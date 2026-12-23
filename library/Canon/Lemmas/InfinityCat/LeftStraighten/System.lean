import Canon.Lemmas.InfinityCat.LeftStraighten.Chains
import Canon.Lemmas.InfinityCat.LeftStraighten.Family
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Systems of transports

A system on a family `e` over `S ⊗ Δ[n]`, with objects `X 0, …, X n` over `S`, moves the simplices
of each `X i` along the chains of subsets out of `i`.  It identifies `X i` with the part of `e`
over the vertex `i`, and moving along a chain through a vertex `c` is moving along the part below
`c` and then along the part above it.  No fibration condition is imposed.

## Main definitions

* `InfinityCat.LeftStraighten.System e X`, with `System.point`, the simplex of `X c` of a member
  over the vertex `c`.
* `System.restrict`: restriction along a simplicial operator.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace InfinityCat.LeftStraighten

namespace Family

variable {B B' : SSet.{u}} (e : Family B)

/-- Simplices of a restricted family with the same images in the base and in the total object of
the family are equal. -/
theorem pull_total_ext (f : B' ⟶ B) {d : SimplexCategoryᵒᵖ} {t t' : (e.pull f).total.obj d}
    (h₁ : t.1 = t'.1) (h₂ : (e.pullMap f).app d t = (e.pullMap f).app d t') : t = t' := by
  obtain ⟨b, v⟩ := t
  obtain ⟨b', v'⟩ := t'
  change b = b' at h₁
  subst h₁
  exact congrArg (Sigma.mk b) (eq_of_heq (Sigma.mk.inj_iff.1 h₂).2)

end Family

variable {S : SSet.{u}} {n : ℕ}

/-- A system of transports on a family `e` over `S ⊗ Δ[n]` with objects `X i` over `S`. -/
@[ext]
structure System (e : Family (S ⊗ Δ[n])) (X : Fin (n + 1) → Over S) where
  /-- The transport of the simplices of `X i` along the chains out of `i`. -/
  map (i : Fin (n + 1)) : (X i).left ⊗ out.{u} i ⟶ e.total
  map_proj (i : Fin (n + 1)) : map i ≫ e.proj = (X i).hom ⊗ₘ out.maxMap i
  existsUnique (i : Fin (n + 1)) {d : SimplexCategoryᵒᵖ} (t : e.total.obj d) :
    t.1.2 = stdSimplex.const n i d → ∃! x, (map i).app d (x, out.single i d) = t
  split {i c : Fin (n + 1)} (h : i ≤ c) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) (y : (X c).left.obj d) :
    (∀ j, c ∈ out.mem I j) →
      (map c).app d (y, out.single c d) = (map i).app d (x, (out.below i c h).app d I) →
        (map c).app d (y, (out.above i c).app d I) = (map i).app d (x, I)

end InfinityCat.LeftStraighten

namespace InfinityCat.LeftStraighten.System

variable {S : SSet.{u}} {n : ℕ} {e : Family (S ⊗ Δ[n])} {X : Fin (n + 1) → Over S}
  (σ : System e X)

/-- A transported simplex lies over the simplex and the largest elements of the chain. -/
theorem proj_app (i : Fin (n + 1)) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) :
    ((σ.map i).app d (x, I)).1 = ((X i).hom.app d x, (out.maxMap i).app d I) :=
  congrArg (fun φ : (X i).left ⊗ out.{u} i ⟶ S ⊗ Δ[n] =>
    φ.app d ((x, I) : ((X i).left ⊗ out.{u} i).obj d)) (σ.map_proj i)

/-- Transported simplices are natural. -/
theorem app_map (i : Fin (n + 1)) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : (X i).left.obj d) (I : (out.{u} i).obj d) :
    (σ.map i).app d' ((X i).left.map θ x, (out.{u} i).map θ I) =
      e.total.map θ ((σ.map i).app d (x, I)) :=
  NatTrans.naturality_apply (σ.map i) θ ((x, I) : ((X i).left ⊗ out.{u} i).obj d)

section Point

variable (c : Fin (n + 1)) {d : SimplexCategoryᵒᵖ} (t : e.total.obj d)
  (ht : t.1.2 = stdSimplex.const n c d)

/-- The simplex of `X c` of a member of the family over the vertex `c`. -/
noncomputable def point : (X c).left.obj d :=
  (σ.existsUnique c t ht).exists.choose

theorem map_point : (σ.map c).app d (σ.point c t ht, out.single c d) = t :=
  (σ.existsUnique c t ht).exists.choose_spec

theorem point_eq {x : (X c).left.obj d} (hx : (σ.map c).app d (x, out.single c d) = t) :
    σ.point c t ht = x :=
  (σ.existsUnique c t ht).unique (σ.map_point c t ht) hx

theorem hom_point : (X c).hom.app d (σ.point c t ht) = t.1.1 := by
  have h := congrArg (fun t : e.total.obj d => t.1.1) (σ.map_point c t ht)
  rwa [σ.proj_app] at h

theorem map_point_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (ht' : (e.total.map θ t).1.2 = stdSimplex.const n c d') :
    (X c).left.map θ (σ.point c t ht) = σ.point c (e.total.map θ t) ht' := by
  refine (σ.point_eq c _ ht' ?_).symm
  rw [← out.map_single c θ, σ.app_map, σ.map_point]

end Point

/-- Two transported simplices at a vertex are equal only for equal simplices. -/
theorem eq_of_map_single {i : Fin (n + 1)} {d : SimplexCategoryᵒᵖ} {x x' : (X i).left.obj d}
    (h : (σ.map i).app d (x, out.single i d) = (σ.map i).app d (x', out.single i d)) : x = x' :=
  (σ.existsUnique i _ (by rw [σ.proj_app, out.maxMap_single])).unique h rfl

/-- The largest elements of the part below a vertex are constant. -/
theorem proj_below {i c : Fin (n + 1)} (h : i ≤ c) {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) :
    ((σ.map i).app d (x, (out.below i c h).app d I)).1.2 = stdSimplex.const n c d := by
  rw [σ.proj_app]
  exact (out.maxMap_eq_iff _ _).2 fun j => out.maxHom_below h I j

section Restrict

variable {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)

/-- The transport of a restricted system. -/
def restrictMap (a : Fin (m + 1)) :
    (X (θ.toOrderHom a)).left ⊗ out.{u} a ⟶ (e.pull (S ◁ SSet.stdSimplex.map θ)).total :=
  e.pullLift _ ((X (θ.toOrderHom a)).hom ⊗ₘ out.maxMap a)
    ((_ ◁ out.image θ.toOrderHom a) ≫ σ.map (θ.toOrderHom a)) (by
      rw [Category.assoc, σ.map_proj]
      ext d z
      · rfl
      · exact out.stdSimplex_ext fun j => out.maxHom_image θ.toOrderHom a z.2 j)

theorem restrictMap_fst (a : Fin (m + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (X (θ.toOrderHom a)).left.obj d) (I : (out.{u} a).obj d) :
    ((σ.restrictMap θ a).app d (x, I)).1 =
      ((X (θ.toOrderHom a)).hom.app d x, (out.maxMap a).app d I) :=
  rfl

theorem restrictMap_pullMap (a : Fin (m + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (X (θ.toOrderHom a)).left.obj d) (I : (out.{u} a).obj d) :
    (e.pullMap (S ◁ SSet.stdSimplex.map θ)).app d ((σ.restrictMap θ a).app d (x, I)) =
      (σ.map (θ.toOrderHom a)).app d (x, (out.image θ.toOrderHom a).app d I) :=
  congrArg (fun φ : (X (θ.toOrderHom a)).left ⊗ out.{u} a ⟶ e.total =>
    φ.app d ((x, I) : ((X (θ.toOrderHom a)).left ⊗ out.{u} a).obj d)) (e.pullLift_pullMap _ _ _ _)

/-- The restriction of a system along a simplicial operator. -/
def restrict :
    System (e.pull (S ◁ SSet.stdSimplex.map θ)) fun a => X (θ.toOrderHom a) where
  map := σ.restrictMap θ
  map_proj _ := Family.pullLift_proj _ _ _ _ _
  existsUnique a d t ht := by
    let t' : e.total.obj d := (e.pullMap _).app d t
    have ht' : t'.1.2 = stdSimplex.const n (θ.toOrderHom a) d := by
      refine (congrArg ((SSet.stdSimplex.map θ).app d) ht).trans ?_
      exact out.stdSimplex_ext fun _ => rfl
    obtain ⟨x, hx, huniq⟩ := σ.existsUnique _ t' ht'
    refine ⟨x, ?_, fun x' hx' => huniq x' ?_⟩
    · refine e.pull_total_ext _ ?_ ?_
      · rw [σ.restrictMap_fst]
        refine Prod.ext ?_ ((out.maxMap_single a).trans ht.symm)
        have h := congrArg (fun t : e.total.obj d => t.1.1) hx
        rwa [σ.proj_app] at h
      · rw [σ.restrictMap_pullMap, out.image_single]
        exact hx
    · have h := congrArg ((e.pullMap _).app d) hx'
      rwa [σ.restrictMap_pullMap, out.image_single] at h
  split {i c} h {d} x I y hc hy := by
    have hy' := congrArg ((e.pullMap _).app d) hy
    rw [σ.restrictMap_pullMap, σ.restrictMap_pullMap, out.image_single,
      ← out.below_image θ.toOrderHom h] at hy'
    have hc' : ∀ j, θ.toOrderHom c ∈ out.mem ((out.image θ.toOrderHom i).app d I) j :=
      fun j => Finset.mem_image_of_mem _ (hc j)
    refine e.pull_total_ext _ ?_ ?_
    · rw [σ.restrictMap_fst, σ.restrictMap_fst, out.maxMap_above I hc]
      refine Prod.ext ?_ rfl
      have h₁ := congrArg (fun t : (e.pull (S ◁ SSet.stdSimplex.map θ)).total.obj d => t.1.1) hy
      exact h₁
    · rw [σ.restrictMap_pullMap, σ.restrictMap_pullMap, ← out.above_image θ.toOrderHom]
      exact σ.split (θ.toOrderHom.monotone h) x _ y hc' hy'

end Restrict

end InfinityCat.LeftStraighten.System
