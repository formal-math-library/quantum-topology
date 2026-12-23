import Canon.Lemmas.InfinityCat.LeftStraighten.PartialSystem
import Canon.Lemmas.InfinityCat.LeftStraighten.PathValues

/-!
# Boundary data over a simplex of the nerve

Given a simplex `z` of the nerve of left fibrations over `S`, transports on the
proper chains that agree with `z` along paths determine transports on the boundary of the chains
out of `0`: the proper chains, and those whose subsets share a vertex other than `0`, the last
one allowed.

## Main definitions and results

* `out.boundaryChains n`: the boundary of the chains out of `0`.
* `PartialSystem.Agrees p z`, and `PartialSystem.boundaryMap` with its values.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

namespace out

variable {d : SimplexCategoryᵒᵖ}

/-- The boundary of the chains out of `0`: the proper chains and those whose subsets share a
vertex other than `0`. -/
def boundaryChains (n : ℕ) : (out.{u} (0 : Fin (n + 2))).Subcomplex where
  obj d := {t | t ∈ (proper 0).obj d ∨ ∃ c, c ≠ 0 ∧ ∀ j, c ∈ mem t j}
  map θ _ hI := hI.imp (fun h => (proper 0).map θ h) fun ⟨c, h₀, hc⟩ => ⟨c, h₀, fun _ => hc _⟩

/-- Under the identification with the cube, the boundary is the boundary of the cube. -/
theorem toCube_mem_boundary_iff (I : (out.{u} (0 : Fin (n + 2))).obj d) :
    (toCube (n + 1)).app d I ∈ (subsetCube.boundary (n + 1)).obj d ↔
      I ∈ (boundaryChains n).obj d := by
  rw [subsetCube.mem_boundary_iff]
  refine or_congr ?_ ⟨?_, ?_⟩
  · rw [mem_proper_iff, not_iff_not, Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
    simp only [mem_toCube_iff]
    exact ⟨fun h k => Fin.cases (self_mem I _) h k, fun h k => h _⟩
  · rintro ⟨c, hc⟩
    rw [mem_toCube_iff] at hc
    exact ⟨c.succ, Fin.succ_ne_zero c, fun j => subsetCube.chain_mono I.1 (Fin.zero_le j) hc⟩
  · rintro ⟨c, h₀, hc⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h₀
    exact ⟨k, (mem_toCube_iff I 0 k).2 (hc 0)⟩

end out

namespace PartialSystem

variable {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} {e : Family B}
  {z : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2)))) (SSet.LFib S)}
  (p : PartialSystem j e fun i => (z.obj ⟨⟨i⟩⟩).obj)

/-- Transports on proper chains agree with `z` when along every proper chain of paths they are the
functions of `z`. -/
def Agrees : Prop :=
  ∀ (a b : ULift.{u} (Fin (n + 2))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
    (x : (z.obj ⟨a⟩).obj.left.obj d)
    (hs : (out.ofPath a b).app d s ∈ (out.proper a.down).obj d),
    p.app b.down (pathValue z s x) (out.single b.down d) (out.single_mem_proper b.down d) =
      p.app a.down x ((out.ofPath a b).app d s) hs

variable {p} (hp : p.Agrees) {d : SimplexCategoryᵒᵖ}

/-- The transport forced by `z` along a chain out of `0` through the vertex `c`. -/
noncomputable def valueThrough (p : PartialSystem j e fun i => (z.obj ⟨⟨i⟩⟩).obj)
    (x : (z.obj ⟨⟨0⟩⟩).obj.left.obj d) (I : (out.{u} (0 : Fin (n + 2))).obj d) (c : Fin (n + 2))
    (h₀ : c ≠ 0) : e.total.obj d :=
  p.app c (pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x)
    ((out.above 0 c).app d I) (out.mem_proper_of_ne_zero h₀ _)

variable {x : (z.obj ⟨⟨0⟩⟩).obj.left.obj d} {I : (out.{u} (0 : Fin (n + 2))).obj d}
  {c c' : Fin (n + 2)}

include hp in
/-- A proper chain through a vertex has the transport forced by `z` there. -/
theorem valueThrough_eq_app (h₀ : c ≠ 0) (hc : ∀ j, c ∈ out.mem I j)
    (hI : I ∈ (out.proper 0).obj d) : p.valueThrough x I c h₀ = p.app 0 x I hI := by
  refine p.split (Fin.zero_le c) x I hI _ hc _ ?_
  have hb := out.below_mem_proper (Fin.zero_le c) hI hc
  have heq := out.ofPath_toPath (Fin.zero_le c) I
  exact (hp ⟨0⟩ ⟨c⟩ d _ x (heq ▸ hb)).trans (p.app_congr x heq _ _)

include hp in
/-- Two shared vertices force the same transport. -/
theorem valueThrough_eq (hcc : c ≤ c') (h₀ : c ≠ 0) (h₀' : c' ≠ 0)
    (hc : ∀ j, c ∈ out.mem I j) (hc' : ∀ j, c' ∈ out.mem I j) :
    p.valueThrough x I c h₀ = p.valueThrough x I c' h₀' := by
  let y := pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x
  let J := (out.above 0 c).app d I
  have hy : pathValue z ((out.toPath 0 c' ((Fin.zero_le c).trans hcc)).app d I) x =
      pathValue z ((out.toPath c c' hcc).app d J) y := by
    rw [out.toPath_comp (Fin.zero_le c) hcc I hc, pathValue_comp]
  have hJ : ∀ j, c' ∈ out.mem J j := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc' j, hcc⟩)
  have hmid : p.app c' (pathValue z ((out.toPath c c' hcc).app d J) y) (out.single c' d)
      (out.single_mem_proper c' d) =
      p.app c y ((out.below c c' hcc).app d J)
        (out.below_mem_proper hcc (out.mem_proper_of_ne_zero h₀ J) hJ) :=
    (hp ⟨c⟩ ⟨c'⟩ d _ y (out.mem_proper_of_ne_zero h₀ _)).trans
      (p.app_congr y (out.ofPath_toPath hcc J) _ _)
  have h := p.split hcc y J (out.mem_proper_of_ne_zero h₀ J) _ hJ
    (out.mem_proper_of_ne_zero h₀' _) hmid
  refine h.symm.trans ?_
  rw [valueThrough]
  exact (p.app_congr _ (out.above_above hcc I) _ _).trans
    (congrArg (fun w => p.app c' w ((out.above 0 c').app d I)
      (out.mem_proper_of_ne_zero h₀' _)) hy.symm)

/-- The transport on the boundary of the chains out of `0`: the given one on proper chains, and
the one forced by `z` at each shared vertex. -/
def IsBoundaryValue (p : PartialSystem j e fun i => (z.obj ⟨⟨i⟩⟩).obj)
    (x : (z.obj ⟨⟨0⟩⟩).obj.left.obj d) (I : (out.{u} (0 : Fin (n + 2))).obj d)
    (t : e.total.obj d) : Prop :=
  (∀ hI : I ∈ (out.proper 0).obj d, t = p.app 0 x I hI) ∧
    ∀ (c : Fin (n + 2)) (h₀ : c ≠ 0), (∀ j, c ∈ out.mem I j) → t = p.valueThrough x I c h₀

include hp in
theorem exists_isBoundaryValue (hI : I ∈ (out.boundaryChains n).obj d) :
    ∃ t, p.IsBoundaryValue x I t := by
  by_cases h : I ∈ (out.proper 0).obj d
  · exact ⟨p.app 0 x I h, fun _ => rfl, fun c h₀ hc => (valueThrough_eq_app hp h₀ hc h).symm⟩
  · obtain ⟨c, h₀, hc⟩ := hI.resolve_left h
    refine ⟨p.valueThrough x I c h₀, fun h' => absurd h' h, fun c' h₀' hc' => ?_⟩
    rcases le_total c c' with hcc | hcc
    · exact valueThrough_eq hp hcc h₀ h₀' hc hc'
    · exact (valueThrough_eq hp hcc h₀' h₀ hc' hc).symm

/-- The transport on the boundary is unique. -/
theorem IsBoundaryValue.unique {t t' : e.total.obj d} (hI : I ∈ (out.boundaryChains n).obj d)
    (h : p.IsBoundaryValue x I t) (h' : p.IsBoundaryValue x I t') : t = t' := by
  obtain hI | ⟨c, h₀, hc⟩ := hI
  · exact (h.1 hI).trans (h'.1 hI).symm
  · exact (h.2 c h₀ hc).trans (h'.2 c h₀ hc).symm

/-- The transport forced at a vertex is natural. -/
theorem map_valueThrough (h₀ : c ≠ 0) {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    e.total.map θ (p.valueThrough x I c h₀) =
      p.valueThrough ((z.obj ⟨⟨0⟩⟩).obj.left.map θ x) ((out.{u} (0 : Fin (n + 2))).map θ I) c
        h₀ := by
  refine (p.app_map c θ _ _ _).trans ?_
  have h₁ : (z.obj ⟨⟨c⟩⟩).obj.left.map θ
      (pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d I) x) =
      pathValue z ((out.toPath 0 c (Fin.zero_le c)).app d' ((out.{u} 0).map θ I))
        ((z.obj ⟨⟨0⟩⟩).obj.left.map θ x) := by
    rw [pathValue_map, NatTrans.naturality_apply]
  refine (congrArg (fun w => p.app c w _ _) h₁).trans ?_
  exact p.app_congr _ (NatTrans.naturality_apply (out.above.{u} 0 c) θ I).symm _ _

variable (p)

/-- The transport on the boundary of the chains out of `0`. -/
noncomputable def boundaryMap :
    (z.obj ⟨⟨0⟩⟩).obj.left ⊗ (out.boundaryChains.{u} n : SSet.{u}) ⟶ e.total where
  app _ := ↾fun t => (exists_isBoundaryValue hp (x := t.1) t.2.2).choose
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    obtain ⟨x, I, hI⟩ := t
    have ht := (exists_isBoundaryValue hp (x := x) hI).choose_spec
    have hI' := (out.boundaryChains n).map θ hI
    have ht' := (exists_isBoundaryValue hp (x := (z.obj ⟨⟨0⟩⟩).obj.left.map θ x) hI').choose_spec
    change _ = e.total.map θ (exists_isBoundaryValue hp (x := x) hI).choose
    obtain h | ⟨c, h₀, hc⟩ := hI
    · refine (ht'.1 ((out.proper 0).map θ h)).trans ?_
      rw [ht.1 h, p.app_map]
    · refine (ht'.2 c h₀ fun j => hc _).trans ?_
      rw [ht.2 c h₀ hc, map_valueThrough]

theorem isBoundaryValue_boundaryMap (x : (z.obj ⟨⟨0⟩⟩).obj.left.obj d)
    (I : (out.boundaryChains.{u} n : SSet.{u}).obj d) :
    p.IsBoundaryValue x I.1 ((p.boundaryMap hp).app d (x, I)) :=
  (exists_isBoundaryValue hp I.2).choose_spec

/-- The transport on the boundary lies over the simplex and the largest elements of the chain. -/
theorem boundaryMap_proj :
    p.boundaryMap hp ≫ e.proj ≫ j =
      (z.obj ⟨⟨0⟩⟩).obj.hom ⊗ₘ ((out.boundaryChains n).ι ≫ out.maxMap 0) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
  obtain ⟨x, I, hI⟩ := t
  have ht := p.isBoundaryValue_boundaryMap hp x ⟨I, hI⟩
  change j.app d ((p.boundaryMap hp).app d (x, ⟨I, hI⟩)).1 =
    ((z.obj ⟨⟨0⟩⟩).obj.hom.app d x, (out.maxMap 0).app d I)
  obtain h | ⟨c, h₀, hc⟩ := hI
  · rw [ht.1 h, p.proj_app]
  · rw [ht.2 c h₀ hc, valueThrough, p.proj_app, out.maxMap_above I hc]
    exact Prod.ext (hom_pathValue z _ x) rfl

end PartialSystem

end InfinityCat.LeftStraighten
