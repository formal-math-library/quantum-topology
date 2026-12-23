import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.InfinityCat.LeftStraighten.System

/-!
# The values of a system on chains of paths

A chain of paths from `a` to `b` in `[n]` is a chain of subsets out of `a` with largest element
`b`.  Moving a simplex of `X a` along it gives a member over the vertex `b`, so a simplex of
`X b`: a system gives each chain of paths from `a` to `b` a simplex of the mapping complex
`Map_S(X a, X b)`.  These values respect identities and composition, by the law of a system.

## Main definitions and results

* `InfinityCat.LeftStraighten.out.ofPath`: chains of paths as chains of subsets.
* `System.value`: the value on a chain of paths, with `value_app`, `value_map`, `value_id`,
  `value_comp` and `value_restrict`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open CoherentNerve (Chains sComp sId)

namespace InfinityCat.LeftStraighten

variable {n : ℕ}

namespace out

variable {a b c : ULift.{u} (Fin (n + 1))} {d d' : SimplexCategoryᵒᵖ}

open Classical in
/-- The subset of a path. -/
noncomputable def pathSet (a b : ULift.{u} (Fin (n + 1)))
    (p : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k => ULift.up k ∈ p.I

open Classical in
theorem mem_pathSet {p : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b}
    {k : Fin (n + 1)} : k ∈ pathSet a b p ↔ ULift.up k ∈ p.I := by
  simp [pathSet]

/-- A chain of paths out of `a` as a chain of subsets out of `a`. -/
noncomputable def ofPath (a b : ULift.{u} (Fin (n + 1))) : Chains a b ⟶ out a.down where
  app _ := ↾fun s => mk (fun j => pathSet a b (s.obj j))
    (fun _ _ h _ hk => mem_pathSet.2 ((s.map (homOfLE h)).1.1.1 (mem_pathSet.1 hk)))
    (fun j => mem_pathSet.2 (s.obj j).left)
    fun j k hk => (s.obj j).left_le ⟨k⟩ (mem_pathSet.1 hk)
  naturality _ _ _ := rfl

theorem mem_ofPath (s : (Chains a b).obj d) (j : Fin (d.unop.len + 1)) {k : Fin (n + 1)} :
    k ∈ mem ((ofPath a b).app d s) j ↔ ULift.up k ∈ (s.obj j).I :=
  mem_pathSet

theorem maxHom_ofPath (s : (Chains a b).obj d) (j : Fin (d.unop.len + 1)) :
    maxHom ((ofPath a b).app d s) j = b.down :=
  maxHom_eq _ ((mem_ofPath s j).2 (s.obj j).right)
    fun l hl => (s.obj j).le_right ⟨l⟩ ((mem_ofPath s j).1 hl)

theorem maxMap_ofPath (s : (Chains a b).obj d) :
    (maxMap a.down).app d ((ofPath a b).app d s) = stdSimplex.const n b.down d :=
  (maxMap_eq_iff _ _).2 (maxHom_ofPath s)

theorem ofPath_id (a : ULift.{u} (Fin (n + 1))) :
    (ofPath a a).app d (Chains.id a d) = single a.down d := by
  refine ext fun j => Finset.ext fun k => ?_
  rw [mem_ofPath, Chains.id_obj, mem_single, Finset.mem_singleton, Set.mem_singleton_iff]
  exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩

theorem ofPath_comp (h : a.down ≤ c.down) (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    (ofPath a b).app d (Chains.comp s t) =
      union h ((ofPath a c).app d s) ((ofPath c b).app d t) := by
  refine ext fun j => Finset.ext fun k => ?_
  rw [mem_ofPath, Chains.comp_obj, mem_union, Finset.mem_union, mem_ofPath, mem_ofPath]
  rfl

theorem ofPath_push {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) {a b : ULift.{u} (Fin (m + 1))}
    (s : (Chains a b).obj d) :
    (ofPath (f.uliftMap a) (f.uliftMap b)).app d (Chains.push f.uliftMap s) =
      (image f a.down).app d ((ofPath a b).app d s) := by
  refine ext fun j => Finset.ext fun k => ?_
  rw [mem_ofPath, Chains.push_obj, mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨l⟩, hl, hlk⟩
    exact ⟨l, (mem_ofPath s j).2 hl, congrArg ULift.down hlk⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l⟩, (mem_ofPath s j).1 hl, rfl⟩

end out

end InfinityCat.LeftStraighten

namespace InfinityCat.LeftStraighten.System

variable {n : ℕ} {S : SSet.{u}} {e : Family (S ⊗ Δ[n])} {X : Fin (n + 1) → Over S}
  (σ : System e X)

variable {a b c : ULift.{u} (Fin (n + 1))} {d : SimplexCategoryᵒᵖ}

theorem proj_ofPath {m : SimplexCategoryᵒᵖ} (x : (X a.down).left.obj m)
    (s : (Chains a b).obj m) :
    ((σ.map a.down).app m (x, (out.ofPath a b).app m s)).1.2 = stdSimplex.const n b.down m := by
  rw [σ.proj_app]
  exact out.maxMap_ofPath s

/-- The transport of a simplex along a chain of paths, read in the target. -/
noncomputable def along {m : SimplexCategoryᵒᵖ} (s : (Chains a b).obj m)
    (x : (X a.down).left.obj m) : (X b.down).left.obj m :=
  σ.point b.down _ (σ.proj_ofPath x s)

theorem hom_along {m : SimplexCategoryᵒᵖ} (s : (Chains a b).obj m)
    (x : (X a.down).left.obj m) : (X b.down).hom.app m (σ.along s x) = (X a.down).hom.app m x := by
  rw [along, σ.hom_point, σ.proj_app]

theorem map_along {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (s : (Chains a b).obj m)
    (x : (X a.down).left.obj m) :
    (X b.down).left.map θ (σ.along s x) =
      σ.along ((Chains a b).map θ s) ((X a.down).left.map θ x) := by
  refine (σ.point_eq b.down _ _ ?_).symm
  rw [← out.map_single b.down θ, σ.app_map, along, σ.map_point, ← σ.app_map]
  rfl

/-- The value of a system on a chain of paths from `a` to `b`. -/
noncomputable def value (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ)
    (s : (Chains a b).obj d) : (SSet.overSHom (X a.down) (X b.down)).obj d :=
  ⟨{ app := fun m f => ↾fun x => σ.along ((Chains a b).map f s) x
     naturality := fun {m m'} g f => by
       refine ConcreteCategory.hom_ext _ _ fun x => ?_
       change σ.along ((Chains a b).map (f ≫ g) s) ((X a.down).left.map g x) =
         (X b.down).left.map g (σ.along ((Chains a b).map f s) x)
       rw [σ.map_along, Functor.map_comp_apply] },
   fun m f => ConcreteCategory.hom_ext _ _ fun x => σ.hom_along _ x⟩

theorem value_app (s : (Chains a b).obj d) (m : SimplexCategoryᵒᵖ) (f : d ⟶ m)
    (x : (X a.down).left.obj m) :
    (σ.value a b d s).1.app m f x = σ.along ((Chains a b).map f s) x :=
  rfl

/-- Values are determined by transports along the chains. -/
theorem value_ext {v w : (SSet.overSHom (X a.down) (X b.down)).obj d}
    (h : ∀ m f x, v.1.app m f x = w.1.app m f x) : v = w :=
  Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
    ConcreteCategory.hom_ext _ _ (h m f)))

theorem value_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d) :
    σ.value a b d' ((Chains a b).map θ s) =
      (SSet.overSHom (X a.down) (X b.down)).map θ (σ.value a b d s) := by
  refine value_ext fun m f x => ?_
  change σ.along ((Chains a b).map f ((Chains a b).map θ s)) x =
    σ.along ((Chains a b).map (θ ≫ f) s) x
  rw [Functor.map_comp_apply]

theorem along_id (x : (X a.down).left.obj d) : σ.along (Chains.id a d) x = x := by
  refine σ.point_eq _ _ _ ?_
  rw [out.ofPath_id]

theorem along_comp (s : (Chains a c).obj d) (t : (Chains c b).obj d)
    (x : (X a.down).left.obj d) :
    σ.along (Chains.comp s t) x = σ.along t (σ.along s x) := by
  have hac : a.down ≤ c.down := (s.obj 0).left_le c (s.obj 0).right
  have hc : ∀ j, c.down ∈ out.mem
      (out.union hac ((out.ofPath a c).app d s) ((out.ofPath c b).app d t)) j := fun j =>
    Finset.mem_union_right _ (out.self_mem _ j)
  refine σ.point_eq _ _ _ ?_
  rw [out.ofPath_comp hac, along, σ.map_point]
  have h := σ.split hac x _ (σ.along s x) hc (by
    rw [out.below_union hac _ _ (out.maxHom_ofPath s), along, σ.map_point])
  rwa [out.above_union hac _ _ (out.maxHom_ofPath s)] at h

theorem value_id (a : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ) :
    σ.value a a d (Chains.id a d) = sId (C := CategoryTheory.Over S) (X a.down) d := by
  refine value_ext fun m f x => ?_
  change σ.along ((Chains a a).map f (Chains.id a d)) x = x
  exact σ.along_id x

theorem value_comp (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    σ.value a b d (Chains.comp s t) =
      sComp (C := CategoryTheory.Over S) (X := X a.down) (Y := X c.down) (Z := X b.down)
        (σ.value a c d s) (σ.value c b d t) := by
  refine value_ext fun m f x => ?_
  change σ.along ((Chains a b).map f (Chains.comp s t)) x =
    σ.along ((Chains c b).map f t) (σ.along ((Chains a c).map f s) x)
  rw [← σ.along_comp]
  rfl

/-- Transports along chains of paths of a restricted system. -/
theorem along_restrict {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {a b : ULift.{u} (Fin (m + 1))}
    (s : (Chains a b).obj d) (x : (X (θ.toOrderHom a.down)).left.obj d) :
    (σ.restrict θ).along s x =
      σ.along (a := θ.toOrderHom.uliftMap a) (b := θ.toOrderHom.uliftMap b)
        (Chains.push θ.toOrderHom.uliftMap s) x := by
  refine (σ.restrict θ).point_eq _ _ _ ?_
  refine e.pull_total_ext _ ?_ ?_
  · refine (σ.restrictMap_fst θ b.down _ _).trans (Eq.trans ?_ (σ.restrictMap_fst θ a.down x _).symm)
    exact Prod.ext (σ.hom_along _ x)
      ((out.maxMap_single b.down).trans (out.maxMap_ofPath s).symm)
  · refine (σ.restrictMap_pullMap θ b.down _ _).trans
      (Eq.trans ?_ (σ.restrictMap_pullMap θ a.down x _).symm)
    refine Eq.trans ?_ (congrArg (fun I => (σ.map (θ.toOrderHom a.down)).app d (x, I))
      (out.ofPath_push θ.toOrderHom s))
    exact (congrArg (fun I => (σ.map (θ.toOrderHom b.down)).app d (_, I))
      (out.image_single θ.toOrderHom b.down)).trans (σ.map_point _ _ _)

end InfinityCat.LeftStraighten.System
