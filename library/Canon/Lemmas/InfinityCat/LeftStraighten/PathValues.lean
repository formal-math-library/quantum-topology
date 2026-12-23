import Canon.Lemmas.InfinityCat.LeftStraighten.SystemNerve

/-!
# Simplices of the nerve of left fibrations as maps along paths

A simplex `z` of the coherent nerve of left fibrations over `S` assigns to a chain of paths from
`a` to `b` a function from the simplices of the left fibration at `a` to those of the one at `b`.
These functions are natural, compose and keep identities, and determine `z`.

## Main definitions and results

* `InfinityCat.LeftStraighten.pathValue z s`: the function of a chain of paths.
* `pathValue_map`, `pathValue_id`, `pathValue_comp`, `hom_pathValue`.
* `InfinityCat.LeftStraighten.System.toNerve_eq`: a system whose transports along paths are these
  functions gives back `z`.
* `out.toPath`: the path of a part of a chain below a vertex.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {n : ℕ}

namespace out

variable {i c : Fin (n + 1)} {d d' : SimplexCategoryᵒᵖ}

/-- The part below `c` of a chain through `c`, as a chain of paths from `i` to `c`. -/
def toPath (i c : Fin (n + 1)) (h : i ≤ c) : out.{u} i ⟶ Chains (ULift.up i) (ULift.up c) where
  app d := ↾fun t =>
    { obj := fun j : Fin (d.unop.len + 1) =>
        ({ I := {x | x.down ∈ mem ((below i c h).app d t) j}
           left := self_mem ((below i c h).app d t) j
           right := Finset.mem_insert_self _ _
           left_le := fun _ hk => le_of_mem ((below i c h).app d t) hk
           le_right := fun _ hk => (le_maxHom ((below i c h).app d t) hk).trans_eq
             (maxHom_below h t j) } :
          SimplicialThickening.mk (ULift.up.{u} i) ⟶ SimplicialThickening.mk (ULift.up.{u} c))
      map := fun f => ⟨⟨⟨fun _ hx =>
        subsetCube.chain_mono ((below i c h).app d t).1 (leOfHom f) hx⟩⟩⟩ }
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => Chains.ext fun j => ?_
    rfl

theorem ofPath_toPath (h : i ≤ c) (t : (out.{u} i).obj d) :
    (ofPath (ULift.up i) (ULift.up c)).app d ((toPath i c h).app d t) =
      (below i c h).app d t := by
  refine ext fun j => Finset.ext fun k => ?_
  rw [mem_ofPath]
  exact Iff.rfl

theorem ofPath_injective {a b : ULift.{u} (Fin (n + 1))} {s s' : (Chains a b).obj d}
    (h : (ofPath a b).app d s = (ofPath a b).app d s') : s = s' := by
  refine Chains.ext fun j => Set.ext fun k => ?_
  have hj := congrArg (fun t => k.down ∈ mem t j) h
  simpa only [mem_ofPath, ULift.up_down, eq_iff_iff] using hj

theorem below_of_forall_eq (h : i ≤ c) (t : (out.{u} i).obj d) (hc : ∀ j, maxHom t j = c) :
    (below i c h).app d t = t := by
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, Finset.mem_insert, Finset.mem_filter]
  refine ⟨?_, fun hk => Or.inr ⟨hk, (le_maxHom t hk).trans_eq (hc j)⟩⟩
  rintro (rfl | ⟨hk, -⟩)
  · exact hc j ▸ maxHom_mem t j
  · exact hk

/-- The part up to a later vertex is the part up to `c` followed by the part between them. -/
theorem toPath_comp (h : i ≤ c) {c' : Fin (n + 1)} (hc : c ≤ c') (t : (out.{u} i).obj d)
    (hm : ∀ j, c ∈ mem t j) :
    (toPath i c' (h.trans hc)).app d t =
      Chains.comp ((toPath i c h).app d t)
        ((toPath c c' hc).app d ((above i c).app d t)) := by
  refine ofPath_injective ?_
  rw [ofPath_toPath, ofPath_comp (c := ULift.up c) h, ofPath_toPath, ofPath_toPath]
  refine ext fun j => Finset.ext fun k => ?_
  simp only [mem_below, mem_union, mem_above, Finset.mem_union, Finset.mem_insert,
    Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨hk, hkc⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases le_total k c with hkc' | hck
      · exact Or.inl (Or.inr ⟨hk, hkc'⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨hk, hck⟩, hkc⟩)
  · rintro ((rfl | ⟨hk, hkc⟩) | rfl | ⟨rfl | ⟨hk, -⟩, hkc⟩)
    · exact Or.inr ⟨hm j, hc⟩
    · exact Or.inr ⟨hk, hkc.trans hc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hm j, hkc⟩
    · exact Or.inr ⟨hk, hkc⟩

end out

section PathValue

variable {S : SSet.{u}} {J : Type u} [LinearOrder J]
  (z : EnrichedFunctor SSet.{u} (SimplicialThickening J) (SSet.LFib S))
  {a b c : J} {d d' : SimplexCategoryᵒᵖ}

/-- The function of a simplex of the nerve along a chain of paths. -/
noncomputable def pathValue (s : (Chains a b).obj d) (x : (z.obj ⟨a⟩).obj.left.obj d) :
    (z.obj ⟨b⟩).obj.left.obj d :=
  (show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app d (𝟙 d) x

/-- The value at an operator of a simplex of the nerve is the function along the restricted
chain. -/
theorem app_eq_pathValue (s : (Chains a b).obj d) {m : SimplexCategoryᵒᵖ} (f : d ⟶ m)
    (x : (z.obj ⟨a⟩).obj.left.obj m) :
    (show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
      (z.map ⟨a⟩ ⟨b⟩).app d s).1.app m f x = pathValue z ((Chains a b).map f s) x := by
  have h := NatTrans.naturality_apply (z.map ⟨a⟩ ⟨b⟩) f s
  refine Eq.trans ?_ (congrArg (fun v : (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj m =>
    v.1.app m (𝟙 m) x) h).symm
  change _ = (show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app m (f ≫ 𝟙 m) x
  rw [Category.comp_id]

theorem hom_pathValue (s : (Chains a b).obj d) (x : (z.obj ⟨a⟩).obj.left.obj d) :
    (z.obj ⟨b⟩).obj.hom.app d (pathValue z s x) = (z.obj ⟨a⟩).obj.hom.app d x :=
  ConcreteCategory.congr_hom ((show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).2 d (𝟙 d)) x

theorem pathValue_map (θ : d ⟶ d') (s : (Chains a b).obj d)
    (x : (z.obj ⟨a⟩).obj.left.obj d) :
    (z.obj ⟨b⟩).obj.left.map θ (pathValue z s x) =
      pathValue z ((Chains a b).map θ s) ((z.obj ⟨a⟩).obj.left.map θ x) := by
  rw [← app_eq_pathValue z s θ]
  have h := (show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.naturality θ (𝟙 d)
  refine (ConcreteCategory.congr_hom h x).symm.trans ?_
  change _ = (show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app d' θ ((z.obj ⟨a⟩).obj.left.map θ x)
  refine congrArg (fun f => (show (SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app d' f ((z.obj ⟨a⟩).obj.left.map θ x)) ?_
  exact Category.id_comp θ

theorem pathValue_id (a : J) (x : (z.obj ⟨a⟩).obj.left.obj d) :
    pathValue z (Chains.id a d) x = x :=
  congrArg (fun φ : 𝟙_ SSet.{u} ⟶ SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨a⟩).obj =>
    (φ.app d PUnit.unit).1.app d (𝟙 d) x) (z.map_id ⟨a⟩)

theorem pathValue_comp (s : (Chains a c).obj d) (t : (Chains c b).obj d)
    (x : (z.obj ⟨a⟩).obj.left.obj d) :
    pathValue z (Chains.comp s t) x = pathValue z t (pathValue z s x) :=
  congrArg (fun φ : (Chains a c ⊗ Chains c b : SSet.{u}) ⟶
      SSet.overSHom (z.obj ⟨a⟩).obj (z.obj ⟨b⟩).obj =>
    (φ.app d ((s, t) : (Chains a c ⊗ Chains c b : SSet.{u}).obj d)).1.app d (𝟙 d) x)
    (z.map_comp ⟨a⟩ ⟨c⟩ ⟨b⟩)

end PathValue

/-- A system whose transports along chains of paths are the functions of `z` has the simplex
`z`. -/
theorem System.toNerve_eq {S : SSet.{u}}
    (z : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (SSet.LFib S))
    {e : Family (S ⊗ Δ[n])} (σ : System e fun i => (z.obj ⟨⟨i⟩⟩).obj)
    (h : ∀ (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
      (x : (z.obj ⟨a⟩).obj.left.obj d), σ.along s x = pathValue z s x) :
    System.toNerve (X := fun i => z.obj ⟨⟨i⟩⟩) σ = z := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine congrArg (fun v => (⟨z.obj i, z.obj j, v⟩ :
    Σ A B : SSet.LFib S, (SSet.overSHom A.obj B.obj).obj d)) ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun k => funext fun f =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  exact (h i.as j.as k _ x).trans (app_eq_pathValue z s f x).symm

end InfinityCat.LeftStraighten
