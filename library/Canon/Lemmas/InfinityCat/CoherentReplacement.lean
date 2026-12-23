import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.CoherentRetract
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Replacing the objects of a coherent nerve

Let `u a : O a ⟶ a` be maps of a simplicial category `C` such that composition with `u b` is
bijective on the simplices of the mapping objects out of each `O a`.  Then the values of the
coherent nerve can be replaced: there is a homotopy to the identity of the coherent nerve from
a map with the values `O a`, whose edge at each vertex is that of `u a`.

## Main definitions and results

* `CoherentNerve.replacement`, with `ι₁_comp_replacement` and `replacement_app_edge`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (O : C → C) (u : ∀ a, O a ⟶ a)

/-- The values of the replacement at `0` and of the identity at `1`. -/
def endObj : Fin 2 → C → C
  | 0, a => O a
  | 1, a => a

/-- The maps from the values at an end to those at `1`. -/
def endHom : ∀ (s : Fin 2) (a : C), endObj O s a ⟶ a
  | 0, a => u a
  | 1, a => 𝟙 a

variable {O u}

/-- Simplices of mapping objects have unique lifts along the maps at the ends. -/
theorem existsUnique_sComp_endHom
    (h : ∀ (a b : C) (d : SimplexCategoryᵒᵖ) (z : (sHom (O a) b).obj d),
      ∃! y : (sHom (O a) (O b)).obj d, sComp y (constSimplex (u b) d) = z)
    {s t : Fin 2} (hst : s ≤ t) {a b : C} {d : SimplexCategoryᵒᵖ} (x : (sHom a b).obj d) :
    ∃! y : (sHom (endObj O s a) (endObj O t b)).obj d,
      sComp y (constSimplex (endHom O u t b) d) = sComp (constSimplex (endHom O u s a) d) x := by
  fin_cases t
  · obtain rfl : s = 0 := Fin.le_zero_iff.1 hst
    exact h a b d _
  · have hb : constSimplex (endHom O u 1 b) d = sId b d := constSimplex_id b d
    refine ⟨sComp (constSimplex (endHom O u s a) d) x, ?_, fun y hy => ?_⟩
    · exact (congrArg (sComp _) hb).trans (sComp_id _)
    · exact ((sComp_id y).symm.trans (congrArg (sComp y) hb.symm)).trans hy

variable (h : ∀ (a b : C) (d : SimplexCategoryᵒᵖ) (z : (sHom (O a) b).obj d),
      ∃! y : (sHom (O a) (O b)).obj d, sComp y (constSimplex (u b) d) = z)

/-- The lift of a simplex of a mapping object to the values at the ends. -/
noncomputable def endLift {s t : Fin 2} (hst : s ≤ t) {a b : C} {d : SimplexCategoryᵒᵖ}
    (x : (sHom a b).obj d) : (sHom (endObj O s a) (endObj O t b)).obj d :=
  (existsUnique_sComp_endHom h hst x).choose

theorem sComp_endLift {s t : Fin 2} (hst : s ≤ t) {a b : C} {d : SimplexCategoryᵒᵖ}
    (x : (sHom a b).obj d) :
    sComp (endLift h hst x) (constSimplex (endHom O u t b) d) =
      sComp (constSimplex (endHom O u s a) d) x :=
  (existsUnique_sComp_endHom h hst x).choose_spec.1

theorem eq_endLift {s t : Fin 2} (hst : s ≤ t) {a b : C} {d : SimplexCategoryᵒᵖ}
    {x : (sHom a b).obj d} {y : (sHom (endObj O s a) (endObj O t b)).obj d}
    (hy : sComp y (constSimplex (endHom O u t b) d) =
      sComp (constSimplex (endHom O u s a) d) x) : y = endLift h hst x :=
  (existsUnique_sComp_endHom h hst x).choose_spec.2 y hy

theorem endLift_map {s t : Fin 2} (hst : s ≤ t) {a b : C} {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (x : (sHom a b).obj d) :
    (sHom (endObj O s a) (endObj O t b)).map θ (endLift h hst x) =
      endLift h hst ((sHom a b).map θ x) := by
  refine eq_endLift h hst ?_
  rw [← map_constSimplex (endHom O u t b) θ, ← map_constSimplex (endHom O u s a) θ, ← sComp_map,
    ← sComp_map, sComp_endLift]

theorem endLift_sId (s : Fin 2) (a : C) (d : SimplexCategoryᵒᵖ) :
    endLift h (le_refl s) (sId a d) = sId (endObj O s a) d :=
  (eq_endLift h (le_refl s) ((sId_comp _).trans (sComp_id _).symm)).symm

theorem endLift_sComp {r s t : Fin 2} (hrs : r ≤ s) (hst : s ≤ t) {a b c : C}
    {d : SimplexCategoryᵒᵖ} (x : (sHom a b).obj d) (y : (sHom b c).obj d) :
    endLift h (hrs.trans hst) (sComp x y) = sComp (endLift h hrs x) (endLift h hst y) := by
  refine (eq_endLift h (hrs.trans hst) ?_).symm
  rw [sComp_assoc, sComp_endLift, ← sComp_assoc, sComp_endLift, sComp_assoc]

/-- The simplex of the cylinder on the coherent nerve. -/
noncomputable def replacementDiagram {m : ℕ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C)
    (τ : Fin (m + 1) →o Fin 2) :
    Diagram fun i : ULift.{v} (Fin (m + 1)) => endObj O (τ i.down) (S.obj ⟨i⟩) where
  app i j d s := endLift h (τ.monotone ((Chains.le_of_chain s : i ≤ j))) ((S.map ⟨i⟩ ⟨j⟩).app d s)
  app_map i j d d' θ s := by
    rw [NatTrans.naturality_apply (S.map ⟨i⟩ ⟨j⟩) θ s, endLift_map]
  app_id i d := by
    have hid : (S.map ⟨i⟩ ⟨i⟩).app d (Chains.id i d) = sId (S.obj ⟨i⟩) d :=
      congrArg (fun φ => φ.app d PUnit.unit) (S.map_id ⟨i⟩)
    rw [hid]
    exact endLift_sId h _ _ _
  app_comp i j k d s t := by
    have hcomp : (S.map ⟨i⟩ ⟨k⟩).app d (Chains.comp s t) =
        sComp ((S.map ⟨i⟩ ⟨j⟩).app d s) ((S.map ⟨j⟩ ⟨k⟩).app d t) :=
      congrArg (fun φ : ((SimplicialThickening.mk i ⟶[SSet] SimplicialThickening.mk j) ⊗
        (SimplicialThickening.mk j ⟶[SSet] SimplicialThickening.mk k) : SSet.{v}) ⟶
          sHom (S.obj ⟨i⟩) (S.obj ⟨k⟩) => φ.app d (s, t)) (S.map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩)
    rw [hcomp]
    exact endLift_sComp h (τ.monotone ((Chains.le_of_chain s : i ≤ j)))
      (τ.monotone ((Chains.le_of_chain t : j ≤ k))) _ _

/-- The cylinder from the replacement to the identity of the coherent nerve. -/
noncomputable def replacement :
    SimplicialNerve C ⊗ Δ[1] ⟶ SimplicialNerve C where
  app d := ↾fun q => (replacementDiagram h q.1 (stdSimplex.asOrderHom q.2)).toFunctor
  naturality d d' g := by
    ext q
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

theorem ι₁_comp_replacement : ι₁ ≫ replacement h = 𝟙 (SimplicialNerve C) := by
  ext d S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext d' s
  refine (eq_endLift h (s := (1 : Fin 2)) (t := 1) le_rfl (y := (S.map i j).app d' s) ?_).symm
  change sComp _ (constSimplex (𝟙 _) d') = sComp (constSimplex (𝟙 _) d') _
  exact ((congrArg (sComp _) (constSimplex_id _ _)).trans (sComp_id _)).trans
    ((congrArg (fun y => sComp y _) (constSimplex_id _ _)).trans (sId_comp _)).symm

/-- The edge of the cylinder at a vertex is that of `u`. -/
theorem replacement_app_edge
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C) :
    (replacement h).app (op ⦋1⦌)
        ((SimplicialNerve C).σ 0 (S : (SimplicialNerve C) _⦋0⦌), stdSimplex.objMk₁ 1) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (u (S.obj ⟨⟨0⟩⟩))) := by
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    (replacement h).app (op ⦋1⦌)
      ((SimplicialNerve C).σ 0 (S : (SimplicialNerve C) _⦋0⦌), stdSimplex.objMk₁ 1)
  have hT : (underlying T).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      u (S.obj ⟨⟨0⟩⟩) := by
    rw [underlying_map]
    refine (homEquiv' _ _).symm_apply_eq.2 (((constSimplex_zero _).symm.trans ?_).symm)
    refine eq_endLift h (s := (0 : Fin 2)) (t := 1) (Fin.zero_le _)
      (a := S.obj ⟨⟨0⟩⟩) (b := S.obj ⟨⟨0⟩⟩) (y := constSimplex (u (S.obj ⟨⟨0⟩⟩)) (op ⦋0⦌)) ?_
    have hx : ∀ s : (Chains (ULift.up.{v} (0 : Fin 1)) (ULift.up 0)).obj (op ⦋0⦌),
        (S.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ s = sId (S.obj ⟨⟨0⟩⟩) _ := fun s => by
      rw [Chains.eq_id s]
      exact congrArg (fun φ => φ.app (op ⦋0⦌) PUnit.unit) (S.map_id ⟨⟨0⟩⟩)
    refine (congrArg (sComp _) (constSimplex_id _ _)).trans ((sComp_id _).trans ?_)
    exact ((congrArg (sComp (constSimplex (u (S.obj ⟨⟨0⟩⟩)) _)) (hx _)).trans (sComp_id _)).symm
  exact (eq_ofOrderFunctor_mk₁ T).trans
    (congrArg (fun f => ofOrderFunctor (C := C) (down.{v} 1 ⋙ ComposableArrows.mk₁ f)) hT)

/-- The value of the replacement at a vertex. -/
theorem ι₀_comp_replacement_obj
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C)
    (i : SimplicialThickening (ULift.{v} (Fin 1))) :
    EnrichedFunctor.obj (show EnrichedFunctor SSet.{v} _ C from
      (ι₀ ≫ replacement h).app (op ⦋0⦌) (S : (SimplicialNerve C) _⦋0⦌)) i = O (S.obj i) :=
  rfl

end CoherentNerve
