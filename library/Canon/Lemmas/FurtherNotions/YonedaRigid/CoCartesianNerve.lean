import Canon.Lemmas.InfinityCat.CoherentCartesian

/-!
# CoCartesian fibrations of coherent nerves

A simplicial functor that is a Kan fibration on mapping objects, and for which every morphism out of
the image of an object lifts to one that is coCartesian up to homotopy, gives a coCartesian
fibration of coherent nerves.

## Main results

* `FurtherNotions.YonedaRigid.isCoCartesianEdge_of_lifting`
* `FurtherNotions.YonedaRigid.isCoCartesianFibration_of_lifting`

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.10.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen CoherentNerve

namespace FurtherNotions.YonedaRigid

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- The edge of a morphism composition with which has the relative lifting property is coCartesian
for the map of coherent nerves, for a simplicial functor with Kan fibrations on mapping objects. -/
theorem isCoCartesianEdge_of_lifting (hG : ∀ X Y : C, Fibration (G.map X Y)) {X Y : C}
    (e : X ⟶ Y) (he : IsLiftingCoCartesianRel G e) :
    InfinityCat.IsCoCartesianEdge (mapOfEnriched G)
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) := by
  intro n σ₀ τ hτ hedge
  let P := HornDiagram.ofHorn σ₀
  have hzo : (ULift.up (0 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up 1 :=
    (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
  have hot : (ULift.up (1 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up (Fin.last _) := by
    change (1 : Fin (n + 3)) < Fin.last _
    rw [Fin.lt_def]
    simp
  have key := hornDiagram_app_edge σ₀ P (HornDiagram.isFace_ofHorn σ₀) hzo.le
    (ULift.up (Fin.last _)) (hzo.trans hot).ne' (Chains.mem_avoid_of_lt hot _)
  rw [hedge] at key
  have key' := key.trans (congrArg (fun f : X ⟶ Y => (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y))
    (underlying_ofOrderFunctor_map_edgePath _ _ _ _))
  have hrel : ∀ t : Σ X Y : C, X ⟶ Y, t = ⟨X, Y, e⟩ → IsLiftingCoCartesianRel G t.2.2 := by
    rintro t rfl
    exact he
  have := hG (hornObj σ₀ (ULift.up 0)) (hornObj σ₀ (ULift.up (Fin.last _)))
  obtain ⟨F, hF, hFT⟩ := P.exists_diagramOver_of_lifting G (z := ULift.up 0) (o := ULift.up 1)
    (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) hzo
    (fun x hx => Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hx)) hot
    (fun x => Fin.le_last x.down) (Diagram.ofBase G σ₀ τ hτ) (map_app_ofHorn G σ₀ τ hτ)
    (hrel _ key')
  exact exists_fill_of_diagramOver G σ₀ τ hτ F hF hFT

/-- A simplicial functor with Kan fibrations on mapping objects gives a coCartesian fibration of
coherent nerves, if every morphism out of the image of an object lifts to one composition with
which has the relative lifting property. -/
theorem isCoCartesianFibration_of_lifting (hG : ∀ X Y : C, Fibration (G.map X Y))
    (hlift : ∀ (X : C) (Z : D) (φ : G.obj X ⟶ Z), ∃ (Y : C) (e : X ⟶ Y) (h : G.obj Y = Z),
      (underlying G).map e ≫ eqToHom h = φ ∧ IsLiftingCoCartesianRel G e) :
    InfinityCat.IsCoCartesianFibration (mapOfEnriched G) := by
  refine ⟨innerFibration_mapOfEnriched G hG, fun x f hf => ?_⟩
  let a : C := EnrichedFunctor.obj x ⟨ULift.up 0⟩
  have h0 : EnrichedFunctor.obj f ⟨ULift.up 0⟩ = G.obj a :=
    congrArg (fun y : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) D =>
      y.obj ⟨ULift.up 0⟩) hf
  let φ := (underlying f).map (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  obtain ⟨Y, e, hY, he, hec⟩ := hlift a _ (eqToHom h0.symm ≫ φ)
  refine ⟨(ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e), ?_, ?_,
    isCoCartesianEdge_of_lifting G hG e hec⟩
  · refine enrichedFunctor_ext_of_sigma fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ d s => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Chains.eq_id s]
    exact congrArg (fun p => (⟨a, a, p⟩ : Σ X Y : C, (sHom X Y).obj d))
      ((map_app_chainsId (J := ULift.{v} (Fin 1)) _ ⟨0⟩ d).trans
        (map_app_chainsId (J := ULift.{v} (Fin 1)) x ⟨0⟩ d).symm)
  · refine (congrArg (fun ψ : nerve C ⟶ SimplicialNerve D =>
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ e)) (ofNerve_comp_mapOfEnriched G)).trans ?_
    refine Eq.trans (congrArg ((ofNerve D).app (op ⦋1⦌)) ?_) (eq_ofOrderFunctor_mk₁ f).symm
    refine ComposableArrows.ext₁ h0.symm hY ?_
    change (underlying G).map e = eqToHom h0.symm ≫ φ ≫ eqToHom hY.symm
    exact eq_comp_eqToHom hY _ _ he

end FurtherNotions.YonedaRigid
