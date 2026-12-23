/-
Equivalences of homotopy coherent nerves from retractions of mapping spaces.
-/
import Canon.Lemmas.InfinityCat.CoherentPathLift
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Simplicial functors that are equivalences

A simplicial functor that has a retraction up to homotopy on every mapping object, and whose values
reach every object up to equivalence, gives an equivalence of homotopy coherent nerves.

## Main results

* `FurtherNotions.isEquivalence_mapOfEnriched_of_edges`: the values reach every object up to
  equivalence.
* `FurtherNotions.isEquivalence_mapOfEnriched`: the values reach every object up to isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SimplicialCategory MorphismProperty InfinityCat CoherentNerve CoherentNerve.Paths

noncomputable section

namespace FurtherNotions

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- The vertices of a coherent nerve that are values of a simplicial functor. -/
def values : Set (SimplicialNerve D _⦋0⦌) :=
  Set.range fun X : C => (ofNerve D).app (op ⦋0⦌) (nerveEquiv.symm (G.obj X))

/-- On the vertices of the coherent nerves a simplicial functor is its map of objects. -/
theorem mapOfEnriched_app_vertex (x : SimplicialNerve C _⦋0⦌) :
    (mapOfEnriched G).app _ x = (ofNerve D).app (op ⦋0⦌)
      (nerveEquiv.symm (G.obj (EnrichedFunctor.obj x ⟨ULift.up 0⟩))) :=
  eq_ofNerve_zero ((mapOfEnriched G).app _ x)

/-- The map of coherent nerves has its image in the full part on the values of the functor. -/
theorem range_mapOfEnriched_le : Subcomplex.range (mapOfEnriched G) ≤
    InfinityCat.fullSubcomplex (SimplicialNerve D) (values G) :=
  range_le_fullSubcomplex _ fun x => ⟨_, (mapOfEnriched_app_vertex G x).symm⟩

/-- The functor to the full part on the values is a trivial fibration if it is one on the mapping
objects. -/
theorem rlp_monomorphisms_lift (hG : ∀ X Y : C, (monomorphisms SSet.{v}).rlp (G.map X Y)) :
    (monomorphisms SSet.{max u v}).rlp
      (Subcomplex.lift (mapOfEnriched G) (range_mapOfEnriched_le G)) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {β τ} sq => ?_⟩
  let ι := (InfinityCat.fullSubcomplex (SimplicialNerve D) (values G)).ι
  have hsq : β ≫ mapOfEnriched G = ∂Δ[m].ι ≫ τ ≫ ι := by
    rw [← Category.assoc, ← sq.w, Category.assoc, Subcomplex.lift_ι]
  suffices ∃ σ : Δ[m] ⟶ SimplicialNerve C, ∂Δ[m].ι ≫ σ = β ∧ σ ≫ mapOfEnriched G = τ ≫ ι by
    obtain ⟨σ, h₁, h₂⟩ := this
    exact ⟨⟨{ l := σ, fac_left := h₁, fac_right := (cancel_mono ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, h₂]) }⟩⟩
  match m, β, τ, hsq with
  | 0, β, τ, _ =>
    obtain ⟨X, hX⟩ := vertex_mem_fullSubcomplex_iff _ |>.1 (SSet.yonedaEquiv τ).2
    refine ⟨SSet.yonedaEquiv.symm ((ofNerve C).app _ (nerveEquiv.symm X)), boundary.hom_ext₀,
      (yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)⟩
    exact (mapOfEnriched_app_vertex G _).trans hX
  | 1, β, τ, h => exact exists_edge_fill G hG β (τ ≫ ι) h
  | n + 2, β, τ, h => exact exists_boundary_fill G β (τ ≫ ι) hG h

/-- A simplicial functor is an equivalence of homotopy coherent nerves if it has a retraction up to
homotopy on every mapping object and every object is equivalent to a value. -/
theorem isEquivalence_mapOfEnriched_of_edges [∀ X Y : C, KanComplex (sHom X Y)]
    [∀ X Y : D, KanComplex (sHom X Y)]
    (h : ∀ X Y : C, ∃ (ψ : sHom (G.obj X) (G.obj Y) ⟶ sHom X Y)
      (K : sHom (G.obj X) (G.obj Y) ⊗ Δ[1] ⟶ sHom (G.obj X) (G.obj Y)),
      G.map X Y ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ G.map X Y)
    (hobj : ∀ y : SimplicialNerve D _⦋0⦌, ∃ x ∈ values G, ∃ e : Edge x y, IsInvertibleEdge e) :
    IsEquivalence (mapOfEnriched G) := by
  have h₀ := rlp_monomorphisms_mapOfEnriched (source G) (fun X => ⟨⟨X⟩, rfl⟩)
    rlp_monomorphisms_source
  have h₁ := rlp_monomorphisms_lift (target G) fun X Y =>
    rlp_monomorphisms_target X Y (h X.obj Y.obj)
  have h₂ : IsEquivalence
      (InfinityCat.fullSubcomplex (SimplicialNerve D) (values (target G))).ι := by
    refine isEquivalence_fullSubcomplex_ι fun y => ?_
    obtain ⟨_, ⟨X, rfl⟩, e, he⟩ := hobj y
    exact ⟨_, ⟨⟨X⟩, rfl⟩, e, he⟩
  have : Quasicategory (SimplicialNerve (Paths G)) := quasicategory_of_trivialFibrations h₀
  have h₃ : IsEquivalence (mapOfEnriched (source G)) :=
    isEquivalence_of_trivialFibration _ fun n => h₀ _ (monomorphisms.infer_property _)
  have h₄ : IsEquivalence (mapOfEnriched (target G)) := by
    have h₅ := (isEquivalence_of_trivialFibration _ fun n =>
      h₁ ∂Δ[n].ι (monomorphisms.infer_property _)).comp h₂
    rwa [Subcomplex.lift_ι] at h₅
  have h₅ : IsEquivalence (mapOfEnriched (constant G)) := by
    refine h₃.of_comp_right ?_
    rw [← mapOfEnriched_comp, constant_comp_source, mapOfEnriched_id]
    exact isEquivalence_of_isIso _
  have h₆ := h₅.comp h₄
  rwa [← mapOfEnriched_comp, constant_comp_target] at h₆

/-- A simplicial functor is an equivalence of homotopy coherent nerves if it has a retraction up to
homotopy on every mapping object and every object is isomorphic to a value. -/
theorem isEquivalence_mapOfEnriched [∀ X Y : C, KanComplex (sHom X Y)]
    [∀ X Y : D, KanComplex (sHom X Y)]
    (h : ∀ X Y : C, ∃ (ψ : sHom (G.obj X) (G.obj Y) ⟶ sHom X Y)
      (K : sHom (G.obj X) (G.obj Y) ⊗ Δ[1] ⟶ sHom (G.obj X) (G.obj Y)),
      G.map X Y ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ G.map X Y)
    (hobj : ∀ Y : D, ∃ X : C, Nonempty (G.obj X ≅ Y)) : IsEquivalence (mapOfEnriched G) := by
  refine isEquivalence_mapOfEnriched_of_edges G h fun y => ?_
  obtain ⟨Y, rfl⟩ : ∃ Y, (ofNerve D).app (op ⦋0⦌) (nerveEquiv.symm Y) = y :=
    ⟨_, (eq_ofNerve_zero y).symm⟩
  obtain ⟨X, ⟨i⟩⟩ := hobj Y
  refine ⟨_, ⟨X, rfl⟩, (nerve.edgeMk i.hom).map (ofNerve D), IsInvertibleEdge.map ?_ _⟩
  refine ⟨nerve.edgeMk i.inv, nerve.edgeMk i.inv, ?_, ?_⟩
  · rw [← nerve.edgeMk_id]
    exact (nerve.nonempty_compStruct_iff _ _ _).2 i.hom_inv_id
  · rw [← nerve.edgeMk_id]
    exact (nerve.nonempty_compStruct_iff _ _ _).2 i.inv_hom_id

end FurtherNotions
