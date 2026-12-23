import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Right orthogonals under equivalences

An equivalence of quasicategories carries suspensions to suspensions, and an equivalence of
homotopy categories carries zero hom-sets to zero hom-sets, so it matches right orthogonals of
classes of objects that it matches.

## Main results

* `InfinityCat.isSuspension_of_iso_target`: suspensions are invariant under isomorphism.
* `InfinityCat.IsEquivalence.isSuspension_app`: equivalences keep suspensions.
* `InfinityCat.IsEquivalence.mem_rightOrthogonal_iff`: equivalences match right orthogonals.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]

/-- An object isomorphic to a suspension of `x` is one. -/
theorem isSuspension_of_iso_target {x y z : A _⦋0⦌} (h : IsSuspension A x y)
    (i : hoObj y ≅ hoObj z) : ∃ x', IsSuspension A x' z ∧ Nonempty (hoObj x ≅ hoObj x') := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ G).1 hG
  obtain ⟨w, rfl, hiso, hpo'⟩ := exists_square_corner_eq (homOfVertex G) 1 1 i
  exact ⟨_, isSuspension_of_square w (isZeroVertex_of_iso (hiso _).some h₀₁)
    (isZeroVertex_of_iso (hiso _).some h₁₀) (hpo' hpo), hiso _⟩

variable {F : A ⟶ B}

/-- An equivalence carries suspensions to suspensions. -/
theorem IsEquivalence.isSuspension_app (hF : IsEquivalence F) {x y : A _⦋0⦌}
    (h : IsSuspension A x y) : IsSuspension B (F.app _ x) (F.app _ y) := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ G).1 hG
  exact isSuspension_of_square (homOfVertex G ≫ F) (hF.isZeroVertex_app h₀₁)
    (hF.isZeroVertex_app h₁₀) (hF.isPushoutSquare_comp hpo)

/-- An equivalence matches the right orthogonals of matching classes of objects. -/
theorem IsEquivalence.mem_rightOrthogonal_iff (hF : IsEquivalence F) {P : Set (A _⦋0⦌)}
    {Q : Set (B _⦋0⦌)} (hPQ : ∀ x, F.app _ x ∈ Q ↔ x ∈ P)
    (hQ : ∀ {q q' : B _⦋0⦌}, Nonempty (hoObj q ≅ hoObj q') → q ∈ Q → q' ∈ Q) (y : A _⦋0⦌) :
    F.app _ y ∈ rightOrthogonal B Q ↔ y ∈ rightOrthogonal A P := by
  have := isEquivalence_hoFunctor_map hF
  let Φ := (hoFunctor.map F).toFunctor
  refine ⟨fun hy x hx y' h => ?_, fun hy q hq w h => ?_⟩
  · have := hy _ ((hPQ x).2 hx) _ (hF.isSuspension_app h)
    exact ⟨fun f g => Φ.map_injective (@Subsingleton.elim _ this (Φ.map f) (Φ.map g))⟩
  · obtain ⟨-, -, G, h₁, h₂⟩ := id hF
    have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩
    obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
    obtain ⟨θ⟩ := h₂.nonempty_iso_hoFunctor
    rw [hoFunctor.map_id, hoFunctor.map_comp] at η θ
    obtain ⟨w', hw, ⟨e⟩⟩ :=
      isSuspension_of_iso_target (hG.isSuspension_app h) (η.app (hoObj y)).symm
    obtain ⟨x₀, ⟨i⟩⟩ := CategoryTheory.Functor.EssSurj.mem_essImage (F := Φ) (hoObj q)
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x₀
    have := hy x ((hPQ x).1 (hQ ⟨i.symm⟩ hq)) w' hw
    let j : Φ.obj (hoObj w') ≅ hoObj w := Φ.mapIso e.symm ≪≫ θ.app (hoObj w)
    refine ⟨fun f g => ?_⟩
    obtain ⟨f', hf⟩ := Φ.map_surjective (i.hom ≫ f ≫ j.inv)
    obtain ⟨g', hg⟩ := Φ.map_surjective (i.hom ≫ g ≫ j.inv)
    have h' := (hf.symm.trans (congrArg Φ.map (@Subsingleton.elim _ this f' g'))).trans hg
    exact (cancel_mono j.inv).1 ((cancel_epi i.hom).1 h')

end InfinityCat

end
