import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct

/-!
# The edges to the corepresenting vertex of a fibre product

If left fibrations are corepresented by `x₁` and `x₂` over `a₁` and `a₂` and the fibre product of
the slices under `a₁` and `a₂` is corepresented by a pair of arrows `ε₁`, `ε₂`, then their fibre
product is corepresented by a vertex that receives edges from `x₁` and `x₂` over `ε₁` and `ε₂`.

## Main results

* `SSet.leftFibrations.exists_isStronglyInitial_pullback_edges`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace SSet.leftFibrations

open InfinityCat

variable {S : SSet.{u}} [Quasicategory S]

/-- A left fibration corepresented over `a` is the slice under `a`, and the equivalence sends an
arrow to the end of an edge over it out of the corepresenting vertex. -/
theorem exists_isEquivalence_altSlice {X : SSet.{u}} {q : X ⟶ S} (hq : leftFibrations q)
    {x : X _⦋0⦌} (hx : InfinityCat.IsStronglyInitial x) {a : S _⦋0⦌} (ha : q.app _ x = a) :
    ∃ f : altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ S) ⟶ X,
      f ≫ q = altSlice.forget _ ∧ InfinityCat.IsEquivalence f ∧
        ∀ {c : S _⦋0⦌} (ε : Edge a c), ∃ η : Edge x (f.app _ (altSlice.edgeVertex a ε)),
          q.app _ η.edge = ε.edge := by
  have h₀ := HomInitial.isStronglyInitial_identity a
  obtain ⟨f, hf, hfx⟩ := exists_map_of_isStronglyInitial hq (altSlice.forget _) h₀ x
    (ha.trans (SSet.yonedaEquiv_const a).symm)
  refine ⟨f, hf, isEquivalence_of_isStronglyInitial (altSlice.leftFibrations_forget _) hq f hf h₀
    (hfx ▸ hx), fun {c} ε => ?_⟩
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity ε
  refine ⟨(η.map f).ofEq hfx rfl, ?_⟩
  exact (congrArg (fun φ => φ.app _ η.edge) hf).trans hη

/-- **Fibre products of corepresented left fibrations are corepresented by the pair of arrows**
that corepresents the fibre product of the slices, with the edges over the two arrows. -/
theorem exists_isStronglyInitial_pullback_edges {X₁ X₂ : SSet.{u}} {q₁ : X₁ ⟶ S} {q₂ : X₂ ⟶ S}
    (hq₁ : leftFibrations q₁) (hq₂ : leftFibrations q₂) {x₁ : X₁ _⦋0⦌} {x₂ : X₂ _⦋0⦌}
    (hx₁ : InfinityCat.IsStronglyInitial x₁) (hx₂ : InfinityCat.IsStronglyInitial x₂)
    {a₁ a₂ c : S _⦋0⦌} (h₁ : q₁.app _ x₁ = a₁) (h₂ : q₂.app _ x₂ = a₂) (ε₁ : Edge a₁ c)
    (ε₂ : Edge a₂ c)
    {w : (pullback (altSlice.forget (SSet.const a₁ : (Δ[0] : SSet.{u}) ⟶ S))
      (altSlice.forget (SSet.const a₂ : (Δ[0] : SSet.{u}) ⟶ S))) _⦋0⦌}
    (hw : InfinityCat.IsStronglyInitial w)
    (hw₁ : (pullback.fst (altSlice.forget _) (altSlice.forget _)).app _ w =
      altSlice.edgeVertex a₁ ε₁)
    (hw₂ : (pullback.snd (altSlice.forget _) (altSlice.forget _)).app _ w =
      altSlice.edgeVertex a₂ ε₂) :
    ∃ z : (pullback q₁ q₂) _⦋0⦌, InfinityCat.IsStronglyInitial z ∧
      (∃ η : Edge x₁ ((pullback.fst q₁ q₂).app _ z), q₁.app _ η.edge = ε₁.edge) ∧
      ∃ η : Edge x₂ ((pullback.snd q₁ q₂).app _ z), q₂.app _ η.edge = ε₂.edge := by
  obtain ⟨f₁, hf₁, he₁, hη₁⟩ := exists_isEquivalence_altSlice hq₁ hx₁ h₁
  obtain ⟨f₂, hf₂, he₂, hη₂⟩ := exists_isEquivalence_altSlice hq₂ hx₂ h₂
  let F := pullback.map (altSlice.forget _) (altSlice.forget _) q₁ q₂ f₁ f₂ (𝟙 S)
    (by simp [hf₁]) (by simp [hf₂])
  have hF : InfinityCat.IsEquivalence F := DerivedGeometry.isEquivalence_pullback_map hq₁
    (altSlice.leftFibrations_forget _) hf₁ he₁ hf₂ he₂
  have hF₁ : (pullback.fst q₁ q₂).app _ (F.app _ w) = f₁.app _ (altSlice.edgeVertex a₁ ε₁) := by
    rw [← hw₁]
    exact congrArg (fun φ : pullback (altSlice.forget (SSet.const a₁ : (Δ[0] : SSet.{u}) ⟶ S))
      (altSlice.forget (SSet.const a₂ : (Δ[0] : SSet.{u}) ⟶ S)) ⟶ X₁ => φ.app _ w)
      (pullback.lift_fst _ _ _ : F ≫ pullback.fst q₁ q₂ = _)
  have hF₂ : (pullback.snd q₁ q₂).app _ (F.app _ w) = f₂.app _ (altSlice.edgeVertex a₂ ε₂) := by
    rw [← hw₂]
    exact congrArg (fun φ : pullback (altSlice.forget (SSet.const a₁ : (Δ[0] : SSet.{u}) ⟶ S))
      (altSlice.forget (SSet.const a₂ : (Δ[0] : SSet.{u}) ⟶ S)) ⟶ X₂ => φ.app _ w)
      (pullback.lift_snd _ _ _ : F ≫ pullback.snd q₁ q₂ = _)
  obtain ⟨η₁, e₁⟩ := hη₁ ε₁
  obtain ⟨η₂, e₂⟩ := hη₂ ε₂
  exact ⟨F.app _ w, hF.isStronglyInitial_app hw, ⟨η₁.ofEq rfl hF₁.symm, e₁⟩,
    η₂.ofEq rfl hF₂.symm, e₂⟩

end SSet.leftFibrations

end
