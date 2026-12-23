import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Extension
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.UnitAlgebra

/-!
# Base change of braided functors along a character

Let `π : E ⥤ F` be a braided linear functor out of a rigid category, dense up to direct sums and
retracts, and let `A` be the commutative algebra of `E` that represents `X ↦ Hom(π X, 𝟙)`.  A
braided linear functor `ω : E ⥤ D` with a morphism of algebras `ω A ⟶ 𝟙` extends along `π` to a
braided linear functor `F ⥤ D`: `exists_extension_of_character`.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonObj

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  {F : Type u₁} [Category.{v₁} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] [MonoidalPreadditive F] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  (π : E ⥤ F) [π.Braided] [π.Additive] [π.Linear k] (ω : E ⥤ D) [ω.Braided] [ω.Additive]
  [ω.Linear k]

/-- A braided functor `ω` extends along a dense braided functor `π` when the image under `ω` of the
algebra that represents the morphisms to the unit along `π` has a character. The extension has this
character, and it is fully faithful if the character is universal. -/
theorem exists_extension_of_character [HasFiniteBiproducts D] [IsIdempotentComplete D]
    (hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y)) (g : RetractPres.Generates π.obj)
    {A : E} [MonObj A] [IsCommMonObj A] (e : π.obj A ⟶ 𝟙_ F)
    (he : ∀ X : E, Function.Bijective fun g : X ⟶ A => π.map g ≫ e)
    (he₁ : Functor.LaxMonoidal.ε π ≫ π.map η[A] ≫ e = 𝟙 (𝟙_ F))
    (he₂ : Functor.LaxMonoidal.μ π A A ≫ π.map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ F)).hom)
    (χ : ω.obj A ⟶ 𝟙_ D) (hχ₁ : Functor.LaxMonoidal.ε ω ≫ ω.map η[A] ≫ χ = 𝟙 (𝟙_ D))
    (hχ₂ : Functor.LaxMonoidal.μ ω A A ≫ ω.map μ[A] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom) :
    ∃ (G : F ⥤ D) (_ : G.Braided), G.Additive ∧ G.Linear k ∧
      ((∀ X : E, Function.Bijective fun g : X ⟶ A => ω.map g ≫ χ) → G.Full ∧ G.Faithful) ∧
      ∃ i : π ⋙ G ≅ ω, NatTrans.IsMonoidal i.hom ∧
        i.hom.app A ≫ χ = G.map e ≫ Functor.OplaxMonoidal.η G := by
  let L : FreeMod A ⥤ F := FreeMod.lift π e he₁ he₂
  let L' : FreeMod A ⥤ D := FreeMod.lift ω χ hχ₁ hχ₂
  have : L.Linear k := FreeMod.lift_linear π e he₁ he₂ k
  have : L'.Linear k := FreeMod.lift_linear ω χ hχ₁ hχ₂ k
  have hL : ∀ a b : E, Function.Bijective
      (L.mapLinearMap k (X := FreeMod.of a) (Y := FreeMod.of b)) := fun a b => by
    obtain ⟨b', ⟨_⟩⟩ := hE b
    have h := bijective_map_evalAt π e he a (W := b) (W' := b')
    refine ⟨fun f f' hf => FreeMod.hom_ext (h.1 hf), fun f => ?_⟩
    obtain ⟨f', hf'⟩ := h.2 f
    exact ⟨⟨f'⟩, hf'⟩
  let Λ : ∀ a b : E, (FreeMod.of a ⟶ (FreeMod.of b : FreeMod A)) ≃ₗ[k] (π.obj a ⟶ π.obj b) :=
    fun a b => LinearEquiv.ofBijective (L.mapLinearMap k) (hL a b)
  let φ : ∀ a b : E, (π.obj a ⟶ π.obj b) →ₗ[k] (ω.obj a ⟶ ω.obj b) := fun a b =>
    (L'.mapLinearMap k).comp (Λ a b).symm.toLinearMap
  have hφ : ∀ {a b : E} (f : FreeMod.of a ⟶ (FreeMod.of b : FreeMod A)),
      φ a b (L.map f) = L'.map f := fun {a b} f =>
    congrArg L'.map ((Λ a b).symm_apply_apply f)
  let Φ : FamilyHom k π.obj ω.obj :=
    { hom := φ
      map_id := fun a => ((congrArg (φ a a) (L.map_id (FreeMod.of a)).symm).trans (hφ _)).trans
        (L'.map_id _)
      map_comp := fun {a b c} f g => by
        obtain ⟨f, rfl⟩ := (hL a b).2 f
        obtain ⟨g, rfl⟩ := (hL b c).2 g
        exact ((congrArg (φ a c) (L.map_comp f g).symm).trans (hφ _)).trans
          ((L'.map_comp f g).trans (congrArg₂ (· ≫ ·) (hφ f) (hφ g)).symm) }
  have hmap : ∀ {a b : E} (f : a ⟶ b), φ a b (π.map f) = ω.map f := fun f =>
    ((congrArg (φ _ _) (FreeMod.lift_map_inc π e he₁ he₂ f).symm).trans (hφ _)).trans
      (FreeMod.lift_map_inc ω χ hχ₁ hχ₂ f)
  obtain ⟨G, hG, hGa, hGl, hGf, i, hi, hi'⟩ :=
    exists_braided_extension Φ hmap (fun {a a' b b'} f g => by
      obtain ⟨f, rfl⟩ := (hL a a').2 f
      obtain ⟨g, rfl⟩ := (hL b b').2 g
      let _ := FreeMod.liftMonoidal π e he₁ he₂
      let _ := FreeMod.liftMonoidal ω χ hχ₁ hχ₂
      exact ((congrArg (φ _ _) (Functor.Monoidal.map_tensor L f g).symm).trans (hφ (f ⊗ₘ g))).trans
        ((Functor.Monoidal.map_tensor L' f g).trans
          (congrArg₂ (fun s t => (valueFamily ω).tensorHom s t) (hφ f) (hφ g)).symm)) g
  refine ⟨G, hG, hGa, hGl, fun h => hGf fun a b => ?_, i, hi, ?_⟩
  · -- both functors from the free modules are fully faithful
    obtain ⟨b', ⟨_⟩⟩ := hE b
    have h' := bijective_map_evalAt ω χ h a (W := b) (W' := b')
    have h'' : Function.Bijective (L'.mapLinearMap k (X := FreeMod.of a) (Y := FreeMod.of b)) :=
      ⟨fun f f' hf => FreeMod.hom_ext (h'.1 hf), fun f => ⟨⟨(h'.2 f).choose⟩, (h'.2 f).choose_spec⟩⟩
    exact h''.comp (Λ a b).symm.bijective
  · -- the character is the value at the unit of the free module on `A`
    let f : FreeMod.of A ⟶ (FreeMod.of (𝟙_ E) : FreeMod A) := ⟨(λ_ A).inv⟩
    have h1 : L.map f = e ≫ Functor.LaxMonoidal.ε π := map_leftUnitor_inv_evalAt π e
    have h2 : L'.map f = χ ≫ Functor.LaxMonoidal.ε ω := map_leftUnitor_inv_evalAt ω χ
    have h3 := hi' (e ≫ Functor.LaxMonoidal.ε π)
    have h4 := hi.unit
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h4
    rw [← h1, hφ, h2, h1] at h3
    rw [← cancel_mono (Functor.LaxMonoidal.ε ω), Category.assoc, ← h3, ← h4]
    simp

end FurtherProofs.MultifusionClassification
