/-
Two involutive cells over the same involution differ by a sign.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCommute
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.NegativeCell

/-!
# Involutive cells up to a sign

The involutive cells over an involution of `a` at an object `y` are `κ` and `-κ` if the
2-endomorphisms of the identity of `a ⊗ y` are the scalars.

* `FurtherProofs.EmergentFermions.eq_or_eq_neg_of_isInvolutive`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- A 2-endomorphism of an equivalence is a scalar if those of the identity of its source are. -/
theorem exists_eq_smul_of_isEquivalence [LocallyLinear k D] {a b : D} {f g : a ⟶ b}
    (hf : Bicategory.IsEquivalence f) (ha : ∀ φ : 𝟙 a ⟶ 𝟙 a, ∃ c : k, φ = c • 𝟙 _) (κ κ' : f ≅ g) :
    ∃ c : k, κ'.hom = c • κ.hom := by
  obtain ⟨f', ⟨η⟩, ⟨θ⟩⟩ := hf
  obtain ⟨φ, hφ⟩ := ((Bicategory.Equivalence.mkOfAdjointifyCounit η θ).postcompEquivalence
    a).functor.map_surjective
      (show 𝟙 a ≫ f ⟶ 𝟙 a ≫ f from (λ_ f).hom ≫ (κ'.hom ≫ κ.inv) ≫ (λ_ f).inv)
  change φ ▷ f = _ at hφ
  obtain ⟨c, rfl⟩ := ha φ
  refine ⟨c, ?_⟩
  rw [LocallyLinear.smul_whiskerRight, id_whiskerRight] at hφ
  have h₁ := congrArg (fun t => (λ_ f).inv ≫ t ≫ (λ_ f).hom ≫ κ.hom) hφ
  simpa using h₁.symm

/-- If an equivalence has no nonzero 2-endomorphism then neither has any 1-morphism with the same
source. -/
theorem id_eq_zero_of_isEquivalence [LocallyLinear k D] {a b c : D} {f : a ⟶ b}
    (hf : Bicategory.IsEquivalence f) (h : 𝟙 f = 0) (g : a ⟶ c) : 𝟙 g = 0 := by
  have hz {b : D} (f : a ⟶ b) : (0 : 𝟙 a ⟶ 𝟙 a) ▷ f = 0 := by
    rw [← zero_smul k (𝟙 (𝟙 a)), LocallyLinear.smul_whiskerRight, zero_smul]
  have h₁ : 𝟙 (𝟙 a) = 0 := hf.whiskerRight_injective <| by
    rw [hz, id_whiskerRight, ← (λ_ f).hom_inv_id, ← Category.id_comp (λ_ f).inv, h]
    simp
  have h₂ : (λ_ g).inv ≫ (𝟙 (𝟙 a)) ▷ g ≫ (λ_ g).hom = 0 := by
    rw [h₁, hz]
    simp
  simpa using h₂

variable {X : HalfBraided MD} {s : X.obj ⟶ X.obj} {μ : s ≫ s ≅ 𝟙 X.obj} {y : D}
  {κ κ' : CellAt X.braiding.app X.braiding.app s y}

/-- **Two involutive cells at the same object differ by a sign.** -/
theorem eq_or_eq_neg_of_isInvolutive (hD : MD.IsLinear k)
    (hy : ∀ φ : 𝟙 (MD.tensorObj X.obj y) ⟶ 𝟙 (MD.tensorObj X.obj y), ∃ c : k, φ = c • 𝟙 _)
    (hκ : IsInvolutive μ κ) (hκ' : IsInvolutive μ κ') : κ' = κ ∨ κ' = negCell κ := by
  have := hD.toLocallyLinear
  have hs : Bicategory.IsEquivalence s := ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩
  have hX : Bicategory.IsEquivalence (X.braiding.app y) := by
    obtain ⟨E, hE⟩ := X.braiding.isEquivalence y
    exact (show Bicategory.IsEquivalence (X.braiding.braid.app y) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have hf : Bicategory.IsEquivalence (MD.tensorHom s (𝟙 y) ≫ X.braiding.app y) :=
    (SymBicatGeneral.isEquivalence_tensorHom _ hs (.id y)).comp hX
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isEquivalence hf hy κ κ'
  have h₁ : (compCellAt κ' κ').hom = (c * c) • (compCellAt κ κ).hom := by
    simp only [compCellAt, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hc,
      LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
  rw [IsInvolutive, h₁, Linear.smul_comp] at hκ'
  have h₂ : (c * c - 1) • ((compCellAt κ κ).hom ≫ X.braiding.app y ◁ leftMap₂ y μ.hom) = 0 := by
    rw [sub_smul, one_smul, ← hκ', ← hκ, sub_self]
  rcases smul_eq_zero.1 h₂ with h₃ | h₃
  · rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 h₃) with rfl | rfl
    · exact .inl (Iso.ext (hc.trans (one_smul k _)))
    · exact .inr (Iso.ext (hc.trans (neg_one_smul k _)))
  · have hg : Bicategory.IsEquivalence (MD.tensorHom (s ≫ s) (𝟙 y) ≫ X.braiding.app y) :=
      (SymBicatGeneral.isEquivalence_tensorHom _ (hs.comp hs) (.id y)).comp hX
    let i := compCellAt κ κ ≪≫ whiskerLeftIso (X.braiding.app y)
      ((tensorLeftBy MD.toTensorAssociator y).map₂Iso μ)
    have h₄ := id_eq_zero_of_isEquivalence (k := k) hg (by
      rw [← i.hom_inv_id, show i.hom = 0 from h₃, Limits.zero_comp])
        (MD.tensorHom s (𝟙 y) ≫ X.braiding.app y)
    refine .inl (Iso.ext ?_)
    rw [← Category.id_comp κ'.hom, ← Category.id_comp κ.hom, h₄, Limits.zero_comp,
      Limits.zero_comp]

end FurtherProofs.EmergentFermions
