/-
Adjunctions between split idempotent 2-morphisms.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FusionFieldTheory.Dualizable.Zigzag
import Mathlib.CategoryTheory.Retract

/-!
# Adjunctions between split idempotent 2-morphisms

In a bicategory let a composite `π ≫ ι` be a retract of an identity 1-morphism and `ι ≫ π` be
isomorphic to one. Then `π` and `ι` are adjoint in both directions: the idempotent acts as the
identity on the retract. Let an idempotent 2-morphism of a left adjoint and its mate split. Then
the splittings are adjoint.

* `CategoryTheory.Bicategory.nonempty_adjunction_of_retract_id`
* `CategoryTheory.Bicategory.Adjunction.ofSplit`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- The idempotent of a retract of an identity fixes the retract on the right. -/
theorem idempotent_whiskerRight_of_retract_id {e : a ⟶ a} (r : Retract e (𝟙 a)) :
    (r.r ≫ r.i) ▷ e = 𝟙 (𝟙 a ≫ e) := by
  have : IsSplitMono (𝟙 a ◁ r.i) := IsSplitMono.mk' ⟨𝟙 a ◁ r.r, by simp⟩
  rw [← cancel_mono (𝟙 a ◁ r.i), ← whisker_exchange, Category.id_comp]
  simp [unitors_inv_equal]

/-- The idempotent of a retract of an identity fixes the retract on the left. -/
theorem whiskerLeft_idempotent_of_retract_id {e : a ⟶ a} (r : Retract e (𝟙 a)) :
    e ◁ (r.r ≫ r.i) = 𝟙 (e ≫ 𝟙 a) := by
  have : IsSplitMono (r.i ▷ 𝟙 a) := IsSplitMono.mk' ⟨r.r ▷ 𝟙 a, by simp⟩
  rw [← cancel_mono (r.i ▷ 𝟙 a), whisker_exchange, Category.id_comp]
  simp [unitors_inv_equal]

/-- **A splitting of a retract of an identity is an adjunction, in both directions.** -/
theorem nonempty_adjunction_of_retract_id {p : a ⟶ b} {s : b ⟶ a} (r : Retract (p ≫ s) (𝟙 a))
    (j : s ≫ p ≅ 𝟙 b) : Nonempty (p ⊣ s) ∧ Nonempty (s ⊣ p) := by
  -- `p` and `s` are retracts of their composites with the retract
  let P : p ≅ (p ≫ s) ≫ p := (ρ_ p).symm ≪≫ whiskerLeftIso p j.symm ≪≫ (α_ p s p).symm
  let S : s ≅ s ≫ p ≫ s := (λ_ s).symm ≪≫ whiskerRightIso j.symm s ≪≫ α_ s p s
  have hp : (r.r ≫ r.i) ▷ p = 𝟙 (𝟙 a ≫ p) := by
    rw [← cancel_mono (𝟙 a ◁ P.hom), ← whisker_exchange, whiskerRight_comp,
      idempotent_whiskerRight_of_retract_id r]
    simp
  have hs : s ◁ (r.r ≫ r.i) = 𝟙 (s ≫ 𝟙 a) := by
    rw [← cancel_mono (S.hom ▷ 𝟙 a), whisker_exchange, comp_whiskerLeft,
      whiskerLeft_idempotent_of_retract_id r]
    simp
  have : IsIso (r.r ▷ p) := ⟨r.i ▷ p, (comp_whiskerRight _ _ _).symm.trans hp,
    (comp_whiskerRight _ _ _).symm.trans (by rw [r.retract, id_whiskerRight])⟩
  have : IsIso (s ◁ r.r) := ⟨s ◁ r.i, (whiskerLeft_comp _ _ _).symm.trans hs,
    (whiskerLeft_comp _ _ _).symm.trans (by rw [r.retract, whiskerLeft_id])⟩
  have : IsIso (leftZigzag r.r j.hom) := by
    simp only [leftZigzag, bicategoricalComp]; infer_instance
  have : IsIso (rightZigzag r.r j.hom) := by
    simp only [rightZigzag, bicategoricalComp]; infer_instance
  have : IsIso (s ◁ r.i) := ⟨s ◁ r.r, (whiskerLeft_comp _ _ _).symm.trans
    (by rw [r.retract, whiskerLeft_id]), (whiskerLeft_comp _ _ _).symm.trans hs⟩
  have : IsIso (r.i ▷ p) := ⟨r.r ▷ p, (comp_whiskerRight _ _ _).symm.trans
    (by rw [r.retract, id_whiskerRight]), (comp_whiskerRight _ _ _).symm.trans hp⟩
  have : IsIso (leftZigzag j.inv r.i) := by
    simp only [leftZigzag, bicategoricalComp]; infer_instance
  have : IsIso (rightZigzag j.inv r.i) := by
    simp only [rightZigzag, bicategoricalComp]; infer_instance
  obtain ⟨adj, -⟩ := FusionFieldTheory.Dualizable.nonempty_adjunction_of_isIso_zigzag r.r j.hom
  obtain ⟨adj', -⟩ := FusionFieldTheory.Dualizable.nonempty_adjunction_of_isIso_zigzag j.inv r.i
  exact ⟨⟨adj⟩, ⟨adj'⟩⟩

variable {K c : a ⟶ b} {K' h : b ⟶ a}

/-- **Splittings of an idempotent and of its mate are adjoint.** -/
def Adjunction.ofSplit (adj : K ⊣ K') (π : K ⟶ c) (ι : c ⟶ K) (π' : K' ⟶ h) (ι' : h ⟶ K')
    (hι : ι ≫ π = 𝟙 c) (hι' : ι' ≫ π' = 𝟙 h)
    (hm : conjugateEquiv adj adj (π ≫ ι) = π' ≫ ι') : c ⊣ h where
  unit := adj.unit ≫ π ▷ K' ≫ c ◁ π'
  counit := ι' ▷ c ≫ K' ◁ ι ≫ adj.counit
  left_triangle := by
    have hc : (π' ≫ ι') ▷ K ≫ adj.counit = K' ◁ (π ≫ ι) ≫ adj.counit :=
      hm ▸ conjugateEquiv_counit adj adj (π ≫ ι)
    calc leftZigzag (adj.unit ≫ π ▷ K' ≫ c ◁ π') (ι' ▷ c ≫ K' ◁ ι ≫ adj.counit)
        = 𝟙 _ ⊗≫ adj.unit ▷ c ⊗≫ π ▷ K' ▷ c ⊗≫
            c ◁ ((π' ≫ ι') ▷ c ≫ K' ◁ ι ≫ adj.counit) ⊗≫ 𝟙 _ := by
          rw [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ c ⊗≫ π ▷ K' ▷ c ⊗≫ c ◁ (K' ◁ ι ≫ adj.counit) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange_assoc, hc, ← whiskerLeft_comp_assoc,
            ← Category.assoc ι π ι, hι, Category.id_comp]
      _ = 𝟙 _ ⊗≫ adj.unit ▷ c ⊗≫ (π ▷ (K' ≫ c) ≫ c ◁ (K' ◁ ι ≫ adj.counit)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ c ≫ (K ≫ K') ◁ ι) ⊗≫ K ◁ adj.counit ⊗≫ π ▷ 𝟙 b ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ι ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ π ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (ι ≫ π) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = (λ_ c).hom ≫ (ρ_ c).inv := by rw [hι]; bicategory
  right_triangle := by
    have hu : adj.unit ≫ K ◁ (π' ≫ ι') = adj.unit ≫ (π ≫ ι) ▷ K' :=
      hm ▸ unit_conjugateEquiv adj adj (π ≫ ι)
    calc rightZigzag (adj.unit ≫ π ▷ K' ≫ c ◁ π') (ι' ▷ c ≫ K' ◁ ι ≫ adj.counit)
        = 𝟙 _ ⊗≫ h ◁ adj.unit ⊗≫ h ◁ π ▷ K' ⊗≫ ((h ≫ c) ◁ π' ≫
            (ι' ▷ c ≫ K' ◁ ι ≫ adj.counit) ▷ h) ⊗≫ 𝟙 _ := by
          rw [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (h ◁ (adj.unit ≫ π ▷ K') ≫ ι' ▷ (c ≫ K')) ⊗≫
            K' ◁ ι ▷ K' ⊗≫ adj.counit ▷ K' ⊗≫ π' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙 a ⊗≫ K' ◁ (adj.unit ≫ (π ≫ ι) ▷ K') ⊗≫
            adj.counit ▷ K' ⊗≫ π' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙 a ⊗≫ K' ◁ adj.unit ⊗≫ ((K' ≫ K) ◁ (π' ≫ ι') ≫
            adj.counit ▷ K') ⊗≫ π' ⊗≫ 𝟙 _ := by
          rw [← hu]; bicategory
      _ = 𝟙 _ ⊗≫ ι' ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ ((π' ≫ ι') ≫ π') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (ι' ≫ π') ⊗≫ 𝟙 _ := by
          rw [adj.right_triangle,
            show (π' ≫ ι') ≫ π' = π' by rw [Category.assoc, hι', Category.comp_id]]
          bicategory
      _ = (ρ_ h).hom ≫ (λ_ h).inv := by rw [hι']; bicategory

end CategoryTheory.Bicategory
