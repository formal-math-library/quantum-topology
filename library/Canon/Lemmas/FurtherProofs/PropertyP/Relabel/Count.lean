/-
The number of solutions with insertions on a twisted space on which the group acts through an
automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Regular

/-!
# Numbers of solutions with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion gives a bijection of the solutions with insertions, and so the numbers of solutions are
the same.

## Main results

* `FurtherProofs.PropertyP.IsLabelTurn.isInGeneralPosition`: general position.
* `FurtherProofs.PropertyP.IsLabelTurn.insertionCount_eq`: the numbers.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Sums over the classes of two equivalence relations which correspond. -/
private theorem finsum_quotient_eq {α β : Type*} {r : Setoid α} {s : Setoid β} {f : α → β}
    (hf : Function.Surjective f) (hr : ∀ a b, s (f a) (f b) ↔ r a b) {u : α → ℤ} {v : β → ℤ}
    (hu : ∀ a b, r a b → u a = u b) (huv : ∀ a, v (f a) = u a) :
    ∑ᶠ c : Quotient s, v c.out = ∑ᶠ c : Quotient r, u c.out := by
  refine (finsum_eq_of_bijective (Quotient.map f fun a b => (hr a b).2) ⟨?_, ?_⟩ fun c => ?_).symm
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact Quotient.sound ((hr a b).1 (Quotient.exact hab))
  · rintro ⟨b⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨⟦a⟧, rfl⟩
  · obtain ⟨a, ha⟩ := hf (Quotient.map f (fun a b => (hr a b).2) c).out
    have h1 : s (Quotient.map f (fun a b => (hr a b).2) c).out (f c.out) := by
      conv_lhs => rw [← c.out_eq]
      exact Quotient.mk_out (f c.out)
    rw [← ha, huv]
    exact hu _ _ (r.symm ((hr _ _).1 (ha.symm ▸ h1)))

/-- Isomorphisms do not change the index. -/
theorem index_equiv_comp_equiv {E F E₁ F₁ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] (D : E →ₗ[ℝ] F)
    (T : E₁ ≃ₗ[ℝ] E) (S : F ≃ₗ[ℝ] F₁) : (S.toLinearMap ∘ₗ D ∘ₗ T.toLinearMap).index = D.index := by
  have h1 : (S.toLinearMap ∘ₗ D ∘ₗ T.toLinearMap).ker = D.ker.comap T.toLinearMap := by
    ext x
    simp
  have h2 : D.range.map S.toLinearMap = (S.toLinearMap ∘ₗ D ∘ₗ T.toLinearMap).range := by
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ T.range]
  rw [LinearMap.index, LinearMap.index, h1, (T.ofSubmodule' D.ker).finrank_eq,
    (Submodule.Quotient.equiv _ _ S h2).finrank_eq]

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

namespace IsLabelTurn

variable (h : IsLabelTurn σ w ε) {A B : Fin 4 → X → ℍ[ℝ]}

include h

/-- Connections near each other correspond. -/
theorem isNear_iff : IsNear (X.relabel σ).frame (turned w A) (turned w B) ↔ IsNear X.frame A B := by
  have h1 : toForm (turned w A - turned w B) = fun x => twistForm id w (toForm (A - B) x) := by
    rw [← turned_sub]
    rfl
  have h2 : ∀ a, ‖twistForm id w a‖ = ‖a‖ := fun a => by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [h.norm_eq_one]
  have h3 : MemLp (fun x => twistForm id w (toForm (A - B) x)) 2 (frameVolume X.frame) ↔
      MemLp (toForm (A - B)) 2 (frameVolume X.frame) := by
    refine ⟨fun h4 => ?_, fun h4 => (twistForm id w).comp_memLp' h4⟩
    have h5 := (twistForm id w⁻¹).comp_memLp' h4
    simpa only [Function.comp_def, h.twistForm_inv_twistForm] using h5
  show IsNear X.frame (turned w A) (turned w B) ↔ _
  constructor
  · rintro ⟨h4, K, hK⟩
    rw [h1] at h4 hK
    exact ⟨h3.1 h4, K, fun x => (h2 _).symm.trans_le (hK x)⟩
  · rintro ⟨h4, K, hK⟩
    refine ⟨h1 ▸ h3.2 h4, K, fun x => ?_⟩
    rw [h1]
    exact (h2 _).trans_le (hK x)

variable {T : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn ≃L[ℝ]
    TwistedJets (twistForm pairTwist) imaginaryForms (X.relabel σ).isLocalFrameOn}
  (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume X.frame] fun x =>
    (twistForm id w (J.1.1 x).1, fun i => twistForm id w ((J.1.1 x).2 i)))
  {S : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame) ≃L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (X.relabel σ).frame)}
  (hS : ∀ F, (S F).1 =ᵐ[frameVolume X.frame] fun x => twistForm id w (F.1 x))
  {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {ι κ : Type*} [Fintype ι] [Fintype κ]

section Value

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ Φ} (hC : C.IsAdmissible P)
  (hA : IsConnection (𝓡 4) pairTwist A) {x : ι → X}

include hC hA

omit [Fintype ι] in
/-- The same conditions hold. -/
theorem value_apply_eq_zero_iff (i : ι) :
    (C.relabel h).value pairTwist (turned w A) x i = 0 ↔ C.value pairTwist A x i = 0 := by
  rw [Insertions.value_relabel h hA hC]
  simp [Prod.ext_iff, h.ne_zero]

omit [Fintype ι] in
theorem value_eq_zero_iff :
    (C.relabel h).value pairTwist (turned w A) x = 0 ↔ C.value pairTwist A x = 0 := by
  simp only [funext_iff]
  exact forall_congr' (h.value_apply_eq_zero_iff hC hA)

end Value

/-- **The numbers of solutions with insertions** are the same. -/
theorem insertionCount_eq {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
    [FiniteDimensional ℂ Φ] {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ Φ} (hC : C.IsAdmissible P)
    (hP : P.HasCompactDomain) (hb : ∃ K, ∀ i x, ‖A i x‖ ≤ K) :
    insertionCount (P.relabel h) (C.relabel h) (turned w A) (X.relabel σ).isTwist
      (X.relabel σ).isComplexField = insertionCount P C A X.isTwist X.isComplexField := by
  obtain ⟨S, hS⟩ := h.exists_turnLp (X := X)
  obtain ⟨T, hT⟩ := h.exists_turnJets (X := X)
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  have h1 : ∀ {B : Fin 4 → X → ℍ[ℝ]} {x : ι → X},
      ((turned w B, x) : (Fin 4 → X.relabel σ → ℍ[ℝ]) × (ι → X.relabel σ)) ∈
        insertionsNear (X.relabel σ).isLocalFrameOn (P.relabel h) (C.relabel h) (turned w A) ↔
          (B, x) ∈ insertionsNear X.isLocalFrameOn P C A := fun {B x} =>
    ⟨fun ⟨⟨h2, h3⟩, h4, h5⟩ => ⟨⟨h.isSolution_iff.1 h2, h.isNear_iff.1 h3⟩, h4,
      (h.value_eq_zero_iff hC (h.isSolution_iff.1 h2).isConnection).1 h5⟩,
    fun ⟨⟨h2, h3⟩, h4, h5⟩ => ⟨⟨h.isSolution_iff.2 h2, h.isNear_iff.2 h3⟩, h4,
      (h.value_eq_zero_iff hC h2.isConnection).2 h5⟩⟩
  have h2 : ∀ z : insertionsNear X.isLocalFrameOn P C A, ∃ K, ∀ i x, ‖z.1.1 i x‖ ≤ K := fun z =>
    z.2.1.2.exists_norm_le_of_bounded hb
  let f : insertionsNear X.isLocalFrameOn P C A → insertionsNear (X.relabel σ).isLocalFrameOn
      (P.relabel h) (C.relabel h) (turned w A) := fun z => ⟨(turned w z.1.1, z.1.2), h1.2 z.2⟩
  refine finsum_quotient_eq (r := insertionSetoid X.isLocalFrameOn P C A)
    (s := insertionSetoid (X.relabel σ).isLocalFrameOn (P.relabel h) (C.relabel h) (turned w A))
    (f := f) (u := fun z => insertionSign P C z.1.1 z.1.2 X.isTwist X.isComplexField)
    (v := fun z => insertionSign (P.relabel h) (C.relabel h) z.1.1 z.1.2 (X.relabel σ).isTwist
      (X.relabel σ).isComplexField) (fun z => ?_)
      (fun y z => and_congr_left' h.isGaugeEquivalent_iff) (fun y z hyz => ?_) fun z => ?_
  · obtain ⟨⟨B, x⟩, hB⟩ := z
    obtain ⟨B, rfl⟩ : ∃ B' : Fin 4 → X → ℍ[ℝ], turned w B' = B :=
      ⟨turned w⁻¹ B, turned_turned_inv h.ne_zero B⟩
    exact ⟨⟨(B, x), h1.1 hB⟩, rfl⟩
  · have h3 : y.1.2 = z.1.2 := hyz.2
    rw [h3]
    exact insertionSign_eq_of_isGaugeEquivalent X.isTwist hK₀ X.denseRange_smoothJet hC
      X.isComplexField hP X.isExhaustion hN y.2.1.1.isConnection (h2 y) (h2 z) hyz.1
      (h3 ▸ y.2.2.2)
  · exact h.insertionSign_eq hT hS hC z.2.1.1.isConnection hP (h2 z)

/-- **General position** is preserved. -/
theorem isInGeneralPosition {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} (hC : C.IsAdmissible P)
    (h1 : IsInGeneralPosition X.isLocalFrameOn P C) :
    IsInGeneralPosition (X.relabel σ).isLocalFrameOn (P.relabel h) (C.relabel h) := by
  obtain ⟨S, hS⟩ := h.exists_turnLp (X := X)
  obtain ⟨T, hT⟩ := h.exists_turnJets (X := X)
  have h2 : ∀ {B : Fin 4 → X.relabel σ → ℍ[ℝ]} {D' : TwistedJets (twistForm pairTwist)
      imaginaryForms (X.relabel σ).isLocalFrameOn →L[ℝ] TwistedLp (twistForm pairTwist)
        imaginaryForms 2 (frameVolume (X.relabel σ).frame)},
      IsSolution (X.relabel σ).isLocalFrameOn (P.relabel h) B → (∃ K, ∀ i x, ‖B i x‖ ≤ K) →
        IsLinearization (X.relabel σ).isLocalFrameOn (P.relabel h) B D' →
          ∃ (A : Fin 4 → X → ℍ[ℝ]) (D : _), turned w A = B ∧ IsSolution X.isLocalFrameOn P A ∧
            (∃ K, ∀ i x, ‖A i x‖ ≤ K) ∧ IsLinearization X.isLocalFrameOn P A D ∧
              D.toLinearMap.index = D'.toLinearMap.index := by
    intro B D' hB hb hD'
    obtain ⟨A, rfl⟩ : ∃ A : Fin 4 → X → ℍ[ℝ], turned w A = B :=
      ⟨turned w⁻¹ B, turned_turned_inv h.ne_zero B⟩
    obtain ⟨D, rfl⟩ : ∃ D, S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap = D' :=
      ⟨S.symm.toContinuousLinearMap ∘L D' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
    exact ⟨A, D, rfl, h.isSolution_iff.1 hB, hb.imp fun K hK i x =>
      (norm_turned h.ne_zero A i x).symm.trans_le (hK i x), (h.isLinearization_iff hT hS).1 hD',
      (index_equiv_comp_equiv D.toLinearMap T.symm.toLinearEquiv S.toLinearEquiv).symm⟩
  constructor
  · intro B x J D' hB hb hD' hJ
    obtain ⟨A, D, rfl, hA, hA', hD, hi⟩ := h2 hB hb hD'
    rw [← hi]
    exact h1.two_mul_card_le hA hA' hD (x := x) fun i hi =>
      ⟨(hJ i hi).1, (h.value_apply_eq_zero_iff hC hA.isConnection i).1 (hJ i hi).2⟩
  · intro B x D' hB hb hD' hx hv hi
    obtain ⟨A, D, rfl, hA, hA', hD, hi'⟩ := h2 hB hb hD'
    exact (h.isRegularInsertion_iff hT hS hC hA.isConnection).2 (h1.isRegularInsertion hA hA' hD hx
      ((h.value_eq_zero_iff hC hA.isConnection).1 hv) (hi'.trans hi))

end IsLabelTurn

end FurtherProofs.PropertyP
