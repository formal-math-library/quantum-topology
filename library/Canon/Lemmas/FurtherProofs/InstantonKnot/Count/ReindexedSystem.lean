/-
Numbers of solutions for the ends of a four-manifold in another order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylindricalData

/-!
# Numbers of solutions for ends in another order

The ends of a four-manifold are listed in another way.  Families of metrics and perturbations which
are cylindrical or sliced on the ends stay so, and the same solutions are counted with the same
signs.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed.signSystem`: the signs.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed.isRegularIn_iff`: regular
  families.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed.number_signSystem`: **the numbers
  of solutions**.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ κ' : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ} (h : W'.IsReindexed W e)
include h

/-- The given order is another one, too. -/
theorem symm : W.IsReindexed W' e.symm where
  slice_eq k := ((h.slice_eq (e.symm k)).trans (congrArg N (e.apply_symm_apply k))).symm
  sign_eq k := ((h.sign_eq (e.symm k)).trans (congrArg ε (e.apply_symm_apply k))).symm
  time_eq := h.time_eq.symm
  endAt_heq k := .symm <| (h.endAt_heq (e.symm k)).trans <| by rw [e.apply_symm_apply]

variable [FiniteDimensional ℝ E]

/-- **Terms which live late on the ends.** -/
theorem isLate_iff {q : (M → FormSpace) → M → FormSpace} {R : ℝ} :
    W'.IsLate q R ↔ W.IsLate q R := by
  refine h.elim (motive := fun W' => W'.IsLate q R ↔ W.IsLate q R)
    ⟨fun h1 => ⟨h1.eq_zero, fun k => ?_⟩, fun h1 => ⟨h1.eq_zero, fun k => h1.eq_of_slice (e k)⟩⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  exact h1.eq_of_slice k

/-- **Late terms.** -/
theorem lateData_eq (R : ℝ) : W'.lateData R = W.lateData R := by
  ext z
  refine and_congr ?_ (and_congr ?_ h.isLate_iff) <;> rw [h.time_eq]

/-- **Products.** -/
theorem isProductSystem_iff {G : T.Stretch} {R R' : ℝ} {η : Type*} {Ω : Set M} {t : η → M → ℝ}
    {L : η → Set M} {J' : η → Set ℝ} :
    W'.IsProductSystem G R R' Ω t L J' ↔ W.IsProductSystem G R R' Ω t L J' := by
  refine h.elim (motive := fun W' => W'.IsProductSystem G R R' Ω t L J' ↔ _)
    ⟨fun h1 => ⟨h1.toIsProductSystem, h1.eq_one, h1.mem, fun k => ?_⟩,
      fun h1 => ⟨h1.toIsProductSystem, h1.eq_one, h1.mem, fun k => h1.exists_eq (e k)⟩⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  exact h1.exists_eq k

/-- **Cylindrical data.** -/
theorem cylindricalData_eq (R : ℝ) : W'.cylindricalData R = W.cylindricalData R := by
  simp only [cylindricalData, h.isProductSystem_iff]

/-- **Sliced data.** -/
theorem slicedData_eq (R : ℝ) : W'.slicedData R = W.slicedData R := by
  simp only [slicedData, h.isProductSystem_iff]

/-- **Terms of the slices.** -/
theorem isSliceTermAfter_iff {q : (M → FormSpace) → M → FormSpace} {R : ℝ} :
    (∀ k, (W'.toEnd k).IsSliceTermAfter q R) ↔ ∀ k, (W.toEnd k).IsSliceTermAfter q R :=
  h.elim (motive := fun W' => (∀ k, (W'.toEnd k).IsSliceTermAfter q R) ↔ _)
    (e.forall_congr_right (q := fun k => (W.toEnd k).IsSliceTermAfter q R))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Q : Perturbation F}

section

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **Families with a given fixed term.** -/
theorem isOver_iff : P.IsOver W' Q ↔ P.IsOver W Q :=
  ⟨fun hP => ⟨h.symm.isCylindrical hP.toIsCylindrical, hP.fixedTerm_eq, hP.eventually_eq_one⟩,
    fun hP => ⟨h.isCylindrical hP.toIsCylindrical, hP.fixedTerm_eq, hP.eventually_eq_one⟩⟩

/-- **Regular families.** -/
theorem isRegularIn_iff {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {k : ℤ} :
    P.IsRegularIn W' Q 𝒟 k ↔ P.IsRegularIn W Q 𝒟 k := by
  have h1 {κ₁ κ₂ : Type} {N₁ : κ₁ → SliceDatum J} {N₂ : κ₂ → SliceDatum J} {ε₁ : κ₁ → ℝ}
      {ε₂ : κ₂ → ℝ} {W₁ : F.Ends N₁ ε₁} {W₂ : F.Ends N₂ ε₂} {e : κ₁ ≃ κ₂}
      (h : W₁.IsReindexed W₂ e) (hP : P.IsRegularIn W₂ Q 𝒟 k) : P.IsRegularIn W₁ Q 𝒟 k :=
    ⟨⟨h.isOver_iff.2 hP.toIsOver, hP.mem⟩,
      fun x => h.withLimits_eq (h.heq_limits x) ▸ hP.isRegularTo (h.limits x)⟩
  exact ⟨h1 h.symm, h1 h⟩

end

variable [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {r : κ → ℕ} {r' : κ' → ℕ} (hr : ∀ k, r' k = r (e k)) {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {d' : ∀ k, (N' k).CriticalClass → ZMod 2} (hd : ∀ k, HEq (d' k) (d (e k)))
  {o₀ : ∀ k, (N k).Signs} {o₀' : ∀ k, (N' k).Signs} (ho₀ : ∀ k, HEq (o₀' k) (o₀ (e k)))
  (σ : W.SignSystem Q r d o₀)

/-- **The signs** for the ends in another order. -/
def signSystem : W'.SignSystem Q r' d' o₀' where
  signs hP := h.signs (σ.signs (h.isOver_iff.1 hP))
  isCoherent hP := h.isCoherent hr hd ho₀ (σ.isCoherent (h.isOver_iff.1 hP))
  sign_eq hP hP' _ _ hPP' x _ hA _ _ S := σ.sign_eq (h.isOver_iff.1 hP) (h.isOver_iff.1 hP') hPP'
    (h.limits x) ((h.withLimits_eq (h.heq_limits x)).subset hA) S

/-- **The numbers of solutions** do not depend on the order of the ends. -/
theorem number_signSystem {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsOver W' Q) (U : Set Λ)
    {x : ∀ k, (N k).CriticalClass} {x' : ∀ k, (N' k).CriticalClass}
    (hx : ∀ k, HEq (x' k) (x (e k))) :
    (h.signSystem hr hd ho₀ σ).number hP U x' = σ.number (h.isOver_iff.1 hP) U x :=
  h.number_signs hx

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed
