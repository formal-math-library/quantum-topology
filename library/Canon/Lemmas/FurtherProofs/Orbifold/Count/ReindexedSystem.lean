/-
Numbers of solutions for the ends of a four-orbifold in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SignSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed

/-!
# Numbers of solutions for ends in another order

The ends of a four-orbifold are listed in another way.  Families of metrics and perturbations which
are cylindrical on the ends stay so, and the same solutions are counted with the same signs.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.signSystem`: the signs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.number_signSystem`: **the numbers of
  solutions**.
-/

open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ κ' : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ} (h : W'.IsReindexed W e)
include h

/-- **Terms of the slices.** -/
theorem isSliceTermAfter_iff {q : (M → FormSpace) → M → FormSpace} {R : ℝ} :
    (∀ k, (W'.toEnd k).IsSliceTermAfter q R) ↔ ∀ k, (W.toEnd k).IsSliceTermAfter q R :=
  h.elim (motive := fun W' => (∀ k, (W'.toEnd k).IsSliceTermAfter q R) ↔ _)
    (e.forall_congr_right (q := fun k => (W.toEnd k).IsSliceTermAfter q R))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Q : Perturbation F}

/-- **Families with a given fixed term.** -/
theorem isOver_iff {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} :
    P.IsOver W' Q ↔ P.IsOver W Q :=
  ⟨fun hP => ⟨h.symm.isCylindrical hP.toIsCylindrical, hP.fixedTerm_eq, hP.eventually_eq_one⟩,
    fun hP => ⟨h.isCylindrical hP.toIsCylindrical, hP.fixedTerm_eq, hP.eventually_eq_one⟩⟩

variable [J.Boundaryless] [I.Boundaryless] [T2Space M] {r : κ → ℕ} {r' : κ' → ℕ}
  (hr : ∀ k, r' k = r (e k)) {d : ∀ k, (N k).CriticalClass → ZMod 2}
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

end FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed
