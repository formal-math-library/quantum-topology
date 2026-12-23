/-
Values of a capped system at higher last heights.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Value

/-!
# Raising the last height

A schedule that ends at a height past all the points also ends at every higher level, and the
composite gets the slab between the two heights.  So a value below a higher height is the slab of
the value below a lower one.

## Main results

* `CappedSystem.IsSchedule.mono_finish`: schedules with a higher last height.
* `CappedSystem.fold_finish`: their composites.
* `CappedSystem.value_slab`: the values.
-/

open Set

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) [FiniteDimensional ℝ P] {p : P} {a : ι → ℝ}

variable {X} in
omit [FiniteDimensional ℝ P] in
/-- A schedule ends at every higher level. -/
theorem IsSchedule.mono_finish {τ τ' : ℝ} (hle : τ ≤ τ') (hτ' : X.IsLevel ∅ (p, τ')) :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι}, X.IsSchedule p a J t l τ →
      X.IsSchedule p a J t l τ'
  | _, _, [], hs => ⟨hs.1, hs.2.1.trans hle, hs.2.2.1, hτ'⟩
  | _, _, _ :: _, hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      IsSchedule.mono_finish hle hτ' hs.2.2.2.2.2⟩

variable {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- The composite up to the higher height is the slab after the composite. -/
theorem fold_finish {τ τ' : ℝ} (hle : τ ≤ τ') :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} (hs : X.IsSchedule p a J t l τ)
      (hs' : X.IsSchedule p a J t l τ') {n m : ℤ} (e : n + (l.map d).sum = m),
      X.fold B ha v J t l τ' hs' e =
        X.slab A hle hs.finish hs'.finish m ∘ₗ X.fold B ha v J t l τ hs e
  | J, t, [], hs, hs', n, m, e => by
    obtain rfl : n = m := by simpa using e
    obtain rfl : J = ∅ := hs.1
    simp only [fold]
    ext x
    simp only [LinearMap.comp_apply, SpaceTheory.castDeg_rfl]
    exact (LinearMap.congr_fun (X.slab_slab A hs.2.1 hle hs.2.2.1 hs.2.2.2 hs'.2.2.2 n) x).symm
  | J, t, i :: l, hs, hs', n, m, e => by
    simp only [fold]
    rw [fold_finish hle hs.2.2.2.2.2 hs'.2.2.2.2.2, LinearMap.comp_assoc]

/-- **The value below a higher height is the slab of the value below the lower one.** -/
theorem value_slab [Fintype ι] {τ τ' : ℝ} (hle : τ ≤ τ') (hτ : X.IsLevel ∅ (p, τ))
    (hτ' : X.IsLevel ∅ (p, τ')) {r : ι → ℕ} (hr : Function.Injective r) {m : ℤ}
    (e : ∑ i, d i = m) :
    X.slab A hle hτ hτ' m (X.value B ha hτ r e v) = X.value B ha hτ' r e v := by
  obtain ⟨a', t, l, ha', hrun⟩ := X.exists_run hτ
  have hrun' : X.IsRun p τ' a' t l := ⟨hrun.1.mono_finish hle hτ', hrun.2⟩
  rw [X.value_eq B ha hτ hr e ha' hrun, X.value_eq B ha hτ' hr e ha' hrun']
  simp only [runValue, MultilinearMap.coe_mk, map_smul]
  rw [X.fold_finish B ha' _ hle hrun.1 hrun'.1]
  rfl

end Lasagna.GlTwo.CappedSystem

end
