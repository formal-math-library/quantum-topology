/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, Raise).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Value
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Raise

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Raise`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.fold_finish`
* `CappedSystem.value_slab`
-/

open Set

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace FloerLinks.LasagnaMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) [FiniteDimensional ℝ P] {p : P} {a : ι → ℝ}

variable {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- The composite up to the higher height is the slab after the composite. -/
theorem fold_finish {τ τ' : ℝ} (hle : τ ≤ τ') :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} (hs : X.IsSchedule p a J t l τ)
      (hs' : X.IsSchedule p a J t l τ') {n m : ℤ} (e : n + (l.map d).sum = m),
      CappedSystem.fold X B ha v J t l τ' hs' e =
        X.slab A hle hs.finish hs'.finish m ∘ₗ CappedSystem.fold X B ha v J t l τ hs e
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
    X.slab A hle hτ hτ' m (CappedSystem.value X B ha hτ r e v) = CappedSystem.value X B ha hτ' r e
        v := by
  obtain ⟨a', t, l, ha', hrun⟩ := X.exists_run hτ
  have hrun' : X.IsRun p τ' a' t l := ⟨hrun.1.mono_finish hle hτ', hrun.2⟩
  rw [CappedSystem.value_eq X B ha hτ hr e ha' hrun, CappedSystem.value_eq X B ha hτ' hr e ha'
      hrun']
  simp only [runValue, MultilinearMap.coe_mk, map_smul]
  rw [CappedSystem.fold_finish X B ha' _ hle hrun.1 hrun'.1]
  rfl

end FloerLinks.LasagnaMachine.CappedSystem

end
