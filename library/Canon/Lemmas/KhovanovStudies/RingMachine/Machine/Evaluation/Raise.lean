/-
The lasagna machine over a commutative ring: raise (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Raise
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Value

/-!
# Over a commutative ring: raise

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Raise`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.fold_finish`: the composite up to the higher height is the slab after the
  composite.
* `CappedSystem.value_slab`: **The value below a higher height is the slab of the value below the
  lower one.**
-/

open Set

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace KhovanovStudies.RingMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) [FiniteDimensional ℝ P] {p : P} {a : ι → ℝ}

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : BallProduct A)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- The composite up to the higher height is the slab after the composite. -/
theorem fold_finish {τ τ' : ℝ} (hle : τ ≤ τ') :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} (hs : X.IsSchedule p a J t l τ)
      (hs' : X.IsSchedule p a J t l τ') {n m : ℤ} (e : n + (l.map d).sum = m),
      CappedSystem.fold X B ha v J t l τ' hs' e =
        CappedSystem.slab X A hle hs.finish hs'.finish m ∘ₗ CappedSystem.fold X B ha v J t l τ hs e
  | J, t, [], hs, hs', n, m, e => by
    obtain rfl : n = m := by simpa using e
    obtain rfl : J = ∅ := hs.1
    simp only [fold]
    ext x
    simp only [LinearMap.comp_apply, SpaceTheory.castDeg_rfl]
    exact (LinearMap.congr_fun (CappedSystem.slab_slab X A hs.2.1 hle hs.2.2.1 hs.2.2.2 hs'.2.2.2 n)
        x).symm
  | J, t, i :: l, hs, hs', n, m, e => by
    simp only [fold]
    rw [fold_finish hle hs.2.2.2.2.2 hs'.2.2.2.2.2, LinearMap.comp_assoc]

/-- **The value below a higher height is the slab of the value below the lower one.** -/
theorem value_slab [Fintype ι] {τ τ' : ℝ} (hle : τ ≤ τ') (hτ : X.IsLevel ∅ (p, τ))
    (hτ' : X.IsLevel ∅ (p, τ')) {r : ι → ℕ} (hr : Function.Injective r) {m : ℤ}
    (e : ∑ i, d i = m) :
    CappedSystem.slab X A hle hτ hτ' m (CappedSystem.value X B ha hτ r e v) = CappedSystem.value X B
        ha hτ' r e
        v := by
  obtain ⟨a', t, l, ha', hrun⟩ := X.exists_run hτ
  have hrun' : X.IsRun p τ' a' t l := ⟨hrun.1.mono_finish hle hτ', hrun.2⟩
  rw [CappedSystem.value_eq X B ha hτ hr e ha' hrun, CappedSystem.value_eq X B ha hτ' hr e ha'
      hrun']
  simp only [runValue, MultilinearMap.coe_mk, map_smul]
  rw [CappedSystem.fold_finish X B ha' _ hle hrun.1 hrun'.1]
  rfl

end KhovanovStudies.RingMachine.CappedSystem

end
