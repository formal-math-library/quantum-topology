/-
The lasagna machine over a commutative ring: step (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Step
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.BallProduct
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Step

/-!
# Over a commutative ring: step

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Step`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.ins`: inserting classes of a section.
* `CappedSystem.fold`: the composite of slabs and insertions along a schedule.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι)

variable {k : Type} [CommRing k] (A : SpaceTheory k)

variable {A} (B : BallProduct A) [FiniteDimensional ℝ P]

/-- Inserting classes of a section. -/
def ins {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) {a b c : ℤ} (e : a + b = c) :
    A.space (X.sectLink hi) b →ₗ[k] A.space (X.link h) a →ₗ[k] A.space (X.link (h.erase hiJ hi)) c
        :=
  ((B.mul (X.isBallSplit hiJ h hi) e).compr₂
    (A.relabel (h.erase hiJ hi).isRegular (X.isLevelLink_insert hiJ h hi)
      (X.isLevelLink_link (h.erase hiJ hi)) c)).flip

variable {p : P} {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- The composite of slabs and insertions along a schedule. -/
def fold : ∀ (J : Finset ι) (t : ℝ) (l : List ι) (τ : ℝ) (hs : X.IsSchedule p a J t l τ)
    {n m : ℤ}, n + (l.map d).sum = m →
      A.space (X.link hs.start) n →ₗ[k] A.space (X.link hs.finish) m
  | J, t, [], τ, hs, n, m, e =>
    have hJ : J = ∅ := hs.1
    have hτ : X.IsLevel J (p, τ) := hJ ▸ hs.2.2.2
    (A.pathMap (X.isTransversal_slabPath hs.2.1 hs.2.2.1 hτ)
      (by rw [slabPath_zero]; exact X.isLevelLink_link hs.2.2.1)
      (by rw [slabPath_one]; subst hJ; exact X.isLevelLink_link hs.2.2.2) m) ∘ₗ
      A.castDeg (by simpa using e)
  | J, t, i :: l, τ, hs, n, m, e =>
    fold (J.erase i) (a i) l τ hs.2.2.2.2.2 (n := n + d i) (m := m)
        (by simpa [add_assoc] using e) ∘ₗ
      CappedSystem.ins X B hs.1 hs.2.2.2.1 hs.2.2.2.2.1 rfl (v i) ∘ₗ
      CappedSystem.slab X A hs.2.1 hs.2.2.1 hs.2.2.2.1 n

end CappedSystem

end KhovanovStudies.RingMachine

end
