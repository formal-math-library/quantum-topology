/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, Step).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Step

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Step`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.fold`
* `CappedSystem.ins`
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι)

variable {k : Type} [Field k] (A : SpaceTheory k)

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
      X.slab A hs.2.1 hs.2.2.1 hs.2.2.2.1 n

end CappedSystem

end FloerLinks.LasagnaMachine

end
