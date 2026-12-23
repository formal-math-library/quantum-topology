/-
Composites of maps by components that do not lower a degree of states.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Maps that do not lower a degree

Along the movie of a strand swept round a tangle the crossings of the tangle are followed, and
the degree of a state at one of them is a filtration.  Maps given by components between states
that do not lower it compose to such maps.

* `FloerLinks.Sweep.IsMonotone`: no component lowers the degree.
* `FloerLinks.Sweep.IsMonotone.matrixComp`: composites are monotone.
* `FloerLinks.Sweep.isMonotone_pairBlock`: a crossing traded for a new one by a pair made on
  one side and a pair removed on the other.
-/

namespace FloerLinks.Sweep

open Finset

variable {R : Type*} [CommRing R] {α β γ δ : Type*}
  {A : α → Type*} [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)]
  {B : β → Type*} [∀ b, AddCommGroup (B b)] [∀ b, Module R (B b)]
  {C : γ → Type*} [∀ c, AddCommGroup (C c)] [∀ c, Module R (C c)]
  {E : δ → Type*} [∀ d, AddCommGroup (E d)] [∀ d, Module R (E d)]

/-- The components of the composite of two maps given by components between states. -/
def matrixComp [Fintype β] (g : ∀ b c, B b →ₗ[R] C c) (f : ∀ a b, A a →ₗ[R] B b) (a : α) (c : γ) :
    A a →ₗ[R] C c :=
  ∑ b, (g b c).comp (f a b)

/-- Components that never lower the degree of a state. -/
def IsMonotone (e : α → ℤ) (e' : β → ℤ) (f : ∀ a b, A a →ₗ[R] B b) : Prop :=
  ∀ a b, e' b < e a → f a b = 0

variable {e : α → ℤ} {e' : β → ℤ} {e'' : γ → ℤ}

/-- A component that is not zero does not lower the degree. -/
theorem IsMonotone.le {f : ∀ a b, A a →ₗ[R] B b} (h : IsMonotone e e' f) {a : α} {b : β}
    (hne : f a b ≠ 0) : e a ≤ e' b :=
  not_lt.1 fun hlt => hne (h a b hlt)

/-- A composite has a component only along components that are not zero. -/
theorem exists_of_matrixComp_ne_zero [Fintype β] {g : ∀ b c, B b →ₗ[R] C c}
    {f : ∀ a b, A a →ₗ[R] B b} {a : α} {c : γ} (h : matrixComp g f a c ≠ 0) :
    ∃ b, f a b ≠ 0 ∧ g b c ≠ 0 := by
  obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨b, fun h0 => hb (by rw [h0, LinearMap.comp_zero]),
    fun h0 => hb (by rw [h0, LinearMap.zero_comp])⟩

/-- **The composite of monotone maps is monotone.** -/
theorem IsMonotone.matrixComp [Fintype β] {g : ∀ b c, B b →ₗ[R] C c}
    {f : ∀ a b, A a →ₗ[R] B b} (hg : IsMonotone e' e'' g) (hf : IsMonotone e e' f) :
    IsMonotone e e'' (matrixComp g f) := fun a c hlt => by
  by_contra hne
  obtain ⟨b, hfb, hgb⟩ := exists_of_matrixComp_ne_zero hne
  exact absurd ((hf.le hfb).trans (hg.le hgb)) hlt.not_ge

/-- **A pair on either side.**  A crossing of degree `ec` meets a new pair of degrees `p`, `q`
whose sum vanishes; a map keeps `ec` and does not lower `p` and `q`; then a pair of degrees `p'`
and that of the crossing, whose sum vanishes, goes away.  So the new crossing takes over without
lowering the degree. -/
theorem isMonotone_pairBlock [Fintype β] [Fintype γ] {ec : β → ℤ} {p q : β → ℤ} {ec' : γ → ℤ}
    {p' q' : γ → ℤ} {e₃ : δ → ℤ} {f : ∀ a b, A a →ₗ[R] B b} {g : ∀ b c, B b →ₗ[R] C c}
    {k : ∀ c d, C c →ₗ[R] E d}
    (hf : IsMonotone e ec f) (hnew : ∀ a b, f a b ≠ 0 → p b + q b = 0)
    (hgc : IsMonotone ec ec' g) (hgp : IsMonotone p p' g) (hgq : IsMonotone q q' g)
    (hk : IsMonotone q' e₃ k) (hold : ∀ c d, k c d ≠ 0 → p' c + ec' c = 0) :
    IsMonotone e e₃ (Sweep.matrixComp k (Sweep.matrixComp g f)) := fun a d hlt => by
  by_contra hne
  obtain ⟨c, hgf, hkd⟩ := exists_of_matrixComp_ne_zero hne
  obtain ⟨b, hfb, hgb⟩ := exists_of_matrixComp_ne_zero hgf
  have := hf.le hfb
  have := hnew a b hfb
  have := hgc.le hgb
  have := hgp.le hgb
  have := hgq.le hgb
  have := hk.le hkd
  have := hold c d hkd
  omega

end FloerLinks.Sweep
