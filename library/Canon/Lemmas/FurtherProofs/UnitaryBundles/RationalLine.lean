/-
Rational lines in the quotient of an affine scheme with a group action.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Canon.Lemmas.FurtherProofs.BundleQuotient.Translates
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Rational lines in a quotient

Let a connected linearly reductive group act on an affine scheme over the complex numbers, and let
`S` be a set of points that is stable under the group, open at the points with closed orbit and
trivially acting stabiliser, and closed up to the values of the invariants.  On a rational line
through such a point of `S` all but finitely many points have closed orbit and trivially acting
stabiliser; they form a connected set, so they all lie in `S`.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_mem_of_line_of_isClosedOrbit`: a rational line through a
  point of `S` lies in `S` up to the values of the invariants.
-/

noncomputable section

open TensorProduct Filter Topology Polynomial AffineGroup
open ShortProofs.GoodLocus (IsClosedOrbit HasTrivialStabilizer)

namespace RightComodule.IsAlgebraCoaction

variable {H B : Type} [CommRing H] [HopfAlgebra ℂ H] [CommRing B] [Algebra ℂ B]
  {P : RightComodule ℂ H B} (hP : P.IsAlgebraCoaction) {μ : H →ₗ[ℂ] ℂ}

/-- **A set of points that is open and closed among the stable ones** contains, up to the
values of the invariants, every point that is joined to a stable one by a rational line. -/
theorem exists_mem_of_line_of_isClosedOrbit [IsDomain H] [Algebra.FiniteType ℂ H]
    [Algebra.FiniteType ℂ B] (hμ : IsNormalizedIntegral μ) {S : Set (B →ₐ[ℂ] ℂ)}
    (hmul : ∀ x ∈ S, ∀ s : H →ₐ[ℂ] ℂ, hP.translate x s ∈ S)
    (hopen : ∀ x ∈ S, IsClosedOrbit hP x → HasTrivialStabilizer hP x →
      ∀ (f : ℂ → B →ₐ[ℂ] ℂ) (z₀ : ℂ), f z₀ = x →
        (∀ b, ContinuousAt (fun z ↦ f z b) z₀) → ∀ᶠ z in 𝓝 z₀, f z ∈ S)
    (hclosed : ∀ (y : ℕ → B →ₐ[ℂ] ℂ) (x : B →ₐ[ℂ] ℂ), (∀ n, y n ∈ S) →
      (∀ b ∈ P.invariants, Tendsto (fun n ↦ y n b) atTop (𝓝 (x b))) →
        ∃ u ∈ S, ∀ b ∈ P.invariants, u b = x b)
    {F : Set ℂ} (hF : F.Finite) {f : ℂ → B →ₐ[ℂ] ℂ}
    (hf : ∀ b, ∃ p q : ℂ[X], ∀ z ∉ F, q.eval z ≠ 0 ∧ f z b = p.eval z / q.eval z)
    {z₀ z₁ : ℂ} (h₀ : z₀ ∉ F) (h₁ : z₁ ∉ F) (hS : f z₁ ∈ S)
    (hc : IsClosedOrbit hP (f z₁)) (hs : HasTrivialStabilizer hP (f z₁)) :
    ∃ u ∈ S, ∀ b ∈ P.invariants, u b = f z₀ b := by
  have hcont {z : ℂ} (hz : z ∉ F) (b : B) : ContinuousAt (fun z ↦ f z b) z := by
    obtain ⟨p, q, h⟩ := hf b
    refine (p.continuous.continuousAt.div q.continuous.continuousAt (h z hz).1).congr ?_
    filter_upwards [hF.isClosed.isOpen_compl.mem_nhds hz] with w hw using (h w hw).2.symm
  -- All but finitely many points of the line have closed orbit and trivially acting stabiliser.
  obtain ⟨s, hsi, hs₁, hstable⟩ :=
    ShortProofs.GoodLocus.exists_invariant_forall_closedOrbit hP hc hs hμ
  obtain ⟨p, q, hpq⟩ := hf s
  have hp : p.eval z₁ ≠ 0 := fun h ↦ hs₁ (by rw [(hpq z₁ h₁).2, h, zero_div])
  have hp₀ : p ≠ 0 := by rintro rfl; simp at hp
  let D : Set ℂ := F ∪ {z | p.IsRoot z}
  have hD : D.Finite := hF.union (Polynomial.finite_setOfPred_isRoot hp₀)
  have hDs {z : ℂ} (hz : z ∈ Dᶜ) : f z s ≠ 0 := by
    rw [(hpq z fun h ↦ hz (.inl h)).2]
    exact div_ne_zero (fun h ↦ hz (.inr h)) (hpq z fun h ↦ hz (.inl h)).1
  have h₁' : z₁ ∈ Dᶜ := fun h ↦ h.elim h₁ hp
  -- They form a connected set, in which those with `f z ∈ S` are open and closed.
  have hV : Dᶜ ⊆ {z | z ∈ Dᶜ ∧ f z ∈ S} := by
    refine (hD.countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Cardinal.one_lt_two)).isPreconnected
      |>.subset_of_closure_inter_subset ?_ ⟨z₁, h₁', h₁', hS⟩ ?_
    · refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
      obtain ⟨h1, h2⟩ := hstable _ (hDs hz.1)
      exact inter_mem (hD.isClosed.isOpen_compl.mem_nhds hz.1)
        (hopen _ hz.2 h1 h2 f z rfl (hcont fun h ↦ hz.1 (.inl h)))
    · rintro z ⟨hz, hzD⟩
      obtain ⟨y, hy, hyz⟩ := mem_closure_iff_seq_limit.1 hz
      obtain ⟨u, hu, hu'⟩ := hclosed (fun n ↦ f (y n)) (f z) (fun n ↦ (hy n).2) fun b _ ↦
        (hcont (fun h ↦ hzD (.inl h)) b).tendsto.comp hyz
      obtain ⟨g, hg⟩ := hP.exists_translate_eq hμ (hstable u (hu' s hsi ▸ hDs hzD)).1
        (hstable _ (hDs hzD)).1 hu'
      exact ⟨hzD, hg ▸ hmul u hu g⟩
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff_seq_limit.1 (hD.countable.dense_compl ℝ z₀)
  exact hclosed (fun n ↦ f (y n)) (f z₀) (fun n ↦ (hV (hy n)).2) fun b _ ↦
    (hcont h₀ b).tendsto.comp hyz

end RightComodule.IsAlgebraCoaction
