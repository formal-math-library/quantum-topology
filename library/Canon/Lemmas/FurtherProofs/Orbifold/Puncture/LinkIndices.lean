/-
The indices of trajectories over the links of isolated points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Squares

/-!
# Indices over the links of isolated points

The automorphisms of the bundle over the link of an isolated point join all flat connections.  Their
squares are gauge transformations.  So an automorphism which carries one flat connection to another
one also carries the second one back, up to a gauge transformation.  It keeps the charges and the
indices of the linearised equation over the cylinder.  So these indices do not change if the limits
are exchanged, and therefore they do not depend on the limits.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsLink.eq_zero_of_hasIndices`: **the numbers of the
  cylinder** over a link are zero.
-/

open scoped Manifold Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle SliceDatum

/-- Automorphisms keep the charges over the cylinder. -/
private theorem charge_carry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
    {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.bundle.IsTurn N.bundle u b) {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) :
    N.bundle.cylinder.charge (h.cylinder.carry A) = N.bundle.cylinder.charge A :=
  congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun p =>
    h.cylinder.isBundleMap.chargeDensity_eq (fun _ _ => one_mem _) (mem_univ p)
      (hA.1.isDiffAt p)))

namespace ModTwoSlice.IsLink

variable {N : ModTwoSlice} (h : N.IsLink)
include h

/-- Over a link the function of the perturbation is constant. -/
private theorem function_eq {A B : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : N.datum.bundle.IsConnection A) (hB : N.datum.bundle.IsConnection B) :
    N.datum.term.function A = N.datum.term.function B := by
  have h1 (t : ℝ) := N.datum.term.hasDerivAt_function t (hA.line (hB.sub hA))
  simp only [h.term_eq_zero, inner_zero_left, integral_zero] at h1
  simpa using is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) 0 1

/-- An automorphism exchanges two classes of flat connections. -/
private theorem exists_carries (s t : N.datum.CriticalClass) :
    ∃ u b, ∃ hu : N.datum.bundle.IsTurn N.datum.bundle u b, Carries hu s t ∧ Carries hu t s := by
  obtain ⟨q, ⟨u, hu, b, hb, hq⟩, rfl⟩ :=
    h.isUniformGroup.orbit_eq_iff.1 (h.subsingleton.elim (orbit _ s) (orbit _ t))
  obtain ⟨d, hd, hbd⟩ := hb.exists_mul hb
  obtain ⟨A, B, hA, hB, hAB⟩ := carries_self (h := hd) (QuaternionBundle.IsTurn.isInner_iff.2
    (mul_self_mem_innerAutomorphisms (h.isUniformGroup.le_automorphisms hu))) s
  obtain ⟨C, hC, hAC⟩ := (hq s).exists_eq hA
  exact ⟨u, b, hb, hq s, C, B, hC, hB, by rw [← hAC, ← hbd, hAB]⟩

/-- **The numbers of the cylinder** over the link of an isolated point are zero: the indices of the
linearised equation do not depend on the limits. -/
theorem eq_zero_of_hasIndices {Q : Perturbation N.datum.bundle.cylinder}
    (hQ : ∃ R, ∀ i, (N.datum.cylinder.toEnd i).IsSliceTermAfter Q.toFun R)
    {c : N.datum.CriticalClass → N.datum.CriticalClass → ℝ}
    (hc : N.datum.cylinder.HasIndices Q fun z => c (z (.inl 0)) (z (.inr 0)))
    (s t : N.datum.CriticalClass) : c s t = 0 := by
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N.datum) (fun _ => N.datum) k : SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact N.isRegular
  obtain ⟨p, d, hp, hd, -, hpd⟩ := N.datum.cylinder.exists_hasIndices hN
    (P := N.datum.perturbation) (N.datum.isAdapted_family Unit)
    (Q := fun k => k.rec (fun _ => Q) fun _ => Q) fun k => by rcases k with k | k <;> exact hQ
  obtain ⟨S, hS⟩ := N.datum.cylinder.isEndSystem.exists_isSobolevPiece_univ
  have hC := N.datum.bundle.cylinder.imaginaryForms.isEmbedded hS
  -- a connection from `t` to `s` and its image from `s` to `t`
  obtain ⟨-, A, R, hA, -, hx⟩ := N.datum.cylinder.nonempty_withLimits (limits t s)
  obtain ⟨u, b, hu, hts, hst⟩ := h.exists_carries t s
  have hB := hu.cylinder.isConnection_carry.2 hA
  have hy (k : Fin 1 ⊕ Fin 1) :
      (N.datum.cylinder.toEnd k).IsConstantAfter (hu.cylinder.carry A) (limits s t k) R := by
    rcases k with k | k
    · obtain ⟨X, hX, hX'⟩ := hx (.inl k)
      obtain ⟨Y, hY, hXY⟩ := hts.exists_eq hX
      exact ⟨Y, hY, fun τ y hτ => hXY ▸ hu.carry_eq_liftForm_iff.2 (hX' τ y hτ)⟩
    · obtain ⟨X, hX, hX'⟩ := hx (.inr k)
      obtain ⟨Y, hY, hXY⟩ := hst.exists_eq hX
      exact ⟨Y, hY, fun τ y hτ => hXY ▸ hu.carry_eq_liftForm_iff.2 (hX' τ y hτ)⟩
  have ha := N.datum.cylinder.exists_norm_le hA hx
  have hb := N.datum.cylinder.exists_norm_le hB hy
  have h1 : (N.datum.perturbation.sliceDeriv hB hb hC 0).toLinearMap.index =
      (N.datum.perturbation.sliceDeriv hA ha hC 0).toLinearMap.index :=
    hu.isBundleMap.index_carry (fun _ _ ha hb _ => h.function_eq ha hb) hC hC hA ha hB hb
  have h2 := hp hB hb hC hy
  rw [h1, hp hA ha hC hx, charge_carry hu hA, add_right_inj] at h2
  have h3 (c' : N.datum.CriticalClass → N.datum.CriticalClass → ℝ)
      (hc' : N.datum.cylinder.HasIndices Q fun z => c' (z (.inl 0)) (z (.inr 0))) :
      c' s t = c s t :=
    add_left_cancel ((hc' hB hb hC hy).symm.trans (hc hB hb hC hy))
  have h4 := hpd (limits t s) (limits s t)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
    if_neg (by simp), if_pos (by simp)] at h4
  have h5 : p (limits s t) = p (limits t s) + (c s t + c s t) :=
    h4.trans (congrArg (_ + ·) (congrArg₂ (· + ·) (h3 _ (hd (.inl 0))) (h3 _ (hd (.inr 0)))))
  linarith

end ModTwoSlice.IsLink

end FurtherProofs.Orbifold
