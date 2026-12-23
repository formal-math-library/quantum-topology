/-
In Lean, no choice of units makes the printed formula for Hitchin's connection hold, as we read and
formalise it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.QuantumRep.SUnCoprime
import Canon.Lemmas.FurtherProofs.HitchinFlat.RicciConstant
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinFactor

/-!
# The printed formula for Hitchin's connection, as we formalise it, fails in Lean in all units

Andersen's formula of 2006 for Hitchin's connection,

`∇_v s = v[s] - (Δ_G s - 2 ∇_{G∂F} s + k v[F] s) / 2(k + n)`, where `v[I] = G·ω`,

uses a symplectic form `ω` with `Ric = 2nω + 2√-1 ∂∂̄F`.  Its factor `1/2(k + n)` depends on the
units of `ω` and on the convention for the contraction `G·ω`.  **Our reading of the formula fails in
Lean at coprime rank and degree for any choice.**  Let `ω = a ω₀` for the curvature form `ω₀` of the
generator of the Picard group, with any real `a`, and `v[I] = κ G·ω`.  The equation of `F` has
a solution only for `na = 1`.  So the formula, written with `ω₀`, has the factor `n/2κ(k + n)` in
place of `-1/4(k + 1)`, for the generator, and similar ones for its powers.  These do not agree
for `|κ| < 4`.

The first order term may have any factor here, and `v[F]` may be any function.

## Main results

* `FurtherProofs.not_preservesFibres_of_isFormulaInUnits`: **our reading of the formula fails in Lean in all units.**
-/

open FurtherTheory.Faithful Filter FlatConnection Supplements QuantumRep.SUn Disproofs
open FurtherProofs.HitchinFlatness
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs

variable {g n : ℕ} {d : ZMod n}

/-- **Display (3) in any units**: the operators `u(v)` on the sections of `L^k`, for the `j`-th
power `L` of the line bundle, are `(Δ_G s + b ∇_{G∂F} s + k f(v) s) / 2(k + n)`, where
`v[I] = κ G·ω` for `ω = a ω₀` and the curvature form `ω₀`. -/
def IsFormulaInUnits (Q : QuantumModuli g n d) (j : ℕ+) (a : ℝ) (κ b : ℂ)
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
    (f : (ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ → irreducibleModuli g n d → ℂ) (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ),
    (∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m)
      (fun Y => (κ * a) • complexCovector (curvatureBilin Q m) Y) (G m)) ∧
    IsBivectorOperator Q (2 / j) b (1 / j) (j * n) G (F (c t)) (f c t) (j * k)
      fun s => u (c t) (markingVelocity c t) s

/-- An operator for the bivector field `G` is one for the multiple `z G`. -/
theorem isBivectorOperator_smul {Q : QuantumModuli g n d} {r a b : ℂ} {l : ℕ}
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    {F : irreducibleModuli g n d → ℝ} {f : irreducibleModuli g n d → ℂ} {k : ℕ+}
    {U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ} (hU : IsBivectorOperator Q r a b l G F f k U) {z : ℂ}
    (hz : z ≠ 0) : IsBivectorOperator Q (z * r) a (z * b) l (fun m => z • G m) F f k U := by
  intro s hs p N c H W hc hH hW hG
  have h1 := hU s hs p N (fun i l m => z⁻¹ * c i l m) H W (fun i l => ?_) hH hW ?_
  · rw [h1]
    simp only [mul_assoc, StatementNotions.cov_const_mul z⁻¹, ← Finset.mul_sum]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne ((k : ℂ) + l) 0 with hk | hk
    · simp [hk]
    field_simp
  · let := Q.charted
    have h2 : ∀ m, (z⁻¹ * c i l m).re = z⁻¹.re * (c i l m).re - z⁻¹.im * (c i l m).im ∧
        (z⁻¹ * c i l m).im = z⁻¹.re * (c i l m).im + z⁻¹.im * (c i l m).re := fun m =>
      ⟨Complex.mul_re _ _, Complex.mul_im _ _⟩
    simp only [h2]
    exact ⟨(contMDiff_const.mul (hc i l).1).sub (contMDiff_const.mul (hc i l).2),
      (contMDiff_const.mul (hc i l).2).add (contMDiff_const.mul (hc i l).1)⟩
  · filter_upwards [hG] with q hq α Z
    have h2 : z * G (Q.projIrr q) α (complexCovector (curvatureBilin Q (Q.projIrr q)) Z) = _ :=
      hq α Z
    simp only [mul_assoc, ← Finset.mul_sum] at h2 ⊢
    rw [← h2, inv_mul_cancel_left₀ hz]

/-- **In Lean, no choice of units makes the printed formula hold, as we read and formalise it,** for
coprime rank and degree. -/
theorem not_preservesFibres_of_isFormulaInUnits (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hd : Nat.Coprime d.val n) (Q : QuantumModuli g n d) (j : ℕ+) {a : ℝ} {κ : ℂ} (hκ : ‖κ‖ < 4)
    (b : ℂ) {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : ∀ h hh, SolvesRicciEquation Q h hh (n * a) (F h))
    (f : (ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ → irreducibleModuli g n d → ℂ) :
    ¬ ∀ k : ℕ+, ∃ u, IsFormulaInUnits Q j a κ b F f k u ∧
      PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
        (fun h hh => Q.verlindeFibre (j * k) h hh) markingVelocity u
        (Q.IsSmoothVerlindeSection (j * k)) := by
  intro h
  have : NeZero n := ⟨by omega⟩
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  obtain ⟨h₀, hh₀⟩ := exists_isTeichmullerPoint hg
  have hna : n * a = 1 := by
    rw [eq_gcd_of_solvesRicciEquation hirr hn hh₀ (hF _ hh₀), hd.symm.gcd_eq_one, Nat.cast_one]
  have ha : a ≠ 0 := right_ne_zero_of_mul (hna ▸ one_ne_zero)
  have hn0 : (n : ℝ) ≠ 0 := left_ne_zero_of_mul (hna ▸ one_ne_zero)
  have hj : (j : ℂ) ≠ 0 := by exact_mod_cast j.pos.ne'
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨ρ, i, X, h0, hX, hne⟩ := exists_fixed_velocity_of_univ hg hn hirr
    obtain ⟨c, hc, t, m, Y, hY⟩ := exists_complexStructureVariation_ne_zero Q h0 hX hne
    obtain ⟨u, hu, -⟩ := h 1
    obtain ⟨G, hG, -⟩ := hu c hc t
    refine hY (ext_inner_left ℝ fun v => ?_)
    have h1 := (hG m).contract (Complex.ofRealCLM.comp (innerSL ℝ v)) Y
    simp only [zero_mul] at h1
    simpa using congrArg Complex.re h1
  have hz : κ * a ≠ 0 := mul_ne_zero hκ0 (by exact_mod_cast ha)
  refine not_preservesFibres_of_factor hg hn (Or.inl hd) Q (r := κ * a * (2 / j))
    (mul_ne_zero hz (div_ne_zero two_ne_zero hj)) (fun h4 => ?_) b (κ * a * (1 / j)) (j * n) j F f
    fun k => ?_
  · have h5 : ‖κ‖ * |a| * (2 / j) = 4 := by simpa using congrArg norm h4
    have h6 : (n : ℝ) * |a| = 1 := by simpa using congrArg abs hna
    have h7 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h8 : (1 : ℝ) ≤ j := by exact_mod_cast j.pos
    have h9 : |a| * 2 ≤ 1 := by nlinarith [abs_nonneg a]
    have h10 : ‖κ‖ * |a| * 2 = 4 * j := by field_simp at h5; linarith
    nlinarith [norm_nonneg κ, mul_le_mul_of_nonneg_left h9 (norm_nonneg κ)]
  · obtain ⟨u, hu, hp⟩ := h k
    refine ⟨u, fun c hc t => ?_, hp⟩
    obtain ⟨G, hG, hB⟩ := hu c hc t
    refine ⟨fun m => (κ * a) • G m, fun m => ⟨fun α β => congrArg (_ * ·) ((hG m).symm α β),
      fun α β h => (congrArg (_ * ·) ((hG m).vanish α β h)).trans (mul_zero _), fun α Y => ?_⟩,
      isBivectorOperator_smul hB hz⟩
    rw [← (hG m).contract α Y, map_smul]
    rfl

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
