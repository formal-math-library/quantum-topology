/-
Adjoint-irreducible representations of surface groups with central holonomy.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.DensePair
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.Gauge.SpecialUnitaryConnected
import Canon.Lemmas.Links.Proofs.Gauge.SpecialUnitary
import Canon.Lemmas.FurtherProofs.TwistedModuli.Commutator
import Canon.Lemmas.FurtherProofs.TwistedModuli.Conjugate
import Canon.Lemmas.FurtherProofs.TwistedModuli.Dense
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.CentralRepresentation

/-!
# Adjoint-irreducible representations of surface groups

Two special unitary matrices that generate a dense subgroup together with the centre are the first
handle of a representation with any given central holonomy: the second handle has the commutator
that is left.

## Main results

* `TwistedModuli.exists_isAdjointIrreducible`
* `TwistedModuli.exists_twists`: two representations of large rank with the central value inverse to
  a given one.
-/

open MeasureTheory FlatConnection Matrix FurtherTheory.Faithful
open scoped Manifold ContDiff commutatorElement Matrix.Norms.L2Operator

namespace TwistedModuli

attribute [local instance] Published.Links.SpecialUnitary.chartedSpace
  Published.Links.SpecialUnitary.lieGroup compactSpace_su

/-- **Every central value is that of an adjoint-irreducible representation** of a surface group of
genus at least two. -/
theorem exists_isAdjointIrreducible {g r : ℕ} (hg : 2 ≤ g) (hr : 2 ≤ r)
    (z : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)) :
    ∃ σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) z,
      IsAdjointIrreducible fun x => (σ.1 x).1 := by
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup r
  let G : Type := specialUnitaryGroup (Fin r) ℂ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, suAlgebra r) ∞
  borelize G
  have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨Measure.haarMeasure_self⟩
  let μ : Measure G := (Measure.haarMeasure ⊤).inv
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  -- two elements that generate a dense subgroup together with the centre
  obtain ⟨⟨s, t⟩, hst⟩ :=
    (Goldman.CompactErgodicity.ae_pair_dense_mod_center_lieGroup (suAlgebra r) μ).exists
  obtain ⟨a, b, hab⟩ := exists_commutator_eq (⁅s, t⁆⁻¹ * z.1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  let ρ : Option (Fin (n + 2) × Fin 2) → G := fun p => p.elim z fun p =>
    (Fin.cons ![s, t] (Fin.cons ![a, b] fun _ => 1) : Fin (n + 2) → Fin 2 → G) p.1 p.2
  refine ⟨⟨ρ, ?_, rfl⟩, isAdjointIrreducible_of_dense hr fun H hH hZ h =>
    hst H hH hZ (h (some (0, 0))) (h (some (0, 1)))⟩
  rintro _ (rfl | ⟨x, rfl⟩)
  · have h1 : (FreeGroup.lift ρ).comp (FreeGroup.map some) = FreeGroup.lift fun x => ρ (some x) :=
      FreeGroup.ext_hom _ _ fun x => by simp
    rw [map_mul, ← MonoidHom.comp_apply, h1, Goldman.lift_mk_surfaceWord]
    have h2 : ⁅s, t⁆ * (⁅t, s⁆ * z.1) * z.1⁻¹ = 1 := by
      rw [← commutatorElement_inv s t, mul_inv_cancel_left, mul_inv_cancel]
    simpa [ρ, List.finRange_succ, Function.comp_def, hab] using h2
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [show ρ none = z from rfl, ← Subgroup.mem_center_iff.1 z.2, mul_inv_cancel_right,
      mul_inv_cancel]

/-- **Two twists**: adjoint-irreducible representations with the central value inverse to that of
`d`, the rank of the first large compared with `n`, and that of the second compared with both.  The
ranks are the multiples by `a` and `k * a + 1` of the least rank with this central value. -/
theorem exists_twists {g n : ℕ} [NeZero n] (hg : 2 ≤ g) (d : ZMod n) :
    ∃ (a k s r : ℕ) (_ : s = n / n.gcd d.val * a) (_ : r = n / n.gcd d.val * (k * a + 1))
      (d₀ : ZMod s) (d₁ : ZMod r)
      (σ₀ : centralHolonomyVariety g (specialUnitaryGroup (Fin s) ℂ) (specialUnitaryCentre s d₀))
      (σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) (specialUnitaryCentre r d₁)),
      n ^ 2 + 1 < s ^ 2 ∧ (n * s * s) ^ 2 + 1 < r ^ 2 ∧
      (IsAdjointIrreducible fun x => (σ₀.1 x).1) ∧ (IsAdjointIrreducible fun x => (σ.1 x).1) ∧
      (specialUnitaryCentre s d₀).1.1 = star (Complex.exp ((2 * Real.pi * d.val / n : ℝ) *
        Complex.I)) • (1 : Matrix (Fin s) (Fin s) ℂ) ∧
      (specialUnitaryCentre r d₁).1.1 = star (Complex.exp ((2 * Real.pi * d.val / n : ℝ) *
        Complex.I)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have hn : 0 < n := Nat.pos_of_neZero n
  set m := n / n.gcd d.val
  have hm : 0 < m := Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)
  have hd (b : ℕ) : n ∣ m * b * d.val := by
    have h1 : n ∣ m * d.val := by
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n d.val
      exact ⟨c, by rw [hc, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]⟩
    exact (h1.mul_right b).trans (by rw [mul_right_comm])
  have key (b : ℕ) (hb : 2 ≤ m * b) : ∃ (d₀ : ZMod (m * b))
      (σ : centralHolonomyVariety g (specialUnitaryGroup (Fin (m * b)) ℂ)
        (specialUnitaryCentre (m * b) d₀)), (IsAdjointIrreducible fun x => (σ.1 x).1) ∧
      (specialUnitaryCentre (m * b) d₀).1.1 = star (Complex.exp ((2 * Real.pi * d.val / n : ℝ) *
        Complex.I)) • (1 : Matrix (Fin (m * b)) (Fin (m * b)) ℂ) := by
    have : NeZero (m * b) := ⟨by omega⟩
    obtain ⟨d₀, h₀⟩ := exists_centre_eq_star d (hd b)
    obtain ⟨σ, hσ⟩ := exists_isAdjointIrreducible hg hb (specialUnitaryCentre (m * b) d₀)
    exact ⟨d₀, σ, hσ, h₀⟩
  have hsq {a b : ℕ} (h : a + 2 ≤ b) : a ^ 2 + 1 < b ^ 2 := by nlinarith
  have hs : n + 2 ≤ m * (n + 2) := Nat.le_mul_of_pos_left _ hm
  obtain ⟨k, hk⟩ : ∃ k, n * (m * (n + 2)) * (m * (n + 2)) + 2 ≤ k := ⟨_, le_rfl⟩
  have hr : k ≤ m * (k * (n + 2) + 1) := (Nat.le_mul_of_pos_right k (Nat.succ_pos _)).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm))
  obtain ⟨d₀, σ₀, hσ₀, h₀⟩ := key (n + 2) (by omega)
  obtain ⟨d₁, σ, hσ, h₁⟩ := key (k * (n + 2) + 1) (by omega)
  exact ⟨n + 2, k, _, _, rfl, rfl, d₀, d₁, σ₀, σ, hsq hs, hsq (hk.trans hr), hσ₀, hσ, h₀, h₁⟩

end TwistedModuli
