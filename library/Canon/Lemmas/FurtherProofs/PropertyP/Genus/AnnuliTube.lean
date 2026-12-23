/-
Products of two annuli in coverings.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusTube
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.BandPoint

/-!
# Products of two annuli

The product of two annuli is the neighbourhood of a torus.  The covering of a four-manifold is
connected over it if the degrees of its two functions on the torus are independent modulo two.  Then
it gives a tube around an odd torus.

## Main definitions

* `FurtherProofs.PropertyP.annuli`: the product of two annuli.

## Main results

* `FurtherProofs.PropertyP.exists_isPart_annuli`
-/

open scoped Manifold ContDiff
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The product of two annuli. -/
def annuli : Set (ℂ × ℂ) := range bandPoint ×ˢ range bandPoint

/-- A matrix which is invertible modulo two has an inverse modulo two which is invertible. -/
private theorem exists_inverse_mod_two {a b c d : ℕ} (h : Odd (a * d + b * c)) :
    ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
      (Odd (a * p + b * r) ∧ Even (a * q + b * s)) ∧
        Even (c * p + d * r) ∧ Odd (c * q + d * s) := by
  refine ⟨(d % 2 : ℕ), (b % 2 : ℕ), (c % 2 : ℕ), (a % 2 : ℕ), ?_⟩
  rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod, Nat.mul_mod b] at h
  simp only [Int.odd_iff, Int.even_iff]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
  simp [ha, hb, hc, hd] at h ⊢ <;> omega

/-- Coordinates of the product of two annuli. -/
private theorem exists_annuliPoint {p q r s : ℤ} (h : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    ∃ κ : ℂ × EuclideanSpace ℝ (Fin 2) → ℂ × ℂ,
      IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ) ∞ κ ∧ range κ = annuli ∧
      ∀ x, κ x = (bandPoint (p * x.2 0 + q * x.2 1, x.1.re),
        bandPoint (r * x.2 0 + s * x.2 1, x.1.im)) := by
  let T (i : Fin 2) : ℂ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 2)))
  let L : ℂ × EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ) × ℝ × ℝ :=
    (((p : ℝ) • T 0 + (q : ℝ) • T 1).prod (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ _))).prod
      (((r : ℝ) • T 0 + (s : ℝ) • T 1).prod (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ _)))
  have hL (x) : L x = ((p * x.2 0 + q * x.2 1, x.1.re), (r * x.2 0 + s * x.2 1, x.1.im)) := rfl
  have hLb : Bijective L := by
    have h1 : finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 2)) = finrank ℝ ((ℝ × ℝ) × ℝ × ℝ) := by simp
    refine (and_iff_left_of_imp (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) h1).1).2 ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    have h2 : L x = 0 := hx
    rw [hL] at h2
    simp only [Prod.mk_eq_zero] at h2
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := h2
    have h6 : ((p * s - q * r : ℤ) : ℝ) ≠ 0 := by rcases h with h | h <;> rw [h] <;> simp
    have h7 : ((p * s - q * r : ℤ) : ℝ) * x.2 0 = 0 ∧ ((p * s - q * r : ℤ) : ℝ) * x.2 1 = 0 := by
      push_cast
      constructor
      · linear_combination s * h2 - q * h4
      · linear_combination p * h4 - r * h2
    refine Prod.ext (Complex.ext h3 h5) ?_
    ext i
    fin_cases i
    exacts [(mul_eq_zero.1 h7.1).resolve_left h6, (mul_eq_zero.1 h7.2).resolve_left h6]
  have hb (y : ℝ × ℝ) : HasFDerivAt bandPoint (fderiv ℝ bandPoint y) y :=
    (contDiff_bandPoint.differentiable (by simp) y).hasFDerivAt
  refine ⟨Prod.map bandPoint bandPoint ∘ L, ?_, ?_, fun _ => rfl⟩
  · have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ) ∞
        (Prod.map bandPoint bandPoint ∘ L) := fun x =>
      isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun y =>
        ((contDiff_bandPoint.prodMap contDiff_bandPoint).comp L.contDiff).contDiffAt)
        ((HasFDerivAt.prodMap _ (hb _) (hb _)).comp x L.hasFDerivAt)
        (((bijective_fderiv_bandPoint _).prodMap (bijective_fderiv_bandPoint _)).comp hLb)
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  · rw [hLb.2.range_comp, range_prodMap]
    rfl

/-- **The product of two annuli** as a tube around an odd torus. -/
theorem exists_isPart_annuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
    {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
    {he : IsLocalFrameOn I E ∞ e univ} [Nonempty (hA.piece hE he)] {Φ : ℂ × ℂ → W}
    (hΦ : ∀ z ∈ annuli, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ Φ z ∧ Φ z ∈ U) (hi : InjOn Φ annuli)
    {m : Fin 2 → Fin 2 → ℕ} (hm : Odd (m 0 0 * m 1 1 + m 0 1 * m 1 0))
    (h : ∀ i, IsSquareTimes annuli (fun z => z.1 ^ m i 0 * z.2 ^ m i 1) fun z => A i (Φ z)) :
    ∃ τ : torusPiece 0 isLocalFrameOn_planeFrame → hA.piece hE he, Piece.IsPart τ ∧
      ∀ x, hA.base hE he x ∈ Φ '' annuli ↔ x ∈ range τ := by
  obtain ⟨p, q, r, s, hd, ⟨h00, h01⟩, h10, h11⟩ := exists_inverse_mod_two hm
  obtain ⟨κ, hκ, hκr, hκb⟩ := exists_annuliPoint hd
  have hκA (x) : κ x ∈ annuli := hκr ▸ mem_range_self x
  choose R hRc hR using h
  let ℓ (i : Fin 2) (x : ℂ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
    m i 0 * ⟨2 * Real.arctan x.1.re, 2 * Real.pi * (p * x.2 0 + q * x.2 1)⟩ +
      m i 1 * ⟨2 * Real.arctan x.1.im, 2 * Real.pi * (r * x.2 0 + s * x.2 1)⟩
  have hℓ (i x) : Complex.exp (ℓ i x) = (κ x).1 ^ m i 0 * (κ x).2 ^ m i 1 := by
    rw [hκb, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
    rfl
  have hℓc (i) : Continuous (ℓ i) := by
    simp only [ℓ, Complex.mk_eq_add_mul_I]
    fun_prop
  have key := exists_isPart_tube (hA := hA) (hE := hE) (he := he) (g := Φ ∘ κ)
    (fun x => (hκ x).comp _ _ (hΦ _ (hκA x)).1) (fun x => (hΦ _ (hκA x)).2)
    (ρ := fun i x => R i (κ x) * Complex.exp (ℓ i x / 2)) (fun i => ?_) (fun i x => ?_)
    (fun x v v' k hk => ?_) fun x x' hx => ?_
  · rwa [range_comp, hκr] at key
  · exact ((hRc i).comp_continuous hκ.contMDiff.continuous hκA).mul ((hℓc i).div_const 2).cexp
  · rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, hℓ]
    exact (hR i _ (hκA x)).2.symm
  · have h1 : κ (x, v') = κ (x, v) := by
      rw [hκb, hκb]
      refine Prod.ext (bandPoint_eq_iff.2 ⟨rfl, p * k 0 + q * k 1, ?_⟩)
        (bandPoint_eq_iff.2 ⟨rfl, r * k 0 + s * k 1, ?_⟩)
      all_goals
        rw [hk, hk]
        push_cast
        ring
    refine ⟨congrArg Φ h1, fun i => ?_⟩
    have h2 : ℓ i (x, v') / 2 =
        ((m i 0 * p + m i 1 * r) * k 0 + (m i 0 * q + m i 1 * s) * k 1 : ℤ) *
          (Real.pi * Complex.I) + ℓ i (x, v) / 2 := by
      simp only [ℓ, hk, Complex.mk_eq_add_mul_I]
      push_cast
      ring
    have h3 : (-1 : ℂ) ^ ((m i 0 * p + m i 1 * r) * k 0 + (m i 0 * q + m i 1 * s) * k 1) =
        (-1) ^ k i := by
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_mul]
      fin_cases i
      · simp [h00.neg_one_zpow, h01.neg_one_zpow]
      · simp [h10.neg_one_zpow, h11.neg_one_zpow]
    rw [h1, h2, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, h3]
    ring
  · have h1 := hi (hκA x) (hκA x') hx
    rw [hκb, hκb, Prod.mk.injEq, bandPoint_eq_iff, bandPoint_eq_iff] at h1
    obtain ⟨⟨h2, a, h3⟩, h4, b, h5⟩ := h1
    have h6 : (p * s - q * r : ℝ) ^ 2 = 1 := by
      exact_mod_cast show (p * s - q * r) ^ 2 = 1 by rcases hd with hd | hd <;> rw [hd] <;> rfl
    refine ⟨Complex.ext h2 h4, Fin.forall_fin_two.2
      ⟨⟨(p * s - q * r) * (s * a - q * b), ?_⟩, (p * s - q * r) * (p * b - r * a), ?_⟩⟩
    · push_cast
      linear_combination (p * s - q * r : ℝ) * (s * h3 - q * h5) - (x.2 0 - x'.2 0) * h6
    · push_cast
      linear_combination (p * s - q * r : ℝ) * (p * h5 - r * h3) - (x.2 1 - x'.2 1) * h6

end FurtherProofs.PropertyP
