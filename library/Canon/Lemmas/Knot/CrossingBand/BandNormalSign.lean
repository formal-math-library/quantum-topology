/-
The sign of the normal of a surface in band position.
-/
import Canon.Lemmas.Knot.BandPosition
import Canon.Lemmas.Knot.SpanSum.Glue

/-!
# The normal of a surface in band position

A surface in band position (`Knot.IsBandPosition`) is, in the cube of half-side `7`, the two flat
half-planes `z = 0`, `y ≥ 1` and `z = 0`, `y ≤ -1`, and the link runs along their edges in the
direction of increasing `x`.  The positive normal of the surface is therefore `(0, 0, 1)` on the
first half-plane and `(0, 0, -1)` on the second one.

## Main statements

* `Knot.IsSeifertMatrix.IsOrientedSurface.normal_eq_smul_single_of_convex`: the positive normal on
  a flat convex piece of the plane `z = 0` of an oriented surface, which a component of the link
  runs along in the direction of increasing `x`.
* `Knot.IsBandPosition.normal_eq`: the positive normal of a surface in band position on its two
  half-planes.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **The normal of a flat piece along an edge.**  Let a convex set `C` of an oriented surface
contain the points `(0, y, 0)`, `(1, y, 0)` and `(0, y + ε, 0)` with `ε = ± 1`, and let a
component of the link run through the line `t ↦ (t, y, 0)` at constant speed.  Then the positive
normal is `ε (0, 0, 1)` at every point of `C`. -/
theorem IsSeifertMatrix.IsOrientedSurface.normal_eq_smul_single_of_convex
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : Convex ℝ C) (hCF : C ⊆ F) {ε y : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h0 : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ C)
    (h1 : (!₂[1, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ C)
    (h2 : (!₂[0, y + ε, 0] : EuclideanSpace ℝ (Fin 3)) ∈ C) {i : Fin n} {a c : ℝ} (hc : 0 < c)
    (hL : ∀ t ∈ Icc (-7 : ℝ) 7, L i (a + c * t) = !₂[t, y, 0])
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ C) :
    ν p = ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  obtain ⟨-, -, -, hsm, hnorm, hcurve⟩ := hF
  have hν : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w h h' => (hcurve γ w h h').1
  have key : ∀ v w : EuclideanSpace ℝ (Fin 3),
      inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := fun v w => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hε0 : ε ≠ 0 := by
    rcases hε with rfl | rfl <;> norm_num
  -- on `C` the normal is vertical
  have hvert : ∀ q ∈ C, ν q 0 = 0 ∧ ν q 1 = 0 ∧ (ν q 2 = 1 ∨ ν q 2 = -1) := by
    intro q hq
    have e0 := inner_sub_eq_zero_of_convex hν hC hCF hq h0
    have e1 := inner_sub_eq_zero_of_convex hν hC hCF hq h1
    have e2 := inner_sub_eq_zero_of_convex hν hC hCF hq h2
    rw [key] at e0 e1 e2
    have e0' : ν q 0 * (0 - q 0) + ν q 1 * (y - q 1) + ν q 2 * (0 - q 2) = 0 := e0
    have e1' : ν q 0 * (1 - q 0) + ν q 1 * (y - q 1) + ν q 2 * (0 - q 2) = 0 := e1
    have e2' : ν q 0 * (0 - q 0) + ν q 1 * (y + ε - q 1) + ν q 2 * (0 - q 2) = 0 := e2
    have hx : ν q 0 = 0 := by linarith
    have hy : ν q 1 = 0 := by
      have : ν q 1 * ε = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hε0
    have hn : inner ℝ (ν q) (ν q) = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm q (hCF hq), one_pow]
    rw [key, hx, hy] at hn
    refine ⟨hx, hy, mul_self_eq_one_iff.1 ?_⟩
    linarith
  -- the sign is constant on `C`
  have hf : ContinuousOn (fun q => ν q 2) C :=
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      hsm.continuous).continuousOn
  have hconst : ∀ q ∈ C, ν q 2 = ν !₂[0, y, 0] 2 := by
    intro q hq
    by_contra hne
    have hzero : ∃ q' ∈ C, ν q' 2 = 0 := by
      rcases (hvert _ h0).2.2 with ha | ha <;> rcases (hvert q hq).2.2 with hb | hb
      · exact (hne (hb.trans ha.symm)).elim
      · exact hC.isPreconnected.intermediate_value hq h0 hf
          (show (0 : ℝ) ∈ Icc (ν q 2) (ν !₂[0, y, 0] 2) by rw [ha, hb]; constructor <;> norm_num)
      · exact hC.isPreconnected.intermediate_value h0 hq hf
          (show (0 : ℝ) ∈ Icc (ν !₂[0, y, 0] 2) (ν q 2) by rw [ha, hb]; constructor <;> norm_num)
      · exact (hne (hb.trans ha.symm)).elim
    obtain ⟨q', hq', hz⟩ := hzero
    rcases (hvert q' hq').2.2 with h3 | h3 <;> rw [hz] at h3 <;> norm_num at h3
  -- the sign at the point `(0, y, 0)` of the link
  have hsign : ν !₂[0, y, 0] 2 = ε := by
    have hd : HasDerivAt (fun s : ℝ => (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((1 : ℝ) * (s / (1 + s ^ 2))) •
          ((!₂[0, y + ε, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, y, 0]))
        ((1 : ℝ) • ((!₂[0, y + ε, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, y, 0])) 0 :=
      ((hasDerivAt_slowParam 1).smul_const _).const_add _
    have hmem : ∀ s : ℝ, 0 ≤ s → (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((1 : ℝ) * (s / (1 + s ^ 2))) •
          ((!₂[0, y + ε, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, y, 0]) ∈ F := by
      intro s hs
      obtain ⟨h1', h2'⟩ := slowParam_mem (δ := 1) zero_le_one hs
      exact hCF (hC.add_smul_sub_mem h0 h2 ⟨h1', h2'⟩)
    have hLa : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) •
          ((!₂[0, y + ε, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, y, 0]) = L i a := by
      have h := hL 0 (by norm_num)
      rw [mul_zero, add_zero] at h
      rw [h]
      simp
    have hdet := (hcurve _ _ hmem hd.hasDerivWithinAt).2 i a hLa
    have hderiv : deriv (L i) a = c⁻¹ • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      have hev : L i =ᶠ[𝓝 a] fun x => (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) +
          ((x - a) / c) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
        have hopen : Ioo (a - 7 * c) (a + 7 * c) ∈ 𝓝 a :=
          Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hopen] with x hx
        have ht : (x - a) / c ∈ Icc (-7 : ℝ) 7 := by
          constructor
          · rw [le_div_iff₀ hc]
            linarith [hx.1]
          · rw [div_le_iff₀ hc]
            linarith [hx.2]
        have h := hL _ ht
        rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel] at h
        rw [h]
        ext k
        fin_cases k <;> simp
      rw [hev.deriv_eq]
      have h := ((((hasDerivAt_id a).sub_const a).div_const c).smul_const
        (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).const_add (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3))
      simpa using h.deriv
    rw [hderiv, Matrix.det_fin_three] at hdet
    obtain ⟨hx0, hy0, hz0⟩ := hvert _ h0
    simp [hx0, hy0] at hdet
    have hci : 0 < c⁻¹ := inv_pos.2 hc
    rcases hz0 with h3 | h3 <;> rcases hε with rfl | rfl
    · exact h3
    · rw [h3] at hdet
      linarith
    · rw [h3] at hdet
      linarith
    · exact h3
  obtain ⟨hx, hy, -⟩ := hvert p hp
  ext k
  fin_cases k
  · simpa using hx
  · simpa using hy
  · simpa using (hconst p hp).trans hsign

/-- The part of the half-plane `z = 0`, `ε y ≥ 1` in the cube of half-side `7` is convex. -/
theorem convex_halfPlane_inter_cube (ε : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0 ∧ 1 ≤ ε * q 1 ∧ ∀ k, |q k| ≤ 7} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx2, hx1, hxc⟩ := hx
  obtain ⟨hy2, hy1, hyc⟩ := hy
  refine ⟨?_, ?_, fun k => ?_⟩
  · show a * x 2 + b * y 2 = 0
    rw [hx2, hy2, mul_zero, mul_zero, add_zero]
  · show 1 ≤ ε * (a * x 1 + b * y 1)
    nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · show |a * x k + b * y k| ≤ 7
    have h1 := abs_le.1 (hxc k)
    have h2 := abs_le.1 (hyc k)
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h2.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]

/-- In band position the two half-planes `z = 0`, `ε y ≥ 1` in the cube lie in the surface. -/
theorem IsBandPosition.halfPlane_inter_cube_subset {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n} (hpos : IsBandPosition L F i j) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0 ∧ 1 ≤ ε * q 1 ∧ ∀ k, |q k| ≤ 7} ⊆ F := by
  rintro q ⟨hq2, hq1, hqc⟩
  have hmem : q ∈ {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ 1 ≤ |p 1| ∧ ∀ k, |p k| ≤ 7} := by
    refine ⟨hq2, ?_, hqc⟩
    rcases hε with rfl | rfl
    · have h := le_abs_self (q 1)
      linarith
    · have h := neg_le_abs (q 1)
      linarith
  rw [← hpos.surface] at hmem
  exact hmem.1

/-- **The normal of a surface in band position.**  In band position the positive normal is `e_z`
on the half-plane `y ≥ 1` and `-e_z` on the half-plane `y ≤ -1`, in the cube. -/
theorem IsBandPosition.normal_eq {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin n}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {p : EuclideanSpace ℝ (Fin 3)} (hz : p 2 = 0) (hcube : ∀ k, |p k| ≤ 7) :
    (1 ≤ p 1 → ν p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      (p 1 ≤ -1 → ν p = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  obtain ⟨a, c, hc, hLi⟩ := hpos.upper
  obtain ⟨b, d, hd, hLj⟩ := hpos.lower
  constructor
  · intro hy
    have h := hF.normal_eq_smul_single_of_convex (convex_halfPlane_inter_cube 1)
      (hpos.halfPlane_inter_cube_subset (Or.inl rfl)) (Or.inl rfl) (y := 1) ?_ ?_ ?_ hc hLi
      (p := p) ⟨hz, by linarith, hcube⟩
    · rwa [one_smul] at h
    all_goals
      refine ⟨by simp, by simp, fun k => ?_⟩
      fin_cases k <;> simp <;> norm_num
  · intro hy
    have h := hF.normal_eq_smul_single_of_convex (convex_halfPlane_inter_cube (-1))
      (hpos.halfPlane_inter_cube_subset (Or.inr rfl)) (Or.inr rfl) (y := -1) ?_ ?_ ?_ hd hLj
      (p := p) ⟨hz, by linarith, hcube⟩
    · rwa [neg_one_smul] at h
    all_goals
      refine ⟨by simp, by simp, fun k => ?_⟩
      fin_cases k <;> simp <;> norm_num

end Knot
