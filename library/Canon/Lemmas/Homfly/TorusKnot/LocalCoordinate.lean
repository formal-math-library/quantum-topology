/-
A local coordinate on the curve of a torus knot is a multiple of the coordinate `ζ`.
-/
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.Homfly.TorusKnot.ExpansionCoordinate

/-!
# Local coordinates on the spectral curve of a torus knot

Near `0` the function `X` is `l^(P - Q) ζ^P` with `ζ = s V^(-Q/P)`.  So in a coordinate `ξ` with
`ξ^P = X` one has `ζ = κ ξ` for a constant `κ` with `κ^P = l^(Q - P)`, and the coefficients of a
differential in `ξ` are those in `ζ` times powers of `κ`.

## Main results

* `Homfly.TorusKnot.IsLocalCoordinate.exists_scale`: the constant.
* `Homfly.TorusKnot.coeff_taylorSeries_comp_of_scale`: the coefficients of a differential.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

variable {P : ℕ} {Q : ℤ} {l : ℂˣ}

/-- Near `0` the function `X` is a multiple of the power `P` of `ζ`. -/
theorem eventually_spectralX_eq (hP : 0 < P) (Q : ℤ) (l : ℂˣ) :
    ∀ᶠ s in 𝓝 0, spectralX P Q l s =
      (l : ℂ) ^ (P - Q) * zetaCoord ((Q : ℂ) / P) ((l : ℂ) ^ 2) s ^ P := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), 1 - s ≠ 0 ∧ 1 - (l : ℂ) ^ 2 * s ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun s : ℂ => 1 - s) 0).eventually_ne (by simp)).and
      ((by fun_prop : ContinuousAt (fun s : ℂ => 1 - (l : ℂ) ^ 2 * s) 0).eventually_ne (by simp))
  filter_upwards [h1] with s ⟨e1, e2⟩
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  rw [spectralX, conifoldV, zpow_natCast, zetaCoord, mul_pow, vPow, ← Complex.exp_nat_mul,
    show (P : ℂ) * (-((Q : ℂ) / P) * vLog ((l : ℂ) ^ 2) s) =
      (Q : ℂ) * (-vLog ((l : ℂ) ^ 2) s) by field_simp,
    Complex.exp_int_mul, vLog, neg_sub, Complex.exp_sub, Complex.exp_log e2, Complex.exp_log e1,
    mul_assoc]

/-- **A local coordinate is a multiple of `ζ`.** -/
theorem IsLocalCoordinate.exists_scale {S : ℂ → ℂ} (hP : 0 < P)
    (hS : IsLocalCoordinate P Q l S) :
    ∃ κ : ℂ, κ ≠ 0 ∧ κ ^ P = (l : ℂ) ^ (Q - P) ∧
      ∀ᶠ z in 𝓝 0, zetaCoord ((Q : ℂ) / P) ((l : ℂ) ^ 2) (S z) = κ * z := by
  obtain ⟨-, hSa, hS0, hS1, hSX⟩ := hS
  set f := (Q : ℂ) / P
  set lam := (l : ℂ) ^ 2
  set T := fun z => zetaCoord f lam (S z) with hT
  have hρ : AnalyticAt ℂ (zetaCoord f lam) (S 0) := by rw [hS0]; exact analyticAt_zetaCoord f lam
  have hTa : AnalyticAt ℂ T 0 := hρ.fun_comp hSa
  have hT0 : T 0 = 0 := by simp [hT, hS0, zetaCoord_zero]
  have hT1 : deriv T 0 = deriv S 0 := by
    refine (hρ.differentiableAt.hasDerivAt.comp 0 hSa.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [hS0, deriv_zetaCoord_zero, one_mul]
  set r := dslope T 0 with hr
  have hra : AnalyticAt ℂ r 0 := analyticAt_dslope_self hTa
  have hTr : ∀ z, T z = z * r z := fun z => by
    simpa [hT0] using (sub_smul_dslope T 0 z).symm
  have hSlim : Tendsto S (𝓝 0) (𝓝 0) := by simpa [hS0] using hSa.continuousAt.tendsto
  have hpow : ∀ᶠ z in 𝓝[≠] 0, r z ^ P = (l : ℂ) ^ (Q - P) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hSX,
      mem_nhdsWithin_of_mem_nhds (hSlim.eventually (eventually_spectralX_eq hP Q l)),
      self_mem_nhdsWithin] with z h1 h2 (hz : z ≠ 0)
    rw [h1, show zetaCoord f lam (S z) = z * r z from hTr z, mul_pow] at h2
    rw [show Q - P = -(P - Q) by ring, zpow_neg]
    refine eq_inv_of_mul_eq_one_right (mul_left_cancel₀ (pow_ne_zero P hz) ?_)
    rw [mul_one]
    linear_combination -h2
  have hκ : r 0 ≠ 0 := by rw [hr, dslope_same, hT1]; exact hS1
  have h0 : r 0 ^ P = (l : ℂ) ^ (Q - P) :=
    tendsto_nhds_unique ((hra.continuousAt.pow P).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hpow.mono fun _ h => h.symm))
  refine ⟨r 0, hκ, h0, ?_⟩
  have hfin : {x : ℂ | x ^ P = (l : ℂ) ^ (Q - P)}.Finite :=
    (Polynomial.nthRootsFinset P ((l : ℂ) ^ (Q - P))).finite_toSet.subset fun x hx =>
      (Polynomial.mem_nthRootsFinset hP _).2 hx
  have hev : ∀ᶠ z in 𝓝 0, r z ∉ {x : ℂ | x ^ P = (l : ℂ) ^ (Q - P)} \ {r 0} :=
    hra.continuousAt.tendsto.eventually
      ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [eventually_nhdsWithin_iff.1 hpow, hev] with z h1 h2
  refine (hTr z).trans ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [mul_comm z]
    congr 1
    by_contra hne
    exact h2 ⟨h1 hz, hne⟩

/-- **The coefficients of a differential** in a coordinate in which `ζ` is a multiple. -/
theorem coeff_taylorSeries_comp_of_scale {f lam κ : ℂ} {u S : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) (h1 : deriv S 0 ≠ 0) (hκ : κ ≠ 0)
    (hκS : ∀ᶠ z in 𝓝 0, zetaCoord f lam (S z) = κ * z) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries fun z => u (S z) * deriv S z) =
      κ ^ (n + 1) * coordCoeff (zetaCoord f lam) u (n + 1) := by
  have hm : MeromorphicAt (fun s => u s / zetaCoord f lam s ^ (n + 1)) 0 :=
    hu.meromorphicAt.fun_div ((analyticAt_zetaCoord f lam).fun_pow _).meromorphicAt
  have hus : AnalyticAt ℂ (fun z => u (S z)) 0 := AnalyticAt.fun_comp (by rwa [h0]) hS
  have hcm : MeromorphicAt
      (fun z => u (S z) / zetaCoord f lam (S z) ^ (n + 1) * deriv S z) 0 :=
    (hus.meromorphicAt.fun_div ((AnalyticAt.fun_comp (by rw [h0]; exact analyticAt_zetaCoord f lam)
      hS).fun_pow _).meromorphicAt).fun_mul hS.deriv.meromorphicAt
  rw [coeff_taylorSeries (hus.fun_mul hS.deriv), coordCoeff, ← residue_comp_mul_deriv hS h0 h1 hm,
    ← residue_const_mul hcm]
  refine residue_congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hκS, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
  rw [hz, mul_pow]
  field_simp

end Homfly.TorusKnot
