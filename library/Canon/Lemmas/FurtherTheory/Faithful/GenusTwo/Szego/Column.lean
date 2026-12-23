/-
The columns of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Zeros

/-!
# The columns of the Szegő kernel

A column of the Szegő kernel is a meromorphic spinor with one simple pole.  If the bundle is
irreducible and the surface has genus two it has at most one zero.

## Main results

* `FurtherTheory.Faithful.IsSzegoKernel.isMeromorphicSpinor`
* `FurtherTheory.Faithful.IsSzegoKernel.zero_unique`
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {χ : ℂ → ℝ} {F : Finset ℂ} {x z w : ℂ} {v : Fin 2 → ℂ}

/-- The pole of a column of the Szegő kernel. -/
theorem IsSzegoKernel.exists_pole_mulVec (hS : IsSzegoKernel ι ρ S) (hw : w ∈ upperHalfPlaneSet)
    (v : Fin 2 → ℂ) : ∃ l : ℂ → Fin 2 → ℂ, AnalyticAt ℂ l w ∧ l w = v ∧
      ∀ᶠ z in 𝓝[≠] w, (S z w).mulVec v = (z - w) ^ (-1 : ℤ) • l z := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_left hw
  refine ⟨fun z => v + (z - w) • (B z).mulVec v, analyticAt_const.add
    ((analyticAt_id.sub analyticAt_const).smul (analyticAt_pi_iff.2 (analyticAt_mulVec hB v))),
    by simp, ?_⟩
  filter_upwards [hBS, self_mem_nhdsWithin] with z hz hne
  have := sub_ne_zero.2 hne
  rw [hz, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, zpow_neg_one, smul_add,
    smul_smul, inv_mul_cancel₀ this, one_smul]

/-- **A column of the Szegő kernel is a meromorphic spinor.** -/
theorem IsSzegoKernel.isMeromorphicSpinor (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hw : w ∈ upperHalfPlaneSet) (hv : v ≠ 0) :
    IsMeromorphicSpinor ι ρ fun z => (S z w).mulVec v := by
  obtain ⟨l, hl, hlw, hlS⟩ := hS.exists_pole_mulVec hw v
  have hne : ∀ᶠ z in 𝓝[≠] w, z ≠ w := self_mem_nhdsWithin
  have hmo : MeromorphicOn (fun z => (S z w).mulVec v) upperHalfPlaneSet := fun z hz => by
    by_cases hn : ∀ γ, moebius (ι γ) w ≠ z
    · exact (analyticAt_pi_iff.2 (analyticAt_mulVec (M := fun z => S z w)
        (hS.analyticAt_left h hz hw hn) v)).meromorphicAt
    · push Not at hn
      obtain ⟨γ, rfl⟩ := hn
      rw [← meromorphicAt_comp_iff_of_deriv_ne_zero (analyticAt_moebius (ι γ) hw).1
        (analyticAt_moebius (ι γ) hw).2]
      have hj : AnalyticAt ℂ (automorphyFactor (ι γ)) w :=
        (analyticAt_const.mul analyticAt_id).add analyticAt_const
      have hM : AnalyticAt ℂ (fun z => (ρ γ).1.mulVec (l z)) w :=
        ((Matrix.mulVecLin (ρ γ).1).toContinuousLinearMap.analyticAt _).comp hl
      refine (hj.meromorphicAt.smul ((((MeromorphicAt.id w).sub (MeromorphicAt.const w w)).zpow
        (-1)).smul hM.meromorphicAt)).congr ?_
      filter_upwards [hlS, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hw)] with z h1 h2
      rw [Function.comp_apply, hS.mulVec_left γ h2 hw, h1, Matrix.mulVec_smul]
      rfl
  refine ⟨hmo, fun γ x hx => ?_, (eventually_eq_zero_or hmo).resolve_left fun h0 => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with z hz
    exact hS.mulVec_left γ hz hw v
  · obtain ⟨z, ⟨h1, h2⟩, h3, h4⟩ := (((h0 w hw).and hlS).and (hne.and
      (nhdsWithin_le_nhds (hl.continuousAt.eventually_ne (hlw.trans_ne hv))))).exists
    exact smul_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 h3)) h4 (h2.symm.trans h1)

/-- The pole of a column is simple. -/
theorem IsSzegoKernel.zeroOrder_mulVec (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hw : w ∈ upperHalfPlaneSet) (hv : v ≠ 0) : zeroOrder (fun z => (S z w).mulVec v) w = -1 := by
  obtain ⟨l, hl, hlw, hlS⟩ := hS.exists_pole_mulVec hw v
  rw [zeroOrder, (meromorphicOrderAt_eq_int_iff ((hS.isMeromorphicSpinor h hw
    hv).meromorphicOn w hw)).2 ⟨l, hl, hlw.trans_ne hv, hlS⟩]
  rfl

/-- A column has no other poles. -/
theorem IsSzegoKernel.zeroOrder_mulVec_nonneg (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z)
    (v : Fin 2 → ℂ) : 0 ≤ zeroOrder (fun z => (S z w).mulVec v) z := by
  have := (analyticAt_pi_iff.2 (analyticAt_mulVec (M := fun z => S z w)
    (hS.analyticAt_left h hz hw hn) v)).meromorphicOrderAt_nonneg
  rw [zeroOrder]
  cases hm : meromorphicOrderAt (fun z => (S z w).mulVec v) z with
  | top => rfl
  | coe a =>
    rw [hm] at this
    exact_mod_cast this

/-- **A column of the Szegő kernel of an irreducible bundle has at most one zero**, which is
simple. -/
theorem IsSzegoKernel.zero_unique (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    (hA : ∫ z, χ z * (4 * z.im ^ 2)⁻¹ = Real.pi)
    (hρ : ∀ v, (∀ γ, wedge v ((ρ γ).1.mulVec v) = 0) → v = 0) (hw : w ∈ upperHalfPlaneSet)
    (hv : v ≠ 0) {x y : ℂ} (hx : x ∈ upperHalfPlaneSet) (hy : y ∈ upperHalfPlaneSet)
    (hx0 : 0 < zeroOrder (fun z => (S z w).mulVec v) x)
    (hy0 : 0 < zeroOrder (fun z => (S z w).mulVec v) y) :
    zeroOrder (fun z => (S z w).mulVec v) x = 1 ∧ ∃ γ, moebius (ι γ) x = y := by
  classical
  have hu := hS.isMeromorphicSpinor h hw hv
  obtain ⟨F, hU, hF, hord⟩ := hu.exists_representatives h hfree
  set n := zeroOrder fun z => (S z w).mulVec v with hn
  have hsum := hu.sum_zeroOrder_nonpos h hχ hA hρ hU hF hord
  have hn1 : n w = -1 := hS.zeroOrder_mulVec h hw hv
  obtain ⟨r, hr, γ, hγ⟩ := hord w hw (by rw [hn1]; decide)
  obtain ⟨x', hx', γx, hγx⟩ := hord x hx hx0.ne'
  obtain ⟨y', hy', γy, hγy⟩ := hord y hy hy0.ne'
  have hnr : n r = -1 := by rw [← hn1, ← hγ, hn, hu.zeroOrder_moebius γ (hU r hr)]
  have hnx : n x' = n x := by rw [← hγx, hn, hu.zeroOrder_moebius γx (hU x' hx')]
  have hny : n y' = n y := by rw [← hγy, hn, hu.zeroOrder_moebius γy (hU y' hy')]
  have hpos : ∀ s ∈ F, 0 ≤ n s + if s = r then 1 else 0 := fun s hs => by
    split_ifs with hsr
    · rw [hsr, hnr]
      decide
    · rw [add_zero]
      refine hS.zeroOrder_mulVec_nonneg h (hU s hs) hw (fun δ hδ => hsr ?_) v
      have h1 : moebius (ι (δ * γ)) r = s := by rw [map_mul, moebius_mul _ _ (hU r hr), hγ, hδ]
      rw [← h1, hF r hr s hs _ h1, map_one, moebius_one (hU r hr)]
  have hle : ∑ s ∈ F, (n s + if s = r then 1 else 0) ≤ 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F r, if_pos hr]
    linarith
  have hxr : x' ≠ r := fun h => by rw [h, hnr] at hnx; omega
  have hyr : y' ≠ r := fun h => by rw [h, hnr] at hny; omega
  have h1 := Finset.single_le_sum hpos hx'
  rw [if_neg hxr, add_zero] at h1
  refine ⟨by omega, ?_⟩
  by_cases hxy : x' = y'
  · exact ⟨γy * γx⁻¹, by
      rw [← hγx, map_mul, moebius_mul _ _ (moebius_mem _ (hU x' hx')), map_inv,
        moebius_inv_moebius _ (hU x' hx'), hxy, hγy]⟩
  · have h2 := Finset.add_le_sum hpos hx' hy' hxy
    rw [if_neg hxr, if_neg hyr, add_zero, add_zero] at h2
    omega

end FurtherTheory.Faithful
