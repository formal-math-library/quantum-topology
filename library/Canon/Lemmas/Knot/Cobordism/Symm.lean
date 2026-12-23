/-
Isotopy of link cobordisms is symmetric.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Isotopy of link cobordisms is symmetric

Two positive parametrizations of pieces of a surface through one point have the same tangent
plane there, with the same orientation.  Hence a diffeomorphism that maps the positive
parametrizations of one link cobordism to positive parametrizations of a second one has an
inverse with the same property, and the inverse of an isotopy is an isotopy.

## Main results

* `Knot.IsPositiveChart.fderiv_mem_range_of_eventually_mem`: a differentiable map of the plane
  into the surface is tangent to it;
* `Knot.IsPositiveChart.fderiv_mem_range`: the derivative of a positive parametrization takes its
  values in the range of the derivative of any other one through the same point;
* `Knot.IsPositiveChart.exists_fderiv_eq`: the matrix of the change of parametrization has a
  positive determinant;
* `Knot.IsPositiveChart.exists_wedge_eq_mul`: a pair of forms takes on the partial derivatives of
  a differentiable map into the surface a multiple of its value on those of a parametrization;
* `Knot.LinkCobordism.IsotopicB.symm`: isotopy of link cobordisms is symmetric.
-/

open scoped Manifold ContDiff Topology

open Filter Asymptotics

namespace Knot

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V W : Set (ℝ × ℝ)} {φ ξ : ℝ × ℝ → E}

/-- A linear map of the plane is determined by its values at the two basis vectors. -/
theorem continuousLinearMap_apply_prodMk (A : ℝ × ℝ →L[ℝ] E) (x y : ℝ) :
    A (x, y) = x • A (1, 0) + y • A (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

/-- The derivative of a positive parametrization is injective at each point of its domain. -/
theorem IsPositiveChart.injective_fderiv (h : IsPositiveChart S c V φ) {q : ℝ × ℝ}
    (hq : q ∈ V) : Function.Injective (fderiv ℝ φ q) := by
  have hpos := h.2.2.2.2 q hq
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  rw [continuousLinearMap_apply_prodMk] at hxy
  have h1 := congrArg (fun u => wedge (c (φ q)) u (fderiv ℝ φ q (0, 1))) hxy
  have h2 := congrArg (fun u => wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) u) hxy
  simp only [wedge, map_add, map_smul, smul_eq_mul, map_zero] at h1 h2 hpos
  have hx : x * ((c (φ q)).1 (fderiv ℝ φ q (1, 0)) * (c (φ q)).2 (fderiv ℝ φ q (0, 1)) -
      (c (φ q)).1 (fderiv ℝ φ q (0, 1)) * (c (φ q)).2 (fderiv ℝ φ q (1, 0))) = 0 := by
    linarith
  have hy : y * ((c (φ q)).1 (fderiv ℝ φ q (1, 0)) * (c (φ q)).2 (fderiv ℝ φ q (0, 1)) -
      (c (φ q)).1 (fderiv ℝ φ q (0, 1)) * (c (φ q)).2 (fderiv ℝ φ q (1, 0))) = 0 := by
    linarith
  rw [(mul_eq_zero.1 hx).resolve_right hpos.ne', (mul_eq_zero.1 hy).resolve_right hpos.ne']
  rfl

/-- A differentiable map of the plane into `S` is tangent to `S`: at a point that it sends to a
point of a positive parametrization of a piece of `S`, its derivative takes its values in the
range of the derivative of the parametrization. -/
theorem IsPositiveChart.fderiv_mem_range_of_eventually_mem (hξ : IsPositiveChart S c W ξ)
    {Φ : ℝ × ℝ → E} {q r : ℝ × ℝ} (hΦ : DifferentiableAt ℝ Φ q) (hS : ∀ᶠ x in 𝓝 q, Φ x ∈ S)
    (hr : r ∈ W) (hqr : Φ q = ξ r) (v : ℝ × ℝ) :
    fderiv ℝ Φ q v ∈ LinearMap.range (fderiv ℝ ξ r : ℝ × ℝ →ₗ[ℝ] E) := by
  set A := fderiv ℝ ξ r with hA_def
  have hA : HasFDerivAt ξ A r := (hξ.differentiableAt hr).hasFDerivAt
  set γ : ℝ → E := fun t => Φ (q + t • v) with hγ
  have hγ' : HasDerivAt γ (fderiv ℝ Φ q v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      have h0 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at h0
      exact (hasDerivAt_const_add_iff q).2 h0
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ q) (q + (0 : ℝ) • v) := by
      simpa using hΦ.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hγ0 : γ 0 = ξ r := by simp [hγ, hqr]
  have hγc : ContinuousAt γ 0 := hγ'.continuousAt
  have hγS : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := by
    have hc : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    have hS' : ∀ᶠ x in 𝓝 (q + (0 : ℝ) • v), Φ x ∈ S := by simpa using hS
    exact hc.eventually hS'
  have key : ∀ N ⊆ W, IsOpen N → r ∈ N → ∀ᶠ t in 𝓝 (0 : ℝ), ∃ w ∈ N, ξ w = γ t := by
    intro N hNW hN hrN
    obtain ⟨U, hU, hNU⟩ := hξ.2.2.2.1 N hNW hN
    have hrU : ξ r ∈ U := by
      have : ξ r ∈ ξ '' N := ⟨r, hrN, rfl⟩
      rw [hNU] at this
      exact this.2
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγc.preimage_mem_nhds (by rw [hγ0]; exact hU.mem_nhds hrU)
    filter_upwards [h1, hγS] with t htU htS
    have : γ t ∈ ξ '' N := by
      rw [hNU]
      exact ⟨htS, htU⟩
    obtain ⟨w, hw, hwt⟩ := this
    exact ⟨w, hw, hwt⟩
  classical
  set w : ℝ → ℝ × ℝ := fun t => if h : ∃ w ∈ W, ξ w = γ t then h.choose else r with hw
  have hwW : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ W ∧ ξ (w t) = γ t := by
    filter_upwards [key W subset_rfl hξ.1 hr] with t ht
    simp only [hw, dif_pos ht]
    exact ht.choose_spec
  have hwt : Tendsto w (𝓝 0) (𝓝 r) := by
    rw [tendsto_nhds]
    intro s hs hrs
    filter_upwards [key (s ∩ W) Set.inter_subset_right (hs.inter hξ.1) ⟨hrs, hr⟩, hwW]
      with t ht ht'
    obtain ⟨w', hw', hw't⟩ := ht
    have : w t = w' := hξ.2.2.1 ht'.1 hw'.2 (ht'.2.trans hw't.symm)
    show w t ∈ s
    rw [this]
    exact hw'.1
  set f : ℝ → ℝ × ℝ := fun t => w t - r with hf
  have he : (fun t => ξ (w t) - ξ r - A (w t - r)) =o[𝓝 0] f := hA.isLittleO.comp_tendsto hwt
  obtain ⟨K, -, hK⟩ := (A : ℝ × ℝ →ₗ[ℝ] E).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hξ.injective_fderiv hr))
  have hfg : f =O[𝓝 0] fun t => A (f t) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun t => ?_)
    have := hK.le_mul_dist (f t) 0
    simpa [dist_eq_norm] using this
  have heg : (fun t => ξ (w t) - ξ r - A (f t)) =o[𝓝 0] fun t => A (f t) := he.trans_isBigO hfg
  have hγO : (fun t => γ t - γ 0) =O[𝓝 0] fun t : ℝ => t := by
    simpa using hγ'.hasFDerivAt.isBigO_sub
  have hgO : (fun t => A (f t)) =O[𝓝 0] fun t : ℝ => t := by
    refine heg.right_isBigO_add.trans (EventuallyEq.trans_isBigO ?_ hγO)
    filter_upwards [hwW] with t ht
    rw [ht.2, hγ0]
    abel
  have heo : (fun t => ξ (w t) - ξ r - A (f t)) =o[𝓝 0] fun t : ℝ => t :=
    he.trans_isBigO (hfg.trans hgO)
  have hγo : (fun t => γ t - γ 0 - t • fderiv ℝ Φ q v) =o[𝓝 0] fun t : ℝ => t := by
    simpa using hγ'.isLittleO
  have hmain : (fun t => A (f t) - t • fderiv ℝ Φ q v) =o[𝓝 0] fun t : ℝ => t := by
    refine (hγo.sub heo).congr' ?_ EventuallyEq.rfl
    filter_upwards [hwW] with t ht
    rw [ht.2, hγ0]
    abel
  have hlim : Tendsto (fun t : ℝ => A (t⁻¹ • f t)) (𝓝[≠] 0) (𝓝 (fderiv ℝ Φ q v)) := by
    have h1 := (hmain.tendsto_inv_smul_nhds_zero.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const (fderiv ℝ Φ q v)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht', one_smul]
    abel
  have hclosed : IsClosed (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] E) : Set E) :=
    Submodule.closed_of_finiteDimensional _
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun t => LinearMap.mem_range_self _ _)

/-- Two positive parametrizations of pieces of `S` through one point have the same tangent plane
there: the derivative of the first takes its values in the range of the derivative of the
second. -/
theorem IsPositiveChart.fderiv_mem_range (hφ : IsPositiveChart S c V φ)
    (hξ : IsPositiveChart S c W ξ) {q r : ℝ × ℝ} (hq : q ∈ V) (hr : r ∈ W) (hqr : φ q = ξ r)
    (v : ℝ × ℝ) : fderiv ℝ φ q v ∈ LinearMap.range (fderiv ℝ ξ r : ℝ × ℝ →ₗ[ℝ] E) := by
  refine hξ.fderiv_mem_range_of_eventually_mem (hφ.differentiableAt hq) ?_ hr hqr v
  filter_upwards [hφ.isOpen.mem_nhds hq] with x hx
  exact hφ.mapsTo hx

/-- Two positive parametrizations of pieces of `S` through one point give the tangent plane the
same orientation there: the partial derivatives of the first are combinations of those of the
second, with a matrix of positive determinant. -/
theorem IsPositiveChart.exists_fderiv_eq (hφ : IsPositiveChart S c V φ)
    (hξ : IsPositiveChart S c W ξ) {q r : ℝ × ℝ} (hq : q ∈ V) (hr : r ∈ W) (hqr : φ q = ξ r) :
    ∃ a b c' d : ℝ, 0 < a * d - b * c' ∧
      fderiv ℝ φ q (1, 0) = a • fderiv ℝ ξ r (1, 0) + c' • fderiv ℝ ξ r (0, 1) ∧
      fderiv ℝ φ q (0, 1) = b • fderiv ℝ ξ r (1, 0) + d • fderiv ℝ ξ r (0, 1) := by
  obtain ⟨⟨a, c'⟩, h1⟩ := hφ.fderiv_mem_range hξ hq hr hqr (1, 0)
  obtain ⟨⟨b, d⟩, h2⟩ := hφ.fderiv_mem_range hξ hq hr hqr (0, 1)
  have h1' : fderiv ℝ φ q (1, 0) = a • fderiv ℝ ξ r (1, 0) + c' • fderiv ℝ ξ r (0, 1) := by
    rw [← continuousLinearMap_apply_prodMk]
    exact h1.symm
  have h2' : fderiv ℝ φ q (0, 1) = b • fderiv ℝ ξ r (1, 0) + d • fderiv ℝ ξ r (0, 1) := by
    rw [← continuousLinearMap_apply_prodMk]
    exact h2.symm
  refine ⟨a, b, c', d, ?_, h1', h2'⟩
  have hp1 := hφ.2.2.2.2 q hq
  have hp2 := hξ.2.2.2.2 r hr
  rw [h1', h2', hqr] at hp1
  simp only [wedge, map_add, map_smul, smul_eq_mul] at hp1 hp2
  by_contra hcon
  nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hcon)) hp2.le]

/-- A differentiable map `Φ` of the plane into `S` against a positive parametrization `ξ` of a
piece of `S` through the same point: every pair of linear forms takes on the partial derivatives
of `Φ` a fixed multiple of its value on those of `ξ`. -/
theorem IsPositiveChart.exists_wedge_eq_mul (hξ : IsPositiveChart S c W ξ)
    {Φ : ℝ × ℝ → E} {q r : ℝ × ℝ} (hΦ : DifferentiableAt ℝ Φ q) (hS : ∀ᶠ x in 𝓝 q, Φ x ∈ S)
    (hr : r ∈ W) (hqr : Φ q = ξ r) :
    ∃ m : ℝ, ∀ ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ),
      wedge ab (fderiv ℝ Φ q (1, 0)) (fderiv ℝ Φ q (0, 1)) =
        m * wedge ab (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) := by
  obtain ⟨⟨a, c'⟩, h1⟩ := hξ.fderiv_mem_range_of_eventually_mem hΦ hS hr hqr (1, 0)
  obtain ⟨⟨b, d⟩, h2⟩ := hξ.fderiv_mem_range_of_eventually_mem hΦ hS hr hqr (0, 1)
  have h1' : fderiv ℝ Φ q (1, 0) = a • fderiv ℝ ξ r (1, 0) + c' • fderiv ℝ ξ r (0, 1) := by
    rw [← continuousLinearMap_apply_prodMk]
    exact h1.symm
  have h2' : fderiv ℝ Φ q (0, 1) = b • fderiv ℝ ξ r (1, 0) + d • fderiv ℝ ξ r (0, 1) := by
    rw [← continuousLinearMap_apply_prodMk]
    exact h2.symm
  refine ⟨a * d - b * c', fun ab => ?_⟩
  rw [h1', h2']
  simp only [wedge, map_add, map_smul, smul_eq_mul]
  ring

end Charts

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- If a diffeomorphism of `ℝ³ × ℝ` maps the surface of `S` onto the surface of `S'` and the
positive parametrizations of `S` to positive parametrizations of `S'`, then its inverse maps the
positive parametrizations of `S'` to positive parametrizations of `S`. -/
theorem isPositiveChart_symm_comp {S S' : LinkCobordism L₀ L₁}
    (Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (himg : Ψ '' S.carrier = S'.carrier)
    (hch : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart S'.carrier S'.coframe V (Ψ ∘ φ))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart S'.carrier S'.coframe V φ) :
    IsPositiveChart S.carrier S.coframe V (Ψ.symm ∘ φ) := by
  have hΨ : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
  have hΨs : ContDiff ℝ ∞ Ψ.symm := Ψ.symm.contMDiff.contDiff
  refine ⟨hφ.1, hΨs.comp_contDiffOn hφ.2.1,
    fun x hx y hy hxy => hφ.2.2.1 hx hy (Ψ.symm.injective hxy), fun V' hV' hV'o => ?_,
    fun q hq => ?_⟩
  · obtain ⟨U, hU, hVU⟩ := hφ.2.2.2.1 V' hV' hV'o
    refine ⟨Ψ ⁻¹' U, hU.preimage Ψ.continuous, ?_⟩
    rw [Set.image_comp, hVU, ← himg]
    ext p
    constructor
    · rintro ⟨p', ⟨⟨s, hs, rfl⟩, hp'U⟩, rfl⟩
      rw [Diffeomorph.symm_apply_apply]
      exact ⟨hs, hp'U⟩
    · rintro ⟨hp, hpU⟩
      exact ⟨Ψ p, ⟨⟨p, hp, rfl⟩, hpU⟩, Ψ.symm_apply_apply p⟩
  · have hp' : φ q ∈ S'.carrier := by
      obtain ⟨U, -, hU⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
      have : φ q ∈ φ '' V := ⟨q, hq, rfl⟩
      rw [hU] at this
      exact this.1
    rw [← himg] at hp'
    obtain ⟨p, hp, hpq⟩ := hp'
    obtain ⟨W, χ, hχ, r, hr, hrp⟩ := S.exists_chart' p hp
    have hqr : φ q = (Ψ ∘ χ) r := by rw [Function.comp_apply, hrp, hpq]
    obtain ⟨a, b, c', d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq (hch W χ hχ) hq hr hqr
    have hΨd : DifferentiableAt ℝ Ψ (χ r) := hΨ.differentiable (by simp) _
    have hΨsd : ∀ z, DifferentiableAt ℝ Ψ.symm z := fun z => hΨs.differentiable (by simp) z
    have hcomp : fderiv ℝ (Ψ ∘ χ) r = (fderiv ℝ Ψ (χ r)).comp (fderiv ℝ χ r) :=
      fderiv_comp r hΨd (hχ.differentiableAt hr)
    have hcomp2 : fderiv ℝ (Ψ.symm ∘ φ) q = (fderiv ℝ Ψ.symm (φ q)).comp (fderiv ℝ φ q) :=
      fderiv_comp q (hΨsd _) (hφ.differentiableAt hq)
    have hinv : ∀ z, fderiv ℝ Ψ.symm (φ q) (fderiv ℝ Ψ (χ r) z) = z := by
      intro z
      have h3 : fderiv ℝ (Ψ.symm ∘ Ψ) (χ r) =
          (fderiv ℝ Ψ.symm (Ψ (χ r))).comp (fderiv ℝ Ψ (χ r)) := fderiv_comp (χ r) (hΨsd _) hΨd
      have h4 : (Ψ.symm ∘ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) = id :=
        funext Ψ.symm_apply_apply
      rw [h4, fderiv_id] at h3
      have h5 : φ q = Ψ (χ r) := hqr
      rw [h5]
      exact (DFunLike.congr_fun h3 z).symm
    have e1 : fderiv ℝ (Ψ.symm ∘ φ) q (1, 0) =
        a • fderiv ℝ χ r (1, 0) + c' • fderiv ℝ χ r (0, 1) := by
      rw [hcomp2, ContinuousLinearMap.comp_apply, h1, hcomp]
      simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, hinv]
    have e2 : fderiv ℝ (Ψ.symm ∘ φ) q (0, 1) =
        b • fderiv ℝ χ r (1, 0) + d • fderiv ℝ χ r (0, 1) := by
      rw [hcomp2, ContinuousLinearMap.comp_apply, h2, hcomp]
      simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, hinv]
    have hpos := hχ.2.2.2.2 r hr
    have hpt : (Ψ.symm ∘ φ) q = χ r := by
      rw [Function.comp_apply, hqr, Function.comp_apply, Diffeomorph.symm_apply_apply]
    rw [hpt, e1, e2]
    simp only [wedge, map_add, map_smul, smul_eq_mul] at hpos ⊢
    nlinarith [mul_pos hdet hpos]

/-- Isotopy of link cobordisms is symmetric: the diffeomorphisms `ψ (1 - u) ∘ (ψ 1)⁻¹` undo the
isotopy `ψ`. -/
theorem IsotopicB.symm {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') : S'.IsotopicB S := by
  obtain ⟨ψ, hsm, h0, hfix, himg, hch⟩ := h
  have hΨs : ContDiff ℝ ∞ (ψ 1).symm := (ψ 1).symm.contMDiff.contDiff
  have hfix' : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ, p.2 ≤ 0 ∨ 1 ≤ p.2 → (ψ 1).symm p = p := by
    intro p hp
    have h1 := congrArg (ψ 1).symm (hfix 1 p hp)
    rw [Diffeomorph.symm_apply_apply] at h1
    exact h1.symm
  have hone : ∀ p, ((ψ 1).symm.trans (ψ (1 - 1))) p = (ψ 1).symm p := by
    intro p
    show ψ (1 - 1) ((ψ 1).symm p) = _
    rw [sub_self, h0]
  refine ⟨fun u => (ψ 1).symm.trans (ψ (1 - u)), ?_, fun p => ?_, fun u p hp => ?_, ?_,
    fun V φ hφ => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ (1 - p.1) ((ψ 1).symm p.2)
    exact hsm.comp ((contDiff_const.sub contDiff_fst).prodMk (hΨs.comp contDiff_snd))
  · show ψ (1 - 0) ((ψ 1).symm p) = p
    rw [sub_zero, Diffeomorph.apply_symm_apply]
  · show ψ (1 - u) ((ψ 1).symm p) = p
    rw [hfix' p hp, hfix _ p hp]
  · rw [Set.image_congr fun p _ => hone p, ← himg, Set.image_image]
    simp
  · have : (⇑((ψ 1).symm.trans (ψ (1 - 1))) ∘ φ) = (ψ 1).symm ∘ φ := funext fun q => hone (φ q)
    rw [this]
    exact isPositiveChart_symm_comp (ψ 1) himg hch hφ

end LinkCobordism

end Knot
