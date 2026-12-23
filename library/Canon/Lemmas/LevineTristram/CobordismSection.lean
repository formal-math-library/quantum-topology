/-
A link cobordism as the zero set of a section with simple zeros.
-/
import Canon.Lemmas.LevineTristram.CobordismNormal
import Canon.Lemmas.LevineTristram.SlabSurface
import Canon.Lemmas.LevineTristram.SpaceTime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The section of a link cobordism

The vector `ν` from the nearest point of the surface and its quarter turn `Jν` give the complex
vector `ν - i Jν`, a simple zero along the surface in the line bundle of the normal planes.  Cut
off at a constant distance and completed by one more coordinate it is a section of a trivial
bundle which vanishes on the surface only and is a unit vector far away.

## Main results

* `Knot.LinkCobordism.nonempty_slabSurface`: a cobordism gives a slab surface of its genus.
-/

open Filter Set Complex
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot

/-- Two vectors of `ℝ³ × ℝ` as the first four coordinates `v - i w` of a complex vector. -/
def complexPair (v w : SpaceTime) : EuclideanSpace ℂ (Fin 5) :=
  !₂[(v.1 0 : ℂ) - I * (w.1 0 : ℂ), (v.1 1 : ℂ) - I * (w.1 1 : ℂ), (v.1 2 : ℂ) - I * (w.1 2 : ℂ),
    (v.2 : ℂ) - I * (w.2 : ℂ), 0]

/-- The last coordinate vector. -/
def lastUnit : EuclideanSpace ℂ (Fin 5) := EuclideanSpace.single 4 1

/-- The complex vector of a pair is zero only if the first vector is. -/
theorem eq_zero_of_complexPair_eq_zero {v w : SpaceTime} (h : complexPair v w = 0) : v = 0 := by
  have h' := fun i => congrArg (fun u : EuclideanSpace ℂ (Fin 5) => (u i).re) h
  refine Prod.ext ?_ (by simpa [complexPair] using h' 3)
  ext i
  fin_cases i
  · simpa [complexPair] using h' 0
  · simpa [complexPair] using h' 1
  · simpa [complexPair] using h' 2

/-- A complex multiple of a complex vector of a pair, with the turned pair. -/
theorem smul_complexPair (m n : SpaceTime) (α β : ℝ) :
    complexPair (α • m + β • n) (α • n - β • m) = ((α : ℂ) + I * β) • complexPair m n := by
  ext i
  fin_cases i <;> simp [complexPair] <;> ring_nf <;> rw [I_sq] <;> ring

/-- The complex vector depends smoothly on the pair. -/
theorem contDiff_complexPair : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => complexPair z.1 z.2 :=
    by
  have hv := contDiff_euclidean.1
    (contDiff_fst.comp contDiff_fst : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => z.1.1)
  have hw := contDiff_euclidean.1
    (contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => z.2.1)
  have hc : ∀ {f g : SpaceTime × SpaceTime → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun z => (f z : ℂ) - I * (g z : ℂ) := fun hf hg =>
    (ofRealCLM.contDiff.comp hf).sub (contDiff_const.mul (ofRealCLM.contDiff.comp hg))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact hc (hv 0) (hw 0)
  · exact hc (hv 1) (hw 1)
  · exact hc (hv 2) (hw 2)
  · exact hc (contDiff_snd.comp contDiff_fst) (contDiff_snd.comp contDiff_snd)
  · exact contDiff_const

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  (S : LinkCobordism L₀ L₁)

/-- The squared distance to the nearest point. -/
def sqDist (y : SpaceTime) : ℝ := sqForm (y - S.proj y) (y - S.proj y)

open Classical in
/-- The cut-off at the distance `δ`. -/
def cutoff (δ : ℝ) (y : SpaceTime) : ℝ :=
  if y ∈ S.domain then Real.smoothTransition (2 - 4 * S.sqDist y / δ ^ 2) else 0

/-- The section at the distance `δ`. -/
def section' (δ : ℝ) (y : SpaceTime) : EuclideanSpace ℂ (Fin 5) :=
  S.cutoff δ y • complexPair (y - S.proj y) (S.turn y (y - S.proj y)) +
    (1 - S.cutoff δ y) • lastUnit

/-- The vector from the nearest point is smooth on the domain. -/
theorem contDiffOn_sub_proj : ContDiffOn ℝ ∞ (fun y => y - S.proj y) S.domain :=
  contDiffOn_id.sub contDiffOn_nearestPoint

/-- Near a point of the surface the squared distance is no more than the one to that point. -/
theorem sqDist_le {y z : SpaceTime} (hy : y ∈ S.domain) (hz : z ∈ S.carrier) :
    S.sqDist y ≤ sqForm (y - z) (y - z) := by
  rcases eq_or_ne z (S.proj y) with rfl | h
  · exact le_rfl
  · exact (nearestPoint_lt hy hz h).le

/-- Where the cut-off is not zero the nearest point is near. -/
theorem sqDist_lt_of_cutoff_ne_zero {δ : ℝ} (hδ : 0 < δ) {y : SpaceTime} (h : S.cutoff δ y ≠ 0) :
    y ∈ S.domain ∧ S.sqDist y < δ ^ 2 / 2 := by
  by_cases hy : y ∈ S.domain
  · refine ⟨hy, ?_⟩
    by_contra hle
    push Not at hle
    refine h ?_
    rw [cutoff, if_pos hy]
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 ≤ 4 * S.sqDist y / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  · exact absurd (if_neg hy) h

/-- Where the cut-off is not zero a point of the surface is within the distance `δ`. -/
theorem exists_near_of_cutoff_ne_zero {δ : ℝ} (hδ : 0 < δ) {y : SpaceTime} (h : S.cutoff δ y ≠ 0) :
    ∃ z ∈ S.carrier, ‖y - z‖ ≤ 3 / 4 * δ ∧ sqForm (y - z) (y - z) < δ ^ 2 / 2 := by
  obtain ⟨hy, hlt⟩ := S.sqDist_lt_of_cutoff_ne_zero hδ h
  refine ⟨S.proj y, nearestPoint_mem hy, ?_, hlt⟩
  have h1 : ‖y - S.proj y‖ ^ 2 < δ ^ 2 / 2 := (sq_norm_le_sqForm _).trans_lt hlt
  nlinarith [norm_nonneg (y - S.proj y)]

/-- The section vanishes exactly on the surface. -/
theorem section'_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (y : SpaceTime) :
    S.section' δ y = 0 ↔ y ∈ S.carrier := by
  constructor
  · intro h
    have h4 : ((1 - S.cutoff δ y : ℝ) : ℂ) = 0 := by
      have := congrArg (fun u : EuclideanSpace ℂ (Fin 5) => u 4) h
      simpa [section', complexPair, lastUnit, Complex.real_smul] using this
    have hc : S.cutoff δ y = 1 := by
      have h5 : 1 - S.cutoff δ y = 0 := by exact_mod_cast h4
      linarith
    obtain ⟨hy, -⟩ := S.sqDist_lt_of_cutoff_ne_zero hδ (by rw [hc]; exact one_ne_zero)
    rw [section', hc, one_smul, sub_self, zero_smul, add_zero] at h
    rw [sub_eq_zero.1 (eq_zero_of_complexPair_eq_zero h)]
    exact nearestPoint_mem hy
  · intro hy
    have hp : S.proj y = y := nearestPoint_self (fun _ => sqForm_pos) hy
    have hc : S.cutoff δ y = 1 := by
      rw [cutoff, if_pos (S.carrier_subset_domain hy)]
      refine Real.smoothTransition.one_of_one_le ?_
      simp [sqDist, hp]
    rw [section', hc, hp, sub_self, map_zero, one_smul, sub_self, zero_smul, add_zero]
    ext i
    fin_cases i <;> simp [complexPair]

/-- The section is smooth. -/
theorem contDiff_section' {δ : ℝ} (hδ : 0 < δ)
    (hrad : ∀ y, ∀ z ∈ S.carrier, ‖y - z‖ ≤ δ → y ∈ S.domain) :
    ContDiff ℝ ∞ (S.section' δ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ S.domain
  · have hN : S.domain ∈ 𝓝 y := isOpen_nearestDomain.mem_nhds hy
    have hd := S.contDiffOn_sub_proj.contDiffAt hN
    have hsq : ContDiffAt ℝ ∞ S.sqDist y :=
      ((sqForm.contDiff.contDiffAt).comp y hd).clm_apply hd
    have hc : ContDiffAt ℝ ∞ (S.cutoff δ) y :=
      (Real.smoothTransition.contDiff.contDiffAt.comp y
        (contDiffAt_const.sub ((contDiffAt_const.mul hsq).div_const _))).congr_of_eventuallyEq
        (eventually_of_mem hN fun z hz => by
          rw [cutoff, if_pos hz]
          rfl)
    exact (hc.smul (contDiff_complexPair.contDiffAt.comp y
      (hd.prodMk ((S.contDiffOn_turn.contDiffAt hN).clm_apply hd)))).add
      ((contDiffAt_const.sub hc).smul contDiffAt_const)
  · refine (contDiffAt_const (c := lastUnit)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds y (by positivity : 0 < δ / 4)] with z hz
    have hz' : S.cutoff δ z = 0 := by
      by_contra h
      obtain ⟨w, hw, hzw, -⟩ := S.exists_near_of_cutoff_ne_zero hδ h
      refine hy (hrad y w hw ?_)
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
      linarith [norm_sub_le_norm_sub_add_norm_sub y z w]
    rw [section', hz', zero_smul, zero_add, sub_zero, one_smul]

/-- Over heights at which the surface and the nearest point are products the section does not
depend on the height. -/
theorem section'_eq_of_product {δ : ℝ} (hδ : 0 < δ)
    (hrad : ∀ y, ∀ z ∈ S.carrier, ‖y - z‖ ≤ δ → y ∈ S.domain) {t₀ t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hprod : (x, t₀) ∈ S.domain →
      sqForm ((x, t₀) - S.proj (x, t₀)) ((x, t₀) - S.proj (x, t₀)) ≤ 2 * δ ^ 2 →
      (x, t) ∈ S.domain ∧ S.proj (x, t) = ((S.proj (x, t₀)).1, t) ∧
        S.turn (x, t) = S.turn (x, t₀))
    (hprod₀ : (x, t₀) ∈ S.domain →
      sqForm ((x, t₀) - S.proj (x, t₀)) ((x, t₀) - S.proj (x, t₀)) ≤ 2 * δ ^ 2 →
      S.proj (x, t₀) = ((S.proj (x, t₀)).1, t₀))
    (hshift : ∀ z ∈ S.carrier, |t - z.2| ≤ δ → (z.1, t₀) ∈ S.carrier) :
    S.section' δ (x, t) = S.section' δ (x, t₀) := by
  by_cases h : (x, t₀) ∈ S.domain ∧
      sqForm ((x, t₀) - S.proj (x, t₀)) ((x, t₀) - S.proj (x, t₀)) ≤ 2 * δ ^ 2
  · obtain ⟨h1, h2, h3⟩ := hprod h.1 h.2
    have h0 := hprod₀ h.1 h.2
    have hν : (x, t) - S.proj (x, t) = (x, t₀) - S.proj (x, t₀) := by
      rw [h2, h0]
      simp
    have hc : S.cutoff δ (x, t) = S.cutoff δ (x, t₀) := by
      rw [cutoff, cutoff, if_pos h1, if_pos h.1, sqDist, sqDist, hν]
    rw [section', section', hν, h3, hc]
  · have hc0 : S.cutoff δ (x, t₀) = 0 := by
      by_contra hne
      obtain ⟨hy, hlt⟩ := S.sqDist_lt_of_cutoff_ne_zero hδ hne
      exact h ⟨hy, hlt.le.trans (by nlinarith [sq_nonneg δ])⟩
    have hc : S.cutoff δ (x, t) = 0 := by
      by_contra hne
      obtain ⟨z, hz, hxz, hlt⟩ := S.exists_near_of_cutoff_ne_zero hδ hne
      have hz0 := hshift z hz ((norm_snd_le ((x, t) - z)).trans (hxz.trans (by linarith)))
      have hflat : sqForm ((x, t₀) - (z.1, t₀)) ((x, t₀) - (z.1, t₀)) ≤
          sqForm ((x, t) - z) ((x, t) - z) := by
        rw [sqForm_apply, sqForm_apply]
        simp only [Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, add_zero]
        exact le_add_of_nonneg_right (mul_self_nonneg _)
      have hxd : (x, t₀) ∈ S.domain := hrad _ _ hz0 (by
        have h1 := (sq_norm_le_sqForm _).trans_lt (hflat.trans_lt hlt)
        nlinarith [norm_nonneg (((x, t₀) : SpaceTime) - (z.1, t₀))])
      exact h ⟨hxd, ((S.sqDist_le hxd hz0).trans hflat).trans
        (hlt.le.trans (by nlinarith [sq_nonneg δ]))⟩
    simp only [section', hc, hc0, zero_smul]

/-- Near a point of the surface the section is a field without zeros times a regular complex
function. -/
theorem exists_local_section' {δ : ℝ} (hδ : 0 < δ) {p : SpaceTime} (hp : p ∈ S.carrier) :
    ∃ (V : Set SpaceTime) (a : SpaceTime → ℂ) (v : SpaceTime → EuclideanSpace ℂ (Fin 5)),
        IsOpen V ∧ p ∈ V ∧
      ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ v V ∧ (∀ x ∈ V, v x ≠ 0) ∧
      (∀ x ∈ V, S.section' δ x = a x • v x) ∧ Function.Surjective (fderiv ℝ a p) := by
  obtain ⟨V₀, φ, hφ, q, hq, rfl⟩ := S.exists_chart' _ hp
  set A := fderiv ℝ φ q
  set T := planeTurn (A (1, 0)) (A (0, 1))
  have hp' : S.proj (φ q) = φ q := nearestPoint_self (fun _ => sqForm_pos) hp
  have hturn : S.turn (φ q) = T := by
    rw [turn, hp']
    exact S.pointTurn_eq hφ hq
  -- a vector that is not tangent, and its normal part
  have hA : ∃ w : SpaceTime, ∀ h, A h ≠ w := by
    by_contra hcon
    push Not at hcon
    have h1 := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) hcon
    simp [Module.finrank_prod] at h1
  obtain ⟨w, hw⟩ := hA
  set m := fun y => S.turn y (S.turn y w)
  set n := fun y => S.turn y (m y)
  set ν := fun y : SpaceTime => y - S.proj y
  set k := fun y => sqForm (m y) (m y)
  have hm0 : m (φ q) ≠ 0 := by
    intro h0
    -- otherwise `w` minus its normal part is tangent and equals `w`
    have hD : ∀ v, fderiv ℝ (nearestPoint sqForm S.carrier) (φ q) v ∈ range A ∧
        ∀ h, sqForm (A h) (v - fderiv ℝ (nearestPoint sqForm S.carrier) (φ q) v) = 0 :=
      fun v => fderiv_nearestPoint sqForm_comm (fun _ => sqForm_pos) S.isClosed_carrier
        (S.isImmersedPatch hφ) hq v
    obtain ⟨⟨h, hh⟩, horth⟩ := hD w
    set r := w - A h
    have hr : ∀ h', sqForm (A h') r = 0 := fun h' => by
      rw [show r = w - fderiv ℝ (nearestPoint sqForm S.carrier) (φ q) w by rw [← hh]]
      exact horth h'
    have hTA : T (A h) = 0 := by
      rw [show A h = _ from continuousLinearMap_apply_prodMk A h.1 h.2, map_add, map_smul,
        map_smul, planeTurn_apply_left, planeTurn_apply_right, smul_zero, smul_zero, add_zero]
    have h2 : m (φ q) = -r := by
      show S.turn (φ q) (S.turn (φ q) w) = -r
      rw [hturn, show w = r + A h by simp [r], map_add, hTA, add_zero, ← hturn]
      exact S.turn_turn hφ hq hp' hr
    rw [h0, zero_eq_neg] at h2
    exact hw h (sub_eq_zero.1 h2).symm
  have hdom : S.domain ∈ 𝓝 (φ q) :=
    isOpen_nearestDomain.mem_nhds (S.carrier_subset_domain hp)
  have hJ := S.contDiffOn_turn
  have hm : ContDiffOn ℝ ∞ m S.domain := hJ.clm_apply (hJ.clm_apply contDiffOn_const)
  have hn : ContDiffOn ℝ ∞ n S.domain := hJ.clm_apply hm
  have hν : ContDiffOn ℝ ∞ ν S.domain := S.contDiffOn_sub_proj
  have hQ : ∀ {f g : SpaceTime → SpaceTime}, ContDiffOn ℝ ∞ f S.domain → ContDiffOn ℝ ∞ g S.domain →
      ContDiffOn ℝ ∞ (fun y => sqForm (f y) (g y)) S.domain := fun hf hg =>
    (sqForm.contDiff.comp_contDiffOn hf).clm_apply hg
  have hk : ContDiffOn ℝ ∞ k S.domain := hQ hm hm
  set a : SpaceTime → ℂ := fun y =>
    ((k y)⁻¹ * sqForm (m y) (ν y) : ℝ) + I * ((k y)⁻¹ * sqForm (n y) (ν y) : ℝ)
  set O := S.domain ∩ {y | 0 < k y ∧ S.sqDist y < δ ^ 2 / 4}
  have hO : IsOpen O := by
    have h1 := hk.continuousOn.isOpen_inter_preimage isOpen_nearestDomain (isOpen_Ioi (a := 0))
    have h2 := (hQ hν hν).continuousOn.isOpen_inter_preimage isOpen_nearestDomain
      (isOpen_Iio (a := δ ^ 2 / 4))
    have hOeq : O = (S.domain ∩ k ⁻¹' Ioi 0) ∩
        (S.domain ∩ (fun y => sqForm (ν y) (ν y)) ⁻¹' Iio (δ ^ 2 / 4)) :=
      Set.ext fun y => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    rw [hOeq]
    exact h1.inter h2
  have hpO : φ q ∈ O := ⟨S.carrier_subset_domain hp, sqForm_pos hm0, by
    rw [sqDist, hp', sub_self, map_zero]
    positivity⟩
  have hk' : ContDiffOn ℝ ∞ (fun y => (k y)⁻¹) O :=
    (hk.mono inter_subset_left).inv fun y hy => hy.2.1.ne'
  have hre : ContDiffOn ℝ ∞ (fun y => (k y)⁻¹ * sqForm (m y) (ν y)) O :=
    hk'.mul ((hQ hm hν).mono inter_subset_left)
  have him : ContDiffOn ℝ ∞ (fun y => (k y)⁻¹ * sqForm (n y) (ν y)) O :=
    hk'.mul ((hQ hn hν).mono inter_subset_left)
  have ha : ContDiffOn ℝ ∞ a O :=
    (ofRealCLM.contDiff.comp_contDiffOn hre).add
      (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn him))
  refine ⟨O, a, fun y => complexPair (m y) (n y), hO, hpO, ha,
    contDiff_complexPair.comp_contDiffOn
      ((hm.mono inter_subset_left).prodMk (hn.mono inter_subset_left)),
    fun y hy h => ?_, fun y hy => ?_, ?_⟩
  · have := eq_zero_of_complexPair_eq_zero h
    have hky := hy.2.1
    simp only [k, this, map_zero] at hky
    exact lt_irrefl _ hky
  · obtain ⟨hyd, hky, hyδ⟩ := hy
    obtain ⟨V', ψ, hψ, r, hr, hψy⟩ := S.exists_chart' _ (nearestPoint_mem hyd)
    set B := fderiv ℝ ψ r
    have hνn : ∀ h, sqForm (B h) (ν y) = 0 := fun h =>
      normal_sub_nearestPoint sqForm_comm (S.isImmersedPatch hψ) hyd hr hψy.symm h
    have hmn : ∀ h, sqForm (B h) (m y) = 0 := fun h => S.sqForm_fderiv_turn hψ hr hψy.symm _ h
    have hnn : ∀ h, sqForm (B h) (n y) = 0 := fun h => S.sqForm_fderiv_turn hψ hr hψy.symm _ h
    have hTm : S.turn y (n y) = -m y := S.turn_turn hψ hr hψy.symm hmn
    have hmn0 : sqForm (m y) (n y) = 0 := by
      have := S.sqForm_turn y (m y) (m y)
      rw [sqForm_comm (S.turn y (m y))] at this
      show sqForm (m y) (S.turn y (m y)) = 0
      linarith
    have hnn' : sqForm (n y) (n y) = k y := by
      have := S.sqForm_turn y (m y) (n y)
      rw [hTm, map_neg, neg_neg] at this
      exact this
    -- the tangent vectors, `m` and `n` span the space
    let L : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] SpaceTime :=
      B.toLinearMap.comp (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        ((LinearMap.toSpanSingleton ℝ SpaceTime (m y)).comp (LinearMap.fst ℝ ℝ ℝ) +
          (LinearMap.toSpanSingleton ℝ SpaceTime (n y)).comp (LinearMap.snd ℝ ℝ ℝ)).comp
            (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    have hL : ∀ h α β, L (h, (α, β)) = B h + (α • m y + β • n y) := fun h α β => rfl
    have hLinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨h, α, β⟩ h0 => ?_
      rw [hL] at h0
      have e1 := congrArg (sqForm (m y)) h0
      have e2 := congrArg (sqForm (n y)) h0
      simp only [map_add, map_smul, smul_eq_mul, map_zero, sqForm_comm (m y) (B h),
        sqForm_comm (n y) (B h), hmn, hnn, hmn0, sqForm_comm (n y) (m y), hnn', mul_zero,
        zero_add, add_zero] at e1 e2
      have hα : α = 0 := (mul_eq_zero.1 e1).resolve_right hky.ne'
      have hβ : β = 0 := (mul_eq_zero.1 e2).resolve_right hky.ne'
      simp only [hα, hβ, zero_smul, add_zero] at h0
      have hh : h = 0 := hψ.injective_fderiv hr (h0.trans (map_zero _).symm)
      simp [hh, hα, hβ]
    have hLsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_prod])).1 hLinj
    obtain ⟨⟨h, α, β⟩, hαβ⟩ := hLsurj (ν y)
    rw [hL] at hαβ
    have hh : B h = 0 := by
      by_contra hne
      have hpos := sqForm_pos hne
      have e := congrArg (sqForm (B h)) hαβ
      simp only [map_add, map_smul, smul_eq_mul, hmn, hnn, hνn, mul_zero, add_zero] at e
      linarith
    rw [hh, zero_add] at hαβ
    have hα : (k y)⁻¹ * sqForm (m y) (ν y) = α := by
      rw [← hαβ, map_add, map_smul, map_smul, hmn0, smul_zero, add_zero, smul_eq_mul]
      show (k y)⁻¹ * (α * k y) = α
      field_simp
    have hβ : (k y)⁻¹ * sqForm (n y) (ν y) = β := by
      rw [← hαβ, map_add, map_smul, map_smul, sqForm_comm (n y) (m y), hmn0, smul_zero,
        zero_add, smul_eq_mul, hnn']
      field_simp
    have hc : S.cutoff δ y = 1 := by
      rw [cutoff, if_pos hyd]
      refine Real.smoothTransition.one_of_one_le ?_
      have : 4 * S.sqDist y / δ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hJν : S.turn y (ν y) = α • n y - β • m y := by
      rw [← hαβ, map_add, map_smul, map_smul, hTm, smul_neg, sub_eq_add_neg]
    show S.cutoff δ y • complexPair (ν y) (S.turn y (ν y)) + (1 - S.cutoff δ y) • lastUnit =
      a y • complexPair (m y) (n y)
    rw [hc, one_smul, sub_self, zero_smul, add_zero, hJν]
    rw [show a y = (α : ℂ) + I * β by simp only [a, hα, hβ], ← hαβ, smul_complexPair]
  · -- the derivative of `a` at the point
    have hν0 : ν (φ q) = 0 := sub_eq_zero.2 hp'.symm
    have hdν : HasFDerivAt ν
        (ContinuousLinearMap.id ℝ SpaceTime - fderiv ℝ (nearestPoint sqForm S.carrier) (φ q))
            (φ q) :=
      (hasFDerivAt_id _).sub
        (((contDiffOn_nearestPoint.contDiffAt hdom).differentiableAt (by simp)).hasFDerivAt)
    have hD : ∀ {f : SpaceTime → SpaceTime}, ContDiffOn ℝ ∞ f S.domain → HasFDerivAt
        (fun y => (k y)⁻¹ * sqForm (f y) (ν y))
        (((k (φ q))⁻¹ • sqForm (f (φ q))).comp (ContinuousLinearMap.id ℝ SpaceTime -
          fderiv ℝ (nearestPoint sqForm S.carrier) (φ q))) (φ q) := fun {f} hf => by
      have h1 := sqForm.hasFDerivAt_of_bilinear
        ((hf.contDiffAt hdom).differentiableAt (by simp)).hasFDerivAt hdν
      have h2 := ((hk'.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt.mul h1
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [hν0]
      ring
    have hda : HasFDerivAt a _ (φ q) :=
      (ofRealCLM.hasFDerivAt.comp (φ q) (hD hm)).add
        ((hasFDerivAt_const I (φ q)).mul (ofRealCLM.hasFDerivAt.comp (φ q) (hD hn)))
    intro z
    have hnm : sqForm (m (φ q)) (n (φ q)) = 0 := by
      have := S.sqForm_turn (φ q) (m (φ q)) (m (φ q))
      rw [sqForm_comm (S.turn (φ q) (m (φ q)))] at this
      show sqForm (m (φ q)) (S.turn (φ q) (m (φ q))) = 0
      linarith
    have hmn : ∀ h, sqForm (A h) (m (φ q)) = 0 := fun h => S.sqForm_fderiv_turn hφ hq hp' _ h
    have hnn : ∀ h, sqForm (A h) (n (φ q)) = 0 := fun h => S.sqForm_fderiv_turn hφ hq hp' _ h
    have hnn' : sqForm (n (φ q)) (n (φ q)) = k (φ q) := by
      have h := S.sqForm_turn (φ q) (m (φ q)) (n (φ q))
      rw [show S.turn (φ q) (n (φ q)) = -m (φ q) from S.turn_turn hφ hq hp' hmn, map_neg,
        neg_neg] at h
      exact h
    set v := z.re • m (φ q) + z.im • n (φ q)
    obtain ⟨⟨h, hh⟩, horth⟩ := fderiv_nearestPoint sqForm_comm (fun _ => sqForm_pos)
      S.isClosed_carrier (S.isImmersedPatch hφ) hq v
    have hDv : fderiv ℝ (nearestPoint sqForm S.carrier) (φ q) v = 0 := by
      rw [← hh]
      by_contra hne
      have e := horth h
      have hpos := sqForm_pos hne
      rw [← hh] at e
      simp only [v, map_sub, map_add, map_smul, smul_eq_mul] at e
      have h3 : sqForm (fderiv ℝ φ q h) (m (φ q)) = 0 := hmn h
      have h4 : sqForm (fderiv ℝ φ q h) (n (φ q)) = 0 := hnn h
      rw [h3, h4] at e
      linarith
    refine ⟨v, ?_⟩
    rw [hda.fderiv]
    have hk0 : k (φ q) ≠ 0 := (sqForm_pos hm0).ne'
    have e1 : sqForm (m (φ q)) v = z.re * k (φ q) := by
      simp [v, hnm, k]
    have e2 : sqForm (n (φ q)) v = z.im * k (φ q) := by
      simp [v, sqForm_comm (n (φ q)) (m (φ q)), hnm, hnn']
    apply Complex.ext <;> simp [hDv, e1, e2] <;> field_simp

/-- **A link cobordism gives a slab surface.**  The zero set of the section is the carrier. -/
theorem nonempty_slabSurface {g : ℕ} (hg : Surface.IsOfType S.surface g (n₀ + n₁) 0) :
    Nonempty (SlabSurface L₀ L₁ g) := by
  obtain ⟨δ, hδ, hδ1, hrad, hbot, htop⟩ := S.exists_radius
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  obtain ⟨δ₁, hδ₁, hδ₁δ, hδ₁ε, hδ₁ε'⟩ : ∃ δ₁ > 0, δ₁ ≤ δ ∧ δ₁ < ε ∧ δ₁ < ε' :=
    ⟨min δ (min (ε / 2) (ε' / 2)), lt_min hδ (lt_min (by positivity) (by positivity)),
      min_le_left _ _, ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hrad₁ : ∀ y, ∀ z ∈ S.carrier, ‖y - z‖ ≤ δ₁ → y ∈ S.domain := fun y z hz h =>
    hrad y z hz (h.trans hδ₁δ)
  have hsq : 2 * δ₁ ^ 2 ≤ 2 * δ ^ 2 := by
    gcongr
  have hb' : ∀ x t, t < ε → ((x, t) ∈ S.carrier ↔ x ∈ L₀.carrier) := fun x t h => (hb t h).1 x
  have ht' : ∀ x t, 1 - ε' < t → ((x, t) ∈ S.carrier ↔ x ∈ L₁.carrier) :=
    fun x t h => (ht t h).1 x
  -- the projection of the surface to space is bounded
  obtain ⟨R, hR⟩ := (S.isCompact'.image continuous_fst).isBounded.exists_norm_le
  have hRall : ∀ z ∈ S.carrier, ‖z.1‖ ≤ R := by
    intro z hz
    rcases lt_or_ge z.2 0 with h0 | h0
    · exact hR _ ⟨(z.1, 0), ⟨(hb' z.1 0 hε).2 ((hb' z.1 z.2 (h0.trans hε)).1 hz), le_rfl,
        zero_le_one⟩, rfl⟩
    rcases le_or_gt z.2 1 with h1 | h1
    · exact hR _ ⟨z, ⟨hz, h0, h1⟩, rfl⟩
    · exact hR _ ⟨(z.1, 1), ⟨(ht' z.1 1 (by linarith)).2 ((ht' z.1 z.2 (by linarith)).1 hz),
        zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨{
    sect := S.section' δ₁
    contDiff_sect := S.contDiff_section' hδ₁ hrad₁
    sect_of_nonpos := fun x t h => S.section'_eq_of_product hδ₁ hrad₁
      (fun hd hc => hbot x hd (hc.trans hsq) t (by linarith))
      (fun hd hc => (hbot x hd (hc.trans hsq) 0 (by linarith)).2.1)
      fun z hz hzt => (hb' z.1 0 hε).2
        ((hb' z.1 z.2 (by linarith [(abs_le.1 hzt).1])).1 hz)
    sect_of_one_le := fun x t h => S.section'_eq_of_product hδ₁ hrad₁
      (fun hd hc => htop x hd (hc.trans hsq) t (by linarith))
      (fun hd hc => (htop x hd (hc.trans hsq) 1 (by linarith)).2.1)
      fun z hz hzt => (ht' z.1 1 (by linarith)).2
        ((ht' z.1 z.2 (by linarith [(abs_le.1 hzt).2])).1 hz)
    exists_sect_eq := ⟨lastUnit, R + 1, by simp [lastUnit], fun x t hx => ?_⟩
    exists_local := fun p hp =>
      S.exists_local_section' hδ₁ ((S.section'_eq_zero_iff hδ₁ p).1 hp)
    sect_zero_eq_zero_iff := fun x => (S.section'_eq_zero_iff hδ₁ _).trans (hb' x 0 hε)
    sect_one_eq_zero_iff := fun x =>
      (S.section'_eq_zero_iff hδ₁ _).trans (ht' x 1 (by linarith))
    isOfType := ?_ }⟩
  · have hc : S.cutoff δ₁ (x, t) = 0 := by
      by_contra hne
      obtain ⟨z, hz, hxz, -⟩ := S.exists_near_of_cutoff_ne_zero hδ₁ hne
      have h1 : ‖x - z.1‖ ≤ 3 / 4 * δ₁ := (norm_fst_le (((x, t) : SpaceTime) - z)).trans hxz
      have h2 : ‖x‖ ≤ ‖z.1‖ + ‖x - z.1‖ := norm_le_norm_add_norm_sub' x z.1
      linarith [hRall z hz]
    rw [section', hc, zero_smul, zero_add, sub_zero, one_smul]
  · have h : {p : SpaceTime | S.section' δ₁ p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} = S.surface := by
      ext p
      simp only [mem_ofPred_eq, surface, mem_inter_iff, mem_Icc, S.section'_eq_zero_iff hδ₁]
    rw [h]
    exact hg

end LinkCobordism

end Knot
