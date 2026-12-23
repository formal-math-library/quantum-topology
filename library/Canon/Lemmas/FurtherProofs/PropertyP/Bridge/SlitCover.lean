/-
The covering of the ring with slits consists of the old covering and of tubes around the strands.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitFilling
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TubeCover
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusCover
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# The tubes around the strands

The covering of the ring with slits contains the covering for the hole `F`, moved off the slits.  The
rest lies near the slits, in tubes around the two strands: two tubes in the copy which is cut along
the slits, and two in their neighbourhood.  The logarithms of the first coordinate and of the function
`F` are coordinates of the universal coverings of these tubes, so they have torus covers.

## Main definitions

* `FurtherProofs.PropertyP.strandCoord a β`: the point with given logarithms near the strand
  through `(1, β)`.
* `FurtherProofs.PropertyP.RingHole.strandTube F m a β D`: a part of the covering near this strand.

## Main results

* `FurtherProofs.PropertyP.RingHole.hasTorusCover_image_strandTube`
* `FurtherProofs.PropertyP.SlitFilling.exists_isTubeCover`: the covering with slits consists of the
  covering for `F` and of four tubes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP

section Point

variable (a : ℝ → ℂ) (β : ℂ)

/-- A square root of `-a y`, which is `β` for `y = 0`. -/
def strandRoot (y : ℝ) : ℂ := β * exp (log (a y / a 0) / 2)

/-- The point near the strand through `(1, β)` at which the first coordinate is `exp p.1` and the
function with the strands as its zeros is `exp p.2`. -/
def strandCoord (p : ℂ × ℂ) : ℂ × ℂ :=
  (exp p.1, strandRoot a β p.1.re * exp (log (1 - exp p.2 / a p.1.re) / 2))

variable {a β} {y : ℝ} {p : ℂ × ℂ}

theorem strandRoot_sq (hβ : β ^ 2 = -a 0) (h0 : a 0 ≠ 0) (hy : a y ≠ 0) :
    strandRoot a β y ^ 2 = -a y := by
  rw [strandRoot, mul_pow, ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    exp_log (div_ne_zero hy h0), hβ]
  field_simp

theorem ringLog_strandCoord : ringLog (strandCoord a β p) = p.1.re := by
  rw [ringLog, strandCoord, norm_exp, Real.log_exp]

theorem strandCoord_sq (hβ : β ^ 2 = -a 0) (h0 : a 0 ≠ 0) (hp : Real.exp p.2.re < ‖a p.1.re‖) :
    (strandCoord a β p).2 ^ 2 + a p.1.re = exp p.2 := by
  have h1 : a p.1.re ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hp)
  have h2 : 1 - exp p.2 / a p.1.re ≠ 0 := fun h2 => by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq h1] at h2
    rw [← h2, norm_exp] at hp
    exact hp.false
  rw [strandCoord, mul_pow, strandRoot_sq hβ h0 h1, ← exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, exp_log h2]
  field_simp
  ring

theorem contDiffAt_strandCoord (ha : ContDiff ℝ ∞ a) (h0 : a p.1.re / a 0 ∈ slitPlane)
    (hp : Real.exp p.2.re < ‖a p.1.re‖) : ContDiffAt ℝ ∞ (strandCoord a β) p := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => a p.1.re := ha.comp (reCLM.contDiff.comp contDiff_fst)
  have h2 {f : ℂ × ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f p) (hf' : f p ∈ slitPlane) :
      ContDiffAt ℝ ∞ (fun p => exp (log (f p) / 2)) p :=
    (((contDiffAt_log hf').restrict_scalars ℝ).comp p hf).div_const 2 |>.cexp
  have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => exp p.2 / a p.1.re) p :=
    contDiff_snd.cexp.contDiffAt.mul (h1.contDiffAt.inv (norm_pos_iff.1 ((Real.exp_pos _).trans hp)))
  refine contDiff_fst.cexp.contDiffAt.prodMk ((contDiffAt_const.mul (h2 (h1.contDiffAt.div_const _)
    h0)).mul (h2 (contDiffAt_const.sub h3) ?_))
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  rwa [norm_neg, norm_div, norm_exp, div_lt_one ((Real.exp_pos _).trans hp)]

theorem isLocalDiffeomorphAt_strandCoord (ha : ContDiff ℝ ∞ a) (hβ : β ^ 2 = -a 0)
    (h0 : a p.1.re / a 0 ∈ slitPlane) (hp : Real.exp p.2.re < ‖a p.1.re‖) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (strandCoord a β) p := by
  have ha0 : a 0 ≠ 0 := fun h => by simp [h] at h0
  have hc : Continuous fun p : ℂ × ℂ => a p.1.re :=
    ha.continuous.comp (continuous_re.comp continuous_fst)
  have h1 : ∀ᶠ p' : ℂ × ℂ in 𝓝 p, a p'.1.re / a 0 ∈ slitPlane ∧ Real.exp p'.2.re < ‖a p'.1.re‖ :=
    ((hc.div_const _).continuousAt.eventually (isOpen_slitPlane.mem_nhds h0)).and
      ((Real.continuous_exp.comp (continuous_re.comp continuous_snd)).continuousAt.eventually_lt
        hc.norm.continuousAt hp)
  have h2 := ((contDiffAt_strandCoord (β := β) ha h0 hp).differentiableAt (by simp)).hasFDerivAt
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (h1.mono fun p' h => contDiffAt_strandCoord ha h.1 h.2) h2 ?_
  -- the value of the function and the first coordinate determine the coordinates
  let G (q : ℂ × ℂ) : ℂ × ℂ := (q.1, q.2 ^ 2 + a (ringLog q))
  have h3 : DifferentiableAt ℝ G (strandCoord a β p) :=
    differentiableAt_fst.prodMk ((differentiableAt_snd.pow 2).add
      ((ha.differentiable (by simp) _).comp _ ((contDiffAt_ringLog (exp_ne_zero _)).differentiableAt
        (by simp))))
  have h4 : HasFDerivAt (fun p : ℂ × ℂ => (exp p.1, exp p.2)) _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).cexp.prodMk (hasFDerivAt_snd (𝕜 := ℝ)).cexp
  have h5 := (h3.hasFDerivAt.comp p h2).unique (h4.congr_of_eventuallyEq (h1.mono fun p' h => by
    show (exp p'.1, _) = _
    rw [ringLog_strandCoord, strandCoord_sq hβ ha0 h.2]))
  have h6 : Function.Injective (fderiv ℝ (strandCoord a β) p) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h6 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) h5
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h6
      simpa [exp_ne_zero, Prod.ext_iff] using h6
  exact ⟨h6, LinearMap.injective_iff_surjective.1 h6⟩

end Point

/-- Torus covers are carried along maps which are embeddings of parts. -/
theorem IsTorusCover.comp_isPartOn {Y : Type*} [TopologicalSpace Y]
    {X Z : Piece (Fin 2 → ℤˣ) pairTwist} {f : Y → X} {O U : Set X} {T : Fin 2 → Y ≃ₜ Y}
    {g : Fin 2 → Fin 2 → ℤˣ} (h : IsTorusCover f O T g) {φ : X → Z} (hφ : Piece.IsPartOn φ U)
    (hOU : O ⊆ U) : IsTorusCover (φ ∘ f) (φ '' O) T g where
  isLocalHomeomorph := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    (IsLocalHomeomorphOn.comp (t := U)
      (IsLocalDiffeomorphOn.isLocalHomeomorphOn fun x => hφ.isLocalDiffeomorphAt x.2)
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 h.isLocalHomeomorph)
      fun x _ => hOU (h.range_eq.subset (mem_range_self x)))
  range_eq := by rw [range_comp, h.range_eq]
  commute := h.commute
  map_apply k x := (congrArg φ (h.map_apply k x)).trans
    (hφ.map_smul _ (hOU (h.range_eq.subset (mem_range_self x))))
  exists_eq x y hxy := h.exists_eq x y (hφ.injOn (hOU (h.range_eq.subset (mem_range_self x)))
    (hOU (h.range_eq.subset (mem_range_self y))) hxy)

namespace RingHole

variable {F F₀ : RingHole} {m : ℕ} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ} {β : ℂ}
  {D : Set (ℝ × ℝ)}

/-- The part of the covering near the strand through `(1, β)` over the set `D` of values of the
logarithms of the first coordinate and of the distance to the strand. -/
def strandTube (F : RingHole) (m : ℕ) (a : ℝ → ℂ) (β : ℂ) (D : Set (ℝ × ℝ)) : Set (F.piece m) :=
  {x | (ringLog (F.base m x), Real.log ‖F (F.base m x)‖) ∈ D ∧
    (F.base m x).2 = strandRoot a β (ringLog (F.base m x)) *
      exp (log (1 - F (F.base m x) / a (ringLog (F.base m x))) / 2)}

/-- The coordinates of a point near a strand. -/
theorem exists_strandCoord_eq {x : F.piece m} (hx : x ∈ F.strandTube m a β D) :
    ∃ p : ℂ × ℂ, (p.1.re, p.2.re) ∈ D ∧ strandCoord a β p = F.base m x := by
  have h1 := base_mem x
  have h2 : (log (F.base m x).1).re = ringLog (F.base m x) := log_re _
  refine ⟨(log (F.base m x).1, log (F (F.base m x))), ?_, Prod.ext (exp_log h1.1.1) ?_⟩
  · show ((log (F.base m x).1).re, (log (F (F.base m x))).re) ∈ D
    rw [h2, log_re]
    exact hx.1
  · rw [hx.2, strandCoord, exp_log h1.2, h2]

section Cover

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
  (hβ : β ^ 2 = -a 0) (hD : IsOpen D) (hDr : D ⊆ Ioo (-(2 * r)) (2 * r) ×ˢ Iio (Real.log (3 * r)))
include h hr hDr

/-- The bounds under which the coordinates are smooth. -/
theorem coeff_mem_slitPlane {p : ℂ × ℂ} (hp : (p.1.re, p.2.re) ∈ D) :
    a p.1.re / a 0 ∈ slitPlane ∧ Real.exp p.2.re < 3 * r ∧ 3 * r < ‖a p.1.re‖ := by
  have hr0 := hr.pos
  have hy : |p.1.re| < 2 * r := abs_lt.2 (hDr hp).1
  refine ⟨ball_one_subset_slitPlane (mem_ball_iff_norm.2 ?_), ?_, lt_norm_coeff hr hy.le⟩
  · have h0 := h.coeff_ne_zero 0
    rw [div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0)]
    linarith [hr.norm_sub_lt hy.le]
  · rw [← Real.exp_log (by linarith : 0 < 3 * r)]
    exact Real.exp_lt_exp.2 (hDr hp).2

include hβ

/-- The value of the function at the point with given coordinates. -/
theorem apply_strandCoord {p : ℂ × ℂ} (hp : (p.1.re, p.2.re) ∈ D) :
    strandCoord a β p ∈ F.nearPart r R₀ ∧ F (strandCoord a β p) = exp p.2 := by
  have hy : |p.1.re| < 2 * r := abs_lt.2 (hDr hp).1
  obtain ⟨-, hw, h1⟩ := coeff_mem_slitPlane h hr hDr hp
  have h2 := strandCoord_sq hβ (h.coeff_ne_zero 0) (hw.trans h1)
  have h3 : ‖(strandCoord a β p).2‖ < R₀ := by
    refine lt_of_pow_lt_pow_left₀ 2 h.radius_pos.le ?_
    rw [← norm_pow, eq_sub_of_add_eq h2]
    have h4 := norm_sub_le (exp p.2) (a p.1.re)
    rw [norm_exp] at h4
    linarith [hr.norm_lt (hy.le.trans hr.lt.le)]
  have h4 : |ringLog (strandCoord a β p)| < c := by
    rw [ringLog_strandCoord]
    exact hy.trans (hr.lt.trans h.length_lt)
  have h5 : F (strandCoord a β p) = exp p.2 := by
    rw [h.new_eq (exp_ne_zero _) h4 (h3.trans h.radius_lt), ringLog_strandCoord, h2]
  refine ⟨⟨⟨⟨exp_ne_zero _, ?_⟩, h5 ▸ exp_ne_zero _⟩, by rwa [ringLog_strandCoord], h3, by
    rwa [h5, norm_exp]⟩, h5⟩
  have h6 := h.sq_add_sq_le
  have h7 := sq_lt_sq' (abs_lt.1 h4).1 (abs_lt.1 h4).2
  have h8 := h3.trans h.radius_lt
  show ringLog (strandCoord a β p) ^ 2 + ‖(strandCoord a β p).2‖ ^ 2 < 3 ^ 2
  nlinarith [norm_nonneg (strandCoord a β p).2]

include hD in
/-- **The tubes have torus covers.** -/
theorem exists_isTorusCover_strandTube : ∃ (f : {p : ℂ × ℂ | (p.1.re, p.2.re) ∈ D} → F.piece m)
    (T : Fin 2 → {p : ℂ × ℂ | (p.1.re, p.2.re) ∈ D} ≃ₜ {p : ℂ × ℂ | (p.1.re, p.2.re) ∈ D}),
    IsTorusCover f (F.strandTube m a β D) T fun i => (Pi.mulSingle i (-1) : Fin 2 → ℤˣ) := by
  let S : Set (ℂ × ℂ) := {p | (p.1.re, p.2.re) ∈ D}
  have hS : IsOpen S := hD.preimage (by fun_prop)
  have hb (p : ℂ × ℂ) (hp : p ∈ S) := apply_strandCoord h hr hβ hDr hp
  have hn (p : ℂ × ℂ) (hp : p ∈ S) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (strandCoord a β) p := by
    obtain ⟨h1, h2, h3⟩ := coeff_mem_slitPlane h hr hDr hp
    exact isLocalDiffeomorphAt_strandCoord h.contDiff_coeff hβ h1 (h2.trans h3)
  have hl : IsLocalHomeomorph fun p : S => strandCoord a β p := by
    have h1 : IsLocalHomeomorphOn (strandCoord a β) S :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn fun p => hn p p.2
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (h1.comp
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
        hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph) fun p _ => p.2)
  let v : Fin 2 → ℂ × ℂ := ![(0, 2 * Real.pi * I), (2 * Real.pi * I, -(m * (2 * Real.pi * I)))]
  have hv (k : Fin 2) : (v k).1.re = 0 ∧ (v k).2.re = 0 := by fin_cases k <;> simp [v]
  have hbv (k : Fin 2) : ∀ p ∈ S, strandCoord a β (p + v k) = strandCoord a β p := fun p _ => by
    have h1 : exp (p.1 + (v k).1) = exp p.1 ∧ exp (p.2 + (v k).2) = exp p.2 := by
      fin_cases k
      · exact ⟨congrArg exp (add_zero p.1), exp_periodic p.2⟩
      · exact ⟨exp_periodic p.1, exp_periodic.sub_nat_mul_eq m⟩
    simp only [strandCoord, Prod.fst_add, Prod.snd_add, h1, add_re, hv, add_zero]
  have hb' : ∀ p ∈ S, ∀ p' ∈ S, strandCoord a β p = strandCoord a β p' →
      ∃ n k : ℤ, p' = p + n • v 0 + k • v 1 := fun p hp p' hp' hpp => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst hpp)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hb p hp).2.symm.trans
      ((congrArg F hpp).trans (hb p' hp').2))
    refine ⟨-(n + m * k), -k, Prod.ext ?_ ?_⟩
    · simp [v, hk]
    · simp [v, hn]
      ring
  -- the logarithms of the labels
  let w (i : Fin 2) (p : ℂ × ℂ) : ℂ := (![m * p.1 + p.2, p.1] : Fin 2 → ℂ) i
  have hw (i : Fin 2) : ContinuousOn (fun p => exp (w i p / 2)) S := by
    refine Continuous.continuousOn (((?_ : Continuous (w i)).div_const 2).cexp)
    fin_cases i
    exacts [(continuous_const.mul continuous_fst).add continuous_snd, continuous_fst]
  have hw' (i : Fin 2) : ∀ p ∈ S, exp (w i p / 2) ^ 2 = F.label m i (strandCoord a β p) :=
      fun p hp => by
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    fin_cases i
    · show exp (m * p.1 + p.2) = exp p.1 ^ m * F (strandCoord a β p)
      rw [(hb p hp).2, exp_add, exp_nat_mul]
    · rfl
  have hwv (k i : Fin 2) : ∀ p ∈ S, exp (w i (p + v k) / 2) =
      ((Pi.mulSingle k (-1) : Fin 2 → ℤˣ) i : ℤ) * exp (w i p / 2) := fun p _ => by
    have h1 : w i (p + v k) = w i p + if i = k then 2 * Real.pi * I else 0 := by
      fin_cases k <;> fin_cases i <;> simp [w, v] <;> ring
    rw [h1, add_div, exp_add]
    split_ifs with hik
    · subst hik
      rw [mul_assoc, mul_div_cancel_left₀ _ two_ne_zero, exp_pi_mul_I]
      simp
    · simp [hik]
  obtain ⟨f, -, hf⟩ := IsLabelling.exists_isTorusCover_of_add (hA := F.isLabelling m)
    (hE := finrank_ring) (he := isLocalFrameOn_ringFrame) hl (fun p hp => (hb p hp).1.1)
    (fun k p => by simp [S, hv]) hbv hb' hw hw' hwv (closure_range_eq_top isUnitPair_pairTwist.anticommute)
  have h1 : F.base m ⁻¹' (strandCoord a β '' S) = F.strandTube m a β D := by
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      have h1 : ringLog (F.base m x) = p.1.re ∧ F (F.base m x) = exp p.2 := by
        rw [← hpx]
        exact ⟨ringLog_strandCoord, (hb p hp).2⟩
      refine ⟨?_, ?_⟩
      · rw [h1.1, h1.2, norm_exp, Real.log_exp]
        exact hp
      · rw [h1.1, h1.2, ← hpx]
        rfl
    · exact exists_strandCoord_eq
  exact ⟨f, _, h1 ▸ hf⟩

include hD

/-- Connected sets of values belong to connected parts of the tubes. -/
theorem isPreconnected_strandTube (hDc : IsPreconnected D) :
    IsPreconnected (F.strandTube m a β D) := by
  obtain ⟨f, T, hf⟩ := exists_isTorusCover_strandTube (m := m) h hr hβ hD hDr
  have h1 : {p : ℂ × ℂ | (p.1.re, p.2.re) ∈ D} =
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) : ℂ × ℂ)) '' (D ×ˢ univ) := by
    ext p
    exact ⟨fun hp => ⟨((p.1.re, p.2.re), (p.1.im, p.2.im)), ⟨hp, trivial⟩, rfl⟩,
      fun ⟨p', hp', hp⟩ => hp ▸ hp'.1⟩
  have h2 : IsPreconnected {p : ℂ × ℂ | (p.1.re, p.2.re) ∈ D} := by
    rw [h1]
    refine (hDc.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
    have h3 {f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
        Continuous fun p => (⟨f p, g p⟩ : ℂ) := equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
    exact (h3 (by fun_prop) (by fun_prop)).prodMk (h3 (by fun_prop) (by fun_prop))
  have := Subtype.preconnectedSpace h2
  rw [← hf.range_eq]
  exact isPreconnected_range hf.isLocalHomeomorph.continuous

/-- **Parts of the tubes in other pieces** have torus covers. -/
theorem hasTorusCover_image_strandTube {W : Piece (Fin 2 → ℤˣ) pairTwist} {l : F.piece m → W}
    {U : Set (F.piece m)} (hl : Piece.IsPartOn l U) (hU : F.strandTube m a β D ⊆ U) {d : ℝ × ℝ}
    (hd : d ∈ D) (hDd : StarConvex ℝ d D) : HasTorusCover pairTwist (l '' F.strandTube m a β D) := by
  obtain ⟨f, T, hf⟩ := exists_isTorusCover_strandTube (m := m) h hr hβ hD hDr
  have h1 : StarConvex ℝ ((d.1 : ℂ), (d.2 : ℂ)) {p : ℂ × ℂ | (p.1.re, p.2.re) ∈ D} :=
    StarConvex.linear_preimage (reCLM.prodMap reCLM).toLinearMap (x := ((d.1 : ℂ), (d.2 : ℂ))) hDd
  have := h1.contractibleSpace ⟨((d.1 : ℂ), (d.2 : ℂ)), hd⟩
  exact ⟨_, _, inferInstance, l ∘ f, T, _, hf.comp_isPartOn hl hU,
    closure_range_eq_top isUnitPair_pairTwist.anticommute, isUnitPair_pairTwist.anticommute⟩

end Cover

theorem mem_strandTube_univ {x : F.piece m} : x ∈ F.strandTube m a β D ↔
    (ringLog (F.base m x), Real.log ‖F (F.base m x)‖) ∈ D ∧ x ∈ F.strandTube m a β univ := by
  simp [strandTube]

/-- A point is near one strand only. -/
theorem notMem_strandTube_neg (hβ : β ≠ 0) {D' : Set (ℝ × ℝ)} {x : F.piece m}
    (hx : x ∈ F.strandTube m a β D) : x ∉ F.strandTube m a (-β) D' := fun hx' => by
  have h1 := hx.2.symm.trans hx'.2
  rw [strandRoot, strandRoot, neg_mul, neg_mul, self_eq_neg] at h1
  exact mul_ne_zero (mul_ne_zero hβ (exp_ne_zero _)) (exp_ne_zero _) h1

section Near

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r) {x y : F.piece m}
include h hr

/-- Every point near the slits is near one of the strands. -/
theorem mem_or_mem_strandTube (hβ : β ^ 2 = -a 0) (hx : F.base m x ∈ F.nearPart r R₀) :
    x ∈ F.strandTube m a β univ ∨ x ∈ F.strandTube m a (-β) univ := by
  have hy := hx.2.1
  have h1 : a (ringLog (F.base m x)) ≠ 0 := h.coeff_ne_zero _
  have h2 : 1 - F (F.base m x) / a (ringLog (F.base m x)) ≠ 0 := fun h2 => by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq h1] at h2
    exact (lt_norm_coeff hr hy.le).not_gt (h2 ▸ hx.2.2.2)
  have h3 : (F.base m x).2 ^ 2 = (strandRoot a β (ringLog (F.base m x)) *
      exp (log (1 - F (F.base m x) / a (ringLog (F.base m x))) / 2)) ^ 2 := by
    rw [mul_pow, strandRoot_sq hβ (h.coeff_ne_zero 0) h1, ← exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, exp_log h2, mul_sub, mul_one, neg_mul, mul_div_cancel₀ _ h1,
      h.new_eq hx.1.1.1 (hy.trans (hr.lt.trans h.length_lt)) (hx.2.2.1.trans h.radius_lt)]
    ring
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h3).imp (fun h4 => ⟨trivial, h4⟩) fun h4 => ⟨trivial, ?_⟩
  rw [h4, strandRoot, strandRoot, neg_mul, neg_mul]

/-- The points stay near the same strand if they are moved away from it. -/
theorem mem_strandTube_push (hy : F.base m y = F.push r R₀ R a 1 (F.base m x)) :
    y ∈ F.strandTube m a β univ ↔ x ∈ F.strandTube m a β univ := by
  have h1 := (push_mem h hr 1 (base_mem x)).2
  have h2 : ringLog (F.base m y) = ringLog (F.base m x) := by
    rw [hy]
    rfl
  simp only [strandTube, mem_univ, true_and, Set.mem_ofPred_eq, h2]
  rw [hy, h1]
  show (F.base m x).2 * exp (_ / 2) = _ ↔ _
  rw [sub_div, exp_sub, ← mul_div_assoc, div_eq_iff (exp_ne_zero _)]
  constructor
  · intro h3
    exact mul_right_cancel₀ (exp_ne_zero _) (h3.trans (mul_right_comm _ _ _))
  · intro h3
    rw [h3]
    exact mul_right_comm _ _ _

/-- The half turn exchanges the strands. -/
theorem turn_mem_strandTube_neg {T : F.piece m → F.piece m}
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) (hx : x ∈ F.slitPart m r R₀) :
    T x ∈ F.strandTube m a (-β) D ↔ x ∈ F.strandTube m a β D := by
  obtain ⟨-, h1, -, h2⟩ := h.turn_turn hr hT hx
  have h3 : (F.base m (T x)).2 = -(F.base m x).2 := by rw [(hT x hx).1]
  simp only [strandTube, Set.mem_ofPred_eq, h1, h2, h3, strandRoot, neg_mul, neg_inj]

end Near

end RingHole

/-- A box which is cut along a part of its axis is star-shaped. -/
theorem starConvex_slitBox {ρ c : ℝ} {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J)
    (hcI : c ∈ I) (hcJ : c ∈ J) :
    StarConvex ℝ ((0, c) : ℝ × ℝ) {d | |d.1| < ρ ∧ d.2 ∈ I ∧ (d.1 ≠ 0 ∨ d.2 ∈ J)} := by
  rintro d ⟨h1, h2, h3⟩ s t hs ht hst
  have h4 : t ≤ 1 := by linarith
  refine ⟨?_, hI hcI h2 hs ht hst, ?_⟩
  · show |s * 0 + t * d.1| < ρ
    rw [mul_zero, zero_add, abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) h4).trans_lt h1
  · rcases h3 with h3 | h3
    · rcases ht.eq_or_lt with rfl | ht
      · rw [add_zero] at hst
        subst hst
        exact .inr (by simpa using hcJ)
      · refine .inl ?_
        show s * 0 + t * d.1 ≠ 0
        rw [mul_zero, zero_add]
        exact mul_ne_zero ht.ne' h3
    · exact .inr (hJ hcJ h3 hs ht hst)

namespace SlitFilling

variable {F F₀ : RingHole} {m : ℕ} (S : SlitFilling F F₀ m)

/-- **The covering with slits** consists of the covering for `F`, moved off the slits, and of tubes
around the two strands. -/
theorem exists_isTubeCover : ∃ L O, IsTubeCover (S.left ∘ S.push) L O := by
  have h := S.isHalfBraid
  have hr := S.isSlitRadius
  have hr0 := hr.pos
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β ^ 2 = -S.coeff 0 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hβ0 : β ≠ 0 := fun h0 => h.coeff_ne_zero 0 (by simpa [h0] using hβ.symm)
  let γ (b : Bool) : ℂ := bif b then β else -β
  have hγ (b : Bool) : γ b ^ 2 = -S.coeff 0 := by cases b <;> simp [γ, hβ]
  have hγ0 (b : Bool) : γ b ≠ 0 := by cases b <;> simp [γ, hβ0]
  have hγn (b : Bool) : γ (!b) = -γ b := by cases b <;> simp [γ]
  let D : Set (ℝ × ℝ) := {d | |d.1| < 2 * S.r ∧ d.2 ∈ Iio (Real.log (3 * S.r)) ∧
    (d.1 ≠ 0 ∨ d.2 ∈ Ioi (Real.log S.r))}
  let D' : Set (ℝ × ℝ) := {d | |d.1| < 2 * S.r ∧ d.2 ∈ Iio (Real.log (2 * S.r)) ∧
    (d.1 ≠ 0 ∨ d.2 ∈ Iio (Real.log S.r))}
  let T (b : Bool) (D : Set (ℝ × ℝ)) : Set (F.piece m) := F.strandTube m S.coeff (γ b) D
  have hab : IsOpen {d : ℝ × ℝ | |d.1| < 2 * S.r} := isOpen_lt continuous_fst.abs continuous_const
  have hne : IsOpen {d : ℝ × ℝ | d.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hD : IsOpen D := hab.inter ((isOpen_Iio.preimage continuous_snd).inter
    (hne.union (isOpen_Ioi.preimage continuous_snd)))
  have hD' : IsOpen D' := hab.inter ((isOpen_Iio.preimage continuous_snd).inter
    (hne.union (isOpen_Iio.preimage continuous_snd)))
  have hl1 : Real.log S.r < Real.log (2 * S.r) := Real.log_lt_log hr0 (by linarith)
  have hl2 : Real.log (2 * S.r) < Real.log (3 * S.r) := Real.log_lt_log (by linarith) (by linarith)
  have hl3 : Real.log S.r - 1 < Real.log S.r := sub_one_lt _
  have hDr : D ⊆ Ioo (-(2 * S.r)) (2 * S.r) ×ˢ Iio (Real.log (3 * S.r)) :=
    fun d hd => ⟨abs_lt.1 hd.1, hd.2.1⟩
  have hDr' : D' ⊆ Ioo (-(2 * S.r)) (2 * S.r) ×ˢ Iio (Real.log (3 * S.r)) :=
    fun d hd => ⟨abs_lt.1 hd.1, hd.2.1.trans hl2⟩
  have hn (x : F.piece m) : 0 < ‖F (F.base m x)‖ := norm_pos_iff.2 (RingHole.base_mem x).2
  have hnear {b : Bool} {x : F.piece m} {D₁ : Set (ℝ × ℝ)}
      (hD₁ : D₁ ⊆ Ioo (-(2 * S.r)) (2 * S.r) ×ˢ Iio (Real.log (3 * S.r))) (hx : x ∈ T b D₁) :
      F.base m x ∈ F.nearPart S.r S.R₀ := by
    obtain ⟨p, hp, hpx⟩ := RingHole.exists_strandCoord_eq hx
    exact hpx ▸ (RingHole.apply_strandCoord h hr (hγ b) hD₁ hp).1
  -- the tubes lie in the two copies
  have hL (b : Bool) : T b D ⊆ {x | -F.slit m S.r S.sign S.R₀ S.R x ∈ slitPlane} := fun x hx =>
    (h.neg_slit_mem_iff hr).2 fun h1 => hx.1.2.2.elim (fun h2 => h2 h1.1) fun h2 =>
      h1.2.2.not_gt ((Real.log_lt_log_iff hr0 (hn x)).1 h2)
  have hO (b : Bool) : T b D' ⊆ {x | x ∈ F.slitPart m S.r S.R₀ ∧
      F.slit m S.r S.sign S.R₀ S.R x ∈ slitPlane} := fun x hx => by
    have h1 := hnear hDr' hx
    have h2 := (Real.log_lt_log_iff (hn x) (by linarith)).1 hx.1.2.1
    refine ⟨⟨h1.2.1, h1.2.2.1, h2⟩, ?_⟩
    rw [h.slit_eq h1.2.2.1.le, mem_slitPlane_iff]
    refine hx.1.2.2.symm.imp (fun h3 => sub_pos.2 ((Real.log_lt_log_iff (hn x) hr0).1 h3))
      fun h3 => neg_ne_zero.2 (mul_ne_zero ?_ h3)
    rcases h.sign_eq with h4 | h4 <;> simp [h4]
  have hmem {x : F.piece m} (hx : F.base m x ∈ F.nearPart S.r S.R₀) : ∃ b, x ∈ T b univ :=
    (RingHole.mem_or_mem_strandTube h hr hβ hx).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hmemD {b : Bool} {x : F.piece m} (hx : F.base m x ∈ F.nearPart S.r S.R₀)
      (hx' : -F.slit m S.r S.sign S.R₀ S.R x ∈ slitPlane) (hb : x ∈ T b univ) : x ∈ T b D := by
    refine RingHole.mem_strandTube_univ.2 ⟨⟨hx.2.1, Real.log_lt_log (hn x) hx.2.2.2, ?_⟩, hb⟩
    by_contra! h1
    exact (h.neg_slit_mem_iff hr).1 hx' ⟨h1.1, hx.2.2.1,
      not_lt.1 fun h2 => h1.2 (Real.log_lt_log hr0 h2)⟩
  have hT {b b' : Bool} {D₁ D₂ : Set (ℝ × ℝ)} {x : F.piece m} (h1 : x ∈ T b D₁) (h2 : x ∈ T b' D₂) :
      b = b' := by
    by_contra hb
    obtain rfl : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
    refine RingHole.notMem_strandTube_neg (hγ0 b) h1 (D' := D₂) ?_
    rw [← hγn]
    exact h2
  refine ⟨fun b => S.left '' T b D, fun b => S.right '' T b D', fun b => ?_, fun b => ?_, ?_, ?_,
    fun b => ?_, fun b b' => ?_, fun {x b} => ?_, fun z => ?_⟩
  · exact RingHole.hasTorusCover_image_strandTube h hr (hγ b) hD hDr S.isSlitSum.isPartOn_left (hL b)
      (d := (0, Real.log (2 * S.r))) ⟨by simpa using hr0, hl2, .inr hl1⟩
      (starConvex_slitBox (convex_Iio _) (convex_Ioi _) hl2 hl1)
  · exact RingHole.hasTorusCover_image_strandTube h hr (hγ b) hD' hDr' S.isSlitSum.isPartOn_right
      (hO b) (d := (0, Real.log S.r - 1)) ⟨by simpa using hr0, hl3.trans hl1, .inr hl3⟩
      (starConvex_slitBox (convex_Iio _) (convex_Iio _) (hl3.trans hl1) hl3)
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [S.isSlitSum.isPartOn_left.injOn (hL _ hy) (hL _ hx) hxy] at hy
    exact Bool.noConfusion (hT hx hy)
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [S.isSlitSum.isPartOn_right.injOn (hO _ hy) (hO _ hx) hxy] at hy
    exact Bool.noConfusion (hT hx hy)
  · -- the points which are moved to a tube are those of the tube
    have h1 : (S.left ∘ S.push) ⁻¹' (S.left '' T b D) =
        T b (Ioo (-(2 * S.r)) (2 * S.r) ×ˢ Iio (Real.log (3 * S.r))) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have h1 := S.isSlitSum.isPartOn_left.injOn (hL _ hy) (S.push_mem x).1 hxy
        rw [h1] at hy
        have h2 : F.base m x ∈ F.nearPart S.r S.R₀ := by
          by_contra h2
          have h3 := hnear hDr hy
          rw [S.base_push, RingHole.push_eq_of_pushed_eq ((RingHole.eventually_pushed_eq h hr
            (RingHole.base_mem x) h2).self_of_nhds 1)] at h3
          exact h2 h3
        exact RingHole.mem_strandTube_univ.2 ⟨⟨abs_lt.1 h2.2.1, Real.log_lt_log (hn x) h2.2.2.2⟩,
          (RingHole.mem_strandTube_push h hr (S.base_push x)).1 (RingHole.mem_strandTube_univ.1 hy).2⟩
      · intro hx
        refine ⟨S.push x, hmemD ?_ (S.push_mem x).1 ((RingHole.mem_strandTube_push h hr
          (S.base_push x)).2 (RingHole.mem_strandTube_univ.1 hx).2), rfl⟩
        rw [S.base_push]
        exact (RingHole.push_of_mem h hr 1 (hnear subset_rfl hx)).1
    rw [h1]
    exact RingHole.isPreconnected_strandTube h hr (hγ b) (isOpen_Ioo.prod isOpen_Iio) subset_rfl
      (isPreconnected_Ioo.prod isPreconnected_Iio)
  · -- above the slits the copies are glued by the identity, below them by the half turn
    have him {x : F.piece m} (hx : x ∈ F.slitPart m S.r S.R₀) :
        (F.slit m S.r S.sign S.R₀ S.R x).im = -(S.sign * ringLog (F.base m x)) := by
      rw [h.slit_eq hx.2.1.le]
    have hT' {x : F.piece m} (hx : x ∈ F.slitPart m S.r S.R₀) {D₁ : Set (ℝ × ℝ)} (hb : x ∈ T b D₁) :
        S.turn x ∈ T (!b) D₁ := by
      show _ ∈ F.strandTube m S.coeff (γ (!b)) D₁
      rw [hγn]
      exact (RingHole.turn_mem_strandTube_neg h hr S.isTurnOn hx).2 hb
    let σ : ℝ := if b' = b then -S.sign else S.sign
    let E := (Ioo (-(2 * S.r)) (2 * S.r) ∩ {y | 0 < σ * y}) ×ˢ Iio (Real.log (2 * S.r))
    have hE {x : F.piece m} (hx : x ∈ T b E) : x ∈ T b D ∧ x ∈ T b D' := by
      have h1 := abs_lt.2 hx.1.1.1
      have h2 : ringLog (F.base m x) ≠ 0 := fun h2 => by
        have h3 : 0 < σ * ringLog (F.base m x) := hx.1.1.2
        simp [h2] at h3
      exact ⟨⟨⟨h1, hx.1.2.trans hl2, .inl h2⟩, hx.2⟩, ⟨h1, hx.1.2, .inl h2⟩, hx.2⟩
    have h1 : S.left '' T b D ∩ S.right '' T b' D' = S.left '' T b E := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
        obtain ⟨h1, h2⟩ := S.isSlitSum.of_eq (hL _ hx) (hO _ hy).1 (hO _ hy).2 hxy.symm
        refine ⟨x, ⟨⟨⟨abs_lt.1 h1.1, ?_⟩, Real.log_lt_log (hn x) h1.2.2⟩, hx.2⟩, rfl⟩
        show 0 < σ * ringLog (F.base m x)
        rcases h2.lt_or_gt with h3 | h3
        · obtain ⟨h4, h5⟩ := h.slit_turn hr S.isTurnOn h1
          obtain rfl := S.isSlitSum.isPartOn_right.injOn (hO _ hy) ⟨h4, .inr (h5 ▸ h2)⟩
            (hxy.trans (S.isSlitSum.eq_of_im_neg h1 h3))
          rw [him h1] at h3
          simpa [σ, hT hy (hT' h1 hx)] using h3
        · obtain rfl := S.isSlitSum.isPartOn_right.injOn (hO _ hy) ⟨h1, .inr h2⟩
            (hxy.trans (S.isSlitSum.eq_of_im_pos h1 h3))
          rw [him h1] at h3
          simpa [σ, hT hy hx] using h3
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := hE hx
        have h3 := (hO _ h2).1
        have h4 : 0 < σ * ringLog (F.base m x) := hx.1.1.2
        refine ⟨⟨x, h1, rfl⟩, ?_⟩
        by_cases h5 : b' = b
        · subst h5
          exact ⟨x, h2, (S.isSlitSum.eq_of_im_pos h3 (by simpa [him h3, σ] using h4)).symm⟩
        · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp at h5 ⊢
          exact ⟨S.turn x, hT' h3 h2,
            (S.isSlitSum.eq_of_im_neg h3 (by simpa [him h3, σ] using h4)).symm⟩
    rw [h1]
    refine (RingHole.isPreconnected_strandTube h hr (hγ b) ((isOpen_Ioo.inter (isOpen_lt
      continuous_const (continuous_const_mul σ))).prod isOpen_Iio) (prod_mono inter_subset_left
        (Iio_subset_Iio hl2.le)) (((convex_Ioo _ _).inter (convex_halfSpace_gt
          (IsLinearMap.isLinearMap_smul σ) 0)).isPreconnected.prod isPreconnected_Iio)).image _
      (S.isSlitSum.isPartOn_left.contMDiffOn.continuousOn.mono fun x hx => hL b (hE hx).1)
  · rintro ⟨y, hy, hxy⟩
    have h1 := S.isSlitSum.of_eq (S.push_mem x).1 (hO _ hy).1 (hO _ hy).2 hxy.symm
    have h2 : F.base m (S.push x) ∈ F.nearPart S.r S.R₀ :=
      ⟨RingHole.base_mem _, h1.1.1, h1.1.2.1, h1.1.2.2.trans (by linarith)⟩
    obtain ⟨b', hb'⟩ := hmem h2
    exact ⟨b', _, hmemD h2 (S.push_mem x).1 hb', rfl⟩
  · rcases S.isSlitSum.exists_eq z with ⟨x, hx, rfl⟩ | ⟨y, hy, hy', rfl⟩
    · by_cases h1 : F.base m x ∈ F.nearPart S.r S.R₀
      · obtain ⟨b, hb⟩ := hmem h1
        exact .inr ⟨b, .inl ⟨x, hmemD h1 hx hb, rfl⟩⟩
      · obtain ⟨g, hg⟩ := RingHole.base_eq_iff.1 ((S.base_push x).trans
          (RingHole.push_eq_of_pushed_eq ((RingHole.eventually_pushed_eq h hr
            (RingHole.base_mem x) h1).self_of_nhds 1)))
        exact .inl ⟨g • x, (S.isPart_new.map_smul g x).trans ((S.isSlitSum.isPartOn_left.map_smul g
          (S.push_mem x).1).symm.trans (congrArg S.left hg))⟩
    · obtain ⟨b, hb⟩ := hmem (x := y) ⟨RingHole.base_mem y, hy.1, hy.2.1, hy.2.2.trans (by linarith)⟩
      refine .inr ⟨b, .inr ⟨y, ⟨⟨hy.1, Real.log_lt_log (hn y) hy.2.2, ?_⟩, hb.2⟩, rfl⟩⟩
      rw [h.slit_eq hy.2.1.le, mem_slitPlane_iff] at hy'
      exact hy'.symm.imp (fun h2 (h3 : ringLog (F.base m y) = 0) => h2 (by simp [h3])) fun h2 =>
        Real.log_lt_log (hn y) (sub_pos.1 h2)

end SlitFilling

end FurtherProofs.PropertyP
