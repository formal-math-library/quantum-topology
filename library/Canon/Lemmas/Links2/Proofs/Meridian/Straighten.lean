/-
A neighbourhood of an embedded disc straightened along the curve that crosses the disc.
-/
import Canon.Lemmas.Links2.Proofs.Meridian.Bend
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straightening along an embedded disc

Let an open part of space that contains the flat unit disc be embedded in an oriented 3-manifold,
which may have boundary, so that the disc meets a closed set `K` at most in its centre.  If near
the centre, on one side of the disc, the set `K` is a curve that leaves the disc transversally,
then the boundary of the disc is the unit circle of a copy of space that meets `K` exactly in its
vertical axis.

## Main results

* `Published2.Links.Meridian.exists_straight`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Skein RibbonGraphB

noncomputable section

namespace Published2.Links.Meridian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- An embedding of a part of space read on Euclidean space is smooth and keeps the
orientation. -/
theorem chart_coords3 {o : Manifold.Orientation I F} {β : ℝ × ℝ × ℝ → F} {N : Set (ℝ × ℝ × ℝ)}
    (hN : IsOpen N) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β N)
    (hpos : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    {x : E3} (hx : Knot.coords3 x ∈ N) :
    ContMDiffAt (𝓡 3) I ∞ (β ∘ Knot.coords3) x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (β ∘ Knot.coords3) x := by
  have h1 : ContMDiffAt (𝓡 3) I ∞ (β ∘ Knot.coords3) x :=
    (hβ.contMDiffAt (hN.mem_nhds hx)).comp x (Knot.coords3.contMDiff.contMDiffAt)
  refine ⟨h1, ?_⟩
  have hcomp : β = (β ∘ Knot.coords3) ∘ ofCoords3 :=
    funext fun q => congrArg β (coords3_ofCoords3 q).symm
  have h2 := hpos _ hx
  have h3 := preserves_ofCoords3 (Knot.coords3 x)
  rw [hcomp] at h2
  rw [← ofCoords3_coords3 x]
  exact Manifold.Orientation.PreservesAt.of_comp_right h3 h2
    (by rw [ofCoords3_coords3]; exact h1.mdifferentiableAt (by simp))
    (ofCoords3.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))

/-- The flat unit disc is compact. -/
theorem isCompact_disc : IsCompact {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ∧ p.2.2 = 0} := by
  have hcl : IsClosed {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ∧ p.2.2 = 0} := by
    have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 = 0} := isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := 1)).subset ?_)
  rintro ⟨x, y, z⟩ ⟨h, rfl⟩
  dsimp only at h
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs, norm_zero, sup_le_iff]
  exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y]),
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x]), zero_le_one⟩

/-- **Straightening along a disc.**  The map `β` embeds an open part `N` of space that contains
the flat unit disc, and the disc meets the closed set `K` at most in its centre.  The curve `c`
leaves the centre upwards, and near the centre, on the side `κ` of the disc, the set `K` is the
part of the curve with parameters of the sign `κ`.  Then there is a positively oriented open copy
of space in the manifold that meets `K` exactly in its vertical axis, run upwards by the curve, and
whose unit circle is the boundary of the disc. -/
theorem exists_straight {o : Manifold.Orientation I F} {K : Set F} [CompleteSpace E]
    {β : ℝ × ℝ × ℝ → F} {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β N) (hinj : InjOn β N)
    (hpos : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    (hK : IsClosed K) (hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → (x, y, 0) ∈ N)
    (honly : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → β (x, y, 0) ∈ K → x = 0 ∧ y = 0)
    {c : ℝ → ℝ × ℝ × ℝ} (hc : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) (hc0 : c 0 = 0)
    (hc' : 0 < (deriv c 0).2.2) {κ : ℝ} (hκ : |κ| = 1)
    (hcK : ∀ᶠ t in 𝓝 0, 0 < κ * t → β (c t) ∈ K)
    (hside : ∀ η > 0, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < κ * p.2.2 → β p ∈ K →
      ∃ t, |t| < η ∧ p = c t) {η : ℝ} (hη : 0 < η) :
    ∃ φ : E3 → F, (∀ x, IsLocalDiffeomorphAt (𝓡 3) I ∞ φ x) ∧ Function.Injective φ ∧
      (Manifold.Orientation.euclidean 3).Preserves o φ ∧ (∀ x, φ x ∈ K ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∃ θ : ℝ → ℝ, StrictMono θ ∧ Continuous θ ∧
        ∀ z, 0 < κ * θ z ∧ |θ z| < η ∧ φ !₂[0, 0, z] = β (c (θ z))) ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → φ !₂[x, y, 0] = β (x, y, 0) := by
  -- an interval on which the curve rises
  have hsm := hc.self_of_nhds
  have hdc : ContinuousAt (fun t => (deriv c t).2.2) 0 := by
    have h : ContinuousAt (fun t => fderiv ℝ c t 1) 0 :=
      (hsm.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact h.snd.snd
  obtain ⟨η₁, hη₁, hI⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.and (hdc.eventually_mem (isOpen_Ioi.mem_nhds hc'))).and hcK)
  have hI' : ∀ t, |t| < η₁ → ContDiffAt ℝ ∞ c t ∧ 0 < (deriv c t).2.2 ∧
      (0 < κ * t → β (c t) ∈ K) := fun t ht =>
    have h := hI t (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
    ⟨h.1.1, h.1.2, h.2⟩
  have hmono : StrictMonoOn (fun t => (c t).2.2) (Ioo (-η₁) η₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => ?_) fun t ht => ?_
    · exact ((hI' t (abs_lt.2 ht)).1.continuousAt.snd.snd).continuousWithinAt
    · rw [interior_Ioo] at ht
      obtain ⟨h1, h2, -⟩ := hI' t (abs_lt.2 ht)
      have h3 := (h1.differentiableAt (by simp)).hasDerivAt
      have h4 : HasDerivAt (fun t => (c t).2.2) (deriv c t).2.2 t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h3
      rw [h4.deriv]
      exact h2
  have hinjc : ∀ {t t' : ℝ}, |t| < η₁ → |t'| < η₁ → (c t).2.2 = (c t').2.2 → t = t' :=
    fun h h' e => hmono.injOn (abs_lt.1 h) (abs_lt.1 h') e
  have hsign : ∀ {t : ℝ}, |t| < η₁ → 0 < κ * t → 0 < κ * (c t).2.2 := fun {t} h h' => by
    have h0 : (0 : ℝ) ∈ Ioo (-η₁) η₁ := ⟨by linarith, hη₁⟩
    rcases eq_or_eq_neg_of_abs_eq hκ with rfl | rfl
    · have := hmono h0 (abs_lt.1 h) (by linarith)
      simpa [hc0] using this
    · have := hmono (abs_lt.1 h) h0 (by linarith)
      simpa [hc0] using this
  -- a thin neighbourhood of the disc
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hside η₁ hη₁)
  set r := min r₁ (1 / 4)
  have hr : 0 < r := lt_min hr₁ (by norm_num)
  obtain ⟨δ, hδ, hth⟩ := isCompact_disc.exists_thickening_subset_open
    ((hβ.continuousOn.isOpen_inter_preimage hN hK.isOpen_compl).union
      (hN.inter (isOpen_ball (x := (0 : ℝ × ℝ × ℝ)) (ε := r)))) (by
      rintro ⟨x, y, z⟩ ⟨h, rfl⟩
      by_cases hm : β (x, y, 0) ∈ K
      · obtain ⟨rfl, rfl⟩ := honly x y h hm
        exact Or.inr ⟨hdisc _ _ h, mem_ball_self hr⟩
      · exact Or.inl ⟨hdisc _ _ h, hm⟩)
  obtain ⟨ε₁, hε₁, hsmall⟩ := Metric.eventually_nhds_iff_ball.1
    (hsm.continuousAt.eventually_mem (ball_mem_nhds (c 0) (lt_min (half_pos hδ)
      (by norm_num : (0 : ℝ) < 1 / 20))))
  set ε := min ε₁ (min η η₁)
  have hε : 0 < ε := lt_min hε₁ (lt_min hη hη₁)
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hεη₁ : ε ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hct : ∀ {t : ℝ}, |t| < ε → ‖c t‖ < δ / 2 ∧ ‖c t‖ < 1 / 20 := fun {t} ht => by
    have h := hsmall t (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ht.trans_le (min_le_left _ _))
    rw [hc0, mem_ball_zero_iff] at h
    exact lt_min_iff.1 h
  obtain ⟨b, hbs, hbp, hbi, hbbox, hbaxis, ⟨ζ, hζm, hζc, hζ⟩, hbcirc⟩ :=
    exists_squeeze (ρ := 1 + δ / 4) (by linarith) hε
  have hlev : ∀ x, |rise κ ε (b x)| < ε := fun x => abs_rise_lt hκ (hbbox x).2
  have hthick : ∀ x, Knot.coords3 (bend c κ ε (b x)) ∈ thickening δ
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ∧ p.2.2 = 0} := fun x => by
    set ρ := 1 + δ / 4 with hρ
    have hρ0 : 0 < ρ := by linarith
    obtain ⟨hxy, -⟩ := hbbox x
    rw [mem_thickening_iff]
    refine ⟨(b x 0 / ρ, b x 1 / ρ, 0), ⟨?_, rfl⟩, ?_⟩
    · dsimp only
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      exact hxy.le
    · have hco : ∀ a : ℝ, a ^ 2 ≤ ρ ^ 2 → |a - a / ρ| ≤ δ / 4 := fun a ha => by
        have h1 : |a| ≤ ρ := abs_le_of_sq_le_sq ha hρ0.le
        have h2 : a - a / ρ = a * (δ / 4 / ρ) := by
          field_simp
          rw [hρ]
          ring
        rw [h2, abs_mul, abs_of_pos (by positivity : 0 < δ / 4 / ρ), mul_div_assoc',
          div_le_iff₀ hρ0]
        nlinarith
      rw [dist_eq_norm, coords3_bend, add_sub_assoc]
      refine (norm_add_le _ _).trans_lt ?_
      have h3 : ‖((b x 0, b x 1, 0) : ℝ × ℝ × ℝ) - (b x 0 / ρ, b x 1 / ρ, 0)‖ ≤ δ / 4 := by
        simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, Real.norm_eq_abs, abs_zero, sup_le_iff]
        exact ⟨hco _ (by nlinarith [sq_nonneg (b x 1)]), hco _ (by nlinarith [sq_nonneg (b x 0)]),
          by linarith⟩
      linarith [(hct (hlev x)).1]
  have hmemN : ∀ x, Knot.coords3 (bend c κ ε (b x)) ∈ N := fun x => by
    rcases hth (hthick x) with h | h
    exacts [h.1, h.1]
  -- the copy of space
  set φ : E3 → F := (β ∘ Knot.coords3) ∘ bend c κ ε ∘ b with hφ
  have hφa : ∀ x, φ x = β (c (rise κ ε (b x)) + (b x 0, b x 1, 0)) := fun x =>
    congrArg β (coords3_bend c κ ε (b x))
  have hbat : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (bend c κ ε) (b x) := fun x =>
    (contDiffAt_bend (hI' _ ((hlev x).trans_le hεη₁)).1).contMDiffAt
  have hbpos : ∀ x, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (bend c κ ε) (b x) := fun x => by
    obtain ⟨h1, h2, -⟩ := hI' _ ((hlev x).trans_le hεη₁)
    refine preservesAt_of_det ?_
    rw [det_fderiv_bend (h1.differentiableAt (by simp))]
    exact mul_pos h2 (by linarith [bump_le_one (b x)])
  have hch := fun x => chart_coords3 hN hβ hpos (hmemN x)
  have hφs : ∀ x, ContMDiffAt (𝓡 3) I ∞ φ x := fun x =>
    (hch x).1.comp x ((hbat x).comp x (hbs x))
  have hφp : (Manifold.Orientation.euclidean 3).Preserves o φ := fun x =>
    (hch x).2.comp (g := β ∘ Knot.coords3) (f := bend c κ ε ∘ b)
      ((hbpos x).comp (g := bend c κ ε) (f := b) (hbp x) ((hbat x).mdifferentiableAt (by simp))
        ((hbs x).mdifferentiableAt (by simp))) ((hch x).1.mdifferentiableAt (by simp))
      (((hbat x).comp x (hbs x)).mdifferentiableAt (by simp))
  have haxis : ∀ {x}, b x 0 = 0 → b x 1 = 0 → 0 < κ * rise κ ε (b x) := fun {x} h0 h1 =>
    rise_pos hκ (hbbox x).2 (by rw [h0, h1]; norm_num)
  refine ⟨φ, fun x => ?_, fun x y h => ?_, hφp, fun x => ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun z => rise κ ε (b !₂[0, 0, z]), fun z z' h => ?_, ?_, fun z => ?_⟩, fun x y h => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3)) (.of_forall hφs) ?_
    obtain ⟨A, hA, -⟩ := hφp x
    rw [show ⇑(mfderiv (𝓡 3) I φ x) = ⇑A from funext fun w => (hA w).symm]
    exact A.bijective
  · have h1 := hinj (hmemN x) (hmemN y) h
    rw [coords3_bend, coords3_bend] at h1
    have h2 : rise κ ε (b x) = rise κ ε (b y) :=
      hinjc ((hlev x).trans_le hεη₁) ((hlev y).trans_le hεη₁)
        (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1)
    rw [h2] at h1
    have h3 := add_left_cancel h1
    exact hbi (eq_of_rise_eq (congrArg Prod.fst h3) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h3) h2)
  · rw [← hbaxis x]
    rcases hth (hthick x) with h' | ⟨-, h'⟩
    · exact absurd h h'.2
    rw [coords3_bend, mem_ball_zero_iff] at h'
    rw [hφa] at h
    set t := rise κ ε (b x) with ht
    obtain ⟨-, hct'⟩ := hct (hlev x)
    have h4 : ‖((b x 0, b x 1, 0) : ℝ × ℝ × ℝ)‖ < 3 / 10 := by
      have h5 := norm_sub_le (c t + (b x 0, b x 1, 0)) (c t)
      rw [add_sub_cancel_left] at h5
      linarith [min_le_right r₁ (1 / 4)]
    simp only [Prod.norm_mk, Real.norm_eq_abs, abs_zero, sup_lt_iff] at h4
    have h6 : 0 < κ * t := rise_pos hκ (hbbox x).2 (by
      nlinarith [sq_abs (b x 0), sq_abs (b x 1), abs_nonneg (b x 0), abs_nonneg (b x 1), h4.1,
        h4.2.1])
    have htη : |t| < η₁ := (hlev x).trans_le hεη₁
    obtain ⟨t', ht', hp⟩ := hball _ (mem_ball_zero_iff.2 (h'.trans_le (min_le_left _ _)))
      (by simpa using hsign htη h6) h
    have h7 : t = t' := hinjc htη ht' (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp)
    rw [← h7] at hp
    have h8 := add_eq_left.1 hp
    exact ⟨congrArg Prod.fst h8, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h8⟩
  · obtain ⟨h0, h1⟩ := (hbaxis x).2 h
    rw [hφa, h0, h1, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, add_zero]
    exact (hI' _ ((hlev x).trans_le hεη₁)).2.2 (haxis h0 h1)
  · have hl : ∀ z, rise κ ε (b !₂[0, 0, z]) = ζ z * (1 - 1 / 2) + κ * ε * 1 / 2 := fun z => by
      rw [hζ, rise, show bump !₂[0, 0, ζ z] = 1 from
        Real.smoothTransition.one_of_one_le (by norm_num)]
      simp
    dsimp only
    rw [hl, hl]
    linarith [hζm h]
  · exact (contDiff_rise κ ε).continuous.comp
      ((continuous_iff_continuousAt.2 fun x => (hbs x).continuousAt).comp (by fun_prop))
  · have h0 : b !₂[0, 0, z] 0 = 0 := by rw [hζ]; simp
    have h1 : b !₂[0, 0, z] 1 = 0 := by rw [hζ]; simp
    refine ⟨haxis h0 h1, (hlev _).trans_le hεη, ?_⟩
    rw [hφa, h0, h1, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, add_zero]
  · have hb0 : bump !₂[x, y, 0] = 0 := Real.smoothTransition.zero_of_nonpos (by simp [h])
    have hl0 : rise κ ε !₂[x, y, 0] = 0 := by rw [rise, hb0]; simp
    rw [hφa, hbcirc x y h, hl0, hc0]
    simp

end Published2.Links.Meridian

end
