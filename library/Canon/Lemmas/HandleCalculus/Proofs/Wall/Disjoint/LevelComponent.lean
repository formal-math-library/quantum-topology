/-
The component of a level which joins two circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelTube
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Small
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Topology.CircleDegree

/-!
# The level between two circles

A map to the circle is the angle near a first circle and a power of it near a second, and the
surgery along the second is simply connected.  The component of a regular level through the point
of the first circle then meets the second one: otherwise a collapse of its collar would give a map
of the surgered manifold to the circle of degree one on a closed curve.

## Main results

* `HandleCalculus.Wall.exists_levelChart`: a ball in the level.
* `HandleCalculus.Wall.IsExchange.exists_connectedLevel`: the component.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A slice of a circle tube is an injective immersion. -/
theorem IsCircleTube.slice {W : ClosedFour} {V : CircleModel → W.carrier} (hV : IsCircleTube W V)
    {r : ℝ} (hr : 0 < r) (θ : Circle) :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (fun a : R3 => V (squash r a, θ)) ∧
      (∀ a, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (fun a : R3 => V (squash r a, θ)) a)) ∧
      Injective fun a : R3 => V (squash r a, θ) := by
  have hs := isLocalDiffeomorph_squash (E := R3) hr
  have hm : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 1)) ∞ fun a : R3 => ((squash r a, θ) : CircleModel) :=
    hs.contMDiff.prodMk contMDiff_const
  refine ⟨hV.isLocalDiffeomorph.contMDiff.comp hm, fun a => ?_,
    fun a b h => injective_squash hr (Prod.ext_iff.1 (hV.injective h)).1⟩
  have h1 : HasMFDerivAt (𝓡 3) ((𝓡 3).prod (𝓡 1)) (fun a : R3 => ((squash r a, θ) : CircleModel)) a
      ((mfderiv (𝓡 3) (𝓡 3) (squash r) a).prod 0) :=
    ((hs a).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      (hasMFDerivAt_const θ a)
  have hV' := hV.isLocalDiffeomorph (squash r a, θ)
  rw [show (fun a : R3 => V (squash r a, θ)) = V ∘ fun a : R3 => ((squash r a, θ) : CircleModel)
      from rfl,
    mfderiv_comp a (hV'.contMDiffAt.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp)),
    h1.mfderiv]
  intro u v huv
  have := (hV'.mfderivToContinuousLinearEquiv (by simp)).injective huv
  exact ((hs a).mfderivToContinuousLinearEquiv (by simp)).injective (Prod.ext_iff.1 this).1

/-- A slice of a ball of the collared level: an injective immersion of space into the level is a
chart of it. -/
theorem exists_levelChart {W : ClosedFour} {f : W.carrier → Circle} {θ₀ : Circle} {δ : ℝ}
    (hδ : 0 < δ) {L N : BordismB.ClosedOrientedManifold 3} {c : ℝ × L.carrier → W.carrier}
    {b : ℝ × N.carrier → W.carrier} {j : N.carrier → L.carrier}
    (hc : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p)
    (hinj : InjOn c {p | |p.1| < δ}) (hj : IsOpenEmbedding j)
    (hjd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) {x₀ : L.carrier}
    (hjr : range j = connectedComponent x₀) (hb : ∀ t y, b (t, y) = c (t, j y))
    (hlev : ∀ w t, |t| < δ → f w = θ₀ * Circle.exp t → ∃ x, c (t, x) = w)
    {P : R3 → W.carrier} (hP : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ P)
    (hPd : ∀ a, Injective (mfderiv (𝓡 3) (𝓡∂ 4) P a)) (hPi : Injective P)
    (hPf : ∀ a, f (P a) = θ₀) {y₀ : N.carrier} (h0 : b (0, y₀) = P 0) :
    ∃ i : R3 → N.carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Injective i ∧
      i 0 = y₀ ∧ ∀ a, b (0, i a) = P a := by
  have hδ' : |(0 : ℝ)| < δ := by rwa [abs_zero]
  choose x hx using fun a => hlev (P a) 0 hδ' (by rw [hPf, Circle.exp_zero, mul_one])
  have hxl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ x := fun a =>
    isLocalDiffeomorphAt_of_collar hδ hc hinj (Eventually.of_forall fun a => ⟨hP a, hx a⟩) (hPd a)
  have hx0 : x 0 = j y₀ := congrArg Prod.snd (hinj (show |((0 : ℝ), x 0).1| < δ from hδ')
    (show |((0 : ℝ), j y₀).1| < δ from hδ') ((hx 0).trans (h0.symm.trans (hb 0 y₀))))
  have hmem : ∀ a, x a ∈ range j := fun a => by
    have hcomp : connectedComponent x₀ = connectedComponent (x 0) :=
      connectedComponent_eq (by rw [hx0, ← hjr]; exact mem_range_self _)
    rw [hjr, hcomp]
    exact (isPreconnected_range hxl.contMDiff.continuous).subset_connectedComponent
      (mem_range_self 0) (mem_range_self a)
  choose i hi using hmem
  have hbi : ∀ a, b (0, i a) = P a := fun a => by rw [hb, hi, hx]
  refine ⟨i, fun a => Manifold.isLocalDiffeomorphAt_of_comp_left hj.injective (hjd _) ?_,
    fun a a' h => hPi (by rw [← hbi a, h, hbi a']), hj.injective (by rw [hi, hx0]), hbi⟩
  rw [show j ∘ i = x from funext hi]
  exact hxl a

variable {W Z : ClosedFour} {V V' : CircleModel → W.carrier} {G : SphereModel → Z.carrier}
  {g : W.carrier → Z.carrier}

/-- The collapse of a collar cannot have degree one on a closed curve of a simply connected
manifold. -/
private theorem false_of_collapse [SimplyConnectedSpace Z.carrier]
    {N : BordismB.ClosedOrientedManifold 3} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {β : ℝ × N.carrier → Z.carrier}
    (hβ : ∀ p : ℝ × N.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ β p)
    (hinj : InjOn β {p | |p.1| < δ}) (γ : C(Circle, Z.carrier)) (θ₀ : Circle) (x : ℝ → N.carrier)
    (hx : ∀ t, |t| < δ → γ (θ₀ * Circle.exp t) = β (t, x t))
    (hang : ∀ p : ℝ × N.carrier, |p.1| < δ → ∀ t, γ (θ₀ * Circle.exp t) = β p →
      Circle.exp p.1 = Circle.exp t) : False := by
  classical
  let χ : ℝ → ℝ := fun t => Real.pi + Real.pi * max (-1) (min 1 (t / (δ / 2)))
  have hχ : Continuous χ := by fun_prop
  have hχhi : ∀ t, δ / 2 ≤ t → χ t = 2 * Real.pi := fun t ht => by
    have : 1 ≤ t / (δ / 2) := (one_le_div (by positivity)).2 ht
    simp only [χ]
    rw [min_eq_left this, max_eq_right (by norm_num)]
    ring
  have hχlo : ∀ t, t ≤ -(δ / 2) → χ t = 0 := fun t ht => by
    have : t / (δ / 2) ≤ -1 := by rw [div_le_iff₀ (by positivity)]; linarith
    simp only [χ]
    rw [min_eq_right (by linarith), max_eq_left this]
    ring
  have hχ1 : ∀ t, δ / 2 ≤ |t| → Circle.exp (χ t) = 1 := fun t ht => by
    rcases le_abs.1 ht with h | h
    · rw [hχhi t h, Circle.exp_two_pi]
    · rw [hχlo t (by linarith), Circle.exp_zero]
  let S : Set (ℝ × N.carrier) := {p | |p.1| < δ}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  let φ : Z.carrier → Circle := fun z =>
    if h : z ∈ β '' S then Circle.exp (χ h.choose.1) else 1
  have hφin : ∀ p ∈ S, φ (β p) = Circle.exp (χ p.1) := fun p hp => by
    have hm : β p ∈ β '' S := mem_image_of_mem _ hp
    simp only [φ]
    rw [dif_pos hm, hinj hm.choose_spec.1 hp hm.choose_spec.2]
  have hφout : ∀ z ∉ β '' S, φ z = 1 := fun z hz => dif_neg hz
  have hK : IsClosed (β '' (Icc (-(δ / 2)) (δ / 2) ×ˢ (univ : Set N.carrier))) := by
    refine ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun p hp => ?_).isClosed
    exact (hβ p ((abs_le.2 hp.1).trans_lt (by linarith))).contMDiffAt.continuousAt
      |>.continuousWithinAt
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ β '' (Icc (-(δ / 2)) (δ / 2) ×ˢ (univ : Set N.carrier))
    · obtain ⟨p, hp, rfl⟩ := hz
      have hp' : p ∈ S := (abs_le.2 hp.1).trans_lt (by linarith)
      have hd := hβ p hp'
      have hev : φ =ᶠ[𝓝 (β p)] fun z => Circle.exp (χ (hd.localInverse z).1) := by
        have h2 : ∀ᶠ z in 𝓝 (β p), hd.localInverse z ∈ S := by
          refine hd.localInverse_contMDiffAt.continuousAt.eventually (hS.mem_nhds ?_)
          rw [hd.localInverse_left_inv hd.localInverse_mem_target]
          exact hp'
        filter_upwards [hd.localInverse_eventuallyEq_right, h2] with z hz1 hz2
        calc φ z = φ (β (hd.localInverse z)) := congrArg φ (Eq.symm hz1)
          _ = _ := hφin _ hz2
      refine ContinuousAt.congr ?_ hev.symm
      exact ((Circle.exp.continuous.comp hχ).comp continuous_fst).continuousAt.comp
        hd.localInverse_contMDiffAt.continuousAt
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw
      by_cases hwS : w ∈ β '' S
      · obtain ⟨p, hp, rfl⟩ := hwS
        rw [hφin p hp, hχ1]
        by_contra hlt
        exact hw ⟨p, ⟨abs_le.1 (not_le.1 hlt).le, trivial⟩, rfl⟩
      · exact (hφout w hwS).symm
  have hval : ∀ t ∈ Icc (-Real.pi) Real.pi, φ (γ (θ₀ * Circle.exp t)) = Circle.exp (χ t) := by
    intro t ht
    rcases lt_or_ge |t| δ with hlt | hge
    · rw [hx t hlt]
      exact hφin (t, x t) hlt
    · rw [hχ1 t (le_trans (by linarith) hge)]
      by_cases hm : γ (θ₀ * Circle.exp t) ∈ β '' S
      · obtain ⟨p, hp, hpe⟩ := hm
        rw [← hpe, hφin p hp]
        refine hχ1 _ (le_of_not_gt fun hsmall => ?_)
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hang p hp t hpe.symm)
        have hp2 := abs_lt.1 (show |p.1| < δ from hp)
        have ht' : |t - p.1| < 2 * Real.pi := by
          have := abs_le.2 ht
          have hpi := Real.pi_gt_three
          rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hm
          rw [hm] at hsmall
          linarith
        · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
          have h2 : |t - p.1| = |(m : ℝ)| * (2 * Real.pi) := by
            rw [show t - p.1 = -((m : ℝ) * (2 * Real.pi)) by linarith, abs_neg, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
      · exact hφout _ hm
  obtain ⟨H⟩ := homotopic_of_simplyConnected γ (ContinuousMap.const Circle (γ 1))
  let F : C(Z.carrier, Circle) := ⟨φ, hφ⟩
  have hdeg : Circle.degree (F.comp γ) = 0 := by
    rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl F).comp ⟨H⟩),
      show F.comp (ContinuousMap.const Circle (γ 1)) =
        ContinuousMap.const Circle (φ (γ 1)) from rfl]
    exact Circle.degree_const _
  obtain ⟨l, hl⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hdeg
  have hI : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have : PreconnectedSpace (Icc (-Real.pi) Real.pi) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc (-Real.pi) Real.pi) := ⟨⟨_, left_mem_Icc.2 hI⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
    (F := fun t : Icc (-Real.pi) Real.pi => χ t)
    (G := fun t => l (θ₀ * Circle.exp t.1)) (by fun_prop) (by fun_prop) fun t => by
      rw [← hval t t.2]
      exact hl _
  have hlo := hm ⟨_, left_mem_Icc.2 hI⟩
  have hhi := hm ⟨_, right_mem_Icc.2 hI⟩
  have hpi : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
    refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
    push_cast
    ring
  simp only at hlo hhi
  rw [hχlo _ (by linarith [Real.pi_gt_three]), hpi] at hlo
  rw [hχhi _ (by linarith [Real.pi_gt_three])] at hhi
  linarith [Real.pi_pos]

/-- The component of the level through the first circle meets the second. -/
private theorem exists_meet [SimplyConnectedSpace Z.carrier]
    (e : IsExchange W Z V' G g) (hV : IsCircleTube W V) (hd : Disjoint (range V) (range V'))
    {f : W.carrier → Circle} {θ₀ : Circle} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {L N : BordismB.ClosedOrientedManifold 3} {c : ℝ × L.carrier → W.carrier}
    {b : ℝ × N.carrier → W.carrier} {j : N.carrier → L.carrier}
    (hc : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p)
    (hinj : InjOn c {p | |p.1| < δ}) {x₀ : L.carrier} (hx₀ : c (0, x₀) = V (0, θ₀))
    (hjr : range j = connectedComponent x₀) (hb : ∀ t y, b (t, y) = c (t, j y))
    (hlev : ∀ w t, |t| < δ → f w = θ₀ * Circle.exp t → ∃ x, c (t, x) = w)
    (hbd : ∀ p : ℝ × N.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p ∧
      f (b p) = θ₀ * Circle.exp p.1)
    (hbi : InjOn b {p | |p.1| < δ}) (hfC : ∀ θ, f (V (0, θ)) = θ) :
    ∃ y φ, b (0, y) = V' (0, φ) := by
  have hδ0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  by_contra! hno
  have hno' : ∀ y, b (0, y) ∉ circleCore V' := fun y ⟨p, hp, hpe⟩ =>
    hno y p.2 (by rw [← hpe, show p = ((0 : R3), p.2) from Prod.ext hp rfl])
  -- a thinner collar misses it
  obtain ⟨δ', hδ', hδ'δ, hmiss⟩ : ∃ δ' > 0, δ' ≤ δ ∧
      ∀ p : ℝ × N.carrier, |p.1| < δ' → b p ∉ circleCore V' := by
    let O : Set (ℝ × N.carrier) := {p | |p.1| < δ ∧ b p ∉ circleCore V'}
    have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp =>
      inter_mem ((isOpen_lt (f := fun p : ℝ × N.carrier => |p.1|) (by fun_prop)
        continuous_const).mem_nhds hp.1)
        ((hbd p hp.1).1.contMDiffAt.continuousAt.preimage_mem_nhds
          (e.circleTube.isClosed_core.isOpen_compl.mem_nhds hp.2))
    obtain ⟨U, Y, hU, -, hU0, hY, hUY⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := N.carrier)) hO
      (by rintro ⟨t, y⟩ ⟨rfl, -⟩; exact ⟨hδ0, hno' y⟩)
    obtain ⟨d, hd0, hdU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hU0 rfl))
    exact ⟨min d δ, lt_min hd0 hδ, min_le_right _ _, fun p hp =>
      (hUY (mk_mem_prod (hdU (by simpa using hp.trans_le (min_le_left _ _)))
        (hY trivial))).2⟩
  have hne : ∀ θ, V (0, θ) ∉ circleCore V' := fun θ h =>
    disjoint_left.1 hd (mem_range_self _) (image_subset_range _ _ h)
  let γ : C(Circle, Z.carrier) := ⟨fun θ => g (V (0, θ)), continuous_iff_continuousAt.2
    fun θ => ((e.isLocalDiffeomorphAt _ (hne θ)).contMDiffAt.continuousAt).comp
      (f := fun θ => V (0, θ))
      (hV.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0)).continuousAt⟩
  -- the point of the first circle stays in the component
  have hcomp : ∀ t, |t| < δ → ∃ y, b (t, y) = V (0, θ₀ * Circle.exp t) := by
    intro t ht
    choose xs hxs using fun s : Ioo (-δ) δ => hlev (V (0, θ₀ * Circle.exp s.1)) s.1
      (abs_lt.2 s.2) (hfC _)
    have hcont : Continuous xs := continuous_iff_continuousAt.2 fun s => by
      have hd := (hc (s.1, xs s) (abs_lt.2 s.2))
      have hk : Continuous fun s : Ioo (-δ) δ => V (0, θ₀ * Circle.exp s.1) :=
        hV.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
      have hli : ContinuousAt hd.localInverse ((fun s : Ioo (-δ) δ =>
          V (0, θ₀ * Circle.exp s.1)) s) := by
        show ContinuousAt hd.localInverse (V (0, θ₀ * Circle.exp s.1))
        rw [← hxs s]
        exact hd.localInverse_contMDiffAt.continuousAt
      refine ContinuousAt.congr (f := fun s' : Ioo (-δ) δ =>
        (hd.localInverse (V (0, θ₀ * Circle.exp s'.1))).2) ?_ ?_
      · exact continuous_snd.continuousAt.comp
          (ContinuousAt.comp (f := fun s : Ioo (-δ) δ => V (0, θ₀ * Circle.exp s.1)) hli
            hk.continuousAt)
      · have hr' := hd.localInverse_eventuallyEq_right
        rw [hxs s] at hr'
        have h1 := hk.continuousAt.eventually hr'
        have hcont : ContinuousAt (fun s' : Ioo (-δ) δ =>
            (hd.localInverse (V (0, θ₀ * Circle.exp s'.1))).1) s :=
          continuous_fst.continuousAt.comp
            (ContinuousAt.comp (f := fun s : Ioo (-δ) δ => V (0, θ₀ * Circle.exp s.1)) hli
              hk.continuousAt)
        have h2 : ∀ᶠ s' : Ioo (-δ) δ in 𝓝 s,
            |(hd.localInverse (V (0, θ₀ * Circle.exp s'.1))).1| < δ := by
          refine hcont.eventually ((isOpen_lt continuous_abs continuous_const).mem_nhds ?_)
          show |(hd.localInverse (V (0, θ₀ * Circle.exp s.1))).1| < δ
          rw [← hxs s, hd.localInverse_left_inv hd.localInverse_mem_target]
          exact abs_lt.2 s.2
        filter_upwards [h1, h2] with s' hs1 hs2
        exact congrArg Prod.snd (hinj hs2 (show |(s'.1, xs s').1| < δ from abs_lt.2 s'.2)
          (hs1.trans (hxs s').symm))
    have h0 : xs ⟨0, abs_lt.1 hδ0⟩ = x₀ := congrArg Prod.snd (hinj
      (show |((0 : ℝ), xs _).1| < δ from hδ0) (show |((0 : ℝ), x₀).1| < δ from hδ0)
      ((hxs ⟨0, abs_lt.1 hδ0⟩).trans
        (by rw [hx₀]; show V (0, θ₀ * Circle.exp 0) = _; rw [Circle.exp_zero, mul_one])))
    have : PreconnectedSpace (Ioo (-δ) δ) := Subtype.preconnectedSpace isPreconnected_Ioo
    have hin : xs ⟨t, abs_lt.1 ht⟩ ∈ range j := by
      rw [hjr, ← h0]
      exact (isPreconnected_range hcont).subset_connectedComponent (mem_range_self _)
        (mem_range_self _)
    obtain ⟨y, hy⟩ := hin
    exact ⟨y, by rw [hb, hy]; exact hxs ⟨t, abs_lt.1 ht⟩⟩
  have : Nonempty N.carrier := ⟨(hcomp 0 hδ0).choose⟩
  choose! ys hys using hcomp
  refine false_of_collapse hδ' (hδ'δ.trans_lt hδ1) (β := g ∘ b) (fun p hp => ?_)
    (fun p hp q hq h => ?_) γ θ₀ ys (fun t ht => ?_) fun p hp t h => ?_
  · exact IsLocalDiffeomorphAt.comp _ _ (hbd p (hp.trans_le hδ'δ)).1
      (e.isLocalDiffeomorphAt _ (hmiss p hp))
  · exact hbi (show |p.1| < δ from lt_of_lt_of_le hp hδ'δ)
      (show |q.1| < δ from lt_of_lt_of_le hq hδ'δ) (e.injOn (hmiss p hp) (hmiss q hq) h)
  · exact congrArg g (hys t (ht.trans_le hδ'δ)).symm
  · have h' := congrArg f (e.injOn (hne _) (hmiss p hp) h)
    rw [hfC, (hbd p (hp.trans_le hδ'δ)).2] at h'
    exact (mul_left_cancel h').symm

/-- **The level between two circles**: a connected collared regular level with balls which are
slices of both tubes. -/
theorem IsExchange.exists_connectedLevel [SimplyConnectedSpace Z.carrier]
    (e : IsExchange W Z V' G g) (hV : IsCircleTube W V) (hd : Disjoint (range V) (range V'))
    {f : W.carrier → Circle} (hf : ContMDiff (𝓡∂ 4) (𝓡 1) ∞ f) {r : ℝ} (hr : 0 < r)
    (hfV : ∀ p, ‖p.1‖ ≤ r → f (V p) = p.2) {ε : ℤ}
    (hfV' : ∀ p, ‖p.1‖ ≤ r → f (V' p) = p.2 ^ ε) :
    ∃ (θ₀ φ₀ : Circle) (δ : ℝ) (N : BordismB.ClosedOrientedManifold 3)
      (b : ℝ × N.carrier → W.carrier) (i i' : R3 → N.carrier),
      0 < δ ∧ ConnectedSpace N.carrier ∧
      (∀ p : ℝ × N.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p ∧
        (Manifold.lineOrientation.prod N.orientation).PreservesAt W.orientation b p ∧
        f (b p) = θ₀ * Circle.exp p.1) ∧
      InjOn b {p | |p.1| < δ} ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i' ∧
      Injective i ∧ Injective i' ∧ Disjoint (range i) (range i') ∧
      (∀ a, b (0, i a) = V (squash r a, θ₀)) ∧ (∀ a, b (0, i' a) = V' (squash r a, φ₀)) ∧
      φ₀ ^ ε = θ₀ := by
  obtain ⟨θ₀, δ, L, c, hδ, hδ1, hc, hinj, hlev⟩ := exists_levelCollar hf
  have hfC : ∀ θ, f (V (0, θ)) = θ := fun θ => hfV (0, θ) (by simp [hr.le])
  have hfC' : ∀ θ, f (V' (0, θ)) = θ ^ ε := fun θ => hfV' (0, θ) (by simp [hr.le])
  obtain ⟨x₀, hx₀⟩ := hlev (V (0, θ₀)) 0 (by rwa [abs_zero])
    (by rw [hfC, Circle.exp_zero, mul_one])
  obtain ⟨N, b, j, hNc, hjr, hj, hjd, hb, hbd, hbi⟩ := exists_connectedCollar hc hinj x₀
  obtain ⟨y₀, hy₀⟩ : x₀ ∈ range j := hjr ▸ mem_connectedComponent
  have hδ0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  -- the level meets the second circle
  obtain ⟨y₁, φ₀, hy₁⟩ := exists_meet e hV hd hδ hδ1 (fun p hp => (hc p hp).1) hinj hx₀ hjr hb
    hlev (fun p hp => ⟨(hbd p hp).1, (hbd p hp).2.2⟩) hbi hfC
  have hφ : φ₀ ^ ε = θ₀ := by
    have h := congrArg f hy₁
    rwa [(hbd _ hδ0).2.2, hfC', Circle.exp_zero, mul_one, eq_comm] at h
  obtain ⟨hP, hPd, hPi⟩ := hV.slice hr θ₀
  obtain ⟨hP', hPd', hPi'⟩ := e.circleTube.slice hr φ₀
  have hsq : ∀ a : R3, ‖squash r a‖ ≤ r := fun a => (norm_squash_lt hr a).le
  have hfP : ∀ a : R3, f (V (squash r a, θ₀)) = θ₀ := fun a => hfV (squash r a, θ₀) (hsq a)
  have hfP' : ∀ a : R3, f (V' (squash r a, φ₀)) = θ₀ := fun a => by
    rw [hfV' (squash r a, φ₀) (hsq a)]
    exact hφ
  have h0 : b (0, y₀) = V (squash r (0 : R3), θ₀) := by rw [hb, hy₀, hx₀, squash_zero]
  have h0' : b (0, y₁) = V' (squash r (0 : R3), φ₀) := by rw [hy₁, squash_zero]
  obtain ⟨i, hi, hii, -, hbI⟩ := exists_levelChart (P := fun a : R3 => V (squash r a, θ₀))
    (y₀ := y₀) hδ (fun p hp => (hc p hp).1) hinj hj hjd hjr hb hlev hP hPd hPi hfP h0
  obtain ⟨i', hi', hii', -, hbI'⟩ := exists_levelChart (P := fun a : R3 => V' (squash r a, φ₀))
    (y₀ := y₁) hδ (fun p hp => (hc p hp).1) hinj hj hjd hjr hb hlev hP' hPd' hPi' hfP' h0'
  refine ⟨θ₀, φ₀, δ, N, b, i, i', hδ, hNc, hbd, hbi, hi, hi', hii, hii', disjoint_left.2 ?_,
    hbI, hbI', hφ⟩
  rintro _ ⟨a, rfl⟩ ⟨a', ha'⟩
  have h1 : V' (squash r a', φ₀) = V (squash r a, θ₀) := by
    rw [← hbI' a', ha', hbI a]
  exact disjoint_left.1 hd (mem_range_self _) ⟨_, h1⟩

end HandleCalculus.Wall

end
