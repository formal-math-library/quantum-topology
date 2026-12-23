/-
A circle-valued map on the complement of a link which is the angle of a tube near every component.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SolidAngleDecay
import Canon.Lemmas.Knot.SolidAngleSmooth
import Canon.Lemmas.Knot.TubeAngleLift
import Canon.Lemmas.Knot.TubeCoordinates

/-!
# The angle of a link

Let `T` be a tube of a link `L` of `ℝ³` such that, for every component, the parallel of the tube
has linking integral zero with the whole link.  The sum `Ω` of the solid angles of the components
is then, in the solid torus of each component, twice the angle of the disc coordinate, up to the
sign of the tube, plus a real function.  Cutting this function off gives a smooth map `ψ` of the
complement of the link to `ℝ / 4π` which is twice the angle near the link and small far away.

## Main results

* `Knot.GordonLitherland.exists_linkAngle_eq_arg_add`: the shape of `Ω` in a solid torus.
* `Knot.GordonLitherland.exists_angleMap`: the map `ψ`.
-/

open scoped Manifold ContDiff Topology
open Set Filter AddCircle

namespace Knot.GordonLitherland

/-- The sum of finitely many circle-valued maps that are smooth on a set is smooth on it. -/
theorem hasSmoothLiftsOn_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    {ι : Type*} [Fintype ι] {ψ : ι → E → AddCircle p} {s : Set E}
    (h : ∀ i, HasSmoothLiftsOn (ψ i) s) : HasSmoothLiftsOn (fun x => ∑ i, ψ i x) s := by
  intro x hx
  choose U hU hxU f hf hfψ using fun i => h i x hx
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, mem_iInter.2 hxU, fun y => ∑ i, f i y,
    ContDiffOn.sum fun i _ => (hf i).mono (iInter_subset _ i), fun y hy => ?_⟩
  calc ((∑ i, f i y : ℝ) : AddCircle p)
      = QuotientAddGroup.mk' _ (∑ i, f i y) := rfl
    _ = ∑ i, ψ i y := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hfψ i y (mem_iInter.1 hy i)

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A lift of the sum of the solid angles of the components along a closed curve off the link
increases by the sum of the linking integrals. -/
theorem sub_eq_sum_linkingIntegral {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hne : ∀ i u t, L i u ≠ γ t) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ v, (φ v : AddCircle (4 * Real.pi)) = ∑ i, solidAngleAt (L i) (γ v)) :
    φ (2 * Real.pi) - φ 0 = ∑ i, linkingIntegral (L i) γ := by
  choose F hF hFΩ hF2 using fun i => exists_lift_solidAngleAt
    ((L.contDiff i).of_le (by simp)) (L.periodic i) hγ (hne i)
  have hcoe : ∀ v, ((∑ i, F i v : ℝ) : AddCircle (4 * Real.pi)) =
      (∑ i, solidAngleAt (L i) (γ v)) - ∑ i, solidAngleAt (L i) (γ 0) := fun v => by
    calc ((∑ i, F i v : ℝ) : AddCircle (4 * Real.pi))
        = QuotientAddGroup.mk' _ (∑ i, F i v) := rfl
      _ = _ := by
        rw [map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (hFΩ i v).trans (sub_eq_add_neg _ _).symm
  have key := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
    (f := φ) (g := fun v => ∑ i, F i v) hφ.continuousOn
    (continuous_finsetSum _ fun i _ => hF i).continuousOn
    (c := ∑ i, solidAngleAt (L i) (γ 0))
    (fun x _ => by rw [h, hcoe]; abel) (mem_univ (2 * Real.pi)) (mem_univ 0)
  simp only [← hF2, Finset.sum_sub_distrib]
  linarith

/-- The meridian of one component of a tube has linking integral zero with the others. -/
theorem linkingIntegral_meridian_of_ne (T : Tube L) {i j : Fin n} (hij : i ≠ j) :
    linkingIntegral (L i) (fun t => T j (0, Complex.exp (t * Complex.I))) = 0 := by
  have hC : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le (by simp)
  have hmiss : ∀ p : ℝ × ℂ, T j p ∈ (range (L i))ᶜ := by
    rintro ⟨t, w⟩ ⟨u, hu⟩
    rw [← T.core i u] at hu
    exact hij (T.injective hu).1
  let g : C(ℂ, AddCircle (4 * Real.pi)) :=
    ⟨fun w => solidAngleAt (L i) (T j (0, w)), (continuousOn_solidAngleAt hC (L.periodic i)
      ).comp_continuous ((T.continuous j).comp (continuous_const.prodMk continuous_id))
      fun w => hmiss _⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (4 * Real.pi)).existsUnique_continuousMap_lifts g 0 e₀ he₀
  rw [← sub_eq_linkingIntegral_of_coe_eq_solidAngleAt hC (L.periodic i)
    (γ := fun t => T j (0, Complex.exp (t * Complex.I)))
    (((T.contDiff_apply j).of_le (by simp)).comp (contDiff_const.prodMk
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const))))
    (fun u t h => hmiss _ ⟨u, h⟩) (φ := fun v => G (Complex.exp (v * Complex.I))) (by fun_prop)
    fun v => congrFun hG (Complex.exp (v * Complex.I))]
  simp [Complex.exp_two_pi_mul_I]

/-- **The shape of the sum of the solid angles in a solid torus.**  If the parallel of the tube
of the component `j` has linking integral zero with the whole link, then on the solid torus off
its core the sum of the solid angles is twice the angle of the disc coordinate, up to the sign of
the tube, plus a smooth real function. -/
theorem exists_linkAngle_eq_arg_add (T : Tube L) (j : Fin n)
    (hT : ∑ i, linkingIntegral (L i) (fun t => T j (t, 1)) = 0) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiffOn ℝ ∞ u (T j '' (univ ×ˢ {w : ℂ | w ≠ 0})) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ∑ i, solidAngleAt (L i) (T j (t, w)) =
        ((2 * σ * Complex.arg w + u (T j (t, w)) : ℝ) : AddCircle (4 * Real.pi)) := by
  have hTsm : ContDiff ℝ 1 (T j) := (T.contDiff_apply j).of_le (by simp)
  have hmiss : ∀ (i : Fin n) (t : ℝ) (w : ℂ), w ≠ 0 → T j (t, w) ∈ (range (L i))ᶜ := by
    rintro i t w hw ⟨u, hu⟩
    rw [← T.core i u] at hu
    exact hw (T.injective hu).2.1.symm
  set b : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => T j (p.1, Complex.exp p.2) with hb
  have hbc : Continuous b :=
    (T.continuous j).comp (continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd))
  have hbo : IsOpenMap b := (T.isOpenMap j).comp (IsOpenMap.id.prodMap Complex.isOpenMap_exp)
  let g : C(ℝ × ℂ, AddCircle (4 * Real.pi)) :=
    ⟨fun p => ∑ i, solidAngleAt (L i) (b p), continuous_finsetSum _ fun i _ =>
      (continuousOn_solidAngleAt ((L.contDiff i).of_le (by simp)) (L.periodic i)).comp_continuous
        hbc fun p => hmiss i p.1 _ (Complex.exp_ne_zero _)⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (4 * Real.pi)).existsUnique_continuousMap_lifts g (0, 0) e₀ he₀
  have hGΩ : ∀ p, (G p : AddCircle (4 * Real.pi)) = ∑ i, solidAngleAt (L i) (b p) :=
    fun p => congrFun hG p
  have hper1 : ∀ (t : ℝ) (ζ : ℂ), G (t + 2 * Real.pi, ζ) = G (t, ζ) := by
    intro t ζ
    have h1 := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun p : ℝ × ℂ => G (p.1 + 2 * Real.pi, p.2)) (g := G)
      (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun p _ => by
        rw [hGΩ, hGΩ]
        simp only [hb]
        rw [T.periodic j, sub_self])
      (mem_univ (t, ζ)) (mem_univ (0, 0))
    have h2 := sub_eq_sum_linkingIntegral (L := L)
      (γ := fun t => T j (t, 1)) (hTsm.comp (contDiff_id.prodMk contDiff_const))
      (fun i u t h => hmiss i t 1 one_ne_zero ⟨u, h⟩)
      (φ := fun v => G (v, 0)) (by fun_prop)
      (fun v => by rw [hGΩ]; simp only [hb, Complex.exp_zero])
    simp only [zero_add] at h1 h2
    linarith
  set s : ℝ := Real.sign (T.coreFrameDet j) with hs
  have hper2 : ∀ (t : ℝ) (ζ : ℂ),
      G (t, ζ + 2 * Real.pi * Complex.I) = G (t, ζ) + 4 * Real.pi * s := by
    intro t ζ
    have h1 := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun p : ℝ × ℂ => G (p.1, p.2 + 2 * Real.pi * Complex.I)) (g := G)
      (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun p _ => by
        rw [hGΩ, hGΩ]
        simp only [hb]
        rw [Complex.exp_periodic, sub_self])
      (mem_univ (t, ζ)) (mem_univ (0, 0))
    have h2 := sub_eq_sum_linkingIntegral (L := L)
      (γ := T.meridian j 0) (contMDiff_iff_contDiff.1 ((T.meridian j).contMDiff 0) |>.of_le
        (by simp))
      (fun i u t h => hmiss i 0 _ (Complex.exp_ne_zero _) ⟨u, h⟩)
      (φ := fun v => G (0, v * Complex.I)) (by fun_prop)
      (fun v => by rw [hGΩ]; rfl)
    have h3 : ∑ i, linkingIntegral (L i) (T.meridian j 0) = 4 * Real.pi * s := by
      rw [← T.linkingIntegral_meridian j]
      exact Finset.sum_eq_single j
        (fun i _ hi => linkingIntegral_meridian_of_ne T hi) (fun h => absurd (Finset.mem_univ _) h)
    rw [h3] at h2
    simp only [zero_add, Complex.ofReal_zero, zero_mul] at h1 h2
    have h4 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h4] at h2
    linarith
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (σ : ℝ) = s := by
    rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero j) with h | h
    · exact ⟨-1, Or.inr rfl, by rw [hs, h]; simp⟩
    · exact ⟨1, Or.inl rfl, by rw [hs, h]; simp⟩
  set H : ℝ × ℂ → ℝ := fun p => G p - 2 * σ * p.2.im with hH
  have hHc : Continuous H := by fun_prop
  have hH1 : ∀ ζ : ℂ, Function.Periodic (fun t : ℝ => H (t, ζ)) (2 * Real.pi) := fun ζ t => by
    simp only [hH]
    rw [hper1]
  have hH2 : ∀ t : ℝ, Function.Periodic (fun ζ : ℂ => H (t, ζ)) (2 * Real.pi * Complex.I) :=
    fun t ζ => by
      have him : (ζ + 2 * Real.pi * Complex.I).im = ζ.im + 2 * Real.pi := by simp
      simp only [hH]
      rw [hper2, hσs, him]
      ring
  have hfac : ∀ p q, b p = b q → H p = H q := by
    rintro ⟨t, ζ⟩ ⟨t', ζ'⟩ h
    obtain ⟨-, hexp, k, hk⟩ := T.apply_eq_iff.1 h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have e1 : H (t' + k * (2 * Real.pi), ζ) = H (t', ζ) := (hH1 ζ).int_mul k t'
    have e2 : H (t', ζ' + m * (2 * Real.pi * Complex.I)) = H (t', ζ') := (hH2 t').int_mul m ζ'
    have hm' : ζ = ζ' + m * (2 * Real.pi * Complex.I) := hm
    have hk' : t = t' + k * (2 * Real.pi) := by
      have : t - t' = k * (2 * Real.pi) := hk
      linarith
    rw [hk', e1, hm', e2]
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := Function.extend b H 0 with hu
  have hub : ∀ p, u (b p) = H p := fun p =>
    Function.FactorsThrough.extend_apply (fun p q h => hfac p q h) 0 p
  have hlog : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → T j (t, w) = b (t, Complex.log w) := fun t w hw => by
    simp only [hb]
    rw [Complex.exp_log hw]
  have huc : ContinuousOn u (T j '' (univ ×ˢ {w : ℂ | w ≠ 0})) := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [hlog t w hw]
    refine ContinuousAt.continuousWithinAt ?_
    refine Tendsto.mono_left ?_ (hbo.nhds_le (t, Complex.log w))
    rw [tendsto_map'_iff, hub]
    exact (hHc.tendsto _).congr fun p => (hub p).symm
  have huΩ : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ∑ i, solidAngleAt (L i) (T j (t, w)) =
      ((2 * σ * Complex.arg w + u (T j (t, w)) : ℝ) : AddCircle (4 * Real.pi)) := fun t w hw => by
    rw [hlog t w hw, hub, ← hGΩ]
    simp only [hH, Complex.log_im]
    congr 1
    ring
  refine ⟨σ, hσ, u, ?_, huΩ⟩
  have hP : IsOpen (T j '' (univ ×ˢ {w : ℂ | w ≠ 0})) := T.isOpen_image_prod j isOpen_ne
  have hΩ : HasSmoothLiftsOn (fun x => ∑ i, solidAngleAt (L i) x)
      (T j '' (univ ×ˢ {w : ℂ | w ≠ 0})) :=
    hasSmoothLiftsOn_sum fun i => (hasSmoothLiftsOn_solidAngleAt (L.contDiff i)
      (L.periodic i)).mono (by rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩; exact hmiss i t w hw)
  rintro _ ⟨⟨t₀, w₀⟩, ⟨-, hw₀⟩, rfl⟩
  have hx₀ : T j (t₀, w₀) ∈ T j '' (univ ×ˢ {w : ℂ | w ≠ 0}) :=
    ⟨(t₀, w₀), ⟨mem_univ _, hw₀⟩, rfl⟩
  obtain ⟨U₁, hU₁, hx₁, f, hf, hfψ⟩ := hΩ _ hx₀
  obtain ⟨U₂, α, hU₂, hx₂, hU₂P, hα, hαarg, -, -⟩ := T.exists_contDiffOn_arg_discCoordE j t₀ hw₀
  have hg : ContDiffAt ℝ ∞ (fun x => f x - 2 * σ * α x) (T j (t₀, w₀)) :=
    (hf.contDiffAt (hU₁.mem_nhds hx₁)).sub
      (contDiffAt_const.mul (hα.contDiffAt (hU₂.mem_nhds hx₂)))
  have hu₀ : ContinuousAt u (T j (t₀, w₀)) := huc.continuousAt (hP.mem_nhds hx₀)
  have hcoe : ∀ᶠ y in 𝓝 (T j (t₀, w₀)),
      ((f y - 2 * σ * α y : ℝ) : AddCircle (4 * Real.pi)) = (u y : ℝ) := by
    filter_upwards [hU₁.mem_nhds hx₁, hU₂.mem_nhds hx₂] with y hy₁ hy₂
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hU₂P hy₂
    obtain ⟨k, hk⟩ := hαarg _ hy₂
    rw [T.discCoordE_apply] at hk
    simp only at hfψ
    rw [AddCircle.coe_sub, hfψ _ hy₁, huΩ t w hw, Tube.coe_two_mul_int_mul_eq hk σ,
      AddCircle.coe_add, add_sub_cancel_left]
  have hconst := eventually_sub_eq_of_coe_eq (p := 4 * Real.pi) hg.continuousAt hu₀ hcoe
  refine ((hg.sub (contDiffAt_const (c := f (T j (t₀, w₀)) - 2 * σ * α (T j (t₀, w₀)) -
    u (T j (t₀, w₀))))).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hconst] with y hy
  linarith

/-- **The angle of a link.**  If every parallel of a tube has linking integral zero with the whole
link, some smooth map of the complement of the link to `ℝ / 4π` is, up to sign, twice the angle
of the tube at radius at most one and the class of a number of modulus less than one far away. -/
theorem exists_angleMap (T : Tube L)
    (hT : ∀ j, ∑ i, linkingIntegral (L i) (fun t => T j (t, 1)) = 0) :
    ∃ (σ : Fin n → ℤ) (ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)),
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ HasSmoothLiftsOn ψ L.carrierᶜ ∧
      (∀ (j : Fin n) (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
        ψ (T j (t, w)) = ((2 * σ j * Complex.arg w : ℝ) : AddCircle (4 * Real.pi))) ∧
      ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
        ∃ s : ℝ, |s| < 1 ∧ (s : AddCircle (4 * Real.pi)) = ψ x := by
  classical
  choose σ hσ u hu hΩu using fun j => exists_linkAngle_eq_arg_add T j (hT j)
  set C : Fin n → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun j => T j '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)) with hC
  have hCc : ∀ j, IsClosed (C j) := fun j =>
    (T.isCompact_image_prod j (isCompact_closedBall _ _)).isClosed
  set b : ℂ → ℝ := fun w => Real.smoothTransition ((9 - 4 * ‖w‖ ^ 2) / 5) with hb
  have hbs : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 5)
  set χ : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ := fun j x =>
    if x ∈ C j then b (T.discCoordE j x) * u j x else 0 with hχ
  have hχin : ∀ j, ∀ (t : ℝ) (w : ℂ), χ j (T j (t, w)) = b w * u j (T j (t, w)) := by
    intro j t w
    by_cases hx : T j (t, w) ∈ C j
    · simp only [hχ, if_pos hx, T.discCoordE_apply]
    · have hw : 3 / 2 < ‖w‖ := by
        by_contra hle
        exact hx ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, rfl⟩
      simp only [hχ, if_neg hx, hb]
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]
  have hχsm : ∀ j, ∀ x ∉ L.carrier, ContDiffAt ℝ ∞ (χ j) x := by
    intro j x hx
    by_cases hxC : x ∈ C j
    · obtain ⟨⟨t, w⟩, -, rfl⟩ := hxC
      have hw : w ≠ 0 := by
        rintro rfl
        exact hx (by rw [T.core]; exact L.apply_mem_carrier j t)
      have hP : IsOpen (T j '' (univ ×ˢ {w : ℂ | w ≠ 0})) := T.isOpen_image_prod j isOpen_ne
      have hmem : T j (t, w) ∈ T j '' (univ ×ˢ {w : ℂ | w ≠ 0}) := ⟨(t, w), ⟨mem_univ _, hw⟩, rfl⟩
      refine (((hbs.contDiffAt).comp _ (((T.contDiffOn_discCoordE j).contDiffAt
        ((T.isOpen_range j).mem_nhds (mem_range_self _))))).mul
        ((hu j).contDiffAt (hP.mem_nhds hmem))).congr_of_eventuallyEq ?_
      filter_upwards [hP.mem_nhds hmem] with y hy
      obtain ⟨⟨t', w'⟩, -, rfl⟩ := hy
      simp [hχin j t' w']
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(hCc j).isOpen_compl.mem_nhds hxC] with y hy
      simp only [hχ, if_neg hy]
  set Ω : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) :=
    fun x => ∑ i, solidAngleAt (L i) x with hΩ
  have hΩs : HasSmoothLiftsOn Ω L.carrierᶜ := hasSmoothLiftsOn_sum fun i =>
    (hasSmoothLiftsOn_solidAngleAt (L.contDiff i) (L.periodic i)).mono
      (compl_subset_compl.2 (by
        rintro _ ⟨t, rfl⟩
        exact L.apply_mem_carrier i t))
  have hKc : IsClosed L.carrier := L.isClosed_carrier
  refine ⟨σ, fun x => Ω x - ((∑ j, χ j x : ℝ) : AddCircle (4 * Real.pi)), hσ, fun x hx => ?_,
    fun j t w hw hw1 => ?_, ?_⟩
  · obtain ⟨U₀, hU₀, hxU₀, f₀, hf₀, hfψ₀⟩ := hΩs x hx
    refine ⟨U₀ ∩ L.carrierᶜ, hU₀.inter hKc.isOpen_compl, ⟨hxU₀, hx⟩,
      fun y => f₀ y - ∑ j, χ j y, ?_, fun y hy => by
        simp only [AddCircle.coe_sub, hfψ₀ y hy.1]⟩
    exact (hf₀.mono inter_subset_left).sub (ContDiffOn.sum fun j _ y hy =>
      (hχsm j y hy.2).contDiffWithinAt)
  · have hsum : ∑ i, χ i (T j (t, w)) = u j (T j (t, w)) := by
      rw [Finset.sum_eq_single j (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h),
        hχin, hb]
      · simp only
        rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w]), one_mul]
      · refine if_neg fun h => hi ?_
        obtain ⟨⟨t', w'⟩, -, h'⟩ := h
        exact (T.injective h').1
    simp only [hΩ, hsum, hΩu j t w hw, AddCircle.coe_add, add_sub_cancel_right]
  · choose R hR using fun i => exists_forall_solidAngleAt_eq_coe_of_le_norm
      ((L.contDiff i).of_le (by simp)) (L.periodic i)
      (show (0 : ℝ) < 1 / (n + 1) by positivity)
    obtain ⟨R₁, hR₁⟩ := (isCompact_iUnion fun j => T.isCompact_image_prod j
      (isCompact_closedBall (0 : ℂ) (3 / 2))).isBounded.subset_closedBall 0
    obtain ⟨R₀, hR₀⟩ := (Set.finite_range R).bddAbove
    refine ⟨max R₀ (R₁ + 1), fun x hx => ?_⟩
    choose s hs hsx using fun i => hR i x ((hR₀ (mem_range_self i)).trans
      ((le_max_left _ _).trans hx))
    have hout : ∀ j, χ j x = 0 := fun j => if_neg fun h => by
      have := hR₁ (mem_iUnion.2 ⟨j, h⟩)
      rw [mem_closedBall_zero_iff] at this
      linarith [(le_max_right R₀ (R₁ + 1)).trans hx]
    refine ⟨∑ i, s i, ?_, ?_⟩
    · calc |∑ i, s i| ≤ ∑ i, |s i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, 1 / ((n : ℝ) + 1) := Finset.sum_le_sum fun i _ => (hs i).le
        _ < 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div, div_lt_one (by positivity)]
          linarith
    · simp only [hout, Finset.sum_const_zero, AddCircle.coe_zero, sub_zero, hΩ]
      calc ((∑ i, s i : ℝ) : AddCircle (4 * Real.pi))
          = QuotientAddGroup.mk' _ (∑ i, s i) := rfl
        _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => hsx i

end Knot.GordonLitherland
