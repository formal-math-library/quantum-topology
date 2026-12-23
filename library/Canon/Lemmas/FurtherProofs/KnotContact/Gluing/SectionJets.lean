/-
Small sections along a map are bounded, with their derivatives, by the distance of the two maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck

/-!
# The derivatives of small sections

A map near a given map `u` is a small section `v` in the bent charts along `u`.  The section and its
derivative at the scale are bounded by the distance of the two maps with their derivatives, with a
constant that is the same for all members of a family of targets.  So the section is of class
`W^{1,4}` for a weight if the map tends to `u` at the rates of the weight.

## Main results

* `KnotContact.IsRetraction.exists_norm_section_le`: the bound at one point.
* `KnotContact.IsRetraction.exists_memLp_jet`: sections of maps with given rates.
-/

open MeasureTheory Set Metric Topology Filter Bornology Asymptotics
open scoped ContDiff

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone relDist fibreScaling gradientSize)
open FloerAnalysis (HasUniformDerivBounds)
open Gluing (jetDist endWeight)
open ScaledHalfPlane (IsMarking jet area scale)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- The derivatives of the bent charts in the point are near the identity for small vectors, and
those in the vector do not shrink vectors, if the covector has size one. -/
private theorem IsRetraction.exists_fderiv_bound (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    (B : ℝ) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ T ∈ 𝒯, ∀ x : Phase, ‖x.2‖ = 1 → ‖x.1‖ ≤ B → ∀ v : Vec, ‖v‖ < ρ →
      (∀ᶠ a in 𝓝 (x, v), a.1.2 ≠ 0 ∧ (a.1 + complexFrame T.acs a.1 a.2).2 ≠ 0) ∧
      ∃ D : Phase × Vec →L[ℝ] Phase,
        HasFDerivAt (fun a : Phase × Vec => nearby N T.acs a.1 a.2) D (x, v) ∧
        (∀ X, ‖D (X, 0) - X‖ ≤ M * ‖v‖ * ‖X‖) ∧ ∀ V, ‖V‖ ≤ M * ‖D (0, V)‖ := by
  obtain ⟨ρ, hρ, M₀, hdom⟩ := hN.exists_domain h𝒯 (B + 1)
  have hb := hN.hasUniformDerivBounds_nearby h𝒯 fun T hT x hx v hv => (hdom T hT x hx v hv).1
  have ho : IsOpen (shell (1 / 3) 3 (B + 1) ×ˢ ball (0 : Vec) ρ) :=
    (isOpen_shell _ _ _).prod isOpen_ball
  obtain ⟨M₁, hM₁, hM⟩ := (hb.fderivWithin (m := 1) ho.uniqueDiffOn le_top).exists_norm_sub_le ho
  refine ⟨ρ, hρ, max |M₀| M₁, (abs_nonneg _).trans (le_max_left _ _), fun T hT x hx hxB v hv => ?_⟩
  have hxs : x ∈ shell (1 / 3) 3 (B + 1) :=
    ⟨by rw [hx]; norm_num, by rw [hx]; norm_num, by linarith⟩
  have hmem : ∀ a ∈ shell (1 / 3) 3 (B + 1) ×ˢ ball (0 : Vec) ρ,
      a.1.2 ≠ 0 ∧ (a.1 + complexFrame T.acs a.1 a.2).2 ≠ 0 := fun a ha =>
    ⟨norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 3).trans ha.1.1),
      norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans (hdom T hT _ ha.1 _ ha.2).1.1)⟩
  have hxv : (x, v) ∈ shell (1 / 3) 3 (B + 1) ×ˢ ball (0 : Vec) ρ := ⟨hxs, mem_ball_zero_iff.2 hv⟩
  have hx0 : (x, (0 : Vec)) ∈ shell (1 / 3) 3 (B + 1) ×ˢ ball (0 : Vec) ρ := ⟨hxs, mem_ball_self hρ⟩
  have hd : ∀ a ∈ shell (1 / 3) 3 (B + 1) ×ˢ ball (0 : Vec) ρ,
      HasFDerivAt (fun a : Phase × Vec => nearby N T.acs a.1 a.2)
        (fderiv ℝ (fun a : Phase × Vec => nearby N T.acs a.1 a.2) a) a := fun a ha =>
    ((contDiffAt_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT) (hmem a ha).1
      (hmem a ha).2).differentiableAt (by simp)).hasFDerivAt
  refine ⟨eventually_of_mem (ho.mem_nhds hxv) hmem, _, hd _ hxv, fun X => ?_, fun V => ?_⟩
  · have h1 : fderiv ℝ (fun a : Phase × Vec => nearby N T.acs a.1 a.2) (x, 0) (X, 0) = X := by
      have h2 := ((hd _ hx0).comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : Vec))).congr_of_eventuallyEq (f₁ := id)
          (Eventually.of_forall fun y => nearby_zero.symm)
      exact (congrArg (· X) (h2.unique (hasFDerivAt_id x)))
    have h2 : segment ℝ (x, (0 : Vec)) (x, v) ⊆ shell (1 / 3) 3 (B + 1) ×ˢ ball (0 : Vec) ρ := by
      rw [← Prod.image_mk_segment_right]
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hxs, (convex_ball (0 : Vec) ρ).segment_subset (mem_ball_self hρ)
        (mem_ball_zero_iff.2 hv) hw⟩
    have h3 := hM ⟨T, hT⟩ _ _ h2
    rw [fderivWithin_of_isOpen ho hxv, fderivWithin_of_isOpen ho hx0, Prod.mk_sub_mk, sub_self,
      sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)] at h3
    nth_rw 2 [← h1]
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg X)]
    gcongr
    exact le_max_right _ _
  · have h1 := (hd _ hxv).comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)
    have h2 := (hdom T hT x hxs v (mem_ball_zero_iff.2 hv)).2.2 V
    rw [show nearby N T.acs x = (fun a : Phase × Vec => nearby N T.acs a.1 a.2) ∘ fun w => (x, w)
      from rfl, h1.fderiv] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self M₀).trans (le_max_left _ _)

/-- **Sections and their derivatives** are bounded by the distance of the maps. -/
theorem IsRetraction.exists_norm_section_le (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (B A : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ z ∈ upperHalf, ∀ (u : ℂ → Phase) (v : ℂ → Vec) (r : ℝ),
      DifferentiableWithinAt ℝ u upperHalf z → DifferentiableWithinAt ℝ v upperHalf z →
      (u z).2 ≠ 0 → ‖(u z).1‖ ≤ B → 0 ≤ r → r * gradientSize upperHalf u z ≤ A → ‖v z‖ < ρ →
      ‖v z‖ + r * ‖fderivWithin ℝ v upperHalf z‖ ≤
        M * jetDist r u (fun w => nearby N T.acs (u w) (v w)) z := by
  obtain ⟨r₀, hr₀, K, hK, hchart⟩ := hN.exists_chart h𝒯 hL B
  obtain ⟨ρ, hρ, M, hM, hD⟩ := hN.exists_fderiv_bound h𝒯 B
  refine ⟨min r₀ ρ, lt_min hr₀ hρ, K + M * (1 + M * K * |A|),
    fun T hT z hz u v r hu hv hu0 huB hr huA hvρ => ?_⟩
  set y := fun w => nearby N T.acs (u w) (v w) with hy
  set J := jetDist r u y z with hJ
  have hS : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffOn_upperHalf z hz
  have hc : 0 < ‖(u z).2‖ := norm_pos_iff.2 hu0
  set c := ‖(u z).2‖ with hcdef
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  -- the section
  have hv1 : ‖v z‖ ≤ K * J := by
    have h1 := ((hchart T hT (u z) hu0 huB).2.1 (v z) 0 (hvρ.le.trans (min_le_left _ _))
      (by simpa using hr₀.le)).1
    rw [sub_zero, nearby_zero] at h1
    have h2 : relDist (y z) (u z) ≤ J := Gluing.relDist_le_jetDist (y := u) (u := y) hr
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  -- the maps with covectors of size one
  set u₀ := fun w => scaleFibre c⁻¹ (u w) with hu₀
  have hcu : ∀ w, scaleFibre c (u₀ w) = u w := fun w => scaleFibre_scaleFibre_inv hc.ne' _
  have hx1 : ‖(u₀ z).2‖ = 1 := by
    show ‖c⁻¹ • (u z).2‖ = 1
    rw [norm_smul, Real.norm_of_nonneg hc'.le, inv_mul_cancel₀ hc.ne']
  obtain ⟨hev, D, hDd, hD1, hD2⟩ := hD _ (h𝒯.scale_mem T hT c hc) (u₀ z) hx1 huB (v z)
    (hvρ.trans_le (min_le_right _ _))
  have hdu : HasFDerivWithinAt u₀ ((fibreScaling c⁻¹).comp (fderivWithin ℝ u upperHalf z)) upperHalf
      z := (fibreScaling c⁻¹).hasFDerivAt.comp_hasFDerivWithinAt z hu.hasFDerivWithinAt
  set du₀ := (fibreScaling c⁻¹).comp (fderivWithin ℝ u upperHalf z)
  have hyd : HasFDerivWithinAt (fun w => scaleFibre c⁻¹ (y w))
      (D.comp (du₀.prod (fderivWithin ℝ v upperHalf z))) upperHalf z := by
    have h1 : (fun w => scaleFibre c⁻¹ (y w)) =ᶠ[𝓝[upperHalf] z]
        (fun a : Phase × Vec => nearby N (T.scale c).acs a.1 a.2) ∘ fun w => (u₀ w, v w) := by
      filter_upwards [(hdu.continuousWithinAt.prodMk hv.continuousWithinAt).eventually hev]
        with w hw
      have h2 := nearby_scaleFibre hN hc hw.1 hw.2
      rw [hcu] at h2
      show scaleFibre c⁻¹ (nearby N T.acs (u w) (v w)) = nearby N (T.scale c).acs (u₀ w) (v w)
      rw [h2, Compactness.scaleFibre_inv_scaleFibre hc.ne']
    exact (hDd.comp_hasFDerivWithinAt z (hdu.prodMk hv.hasFDerivWithinAt)).congr_of_eventuallyEq h1
      (h1.self_of_nhdsWithin hz)
  have hdy : (fibreScaling c⁻¹).comp (fderivWithin ℝ y upperHalf z) =
      D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) := by
    rw [← Compactness.fderivWithin_scaleFibre hc' hS]
    exact hyd.fderivWithin hS
  have hjet := Gluing.norm_fibreScaling_le_jetDist hr (y := u) (u := y) hu0
  rw [hdy] at hjet
  have h1 : ‖fderivWithin ℝ v upperHalf z‖ ≤
      M * (‖D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) - du₀‖ + M * ‖v z‖ * ‖du₀‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h2 : D (0, fderivWithin ℝ v upperHalf z w) =
        (D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) - du₀) w - (D (du₀ w, 0) - du₀ w) := by
      have h3 : D (du₀ w, fderivWithin ℝ v upperHalf z w) =
          D (du₀ w, 0) + D (0, fderivWithin ℝ v upperHalf z w) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      show _ = D (du₀ w, fderivWithin ℝ v upperHalf z w) - du₀ w - (D (du₀ w, 0) - du₀ w)
      rw [h3]
      abel
    refine (hD2 _).trans ?_
    rw [mul_assoc, add_mul, h2]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (ContinuousLinearMap.le_opNorm _ _) ((hD1 _).trans ?_))) hM
    rw [mul_assoc (M * ‖v z‖)]
    exact mul_le_mul_of_nonneg_left (du₀.le_opNorm w) (by positivity)
  have h2 : r * ‖du₀‖ ≤ |A| := (mul_le_mul_of_nonneg_left
    (norm_fibreScaling_comp_le hc'.le _) hr).trans (huA.trans (le_abs_self A))
  have h3 : r * ‖D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) - du₀‖ ≤ J :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hjet
  have hJ0 : 0 ≤ J := Gluing.jetDist_nonneg hr
  have h4 : ‖v z‖ * (r * ‖du₀‖) ≤ K * J * |A| := mul_le_mul hv1 h2 (by positivity) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h1 hr
  have h6 : r * (M * (‖D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) - du₀‖ +
      M * ‖v z‖ * ‖du₀‖)) = M * (r * ‖D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) - du₀‖ +
        M * (‖v z‖ * (r * ‖du₀‖))) := by ring
  rw [h6] at h5
  have h7 : M * (r * ‖D.comp (du₀.prod (fderivWithin ℝ v upperHalf z)) - du₀‖ +
      M * (‖v z‖ * (r * ‖du₀‖))) ≤ M * (J + M * (K * J * |A|)) := by gcongr
  calc ‖v z‖ + r * ‖fderivWithin ℝ v upperHalf z‖ ≤ K * J + M * (J + M * (K * J * |A|)) :=
        add_le_add hv1 (h5.trans h7)
    _ = (K + M * (1 + M * K * |A|)) * J := by ring

/-- The distance with derivatives at a smaller scale is smaller. -/
private theorem jetDist_le_mul {r r' c : ℝ} {u y : ℂ → Phase} {z : ℂ} (hc : 1 ≤ c)
    (hr : r ≤ c * r') : jetDist r u y z ≤ c * jetDist r' u y z := by
  have h1 : 0 ≤ relDist (y z) (u z) :=
    add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))
  refine (add_le_add (le_mul_of_one_le_left h1 hc)
    (mul_le_mul_of_nonneg_right hr (by positivity))).trans_eq ?_
  rw [jetDist]
  ring

/-- **Sections of maps with given rates.**  If a map tends to `u` with its derivatives, at the rates
of a weight, then its small section along `u` is of class `W^{1,4}` for the weight. -/
theorem IsRetraction.exists_memLp_jet (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (δ δ' : ℝ) (u : ℂ → Phase) (v : ℂ → Vec),
      IsMarking X → IsBoundedMap L X C u → ContDiffOn ℝ ∞ v (upperHalf \ X) →
      (∀ z ∈ upperHalf \ X, ‖v z‖ < ρ) →
      (∀ a : ℝ, (a : ℂ) ∈ X → ∃ ε > δ,
        (fun z => jetDist ‖z - a‖ u (fun y => nearby N T.acs (u y) (v y)) z)
          =O[𝓝[upperHalf \ X] (a : ℂ)] fun z => ‖z - a‖ ^ ε) →
      (∃ ε > 2 * δ' - δ, (fun z => jetDist ‖z‖ u (fun y => nearby N T.acs (u y) (v y)) z)
        =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-ε)) →
      MemLp (jet X v) 4 (area X (endWeight X δ δ')) := by
  obtain ⟨ρ, hρ, M, hM⟩ := hN.exists_norm_section_le h𝒯 hL C C
  refine ⟨ρ, hρ, fun T hT X δ δ' u v hX hu hv hvρ ha htop => ?_⟩
  have key : ∀ r c : ℝ, 1 ≤ c → ∀ z ∈ upperHalf \ X, 0 ≤ r → scale X z ≤ c * r →
      ‖jet X v z‖ ≤ |M| * c * ‖jetDist r u (fun y => nearby N T.acs (u y) (v y)) z‖ := by
    intro r c hc z hz hr0 hr
    have hs := (ScaledHalfPlane.scale_pos hX.1 hz.2).le
    have hud := ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz
    have hvd := ScaledHalfPlane.contDiffWithinAt_of_sdiff hv hz
    have h1 := hM T hT z hz.1 u v (scale X z) (hud.differentiableWithinAt (by simp))
      (hvd.differentiableWithinAt (by simp)) (hu.fibre_ne_zero z hz) (hu.norm_le z hz) hs
      (hu.gradient_le z hz) (hvρ z hz)
    have h2 : ∀ w : ℂ, ‖w‖ = 1 → ‖scale X z • fderivWithin ℝ v upperHalf z w‖ ≤
        ‖v z‖ + scale X z * ‖fderivWithin ℝ v upperHalf z‖ := fun w hw => by
      rw [norm_smul, Real.norm_of_nonneg hs]
      have := (fderivWithin ℝ v upperHalf z).le_opNorm w
      rw [hw, mul_one] at this
      exact (mul_le_mul_of_nonneg_left this hs).trans (le_add_of_nonneg_left (norm_nonneg _))
    have h3 : ‖jet X v z‖ ≤ ‖v z‖ + scale X z * ‖fderivWithin ℝ v upperHalf z‖ :=
      max_le (le_add_of_nonneg_right (by positivity)) (max_le (h2 1 norm_one) (h2 _ Complex.norm_I))
    refine h3.trans (h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
      (Gluing.jetDist_nonneg hs)).trans ?_))
    rw [mul_assoc, Real.norm_of_nonneg (Gluing.jetDist_nonneg hr0)]
    exact mul_le_mul_of_nonneg_left (jetDist_le_mul hc hr) (abs_nonneg M)
  refine Gluing.memLp_endWeight hX (ScaledHalfPlane.continuousOn_jet hX hv) (fun a haX => ?_) ?_
  · obtain ⟨ε, hε, h⟩ := ha a haX
    refine ⟨ε, hε, (IsBigO.of_bound (|M| * 1) ?_).trans h⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine key _ 1 le_rfl z hz (norm_nonneg _) ?_
    rw [one_mul]
    exact ScaledHalfPlane.scale_le haX fun h => hz.2 (h ▸ haX)
  · obtain ⟨ε, hε, h⟩ := htop
    obtain ⟨a, haX⟩ := hX.1
    refine ⟨ε, hε, (IsBigO.of_bound (|M| * 2) ?_).trans h⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left (isBounded_def.1 X.finite_toSet.isBounded),
      mem_inf_of_left (tendsto_norm_cobounded_atTop.eventually_ge_atTop ‖a‖)] with z hz hzX hza
    refine key _ 2 one_le_two z ⟨hz, hzX⟩ (norm_nonneg _) ?_
    have h1 : scale X z ≤ ‖z - a‖ := ScaledHalfPlane.scale_le haX fun h => hzX (h ▸ haX)
    have h2 : ‖a‖ ≤ ‖z‖ := hza
    linarith [norm_sub_le z a]

end KnotContact
