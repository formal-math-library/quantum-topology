/-
Rates of convergence at the ends of holomorphic curves.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Homogeneous
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.LiftedDistance
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch

/-!
# Rates at the ends

How fast curves for one target tend to translates of one map, at a real point or at infinity.  The
rates of a target are those of the targets with which it agrees for small and for large covectors;
those of a target pulled back by a diffeomorphism of space are those of the target itself.  For a
cylindrical structure the cylinders over chords decide about all homogeneous maps, because those
that are limits of curves are such cylinders.

## Main definitions

* `KnotContact.Gluing.endPart`, `KnotContact.Gluing.endFilter`: the ends of the half plane at the
  real points and at infinity.
* `KnotContact.Gluing.IsRate T L R W δ`: curves for `T` tend to `W` with the exponent `δ`.

## Main results

* `KnotContact.Gluing.IsRate.of_isHomogeneous`, `KnotContact.Gluing.IsRate.of_ends`,
  `KnotContact.Gluing.IsRate.pullBack`.
-/

open Set Filter Topology Metric Bornology Asymptotics
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.Gluing

open Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R κ δ : ℝ} {T : Target} {W : ℂ → Phase}
  {e : Option ℝ} {r : ℝ}

/-! ### The ends of the half plane -/

/-- The part of radius `r` of an end: about a real point without this point, or about infinity. -/
def endPart : Option ℝ → ℝ → Set ℂ
  | some a, r => ball (a : ℂ) r \ {(a : ℂ)}
  | none, r => (closedBall 0 r)ᶜ

/-- The neighbourhoods of an end in the half plane. -/
def endFilter : Option ℝ → Filter ℂ
  | some a => 𝓝[upperHalf \ {(a : ℂ)}] a
  | none => cobounded ℂ ⊓ 𝓟 upperHalf

/-- The point of an end, zero for infinity. -/
def endPoint (e : Option ℝ) : ℝ :=
  e.getD 0

/-- An exponent at a real point as one at infinity. -/
def endExponent (e : Option ℝ) (δ : ℝ) : ℝ :=
  e.elim (-δ) fun _ => δ

theorem isOpen_endPart : IsOpen (endPart e r) := by
  obtain _ | a := e
  · exact isClosed_closedBall.isOpen_compl
  · exact isOpen_ball.sdiff isClosed_singleton

/-- The parts of an end are its neighbourhoods. -/
theorem exists_endPart {p : ℂ → Prop} (hp : ∀ᶠ z in endFilter e, p z) (hr : 0 < r) :
    ∃ r' > 0, endPart e r' ⊆ endPart e r ∧ ∀ z ∈ endPart e r', z ∈ upperHalf → p z := by
  obtain _ | a := e
  · rw [endFilter, eventually_inf_principal] at hp
    obtain ⟨s, -, hs⟩ := (hasBasis_cobounded_norm.eventually_iff).1 hp
    refine ⟨max r s, hr.trans_le (le_max_left r s), fun z hz h => hz ?_, fun z hz hz' => hs ?_ hz'⟩
    · exact closedBall_subset_closedBall (le_max_left r s) h
    · have h1 : max r s < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
      exact ((le_max_right r s).trans_lt h1).le
  · obtain ⟨s, hs, h⟩ := Metric.mem_nhdsWithin_iff.1 hp
    refine ⟨min r s, lt_min hr hs, fun z hz => ⟨ball_subset_ball (min_le_left r s) hz.1, hz.2⟩,
      fun z hz hz' => h ⟨ball_subset_ball (min_le_right r s) hz.1, hz', hz.2⟩⟩

theorem eventually_mem_endPart (hr : 0 < r) :
    ∀ᶠ z in endFilter e, z ∈ endPart e r ∧ z ∈ upperHalf ∧ z - endPoint e ≠ 0 := by
  obtain _ | a := e
  · rw [endFilter, eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop r] with z hz hz'
    exact ⟨fun h => hz.not_ge (mem_closedBall_zero_iff.1 h), hz', by
      simpa [endPoint] using norm_pos_iff.1 (hr.trans hz)⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)]
      with z hz hz' using ⟨⟨hz', hz.2⟩, hz.1, sub_ne_zero.2 hz.2⟩

/-- At an end the distances from its point tend to zero or to infinity. -/
theorem tendsto_norm_sub (e : Option ℝ) :
    (∀ δ, endExponent e δ = δ) ∧ Tendsto (fun z : ℂ => ‖z - endPoint e‖) (endFilter e) (𝓝[>] 0) ∨
      (∀ δ, endExponent e δ = -δ) ∧
        Tendsto (fun z : ℂ => ‖z - endPoint e‖) (endFilter e) atTop := by
  obtain _ | a := e
  · refine .inr ⟨fun _ => rfl, ?_⟩
    simpa [endPoint, endFilter] using
      (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left inf_le_left
  · refine .inl ⟨fun _ => rfl, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
    · exact (tendsto_norm_sub_self (a : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.2 (sub_ne_zero.2 hz.2)

/-- Half annuli of any shape lie in a part of an end. -/
theorem exists_annulus (e : Option ℝ) (hr : 0 < r) (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ z : ℂ, M⁻¹ < ‖z‖ → ‖z‖ < M → endPoint e + t * z ∈ endPart e r := by
  rcases le_or_gt M 0 with hM | hM
  · exact ⟨1, one_pos, fun z _ h => absurd (norm_nonneg z) (h.trans_le hM).not_ge⟩
  have hn (t : ℝ) (ht : 0 < t) (z : ℂ) : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg ht.le]
  obtain _ | a := e
  · refine ⟨r * M, mul_pos hr hM, fun z hz _ h => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 h
    rw [endPoint, Option.getD_none, Complex.ofReal_zero, zero_add, hn _ (mul_pos hr hM)] at h1
    rw [inv_lt_iff_one_lt_mul₀ hM] at hz
    nlinarith
  · refine ⟨r / M, div_pos hr hM, fun z hz hz' => ⟨?_, fun h => ?_⟩⟩
    · rw [mem_ball_iff_norm, endPoint, Option.getD_some, add_sub_cancel_left, hn _ (div_pos hr hM),
        div_mul_eq_mul_div, div_lt_iff₀ hM]
      exact mul_lt_mul_of_pos_left hz' hr
    · have h1 : ((r / M : ℝ) : ℂ) * z = 0 := by simpa [endPoint] using h
      have h2 := hn _ (div_pos hr hM) z
      rw [h1, norm_zero] at h2
      exact absurd h2 (mul_pos (div_pos hr hM) ((inv_pos.2 hM).trans hz)).ne

/-! ### Rates for one map -/

/-- Curves for `T` that tend to translates of `W` at an end do so with the exponent `δ`, and their
derivatives too. -/
def IsRate (T : Target) (L : Set Phase) (R : ℝ) (W : ℂ → Phase) (δ : ℝ) : Prop :=
  ∀ (e : Option ℝ) (u : ℂ → Phase) (r s : ℝ), 0 < r → 0 < s →
    IsBoundedCurve T L R upperHalf (endPart e r) u →
    Tendsto (fun z => relDist (u z) (scaleFibre s (W (z - endPoint e)))) (endFilter e) (𝓝 0) →
    (fun z => jetDist ‖z - endPoint e‖ (fun y => scaleFibre s (W (y - endPoint e))) u z)
      =O[endFilter e] fun z => ‖z - endPoint e‖ ^ endExponent e δ

theorem hasRate_iff {𝒯 : Set Target} {ι : Type*} {V : Cylinders ι} :
    HasRate 𝒯 L R V δ ↔ ∀ T ∈ 𝒯, ∀ i, IsRate T L R (V.map i) δ := by
  refine ⟨fun h T hT i e u r s hr hs => ?_, fun h T hT i u r s hr hs =>
    ⟨fun a => h T hT i (some a) u r s hr hs, ?_⟩⟩
  · obtain _ | a := e
    · simpa [endPoint] using! (h T hT i u r s hr hs).2
    · exact (h T hT i u r s hr hs).1 a
  · simpa [endPoint] using! h T hT i none u r s hr hs

/-- The powers of the distance tend to zero. -/
theorem tendsto_rpow_endExponent (hδ : 0 < δ) :
    Tendsto (fun z : ℂ => ‖z - endPoint e‖ ^ endExponent e δ) (endFilter e) (𝓝 0) := by
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := tendsto_norm_sub e
  · rw [h1]
    simpa [Real.zero_rpow hδ.ne'] using
      (tendsto_nhds_of_tendsto_nhdsWithin h2).rpow_const (.inr hδ.le)
  · rw [h1]
    exact (tendsto_rpow_neg_atTop hδ).comp h2

theorem IsRate.mono {δ' : ℝ} (h : IsRate T L R W δ) (hδ : δ' ≤ δ) : IsRate T L R W δ' :=
  fun e u r s hr hs hu ht => (h e u r s hr hs hu ht).trans <| by
    refine .of_bound 1 ?_
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := tendsto_norm_sub e
    · rw [h1, h1]
      filter_upwards [h2.eventually (Ioc_mem_nhdsGT one_pos)] with z hz
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 hδ
    · rw [h1, h1]
      filter_upwards [h2.eventually_ge_atTop 1] with z hz
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg hδ)

theorem sub_endPoint_mem {z : ℂ} (hz : z ∈ upperHalf) : z - endPoint e ∈ upperHalf := by
  simpa [upperHalf] using hz

/-- The rates of a map are those of its translates. -/
theorem IsRate.of_translate {W' : ℂ → Phase} (h : IsRate T L R W' δ) {s' : ℝ} (hs' : 0 < s')
    (hW : ∀ z ∈ upperHalf, z ≠ 0 → W z = scaleFibre s' (W' z)) : IsRate T L R W δ := by
  intro e u r s hr hs hu ht
  have h1 : ∀ z ∈ upperHalf, z - endPoint e ≠ 0 → scaleFibre s (W (z - endPoint e)) =
      scaleFibre (s * s') (W' (z - endPoint e)) := fun z hz h0 => by
    rw [hW _ (sub_endPoint_mem hz) h0, scaleFibre_scaleFibre]
  refine (h e u r (s * s') hr (mul_pos hs hs') hu (ht.congr' ?_)).congr' ?_ .rfl
  · filter_upwards [eventually_mem_endPart hr] with z hz
    rw [h1 z hz.2.1 hz.2.2]
  · filter_upwards [eventually_mem_endPart hr] with z hz
    refine jetDist_congr hz.2.1 .rfl ?_
    have h2 : ∀ᶠ y : ℂ in 𝓝 z, y - endPoint e ≠ 0 :=
      (continuous_id.sub continuous_const).continuousAt.eventually_ne hz.2.2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with y hy hy0
    exact (h1 y hy hy0).symm

/-- If the curves for a cylindrical structure have one rate at the cylinders over chords, then they
have it at all homogeneous maps. -/
theorem IsRate.of_isHomogeneous (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hT : T ∈ cylindricalTargets J) (h : ∀ i, IsRate T L R ((chordCylinders L).map i) δ)
    (hW : IsHomogeneous W κ) (hκ : κ ≠ 0) : IsRate T L R W δ := by
  intro e u r s hr hs hu ht
  have hfam := isFamily_cylindricalTargets hJ
  obtain ⟨i, s', hs', hi⟩ := hW.exists_eq_cylinder hκ hJ hL (R := R) fun M η hη => by
    obtain ⟨r', hr', hsub, hp⟩ := exists_endPart (ht.eventually_le_const hη) hr
    obtain ⟨t, ht0, htM⟩ := exists_annulus e hr' M
    have hc : 0 < (s * t ^ κ)⁻¹ := by positivity
    refine ⟨_, hfam.scale_mem T hT _ (inv_pos.2 hc), fun z => scaleFibre (s * t ^ κ)⁻¹
      (u (endPoint e + t * z)), (hu.comp_affine hfam hL hT ht0 (endPoint e) hc).mono ?_
        fun z hz => hsub (htM z hz.1 hz.2), fun z hz h1 h2 => ?_⟩
    · exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    · have hz0 : z ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at h1 h2
        exact absurd h1 (inv_pos.2 h2).not_gt
      have hz' : endPoint e + t * z ∈ upperHalf :=
        (mul_nonneg ht0.le hz).trans_eq (im_affine (endPoint e) t z).symm
      have h3 := hp _ (htM z h1 h2) hz'
      rw [add_sub_cancel_left, hW.map_mul t ht0 z hz hz0, scaleFibre_scaleFibre] at h3
      have h4 : W z = scaleFibre (s * t ^ κ)⁻¹ (scaleFibre (s * t ^ κ) (W z)) := by
        rw [scaleFibre_inv_scaleFibre (by positivity)]
      rw [h4, relDist_scaleFibre hc]
      exact h3
  exact (h i).of_translate hs' hi e u r s hr hs hu ht

/-- Near a translate of a homogeneous map the covectors have the size of a power. -/
theorem exists_eventually_norm_snd_le (hW : IsHomogeneous W κ) {u : ℂ → Phase} {s : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun z => relDist (u z) (scaleFibre s (W (z - endPoint e)))) (endFilter e)
      (𝓝 0)) :
    ∃ m > 0, ∃ M, ∀ᶠ z : ℂ in endFilter e,
      m * ‖z - endPoint e‖ ^ κ ≤ ‖(u z).2‖ ∧ ‖(u z).2‖ ≤ M * ‖z - endPoint e‖ ^ κ := by
  obtain ⟨m, hm, M, hmM⟩ := hW.exists_norm_le
  refine ⟨s * m / 2, by positivity, 2 * s * M, ?_⟩
  filter_upwards [eventually_mem_endPart one_pos, ht.eventually_le_const one_half_pos] with z hz hz'
  obtain ⟨-, h1, h2⟩ := hmM _ (sub_endPoint_mem hz.2.1) hz.2.2
  have h3 : (scaleFibre s (W (z - endPoint e))).2 ≠ 0 :=
    smul_ne_zero hs.ne' (hW.mapsTo ⟨hz.2.2, sub_endPoint_mem hz.2.1⟩)
  have h4 := norm_snd_sub_le h3 (u z)
  have h5 : ‖(scaleFibre s (W (z - endPoint e))).2‖ = s * ‖(W (z - endPoint e)).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le]
  have h6 := abs_le.1 ((abs_norm_sub_norm_le (u z).2 _).trans h4)
  rw [h5] at h6
  have h7 : relDist (u z) (scaleFibre s (W (z - endPoint e))) *
      (s * ‖(W (z - endPoint e)).2‖) ≤ 1 / 2 * (s * ‖(W (z - endPoint e)).2‖) :=
    mul_le_mul_of_nonneg_right hz' (by positivity)
  have h8 := mul_le_mul_of_nonneg_left h1 hs.le
  have h9 := mul_le_mul_of_nonneg_left h2 hs.le
  constructor
  · linarith [h6.1]
  · have : 0 ≤ s * ‖(W (z - endPoint e)).2‖ := by positivity
    linarith [h6.2]

/-- **Covectors at an end** tend to zero or to infinity. -/
theorem tendsto_norm_snd (hW : IsHomogeneous W κ) (hκ : κ ≠ 0) {u : ℂ → Phase} {s : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun z => relDist (u z) (scaleFibre s (W (z - endPoint e)))) (endFilter e)
      (𝓝 0)) :
    Tendsto (fun z => ‖(u z).2‖) (endFilter e) (𝓝 0) ∨
      Tendsto (fun z => ‖(u z).2‖) (endFilter e) atTop := by
  obtain ⟨m, hm, M, hsize⟩ := exists_eventually_norm_snd_le hW hs ht
  have hpow : Tendsto (fun z : ℂ => ‖z - endPoint e‖ ^ κ) (endFilter e) (𝓝 0) ∨
      Tendsto (fun z : ℂ => ‖z - endPoint e‖ ^ κ) (endFilter e) atTop := by
    obtain ⟨-, h1⟩ | ⟨-, h1⟩ := tendsto_norm_sub e <;> rcases hκ.lt_or_gt with h2 | h2
    · exact .inr ((tendsto_rpow_neg_nhdsGT_zero h2).comp h1)
    · refine .inl ?_
      simpa [Real.zero_rpow h2.ne'] using
        (tendsto_nhds_of_tendsto_nhdsWithin h1).rpow_const (.inr h2.le)
    · refine .inl ?_
      simpa using! (tendsto_rpow_neg_atTop (neg_pos.2 h2)).comp h1
    · exact .inr ((tendsto_rpow_atTop h2).comp h1)
  refine hpow.imp (fun h => ?_) fun h => ?_
  · exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hsize.mono fun z hz => hz.2)
      (by simpa using h.const_mul M)
  · exact tendsto_atTop_mono' _ (hsize.mono fun z hz => hz.1) (h.const_mul_atTop hm)

/-- The covectors grow towards infinity if those of the homogeneous map do. -/
theorem tendsto_norm_snd_atTop (hW : IsHomogeneous W κ) (hκ : 0 < κ) {u : ℂ → Phase} {s : ℝ}
    (hs : 0 < s) (ht : Tendsto (fun z => relDist (u z) (scaleFibre s (W z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    Tendsto (fun z => ‖(u z).2‖) (cobounded ℂ ⊓ 𝓟 upperHalf) atTop := by
  obtain ⟨m, hm, M, hsize⟩ := exists_eventually_norm_snd_le (e := none) hW hs
    (by simpa [endPoint, endFilter] using ht)
  refine tendsto_atTop_mono' _ (hsize.mono fun z hz => hz.1) (Tendsto.const_mul_atTop hm ?_)
  simpa [endPoint] using! (tendsto_rpow_atTop hκ).comp
    ((tendsto_norm_cobounded_atTop (E := ℂ)).mono_left inf_le_left)

/-- If `T` agrees with other targets for small and for large covectors, then it has their rates. -/
theorem IsRate.of_ends (hW : IsHomogeneous W κ) (hκ : κ ≠ 0)
    (h₀ : ∃ S, IsRate S L R W δ ∧
      ∃ ε > 0, ∀ x ∈ punctured, ‖x.1‖ ≤ R → ‖x.2‖ ≤ ε → T.acs x = S.acs x)
    (h₁ : ∃ S, IsRate S L R W δ ∧
      ∃ B, ∀ x ∈ punctured, ‖x.1‖ ≤ R → B ≤ ‖x.2‖ → T.acs x = S.acs x) :
    IsRate T L R W δ := by
  intro e u r s hr hs hu ht
  obtain ⟨S, hS, hST⟩ : ∃ S, IsRate S L R W δ ∧ ∀ᶠ z in endFilter e, T.acs (u z) = S.acs (u z) := by
    have hmem : ∀ᶠ z in endFilter e, u z ∈ punctured ∧ ‖(u z).1‖ ≤ R :=
      (eventually_mem_endPart hr).mono fun z hz =>
        ⟨hu.mapsTo ⟨hz.1, hz.2.1⟩, hu.norm_le z ⟨hz.1, hz.2.1⟩⟩
    rcases tendsto_norm_snd hW hκ hs ht with h | h
    · obtain ⟨S, hS, ε, hε, hST⟩ := h₀
      exact ⟨S, hS, (hmem.and (h.eventually_le_const hε)).mono fun z hz => hST _ hz.1.1 hz.1.2 hz.2⟩
    · obtain ⟨S, hS, B, hST⟩ := h₁
      exact ⟨S, hS, (hmem.and (h.eventually_ge_atTop B)).mono fun z hz => hST _ hz.1.1 hz.1.2 hz.2⟩
  obtain ⟨r', hr', hsub, hp⟩ := exists_endPart hST hr
  have hu' := hu.mono isOpen_endPart hsub
  exact hS e u r' s hr' hs ⟨{ hu'.toIsCurve with
    holomorphic := fun z hz => hp z hz.1 hz.2 ▸ hu'.holomorphic z hz }, hu'.norm_le⟩ ht

section Lift

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- The rate of a map for a target that is pulled back by a diffeomorphism of space. -/
theorem IsRate.pullBack {R' : ℝ} (h : IsRate T L R' (cotangentLift φ ∘ W) δ) (hδ : 0 < δ)
    (hR : ∀ q, ‖q‖ ≤ R → ‖φ q‖ ≤ R') (hW : IsHomogeneous W κ) (k : ℝ) :
    IsRate (T.pullBack φ k) (cotangentLift φ ⁻¹' L) R W δ := by
  intro e u r s hr hs hu ht
  have hW' := hW.cotangentLift_comp φ
  have hS : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  obtain ⟨_, -, B, hB⟩ := hW.exists_norm_le
  obtain ⟨_, -, B', hB'⟩ := hW'.exists_norm_le
  obtain ⟨C, hC, hCd⟩ := exists_relDist_cotangentLift_le φ (max R B)
  obtain ⟨A, hA⟩ := exists_norm_mul_gradientSize_le (V := cotangentLift φ ∘ W) (κ := κ)
    (hW'.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩) (fun z hz h0 => hW'.mapsTo ⟨h0, hz⟩) hW'.map_mul
  obtain ⟨ρ, hρ, M, hM⟩ := exists_jetDist_cotangentLift_le φ.symm B' A
  have hu' := isBoundedCurve_comp φ hR hS hu
  have ht' : Tendsto (fun z => relDist ((cotangentLift φ ∘ u) z)
      (scaleFibre s ((cotangentLift φ ∘ W) (z - endPoint e)))) (endFilter e) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => relDist_nonneg _ _) ?_ (by simpa using ht.const_mul C)
    filter_upwards [eventually_mem_endPart hr] with z hz
    rw [Function.comp_apply, Function.comp_apply, ← cotangentLift_scaleFibre]
    exact hCd _ _ ((hu.norm_le z ⟨hz.1, hz.2.1⟩).trans (le_max_left _ _))
      ((hB _ (sub_endPoint_mem hz.2.1) hz.2.2).1.trans (le_max_right _ _))
  have h1 := h e _ r s hr hs hu' ht'
  refine IsBigO.trans (.of_bound M ?_) h1
  filter_upwards [eventually_mem_endPart hr,
    (h1.trans_tendsto (tendsto_rpow_endExponent hδ)).eventually_le_const hρ] with z hz hz'
  have hm : MapsTo (fun y : ℂ => y - endPoint e) ({(endPoint e : ℂ)}ᶜ ∩ upperHalf)
      ({0}ᶜ ∩ upperHalf) := fun y hy => ⟨sub_ne_zero.2 hy.1, sub_endPoint_mem hy.2⟩
  have hz0 : z ∈ ({(endPoint e : ℂ)}ᶜ ∩ upperHalf : Set ℂ) := ⟨sub_ne_zero.1 hz.2.2, hz.2.1⟩
  have hW0 := hW'.contDiffOn.comp (g := cotangentLift φ ∘ W) (f := fun y : ℂ => y - endPoint e)
    (by fun_prop) hm
  have hd : DifferentiableWithinAt ℝ (fun y => (cotangentLift φ ∘ W) (y - endPoint e))
      upperHalf z := by
    have h2 := hW0.differentiableOn (by simp) z hz0
    rw [inter_comm] at h2
    exact (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hz0.1)).1 h2
  have hg : gradientSize upperHalf (fun y => scaleFibre s ((cotangentLift φ ∘ W) (y - endPoint e)))
      z = gradientSize upperHalf (cotangentLift φ ∘ W) (z - endPoint e) := by
    refine (gradientSize_scale hS hs hz.2.1).trans ((gradientSize_comp hW'.contDiffOn
      isOpen_compl_singleton hS isOpen_compl_singleton (by fun_prop) hm hz0).trans ?_)
    simp
  have key := hM ‖z - endPoint e‖ (fun y => scaleFibre s ((cotangentLift φ ∘ W) (y - endPoint e)))
    (cotangentLift φ ∘ u) z (norm_nonneg _) hz.2.1 (smul_ne_zero hs.ne' (hW'.mapsTo (hm hz0)))
    (hB' _ (hm hz0).2 hz.2.2).1 (hg ▸ hA _ (hm hz0).2 hz.2.2)
    ((fibreScaling s).differentiableAt.comp_differentiableWithinAt z hd)
    (hu'.differentiableWithinAt ⟨hz.1, hz.2.1⟩) hz'
  have e1 : cotangentLift φ.symm ∘ (fun y => scaleFibre s ((cotangentLift φ ∘ W)
      (y - endPoint e))) = fun y => scaleFibre s (W (y - endPoint e)) := funext fun y => by
    simp only [Function.comp_apply, cotangentLift_scaleFibre, cotangentLift_symm_apply]
  have e2 : cotangentLift φ.symm ∘ cotangentLift φ ∘ u = u :=
    funext fun y => cotangentLift_symm_apply φ (u y)
  rw [e1, e2] at key
  rwa [Real.norm_of_nonneg (jetDist_nonneg (norm_nonneg _)),
    Real.norm_of_nonneg (jetDist_nonneg (norm_nonneg _))]

end Lift

end KnotContact.Gluing

end
