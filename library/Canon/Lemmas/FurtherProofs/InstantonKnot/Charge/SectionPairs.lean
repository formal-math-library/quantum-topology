/-
Pairs of sections over two parts of a four-manifold, and the charge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PairBundle

/-!
# Pairs of gauge transformations

Let two open sets cover a four-manifold, and let `h` be a gauge transformation where they meet.  We
look for gauge transformations `p` and `q` over the two sets with `p = h q`.  There are sections
`p` and `q` whose zeros are in a given open set.  On a closed manifold the zeros cancel if the
charges fit: then connections over the two sets which differ by `h` become one connection.

## Main results

* `FurtherProofs.InstantonKnot.exists_sectionPair`: the sections.
* `FurtherProofs.InstantonKnot.exists_gaugePair_of_charge`: the gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {τ : M → ℝ} {A : Bool → Set M} {h : M → ℍ[ℝ]}

/-- **Pairs of sections** over two parts of a manifold which differ by `h` where the parts meet.
Their zeros are in a given open set which meets all components. -/
theorem exists_sectionPair (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : IsCompact {x | τ x ≤ 1})
    (hA : ∀ b, IsOpen (A b)) (hAA : ∀ x, ∃ b, x ∈ A b) (hA0 : ∀ x ∈ A true ∩ A false, τ x ≤ 0)
    (hh : ∀ x ∈ A true ∩ A false, F.IsSmoothAt h x ∧ ‖h x‖ = 1) {Q : Set M} (hQ : IsOpen Q)
    (hQM : ∀ x, ∃ y ∈ connectedComponent x, y ∈ Q) :
    ∃ p : Bool → M → ℍ[ℝ], (∀ b, ∀ x ∈ A b, F.IsSmoothAt (p b) x ∧ (x ∉ Q → p b x ≠ 0)) ∧
      ∀ x ∈ A true ∩ A false, p true x = h x * p false x := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ => 1, fun _ x => hM.elim x, fun x => hM.elim x⟩
  have hE : finrank ℝ E = 4 := by
    obtain ⟨b, -⟩ := T.exists_basis_eq_frame x₀
    exact (finrank_eq_card_basis b).trans (Fintype.card_fin 4)
  obtain ⟨T₁, F₁, u, hu, huh⟩ := F.exists_pairBundle hA hAA hh
  choose b hb using hAA
  -- a section without zeros far out
  set f : M → ℍ[ℝ] := fun x => (u (b x) x).symm 1
  have hf (x : M) (hx : 0 < τ x) : F₁.IsSmoothAt f x := by
    refine (hu _ x (hb x) f).2
      ((QuaternionBundle.isSmooth_one.isSmoothAt x).congr_of_eventuallyEq ?_)
    filter_upwards [(hA _).mem_nhds (hb x), (isOpen_lt continuous_const hτ.continuous).mem_nhds hx]
      with y hy hy0
    have h1 : b y = b x := by
      by_contra h1
      have h2 : y ∈ A true ∩ A false := by
        have h3 := hb y
        rcases hbx : b x with _ | _ <;> rcases hby : b y with _ | _ <;> simp_all
      exact (hA0 y h2).not_gt hy0
    show u (b x) y ((u (b y) y).symm 1) = 1
    rw [h1, LinearIsometryEquiv.apply_symm_apply]
  set v : M → ℍ[ℝ] := fun x => Real.smoothTransition (τ x - 1) • f x
  have hv : F₁.IsSmooth v := MetricBundle.isSmooth_iff.2 fun x => by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds hx] with y hy
      show Real.smoothTransition (τ y - 1) • f y = 0
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt hy)), zero_smul]
    · exact (hf x (one_pos.trans_le hx)).smul
        ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff hτ x)
  obtain ⟨w₀, -, hw₀, -, -, -, hfin⟩ := MetricBundle.exists_isRegularAt hE hv hτc fun x hx =>
    smul_ne_zero (Real.smoothTransition.pos_of_pos (sub_pos.2 (not_le.1 hx))).ne'
      ((map_ne_zero_iff _ (u (b x) x).symm.injective).2 one_ne_zero)
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨w, -, hw, -, -, -, hw0⟩ := MetricBundle.exists_isSmooth_forall_zero_mem_of_forall
    (O := univ) (hE ▸ by norm_num) hQ (fun x _ =>
      ⟨connectedComponent x, subset_univ _, isOpen_connectedComponent,
        isPreconnected_connectedComponent, mem_connectedComponent, hQM x⟩) hw₀ (by simpa using hfin)
  exact ⟨fun b x => u b x (w x), fun b x hx => ⟨(hu b x hx w).1 (hw.isSmoothAt x), fun hxQ =>
    (map_ne_zero_iff _ (u b x).injective).2 fun h0 => hxQ (hw0 x (mem_univ x) h0)⟩,
    fun x hx => huh x hx _⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [CompactSpace M] [PreconnectedSpace M] {D : Bool → M → FormSpace} {C : M → FormSpace} {ρ : M → ℝ}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **Pairs of gauge transformations on a closed manifold** which differ by `h` where the parts
meet.  They exist if connections over the parts which differ by `h` have together the charge of a
connection. -/
theorem exists_gaugePair_of_charge (hA : ∀ b, IsOpen (A b)) (hAA : ∀ x, ∃ b, x ∈ A b) {x₀ : M}
    (hx₀ : x₀ ∉ closure (A false))
    (hh : ∀ x ∈ A true ∩ A false, F.IsSmoothAt h x ∧ ‖h x‖ = 1) (hD : ∀ b, F.IsConnection (D b))
    (hDh : ∀ x ∈ A true ∩ A false, D false x = F.gaugeTransform h (D true) x)
    (hρ : ∀ b, ∀ x ∈ A b, F.chargeDensity (D b) x = ρ x) (hC : F.IsConnection C)
    (hq : |∫ x, ρ x ∂T.volume - ∫ x, F.chargeDensity C x ∂T.volume| < 2 * Real.pi ^ 2) :
    ∃ p : Bool → M → ℍ[ℝ], (∀ b, ∀ x ∈ A b, F.IsSmoothAt (p b) x ∧ ‖p b x‖ = 1) ∧
      ∀ x ∈ A true ∩ A false, p true x = h x * p false x := by
  classical
  have hE : finrank ℝ E = 4 := by
    obtain ⟨b, -⟩ := T.exists_basis_eq_frame x₀
    exact (finrank_eq_card_basis b).trans (Fintype.card_fin 4)
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  -- a small open set which contains the zeros of a pair of sections
  set Q := connectedComponentIn (closure (A false))ᶜ x₀
  have hQ : IsOpen Q := isClosed_closure.isOpen_compl.connectedComponentIn
  have hQA {x : M} (hx : x ∈ Q) : x ∉ A false := fun h =>
    connectedComponentIn_subset _ _ hx (subset_closure h)
  have hQA' {x : M} (hx : x ∈ Q) : x ∈ A true := by
    obtain ⟨b | b, hb⟩ := hAA x
    exacts [(hQA hx hb).elim, hb]
  obtain ⟨p, hp, hph⟩ := exists_sectionPair (F := F) (τ := fun _ => 0) contMDiff_const
    (by simpa using isCompact_univ) hA hAA (fun _ _ => le_rfl) hh hQ fun x =>
      ⟨x₀, by simp [PreconnectedSpace.connectedComponent_eq_univ], mem_connectedComponentIn hx₀⟩
  choose b hb using hAA
  let N (c : Bool) (x : M) : ℍ[ℝ] := ‖p c x‖⁻¹ • p c x
  have hN {c : Bool} {x : M} (hx : x ∈ A c) (h0 : p c x ≠ 0) : F.IsSmoothAt (N c) x ∧ ‖N c x‖ = 1 :=
    ⟨isSmoothAt_normalize (hp c x hx).1 h0, norm_smul_inv_norm h0⟩
  have hNh {x : M} (hx : x ∈ A true ∩ A false) : N true x = h x * N false x := by
    simp only [N, hph x hx, norm_mul, (hh x hx).2, one_mul, mul_smul_comm]
  have hpp {c c' : Bool} {x : M} (hx : x ∈ A c) (hx' : x ∈ A c') : ‖p c x‖ = ‖p c' x‖ := by
    rcases c with - | - <;> rcases c' with - | -
    · rfl
    · rw [hph x ⟨hx', hx⟩, norm_mul, (hh x ⟨hx', hx⟩).2, one_mul]
    · rw [hph x ⟨hx, hx'⟩, norm_mul, (hh x ⟨hx, hx'⟩).2, one_mul]
    · rfl
  have hp0 {c : Bool} {x : M} (hx : x ∈ A c) (h0 : p c x ≠ 0) :
      ∀ᶠ y in 𝓝 x, y ∈ A c ∧ p c y ≠ 0 := by
    filter_upwards [(hA c).mem_nhds hx, (hp c x hx).1.continuousAt_norm.eventually_ne
      (norm_ne_zero_iff.2 h0)] with y hy hy0 using ⟨hy, norm_ne_zero_iff.1 hy0⟩
  -- the connection off the zeros
  let G (x : M) : FormSpace := F.gaugeTransform (N (b x)) (D (b x)) x
  have hG' {x : M} (hx : x ∈ A true ∩ A false) (h0 : p false x ≠ 0) :
      F.gaugeTransform (N true) (D true) x = F.gaugeTransform (N false) (D false) x := by
    rw [gaugeTransform_eq_of_eq (hDh x hx), ← gaugeTransform_mul_apply (hh x hx).1.isDiffAt
      (hN hx.2 h0).1.isDiffAt (norm_ne_zero_iff.1 ((hh x hx).2.trans_ne one_ne_zero))]
    refine gaugeTransform_congr ?_
    filter_upwards [(hA true).mem_nhds hx.1, (hA false).mem_nhds hx.2] with y hy hy'
      using hNh ⟨hy, hy'⟩
  have hG {c : Bool} {x : M} (hx : x ∈ A c) (h0 : p c x ≠ 0) :
      G x = F.gaugeTransform (N c) (D c) x := by
    have h1 := hb x
    have h2 := norm_ne_zero_iff.1 ((hpp h1 hx).trans_ne (norm_ne_zero_iff.2 h0))
    show F.gaugeTransform (N (b x)) (D (b x)) x = _
    generalize b x = c' at h1 h2
    rcases c with - | - <;> rcases c' with - | -
    exacts [rfl, hG' ⟨h1, hx⟩ h0, (hG' ⟨hx, h1⟩ h2).symm, rfl]
  have hGn {c : Bool} {x : M} (hx : x ∈ A c) (h0 : p c x ≠ 0) :
      G =ᶠ[𝓝 x] F.gaugeTransform (N c) (D c) := (hp0 hx h0).mono fun _ hy => hG hy.1 hy.2
  set Z : Set M := {x | p (b x) x = 0}
  have hZ : IsCompact Z := by
    refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
    filter_upwards [hp0 (hb x) hx] with y hy
    exact norm_ne_zero_iff.1 ((hpp (hb y) hy.1).trans_ne (norm_ne_zero_iff.2 hy.2))
  have hZQ : Z ⊆ Q := fun x hx => not_not.1 fun hxQ => (hp _ x (hb x)).2 hxQ hx
  have hZ' {c : Bool} {x : M} (hx : x ∈ A c) (hxZ : x ∉ Z) : p c x ≠ 0 :=
    norm_ne_zero_iff.1 ((hpp hx (hb x)).trans_ne (norm_ne_zero_iff.2 hxZ))
  have hd {x : M} (hx : x ∉ Z) : F.chargeDensity G x = ρ x := by
    have h1 := hN (hb x) hx
    rw [chargeDensity_congr (hGn (hb x) hx), chargeDensity_gaugeTransform ((hD _).1.isDiffAt x) h1.1
      (norm_ne_zero_iff.1 (h1.2.trans_ne one_ne_zero)), hρ _ x (hb x)]
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun x => by
    refine (continuous_chargeDensity (hD (b x))).continuousAt.congr ?_
    filter_upwards [(hA _).mem_nhds (hb x)] with y hy using hρ _ y hy
  have hG1 (x : M) (hx : x ∉ Z) : F.forms.IsSmoothAt G x ∧ ∀ i, (G x i).re = 0 := by
    have h1 := (hD (b x)).isSmoothAt_gaugeTransform (u := N (b x))
      ((hp0 (hb x) hx).mono fun y hy => hN hy.1 hy.2)
    exact ⟨h1.1.congr_of_eventuallyEq (hGn (hb x) hx), h1.2⟩
  have hv {x : M} (hx : x ∈ A true) (hxZ : x ∉ Z) : F.IsSmoothAt (fun y => (N true y)⁻¹) x ∧
      ‖(N true x)⁻¹‖ = 1 ∧ D true x = F.gaugeTransform (fun y => (N true y)⁻¹) G x := by
    obtain ⟨h1, h2⟩ := hN hx (hZ' hx hxZ)
    have h3 : N true x ≠ 0 := norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero)
    exact ⟨isSmoothAt_inv h1 h3, by rw [norm_inv, h2, inv_one], by
      rw [gaugeTransform_eq_of_eq (hG hx (hZ' hx hxZ)), gaugeTransform_inv_gaugeTransform h1 h3]⟩
  -- the zeros cancel
  obtain ⟨n, hn, hn0⟩ := exists_int_charge_joined hE hQ isPreconnected_connectedComponentIn hZ hZQ
    hG1 (hD true) (fun x hx => hv (hQA' hx.1) hx.2) hC
  have h1 : n = 0 := by
    have hi : Integrable ρ T.volume :=
      hρc.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [setIntegral_congr_fun hQ.measurableSet.compl fun x hx => hd fun h => hx (hZQ h),
      setIntegral_congr_fun hQ.measurableSet fun x hx => hρ true x (hQA' hx), add_comm,
      integral_add_compl hQ.measurableSet hi, ← sub_eq_iff_eq_add'] at hn
    have h3 : 0 < 2 * Real.pi ^ 2 := by positivity
    rw [hn, abs_mul, abs_of_pos h3, mul_lt_iff_lt_one_right h3] at hq
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hq)
  obtain ⟨_, w, L, -, -, hw, hL, hLQ, hwL⟩ := hn0 h1
  let q (x : M) : ℍ[ℝ] := if x ∈ Q then (w x)⁻¹ else N true x
  have hqN {x : M} (hx : x ∉ L) : q x = N true x := by
    by_cases hxQ : x ∈ Q
    · exact (if_pos hxQ).trans (by rw [hwL x hx, inv_inv])
    · exact if_neg hxQ
  refine ⟨fun c => cond c q (N false), Bool.forall_bool.2 ⟨fun x hx =>
    hN hx ((hp _ x hx).2 fun h => hQA h hx), fun x hx => ?_⟩, fun x hx =>
      (hqN fun h => hQA (hLQ h) hx.2).trans (hNh hx)⟩
  by_cases hxQ : x ∈ Q
  · obtain ⟨h2, h3, -⟩ := hw x hxQ
    refine ⟨(isSmoothAt_inv h2 (norm_ne_zero_iff.1 (h3.trans_ne one_ne_zero))).congr_of_eventuallyEq
      ?_, (congrArg _ (if_pos hxQ)).trans (by rw [norm_inv, h3, inv_one])⟩
    filter_upwards [hQ.mem_nhds hxQ] with y hy using if_pos hy
  · have hxL : x ∉ L := fun h => hxQ (hLQ h)
    have h2 := hN hx ((hp _ x hx).2 hxQ)
    refine ⟨h2.1.congr_of_eventuallyEq ?_, (congrArg _ (hqN hxL)).trans h2.2⟩
    filter_upwards [hL.isOpen_compl.mem_nhds hxL] with y hy using hqN hy

end FurtherProofs.InstantonKnot
