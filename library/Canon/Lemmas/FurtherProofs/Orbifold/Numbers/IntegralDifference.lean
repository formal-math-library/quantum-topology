/-
The values of the Chern-Simons function at a connection and at its gauge transforms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Loss
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Sections

/-!
# Integral differences of the Chern-Simons function

Over a closed three-dimensional orbifold with local groups of order at most two the values of the
Chern-Simons function at a connection and at a gauge transform of it differ by an integer.  It is
the charge of a connection on the cylinder which joins them.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_int_chernSimonsDifference`: gauge transforms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.InstantonKnot (liftForm pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]}

/-- **The Chern-Simons function at gauge transforms**: its values at a connection and at a gauge
transform of it differ by an integer. -/
theorem exists_int_chernSimonsDifference (h : IsLocallyDouble I X) (ha : F.IsConnection a)
    (hu : u ∈ F.gaugeGroup) : ∃ k : ℤ, F.chernSimonsDifference a (F.gaugeTransform u a) = k := by
  have hA := ha.path.isConnection_pathForm
  have := locallyCompactSpace_quotient I X
  -- small sets over points in all parts of the cylinder
  obtain ⟨P, hP, hPC⟩ := T.exists_finite_parts h
  have := hP.to_subtype
  obtain ⟨U, hU, hUU⟩ := (hP.image (Prod.mk (0 : ℝ))).t2_separation
  have h1 (q : P) := (h.prod.isDoubleAt (lift ((0 : ℝ), (q : X)))).exists_involution
    (O := proj ⁻¹' U (0, q)) (continuous_proj.continuousAt.preimage_mem_nhds (by
      rw [proj_lift]
      exact (hU _).2.mem_nhds (hU _).1))
  choose W s e m hy hWU hW hs _ _ _ using h1
  set Q : Set (ℝ × X) := ⋃ q, proj '' W q
  have hQ : IsOpen Q := isOpen_iUnion fun q => isOpenMap_proj _ (hW q).isOpen
  have hQS (p : ℝ × X) : ∃ C : Set (ℝ × X), IsPreconnected C ∧ p ∈ C ∧ (C ∩ Q).Nonempty ∧
      ∀ y ∈ C, y ∈ singularSet (𝓘(ℝ, ℝ).prod I) (ℝ × X) ↔
        p ∈ singularSet (𝓘(ℝ, ℝ).prod I) (ℝ × X) := by
    obtain ⟨C, hC, hpC, ⟨q, hqC, hqP⟩, h1⟩ := hPC p.2
    refine ⟨univ ×ˢ C, isPreconnected_univ.prod hC, ⟨mem_univ _, hpC⟩, ⟨(0, q), ⟨mem_univ _, hqC⟩,
      mem_iUnion.2 ⟨⟨q, hqP⟩, lift (0, q), hy _, proj_lift _⟩⟩, fun y hy => ?_⟩
    rw [singularSet_prod]
    exact and_congr_right fun _ => h1 y.2 hy.2
  -- a section which is one far out on one side, and the gauge transformation on the other side
  let c (p : ℝ × X) : ℝ := Real.smoothTransition p.1
  let f (p : ℝ × X) : ℍ[ℝ] := (1 - c p) • 1 + c p • u p.2
  have hc : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) c :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hu' : F.cylinder.IsSmooth fun p : ℝ × X => u p.2 :=
    fun k => (hu.1 k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  have hc' : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p => 1 - c p :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  have hf : F.cylinder.IsSmooth f := (isSmooth_one.smul hc').add (hu'.smul hc)
  have hf0 {p : ℝ × X} (hp : p.1 ≤ 0) : f p = 1 := by
    simp [f, c, Real.smoothTransition.zero_of_nonpos hp]
  have hf1 {p : ℝ × X} (hp : 1 ≤ p.1) : f p = u p.2 := by
    simp [f, c, Real.smoothTransition.one_of_one_le hp]
  have hfK (p : ℝ × X) (hp : p ∉ Icc 0 1 ×ˢ univ) : f p ≠ 0 := by
    rcases le_or_gt p.1 0 with h1 | h1
    · exact hf0 h1 ▸ one_ne_zero
    · rw [hf1 (not_lt.1 fun h2 => hp ⟨⟨h1.le, h2.le⟩, mem_univ _⟩)]
      exact ne_zero_of_mem_gaugeGroup hu _
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  -- the zeros are moved into the small sets
  obtain ⟨f', hf', ⟨C, hC, hfC⟩, hfQ⟩ := F.cylinder.exists_forall_zero_mem h.prod (ι := Unit)
    (A := fun _ => univ) (fun _ => isOpen_univ) (fun _ => ⟨(), mem_univ _⟩) (g := fun _ _ => 1)
    (fun _ _ => one_ne_zero) (fun _ _ p _ => by simpa using isSmooth_one.isSmoothAt p) hQ hQS
    (fun _ p _ => by simpa using hf.isSmoothAt p) hK fun p hp h0 => (hfK p hp h0).elim
  have hf' (p : ℝ × X) : F.cylinder.IsSmoothAt f' p := by simpa using hf' () p (mem_univ p)
  have hZ₀ : IsCompact {p | f' p = 0} := by
    refine (hK.union hC).of_isClosed_subset ?_ fun p hp => ?_
    · have h1 : Continuous fun p => ‖f' p‖ := (MetricBundle.isSmooth_iff.2 hf').continuous_norm
      simpa using isClosed_eq h1 continuous_const (f := fun p => ‖f' p‖) (g := fun _ => 0)
    · by_contra h1
      exact hfK p (fun h => h1 (.inl h)) ((hfC fun h => h1 (.inr h)).symm.trans hp)
  obtain ⟨Z, hZ, hZ₀Z, hZQ⟩ := exists_compact_between hZ₀ hQ hfQ
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_isSmoothFunction_zero_one_nhds (𝓘(ℝ, ℝ).prod I)
    hZ₀.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hZ₀Z)
  -- the connection
  let v (p : ℝ × X) : ℍ[ℝ] := ‖f' p‖⁻¹ • f' p
  have hv (p : ℝ × X) (hp : f' p ≠ 0) : F.cylinder.IsSmoothAt v p ∧ ‖v p‖ = 1 :=
    ⟨isSmoothAt_normalize (hf' p) hp, norm_smul_inv_norm hp⟩
  let B (p : ℝ × X) := ψ p • F.cylinder.gaugeTransform v (pathForm fun _ => a) p
  have hB : F.cylinder.IsConnection B := by
    have h1 (p : ℝ × X) : F.cylinder.forms.IsSmoothAt B p ∧ ∀ i, (B p i).re = 0 := by
      by_cases hp : f' p = 0
      · have h2 : B =ᶠ[𝓝 p] 0 := by
          filter_upwards [hψ0.filter_mono (nhds_le_nhdsSet (show p ∈ {p | f' p = 0} from hp))]
            with q hq
          simp only [B, hq, zero_smul, Pi.zero_apply]
        exact ⟨(MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq h2, fun i => by
          rw [h2.self_of_nhds]
          rfl⟩
      · have h2 : ∀ᶠ q in 𝓝 p, f' q ≠ 0 := hZ₀.isClosed.isOpen_compl.mem_nhds hp
        have h3 := hA.isSmoothAt_gaugeTransform (h2.mono hv)
        exact ⟨h3.1.smul (isSmoothFunction_iff.1 hψ p), fun i => by simp [B, h3.2 i]⟩
    exact ⟨MetricBundle.isSmooth_iff.2 fun p => (h1 p).1, fun p => (h1 p).2⟩
  have hψZ {p : ℝ × X} (hp : p ∉ Z) : ψ p = 1 :=
    hψ1.self_of_nhdsSet p fun h => hp (interior_subset h)
  obtain ⟨R, hR⟩ := (hZ.union hC).exists_bound_of_continuousOn continuous_fst.continuousOn
  have h1 {p : ℝ × X} (hp : max 1 R < |p.1|) {w : X → ℍ[ℝ]} (hw : w ∈ F.gaugeGroup)
      (hfw : ∀ᶠ q in 𝓝 p, f q = w q.2) : B p = liftForm (F.gaugeTransform w a p.2) := by
    have h2 : v =ᶠ[𝓝 p] fun q => w q.2 := by
      filter_upwards [hfw, (isOpen_lt continuous_const continuous_fst.abs).mem_nhds hp] with q h3 h4
      have h5 : f' q = w q.2 := (hfC fun h =>
        ((le_max_right 1 R).trans_lt h4).not_ge (hR q (.inr h))).trans h3
      simp only [v, h5, hw.2, inv_one, one_smul]
    show ψ p • F.cylinder.gaugeTransform v (pathForm fun _ => a) p = _
    rw [hψZ fun h => ((le_max_right 1 R).trans_lt hp).not_ge (hR p (.inl h)), one_smul,
      gaugeTransform_eq_liftForm hw.1 h2 rfl]
  have h2 := charge_cylinder ha (ha.gaugeTransform hu) hB (R := max 1 R) (fun t x ht => by
    have h3 := le_max_left 1 R
    refine (h1 (p := (t, x)) (lt_abs.2 (.inr (lt_neg_of_lt_neg ht))) (one_mem _) ?_).trans
      (by rw [gaugeTransform_one])
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (show t < 0 by linarith)]
      with q hq using hf0 (le_of_lt hq)) fun t x ht => by
    refine h1 (p := (t, x)) (lt_abs.2 (.inl ht)) hu ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      ((le_max_left 1 R).trans_lt ht)] with q hq using hf1 (le_of_lt hq)
  classical
  have h3 (q : P) : (s q).card ∣ 2 := by
    rw [show s q = {e q, m q} from Finset.ext fun k => by simp [hs]]
    rcases eq_or_ne (e q) (m q) with h | h
    exacts [by simp [h], (Finset.card_pair h).dvd]
  obtain ⟨-, k, hk⟩ := exists_int_integral_chargeDensity_sub (F := F.cylinder) (u := v) two_ne_zero
    hW h3
    (fun q q' hqq' => (hUU (mem_image_of_mem _ q.2) (mem_image_of_mem _ q'.2) fun h =>
      hqq' (Subtype.ext (Prod.mk.inj h).2)).mono (image_subset_iff.2 (hWU q))
        (image_subset_iff.2 (hWU q'))) hA hB hZ hZQ fun p hp =>
    ⟨hv p fun h => hp (interior_subset (hZ₀Z h)), by simp only [B, hψZ hp, one_smul]⟩
  obtain ⟨_, -, h0⟩ := ha.exists_energyDensity_pathForm_le
  simp only [(h0 _).1, zero_sub, integral_neg] at hk
  refine ⟨-k, ?_⟩
  rw [← h2, charge, ← neg_eq_iff_eq_neg.2 hk.symm]
  push_cast
  field_simp

end FurtherProofs.Orbifold.QuaternionBundle
