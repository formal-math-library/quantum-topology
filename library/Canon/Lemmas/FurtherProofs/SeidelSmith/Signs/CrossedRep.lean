/-
Representatives of operators on the strip in a crossed section.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.FrameChange
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedChart

/-!
# Representatives in a crossed section

A representative over a class of discs of a crossed section is one over the class in the manifold.
Its operator there is that in the section with the normal form of a crossing added.

## Main results

* `SeidelSmith.IsCrossedSection.lead_crossedRep`: the coefficient of the operator.
* `SeidelSmith.IsCrossedSection.isFramed_crossedRep`: the frame is smooth.
* `SeidelSmith.IsCrossedSection.isOver_crossedRep`: the class in the manifold.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- Block maps depend smoothly on both blocks. -/
theorem contDiff_blockMap_pair {d n m : ℕ} (e : FibreSplitting d n m) :
    ContDiff ℝ ∞ fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) =>
      blockMap e a.1 a.2 :=
  (contDiff_const.clm_comp (contDiff_fst.clm_comp contDiff_const)).add
    (contDiff_const.clm_comp (contDiff_snd.clm_comp contDiff_const))

/-- Block maps of invertible blocks are invertible. -/
theorem isUnit_blockMap {d n m : ℕ} (e : FibreSplitting d n m)
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hA : IsUnit A)
    (hc : IsUnit c) : IsUnit (blockMap e A c) := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hc
  exact ⟨⟨blockMap e u v, blockMap e ↑u⁻¹ ↑v⁻¹,
    by rw [blockMap_mul, u.mul_inv, v.mul_inv, blockMap_one],
    by rw [blockMap_mul, u.inv_mul, v.inv_mul, blockMap_one]⟩, rfl⟩

/-- The image of the real vectors under a block map. -/
theorem image_blockMap {d n m : ℕ} (e : FibreSplitting d n m)
    (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    blockMap e A c '' realVectors m =
      {u | e.fst u ∈ A '' realVectors d ∧ e.snd u ∈ c '' realVectors n} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := e.fst_snd_mem_realVectors hw
    exact ⟨⟨_, h1, (fst_blockMap e A c w).symm⟩, _, h2, (snd_blockMap e A c w).symm⟩
  · rintro ⟨⟨v, hv, hvu⟩, w, hw, hwu⟩
    refine ⟨e.inl v + e.inr w, fun k => ?_, ?_⟩
    · rw [Pi.add_apply, Complex.add_im, e.inl_mem_realVectors hv k, e.inr_mem_realVectors hw k,
        add_zero]
    rw [map_add, blockMap_inl, blockMap_inr, hvu, hwu, e.inl_add_inr]

namespace IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
include h

/-- The structures of the manifold in the frame are those of the section and multiplication by
`i`. -/
theorem flatPath_mul_crossedFrame {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Z) :
    GLUB.flatPath J s (j z) * crossedFrame e j N z =
      crossedFrame e j N z * blockMap e (GLUB.flatPath J' s z) (Gauge.mulI n) := by
  refine ContinuousLinearMap.ext fun w => ?_
  let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z
  have h1 : D (GLUB.flatPath J' s z (e.fst w)) = GLUB.flatPath J s (j z) (D (e.fst w)) :=
    h.intertwinesPaths s hs z (e.fst w)
  have h2 : N z (Gauge.mulI n (e.snd w)) = GLUB.flatPath J s (j z) (N z (e.snd w)) :=
    h.normal_smul_I s hs z (e.snd w)
  show GLUB.flatPath J s (j z) (D (e.fst w) + N z (e.snd w)) =
    D (e.fst (blockMap e _ _ w)) + N z (e.snd (blockMap e _ _ w))
  rw [map_add, fst_blockMap, snd_blockMap, h1, h2]

/-- **The coefficient of the operator** of the representative in the manifold is that in the section
and multiplication by `i`. -/
theorem lead_crossedRep (r : StripRep d Z) {p : ℝ × ℝ} (hp : p ∈ strip) :
    lead (crossedRep e c j N r) J p = blockMap e (lead r J' p) (Gauge.mulI n) := by
  have h1 := h.flatPath_mul_crossedFrame hp.1 (r.map p)
  have h2 := Ring.inverse_mul_cancel _ (h.isUnit (r.map p))
  have h3 : TR.endRotation c (-p.1) * Gauge.mulI n * TR.endRotation c p.1 = Gauge.mulI n := by
    rw [mul_assoc, ← (commute_endRotation c p.1).eq, ← mul_assoc]
    refine ContinuousLinearMap.ext fun v => ?_
    exact TR.endRotation_neg_apply c p.1 _
  show blockMap e (r.coframe p) (TR.endRotation c (-p.1)) *
      Ring.inverse (crossedFrame e j N (r.map p)) * (GLUB.flatPath J p.1 (j (r.map p)) *
        (crossedFrame e j N (r.map p) * blockMap e (r.frame p) (TR.endRotation c p.1))) = _
  rw [← mul_assoc (GLUB.flatPath J p.1 (j (r.map p))), h1, mul_assoc, ← mul_assoc (Ring.inverse _),
    ← mul_assoc (Ring.inverse _), h2, one_mul, blockMap_mul, blockMap_mul,
    ← mul_assoc (TR.endRotation c (-p.1)), h3]
  rfl

/-- The change between two frames over one map, in the manifold. -/
theorem coframe_mul_frame_crossedRep {r r' : StripRep d Z} {p q : ℝ × ℝ} (hpq : p.1 = q.1)
    (hm : r'.map p = r.map q) :
    (crossedRep e c j N r').coframe p * (crossedRep e c j N r).frame q =
      blockMap e (r'.coframe p * r.frame q) 1 := by
  show blockMap e (r'.coframe p) (TR.endRotation c (-p.1)) *
      Ring.inverse (crossedFrame e j N (r'.map p)) *
    (crossedFrame e j N (r.map q) * blockMap e (r.frame q) (TR.endRotation c q.1)) = _
  have h1 : TR.endRotation c (-q.1) * TR.endRotation c q.1 = 1 :=
    ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply c q.1 v
  rw [hm, hpq, mul_assoc, ← mul_assoc (Ring.inverse _),
    Ring.inverse_mul_cancel _ (h.isUnit (r.map q)), one_mul, blockMap_mul, h1]

/-- The first component of the operator in the manifold is the operator in the section. -/
theorem fst_operator_crossedRep (r : StripRep d Z) {η : ℝ × ℝ → Fin m → ℂ}
    (hη : ContDiffOn ℝ ∞ η strip) :
    (fun q => e.fst ((crossedRep e c j N r).operator J η q)) =
      r.operator J' fun q => e.fst (η q) := by
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
  exact (fieldOperator_comp e.fst (fun q hq z => by rw [h.lead_crossedRep r hq, fst_blockMap])
    (fun q _ z => fst_blockMap e _ _ z) hη).symm

/-- The second component of the operator in the manifold is the normal form of a crossing. -/
theorem snd_operator_crossedRep (r : StripRep d Z) {η : ℝ × ℝ → Fin m → ℂ}
    (hη : ContDiffOn ℝ ∞ η strip) :
    (fun q => e.snd ((crossedRep e c j N r).operator J η q)) =
      fieldOperator (fun _ => Gauge.mulI n) (fun _ => diagI c) fun q => e.snd (η q) := by
  rw [operator_eq_fieldOperator]
  exact (fieldOperator_comp e.snd (fun q hq z => by rw [h.lead_crossedRep r hq, snd_blockMap])
    (fun q _ z => snd_blockMap e _ _ z) hη).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {r : StripRep d Z}

/-- The frame in the manifold, in charts. -/
theorem frameInChart_crossedRep {x : Z} {w : X} {p : ℝ × ℝ}
    (hx : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    (hw : j (r.map p) ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) w).source) :
    (crossedRep e c j N r).frameInChart w p =
      crossedChartFrame e j N x w (extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map p)) *
        blockMap e (r.frameInChart x p) (TR.endRotation c p.1) := by
  show chartDeriv w (j (r.map p)) * (crossedFrame e j N (r.map p) * blockMap e _ _) = _
  rw [← mul_assoc, h.chartDeriv_comp_crossedFrame hx hw, mul_assoc, blockMap_mul, one_mul]
  rfl

omit h in
/-- The map of a framed representative is smooth. -/
theorem _root_.HeegaardFloer.StripRep.IsFramed.contMDiffOn_map (hr : r.IsFramed) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map strip :=
  ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) : Z → Type _)).comp_contMDiffOn
    hr.2).comp (f := fun q : ℝ × ℝ => (q, (0 : Fin d → ℂ)))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun _ hq => ⟨hq, mem_univ _⟩

/-- **The frame in the manifold is smooth and invertible.** -/
theorem isFramed_crossedRep (hr : r.IsFramed) : (crossedRep e c j N r).IsFramed := by
  refine ⟨fun p hp => ?_, contMDiffOn_tangent_of_chart
    (h.contMDiff.comp_contMDiffOn hr.contMDiffOn_map) fun p hp w hw => ?_⟩
  · have h1 := h.isUnit (r.map p)
    have h2 : ∀ s, TR.endRotation c (-s) * TR.endRotation c s = 1 := fun s =>
      ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply c s v
    have h3 := h2 (-p.1)
    rw [neg_neg] at h3
    constructor
    · show crossedFrame e j N (r.map p) * blockMap e (r.frame p) (TR.endRotation c p.1) *
        (blockMap e (r.coframe p) (TR.endRotation c (-p.1)) *
          Ring.inverse (crossedFrame e j N (r.map p))) = 1
      rw [mul_assoc, ← mul_assoc (blockMap e _ _), blockMap_mul, h3,
        show r.frame p * r.coframe p = 1 from (hr.1 p hp).1, blockMap_one, one_mul,
        Ring.mul_inverse_cancel _ h1]
    · show blockMap e (r.coframe p) (TR.endRotation c (-p.1)) *
          Ring.inverse (crossedFrame e j N (r.map p)) *
        (crossedFrame e j N (r.map p) * blockMap e (r.frame p) (TR.endRotation c p.1)) = 1
      rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ h1, one_mul,
        blockMap_mul, h2, show r.coframe p * r.frame p = 1 from (hr.1 p hp).2, blockMap_one]
  · have hx := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map p)
    obtain ⟨h1, h2⟩ := FarFloer.Signs.contDiffWithinAt_frameInChart (S := strip) hr hp hx
    have h3 : ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q))
        strip p := contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt (n := ∞)).comp_contMDiffWithinAt p (hr.contMDiffOn_map p hp))
    have h4 := (((h.contDiffOn_crossedChartFrame (r.map p) w).contDiffAt
      ((isOpen_crossedDomain j (r.map p) w).mem_nhds
        (mem_crossedDomain hx hw))).comp_contDiffWithinAt p h3).mul
      ((contDiff_blockMap_pair e).contDiffAt.comp_contDiffWithinAt p (h1.prodMk
        ((TR.contDiff_endRotation c).contDiffAt.comp_contDiffWithinAt p contDiffWithinAt_fst)))
    refine h4.congr_of_eventuallyEq ?_ (h.frameInChart_crossedRep hx hw)
    have h5 : ContinuousWithinAt (fun q => j (r.map q)) strip p :=
      j.continuous.continuousAt.comp_continuousWithinAt (hr.contMDiffOn_map.continuousOn p hp)
    filter_upwards [h2, h5.eventually_mem ((isOpen_extChartAt_source w).mem_nhds hw)] with q hq hqw
    exact h.frameInChart_crossedRep hq hqw

omit h in
/-- The derivative of a family of block maps. -/
theorem _root_.SeidelSmith.derivWithin_blockMap {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) (e : FibreSplitting d n m) (c : Fin n → ℝ)
    (G : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s => G * blockMap e (l s) (TR.endRotation c s)) (Icc 0 1) s =
      G * blockMap e (derivWithin l (Icc 0 1) s) (TR.endRotation c s * diagI c) := by
  have h1 : HasDerivWithinAt l (derivWithin l (Icc 0 1) s) (Icc 0 1) s :=
    ((hl s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (TR.endRotation c) (TR.endRotation c s * diagI c) (Icc 0 1) s :=
    (TR.hasDerivAt_endRotation c s).hasDerivWithinAt
  have h3 := ((((hasDerivWithinAt_const s _ e.inl).clm_comp
    (h1.clm_comp (hasDerivWithinAt_const s _ e.fst))).add
    ((hasDerivWithinAt_const s _ e.inr).clm_comp
      (h2.clm_comp (hasDerivWithinAt_const s _ e.snd)))).const_mul G).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)
  refine h3.trans ?_
  simp [blockMap]

variable {x y : Z} {φ : WhitneyClass Aα Aβ x y}

/-- **The ends** of the representative in the manifold. -/
theorem hasEnd_crossedRep (hr : r.IsOver φ) {x : Z} {σ : ℤˣ} (he : r.HasEnd x σ) :
    (crossedRep e c j N r).HasEnd (j x) σ := by
  obtain ⟨R, l, hR, hlu, hm, hf, hp⟩ := exists_rep_end hr he
  set ex := extChartAt 𝓘(ℝ, Fin d → ℂ) x with hex
  set D := crossedDomain (d := d) (m := m) j x (j x)
  have hxD : ex x ∈ D := mem_crossedDomain (mem_extChartAt_source x) (mem_extChartAt_source (j x))
  have hDo : IsOpen D := isOpen_crossedDomain j x (j x)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hDo _ hxD
  obtain ⟨R', hR'⟩ := exists_norm_sub_le_of_convergesAtEnd hm.convergesAtEnd (half_pos hρ)
  have hfar : ∀ p ∈ strip, max R R' ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ ex.source ∧
      j (r.map p) ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) (j x)).source := fun p hp hpR => by
    have h1 := hR p hp ((le_max_left _ _).trans hpR)
    have h2 := (hball (mem_ball_iff_norm.2 ((hR' p hp ((le_max_right _ _).trans hpR)).trans_lt
      (half_lt_self hρ)))).2
    rw [mem_preimage, Function.comp_apply, ex.left_inv h1] at h2
    exact ⟨h1, h2⟩
  set G := crossedChartFrame e j N x (j x)
  have hGu : IsUnit (G (ex x)) := by
    obtain ⟨u, hu⟩ := isUnit_blockMap e (isUnit_chartDeriv (mem_extChartAt_source x))
      (isUnit_one (M := (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)))
    have h1 := h.chartDeriv_comp_crossedFrame (mem_extChartAt_source x)
      (mem_extChartAt_source (j x))
    rw [← hu] at h1
    exact (Units.isUnit_mul_units _ u).1
      (h1 ▸ (isUnit_chartDeriv (mem_extChartAt_source (j x))).mul (h.isUnit x))
  have hG : EndLimit (fun p => G (ex (r.map p))) (fun _ => G (ex x)) σ :=
    hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => G a.2) (V := univ ×ˢ D) (isOpen_univ.prod hDo)
      ((h.contDiffOn_crossedChartFrame x (j x)).comp contDiff_snd.contDiffOn fun a ha => ha.2.2)
      fun s _ => ⟨mem_univ _, hxD⟩
  have hB : EndLimit (fun p => blockMap e (r.frameInChart x p) (TR.endRotation c p.1))
      (fun s => blockMap e (l s) (TR.endRotation c s)) σ :=
    (hf.prodMk (EndLimit.of_fst (TR.contDiff_endRotation c).contDiffOn σ)).comp_contDiff
      (contDiff_blockMap_pair e)
  have hL : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (G (ex x) * blockMap e (l s) (TR.endRotation c s)) :=
    fun s hs => hGu.mul (isUnit_blockMap e (hlu s hs) (isUnit_endRotation c s))
  refine ⟨fun s => G (ex x) * blockMap e (l s) (TR.endRotation c s), fun s =>
    Ring.inverse (G (ex x) * blockMap e (l s) (TR.endRotation c s)), fun s hs =>
      ⟨Ring.mul_inverse_cancel _ (hL s hs), Ring.inverse_mul_cancel _ (hL s hs)⟩,
    (hG.mul hB).contDiffOn_limit, ⟨_, fun p hp hpR => (hfar p hp hpR).2⟩, ?_,
    ((hG.mul hB).congr (T₀ := max R R') fun p hp hpR => ?_).convergesAtEnd,
    ((hp.comp_contDiff (contDiff_blockMap e (diagI c))).congr_limit fun s hs => ?_).convergesAtEnd⟩
  · have h1 : EndLimit (fun p => crossedChart (m := m) j x (j x) (ex (r.map p)))
        (fun _ => crossedChart (m := m) j x (j x) (ex x)) σ :=
      hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => crossedChart (m := m) j x (j x) a.2)
        (V := univ ×ˢ D) (isOpen_univ.prod hDo)
        ((h.contDiffOn_crossedChart x (j x)).comp contDiff_snd.contDiffOn fun a ha => ha.2.2)
        fun s _ => ⟨mem_univ _, hxD⟩
    refine ((h1.congr (T₀ := max R R') fun p hp hpR => ?_).congr_limit fun s _ => ?_).convergesAtEnd
    · show _ = extChartAt 𝓘(ℝ, Fin m → ℂ) (j x) (j (ex.symm (ex (r.map p))))
      rw [ex.left_inv (hfar p hp hpR).1]
      rfl
    · show _ = extChartAt 𝓘(ℝ, Fin m → ℂ) (j x) (j (ex.symm (ex x)))
      rw [ex.left_inv (mem_extChartAt_source x)]
  · exact h.frameInChart_crossedRep (hfar p hp hpR).1 (hfar p hp hpR).2
  · show Ring.inverse (G (ex x) * blockMap e (l s) (TR.endRotation c s)) *
      derivWithin (fun s => G (ex x) * blockMap e (l s) (TR.endRotation c s)) (Icc 0 1) s = _
    rw [derivWithin_blockMap hf.contDiffOn_limit e c _ hs]
    have h1 : G (ex x) * blockMap e (derivWithin l (Icc 0 1) s) (TR.endRotation c s * diagI c) =
        G (ex x) * blockMap e (l s) (TR.endRotation c s) *
          blockMap e (Ring.inverse (l s) * derivWithin l (Icc 0 1) s) (diagI c) := by
      rw [mul_assoc, blockMap_mul, ← mul_assoc (l s), Ring.mul_inverse_cancel _ (hlu s hs),
        one_mul]
    rw [h1, ← mul_assoc, Ring.inverse_mul_cancel _ (hL s hs), one_mul]

/-- **The class in the manifold.** -/
theorem isOver_crossedRep (hr : r.IsOver φ) :
    (crossedRep e c j N r).IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) := by
  have hfr := h.isFramed_crossedRep (r := r) ⟨hr.2.1, hr.2.2.1⟩
  obtain ⟨u, hu, hφ, hmap⟩ := hr.1
  refine ⟨⟨j.comp u, MaslovTransport.isWhitneyDisk_comp j h.mapsTo_fst h.mapsTo_snd rfl rfl hu,
      hφ ▸ rfl, fun p hp => ?_⟩, hfr.1, hfr.2,
    (contDiff_blockMap e (diagI c)).comp_contDiffOn hr.2.2.2.1, fun t => ?_,
    h.hasEnd_crossedRep hr hr.2.2.2.2.2.1, h.hasEnd_crossedRep hr hr.2.2.2.2.2.2⟩
  · show j (r.map p) = _
    rw [hmap p hp]
    exact (MaslovTransport.diskExtension_comp j u _).symm
  · obtain ⟨h1, h0⟩ := map_edge_mem hr t
    obtain ⟨e1, e0⟩ := hr.2.2.2.2.1 t
    constructor
    · show (fun v => crossedFrame e j N (r.map (1, t)) (blockMap e (r.frame (1, t))
        (TR.endRotation c 1) v)) '' realVectors m = tangentVectors Tα (j (r.map (1, t)))
      rw [h.tangent_fst _ h1, ← e1, ← image_image, image_blockMap]
    · show (fun v => crossedFrame e j N (r.map (0, t)) (blockMap e (r.frame (0, t))
        (TR.endRotation c 0) v)) '' realVectors m = tangentVectors Tβ (j (r.map (0, t)))
      rw [h.tangent_snd _ h0, ← e0, ← image_image, image_blockMap, TR.endRotation_zero]
      simp

end IsCrossedSection

end SeidelSmith
