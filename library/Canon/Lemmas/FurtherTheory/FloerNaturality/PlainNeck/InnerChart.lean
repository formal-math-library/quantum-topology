/-
The inner tuples of the model of a long neck in parameters, with the complex structure of the
parameters.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.BlendFamily
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathFormulas
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaInner

/-!
# The inner tuples of a plain neck

An inner tuple of the model of a long neck is given by the others, a value of the coordinate and a
point of the torus.  In these parameters the complex structure of the symmetric product is `i` on
the others and the conjugate of `i` by the derivative of the inverse of the blend on the pair.

## Main results

* `FurtherTheory.FloerNaturality.mem_neckZoneChart_source_iff`: the domain of the chart of the zone.
* `FurtherTheory.FloerNaturality.exists_plainInnerChart`: the parameters.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {B ε M r l : ℝ} {β : ℂ → ℝ} {m : ℕ}

/-- **The domain of the chart of the zone** of a long neck. -/
theorem mem_neckZoneChart_source_iff [Nonempty X] (hc : IsShrunkCoordinate c c₀ l)
    (hlr : 8 * l ≤ r) (hr : 3 * r ≤ 1) {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} :
    q ∈ (neckZoneChart c c₀ r).source ↔ (∀ a ∈ points q.1, a ∈ farSide c₀) ∧
      (r / 2 < ‖q.2.1‖ ∧ ‖q.2.1‖ < 3 * r) ∧
      q.2.2 ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2 := by
  have hold : ∀ {a : X}, (a ∈ (c₀.coord 0).source → 4 * l ≤ ‖c₀.coord 0 a‖) →
      a ∈ (oldPiece c).source := fun {a} ha =>
    mem_oldPiece_source c hc.target fun hac => by
      obtain ⟨h₀, hlt⟩ := (hc.mem_source a).1 hac
      exact not_lt.2 (ha h₀) hlt
  refine (mem_zoneChart_source (oldPiece c) (puncturedPiece c).open_target
    (disjoint_oldPiece_puncturedPiece c) (neckAnnulus c₀ r) isOpen_interior
    (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c)).trans ?_
  constructor
  · rintro ⟨hx, hζ, -, he, -⟩
    exact ⟨fun a ha => (hx a ha).1, hζ.1.2, he.2⟩
  · rintro ⟨hx, hζ, he⟩
    have hζ3 : ‖q.2.1‖ < 3 := by linarith
    have hζt : q.2.1 ∈ (c₀.coord 0).target := by
      rw [hc.target₀, mem_ball_zero_iff]
      linarith
    have hsrc : q.2.2 ∈ (puncturedPiece c).source := by
      refine ⟨?_, he⟩
      rw [newMap_source c hc.target]
      exact fun hq => he (image_mono (closedBall_subset_closedBall (by norm_num)) hq)
    refine ⟨fun a ha => ⟨hx a ha, hold fun ha₀ => ?_⟩,
      ⟨⟨mem_ball_zero_iff.2 hζ3, hζ⟩, hζt⟩, hold fun _ => ?_, hsrc,
      (puncturedPiece c).map_source hsrc⟩
    · linarith [norm_coord_of_mem_farSide (hx a ha) ha₀]
    · rw [show c₀.coord 0 ((neckAnnulus c₀ r).symm q.2.1) = q.2.1 from
        (c₀.coord 0).right_inv hζt]
      linarith [hζ.1]

/-- A pair with a point in the band of the cut-off is a value of the blend on the band. -/
theorem exists_torusBlend_eq_of_hasBandPoint (h : IsPairScale B ε M l r β)
    {e₂ : OpenPartialHomeomorph (SymmetricProductSpace AngleTorus (1 + 1)) (ℂ × AngleTorus)}
    (he₂ : IsPairChart l r β (crossNbhd 1) e₂) {q : ℂ × AngleTorus}
    (hq : q ∈ ball (0 : ℂ) 1 ×ˢ crossNbhd 1) (hband : HasBandPoint l r (e₂.symm q)) :
    ∃ p : ℂ × AngleTorus, r ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * r ∧ torusBlend l β p = q := by
  have hC : ∀ y ∈ crossNbhd 1, centredLift y ∈ offLattice torusPeriods 2 :=
    fun y hy => centredLift_mem_offLattice_crossNbhd hy
  have hP : e₂.symm q ∈ e₂.source := e₂.map_target (he₂.target_eq ▸ hq)
  obtain ⟨z, hz, hz1, hz2⟩ := hband
  set η := centredLift z with hη
  set ζ₀ : ℂ := (l : ℂ) / η with hζ₀
  have hl := h.pos
  have hζn : ‖ζ₀‖ = l / ‖η‖ := by
    rw [hζ₀, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hη0 : 0 < ‖η‖ := by
    by_contra! h0
    rw [le_antisymm h0 (norm_nonneg _), div_zero] at hz1
    linarith [h.r_pos]
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨e₀, rfl⟩ : ∃ e₀, R = {e₀} := Multiset.card_eq_one.1 (by
    have := congrArg Multiset.card hR
    rw [card_points, Multiset.card_cons] at this
    omega)
  have hPmk : e₂.symm q = SymmetricProductSpace.mk ![z, e₀] := SymmetricProductSpace.ext (by
    rw [hR, points_mk]
    simp [List.ofFn_succ]
    rfl)
  have hPn : SymmetricProductSpace.mk ![z, e₀] ∈ neckPairs l β (crossNbhd 1) := by
    rw [← hPmk, ← he₂.source_eq]
    exact hP
  have hηε : ‖η‖ < ε := by
    have h1 : r * ‖η‖ ≤ l := (le_div_iff₀ hη0).1 hz1
    have h2 := (div_le_iff₀ h.r_pos).1 h.div_le
    nlinarith [h.range.pos, h.r_pos]
  have hblend2 : (torusBlend l β (ζ₀, e₀)).2 ∈ crossNbhd 1 :=
    squeezeSum_eq_blend h hC hPn hηε ▸ hPn.2
  have hinv : (l : ℂ) / ζ₀ = η := div_div_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne')
  have hζr : r ≤ ‖ζ₀‖ ∧ ‖ζ₀‖ ≤ 2 * r := hζn ▸ ⟨hz1, hz2⟩
  obtain ⟨-, hv⟩ := he₂.apply_blend ζ₀ e₀ (by linarith [hζr.1, h.r_pos])
    (by linarith [hζr.2, h.le_eighth]) hblend2
  rw [hinv, hη, centredProj_centredLift, ← hPmk, e₂.right_inv (he₂.target_eq ▸ hq)] at hv
  exact ⟨(ζ₀, e₀), hζr.1, hζr.2, hv.symm⟩

variable [Nonempty X] {O : Set (SymmetricProductSpace X (m + 1))}
  (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
    (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
  {N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ)}
include hsplit

/-- **The inner tuples of the model in parameters.**  In the parameters the complex structure is
`i` off the annulus of the cut-off and the conjugate of `i` by the untwist near it. -/
theorem exists_plainInnerChart (hc : IsShrunkCoordinate c c₀ l)
    (h : IsPairScale B ε M (l / 4) r β) (hlr : 8 * l ≤ r) (hl : 8 * l ≤ 1) (hO : IsOpen O)
    (hN : IsUntwist (l / 4) r β N) :
    ∃ H : OpenPartialHomeomorph (SymmetricProductSpace X m × (ℂ × AngleTorus))
        (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)),
      H.source = othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1) ∧
      H.target = innerTargets c c₀ l β O ∧
      ContMDiffOn (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ H H.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) ∞ H.symm H.target ∧
      (∀ q ∈ H.source, 2 * r ≤ ‖q.2.1‖ → H q =
        gluePoint (oldMap c) (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2)) ∧
      (∀ q ∈ H.source, ‖q.2.1‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖q.2.1‖ →
        ∀ v : (Fin m → ℂ) × (ℂ × ℂ),
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
              (Complex.I • v : (Fin m → ℂ) × (ℂ × ℂ)) =
            Complex.I • (show Fin (m + 1 + 1) → ℂ from
              mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q v)) ∧
      (∀ q ∈ H.source, q.2 ∈ bandPairs r → ∀ v : (Fin m → ℂ) × (ℂ × ℂ),
        mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
            (zoneField (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => N q.2) q v) =
          Complex.I • (show Fin (m + 1 + 1) → ℂ from
            mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q v)) ∧
      (∀ q ∈ H.source, torusSum (pinchMap c (neckFunction c₀ β l)) (H q) = q.2.2) ∧
      ∀ q ∈ H.source, ∃ P : Multiset (ModelSurface c), (∀ z ∈ P, z ∈ innerSide c c₀ 1) ∧
        points (H q) = (points q.1).map (oldMap c) + P := by
  obtain ⟨e₂, E, H, he₂, hEd, hEi, hEs, hEn, hHs, hHp, hHt, hH, hH', hHI⟩ :=
    hc.exists_modelInnerChart hsplit h (by linarith [hc.pos]) hl hO
  have hr := h.r_pos
  have hr8 := h.le_eighth
  have hl4 : 0 < l / 4 := h.pos
  -- the values deep in the neck
  have hdeep : ∀ (x : SymmetricProductSpace X m) (p : ℂ × AngleTorus), r / 2 ≤ ‖p.1‖ →
      ‖p.1‖ < 1 → (torusBlend (l / 4) β p).2 ∈ crossNbhd 1 →
      H (x, torusBlend (l / 4) β p) =
        gluePoint (oldMap c) (appendPoint (x, (c₀.coord 0).symm p.1), newMap c p.2) := by
    intro x p hζ h1 hmem
    obtain ⟨hp, hv⟩ := he₂.apply_blend p.1 p.2 hζ h1 hmem
    obtain ⟨-, hen⟩ := hc.offLattice_of_torusBlend_mem h.cutoff hlr hζ hmem
    refine SymmetricProductSpace.ext ?_
    rw [hHp, show torusBlend (l / 4) β p = torusBlend (l / 4) β (p.1, p.2) from rfl, ← hv,
      e₂.left_inv hp, points_gluePoint, points_appendPoint, Multiset.map_cons, points_mk]
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    show (points x).map (oldMap c) +
      Multiset.map E (↑[centredProj (((l / 4 : ℝ) : ℂ) / p.1), p.2]) = _
    rw [Multiset.map_coe, List.map_cons, List.map_cons, List.map_nil,
      hEd p.1 (by linarith [hc.pos]) h1, hEn hen, ← Multiset.cons_coe, ← Multiset.cons_coe,
      Multiset.coe_nil, Multiset.cons_zero, Multiset.add_cons, add_comm, Multiset.singleton_add,
      Multiset.cons_swap]
  -- off the annulus
  have hoff : ∀ q ∈ H.source, ‖q.2.1‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖q.2.1‖ →
      ¬ HasBandPoint (l / 4) r (e₂.symm q.2) := by
    intro q hq hq' hband
    obtain ⟨p, hp1, hp2, hpq⟩ := exists_torusBlend_eq_of_hasBandPoint h he₂ (hHs ▸ hq).2 hband
    have hcross : (torusBlend (l / 4) β (p.1, p.2)).2 ∈ crossNbhd 1 := hpq ▸ (hHs ▸ hq).2.2
    obtain ⟨hlat, -⟩ := hc.offLattice_of_torusBlend_mem h.cutoff hlr (by linarith) hcross
    have hp0 : 0 < ‖p.1‖ := hr.trans_le hp1
    obtain ⟨hclose, -⟩ := h.range.close (l / 4) β p.1 (centredLift p.2) hl4
      (norm_pos_iff.1 hp0) (by
        have h1 := (div_le_iff₀ hr).1 h.div_le
        nlinarith [h.range.pos]) hlat (h.cutoff.mem_Icc _)
      (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
    rw [← hpq] at hq'
    have h2 : ‖(torusBlend (l / 4) β p).1 - p.1‖ ≤ l / 4 := hclose
    have h3 := norm_le_norm_add_norm_sub' (torusBlend (l / 4) β p).1 p.1
    have h4 := norm_le_norm_add_norm_sub' p.1 (torusBlend (l / 4) β p).1
    rw [norm_sub_rev] at h4
    rcases hq' with hq' | hq' <;> linarith
  refine ⟨H, hHs, hHt, hH, hH', fun q hq hq2 => ?_, fun q hq hq' => hHI q hq (hoff q hq hq'),
    fun q hq hb v => ?_, fun q hq => ?_, fun q hq => ⟨_, fun z hz => ?_, hHp q⟩⟩
  rotate_left 2
  · have hq' := hHs ▸ hq
    have hP : e₂.symm q.2 ∈ e₂.source := e₂.map_target (he₂.target_eq ▸ hq'.2)
    have hsum : torusSum (pinchMap c (neckFunction c₀ β l)) (H q) =
        squeezeSum (l / 4) β (e₂.symm q.2) := by
      refine torusSum_eq_of_points (hHp q) (fun z hz => ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
        have hf := mem_farSide_of_mem_othersTuples hsplit hq'.1 a ha
        refine hc.pinchMap_eq_center h.cutoff (by linarith [hc.pos])
          (hc.mem_oldMap_source fun h' => ?_) fun h' => ?_
        · linarith [norm_coord_of_mem_farSide hf h'.1, h'.2, hc.le_one]
        · linarith [norm_coord_of_mem_farSide hf h', h.cutoff.le_one]
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun z hz =>
          hc.pinchMap_innerChart h.cutoff (by linarith [hc.pos]) hEs hEn hEd ?_
        rw [he₂.source_eq] at hP
        exact hEs ▸ hP.1 z hz
    rw [hsum, ← he₂.snd_eq _ hP, e₂.right_inv (he₂.target_eq ▸ hq'.2)]
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have hP : e₂.symm q.2 ∈ e₂.source := e₂.map_target (he₂.target_eq ▸ (hHs ▸ hq).2)
    rw [he₂.source_eq] at hP
    exact hEi w (hEs ▸ hP.1 w hw)
  · have hq1 := hHs ▸ hq
    have hid : torusBlend (l / 4) β q.2 = q.2 :=
      torusBlend_of_eq_zero _ (h.cutoff.eq_zero _ hq2)
    have := hdeep q.1 q.2 (by linarith) (mem_ball_zero_iff.1 hq1.2.1) (by rw [hid]; exact hq1.2.2)
    rwa [hid] at this
  by_cases hlow : ‖q.2.1‖ < 3 * r / 4
  · rw [← hHI q hq (hoff q hq (Or.inl hlow)) v]
    refine congrArg _ (Prod.ext rfl ?_)
    show conjI (N q.2) v.2 = Complex.I • v.2
    rw [conjI_of_commute (isUnit_one_add_of_norm_le (hN.norm_le _ hb)) (hN.comm _ hb (Or.inl hlow))]
    rfl
  obtain ⟨p, ⟨hp1, hp2⟩, hlat, hpq, hN1, hN2⟩ := hN.exists_eq q.2 hb (not_lt.1 hlow)
  have hqs := hHs ▸ hq
  -- the derivative of the blend
  have hp0 : 0 < ‖p.1‖ := by linarith
  obtain ⟨-, -, D, hD, hDf, -⟩ := h.range.close (l / 4) β p.1 (centredLift p.2) hl4
    (norm_pos_iff.1 hp0) (by
      have h1 := (div_le_iff₀ hr).1 h.div_le
      nlinarith [h.range.pos]) hlat (h.cutoff.mem_Icc _)
    (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
  have htw : ContinuousLinearMap.id ℝ (ℂ × ℂ) + D = 1 + blendTwist (l / 4) β p := by
    rw [blendTwist, hDf.fderiv, add_sub_cancel_left]
    rfl
  rw [centredProj_centredLift, htw] at hD
  -- the chart of the zone
  set F := neckZoneChart (m := m) c c₀ r with hF
  have hF' : ∀ q, F q = gluePoint (oldMap c)
      (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2) := fun q =>
    (congrFun (IsNeckZone.gluePoint_eq_neckZoneChart (c := c) (c₀ := c₀) (r := r) (m := m)) q).symm
  set q₀ : SymmetricProductSpace X m × (ℂ × AngleTorus) := (q.1, p) with hq₀
  have hq₀F : q₀ ∈ F.source := by
    refine (mem_neckZoneChart_source_iff hc hlr (by linarith)).2
      ⟨mem_farSide_of_mem_othersTuples hsplit hqs.1, ⟨hp1, hp2⟩, ?_⟩
    rintro ⟨w, hw, hwp⟩
    rw [torusCoord_symm_eq, ← centredProj_centredLift p.2] at hwp
    have h1 := mem_offLattice.1 hlat _ ((centredProj_eq_iff _ _).1 hwp)
    rw [sub_sub_cancel, norm_div, Complex.norm_ofNat] at h1
    rw [mem_closedBall_zero_iff] at hw
    linarith
  have hFI : ∀ u : (Fin m → ℂ) × (ℂ × ℂ),
      mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) F q₀
          (Complex.I • u : (Fin m → ℂ) × (ℂ × ℂ)) =
        Complex.I • (show Fin (m + 1 + 1) → ℂ from
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) F q₀ u) := fun u =>
    zoneDeriv_smul_I _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1 hq₀F u
  have hbase : (q₀.1, torusBlend (l / 4) β q₀.2) = q := Prod.ext rfl hpq
  have hev : F =ᶠ[𝓝 q₀] fun q => H (q.1, torusBlend (l / 4) β q.2) := by
    have hcs : ContinuousAt (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        (torusBlend (l / 4) β q.2).2) q₀ :=
      continuousAt_snd.comp (ContinuousAt.comp (x := q₀) (g := torusBlend (l / 4) β) hD.1
        continuousAt_snd)
    have hcn : ContinuousAt (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => ‖q.2.1‖) q₀ :=
      (continuous_fst.comp continuous_snd).norm.continuousAt
    filter_upwards [hcs.preimage_mem_nhds ((isOpen_crossNbhd 1).mem_nhds
      (show (torusBlend (l / 4) β p).2 ∈ crossNbhd 1 from hpq ▸ hqs.2.2)),
      hcn.eventually (eventually_gt_nhds hp1),
      hcn.eventually (eventually_lt_nhds (show ‖p.1‖ < 1 by linarith))] with q' h1 h2 h3
    rw [hF']
    exact (hdeep q'.1 q'.2 (le_of_lt h2) h3 h1).symm
  have hHd : HasMFDerivAt (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H
      (q₀.1, torusBlend (l / 4) β q₀.2)
      (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q) := by
    rw [hbase]
    exact ((hH.mdifferentiableOn (by simp)).mdifferentiableAt
      (H.open_source.mem_nhds hq)).hasMFDerivAt
  have hΓd : HasMFDerivAt (zoneModel m) (zoneModel m)
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        (q.1, torusBlend (l / 4) β q.2)) q₀
      ((ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ)).prod
        ((1 + blendTwist (l / 4) β p).comp (ContinuousLinearMap.snd ℝ (Fin m → ℂ) (ℂ × ℂ)))) :=
    (hasMFDerivAt_fst q₀).prodMk (HasMFDerivAt.comp q₀ hD (hasMFDerivAt_snd q₀))
  have hFd := ((HasMFDerivAt.comp q₀ hHd hΓd).congr_of_eventuallyEq hev).mfderiv
  -- the derivative of the parameters in terms of that of the chart of the zone
  have hHF : ∀ (v₁ : Fin m → ℂ) (u : ℂ × ℂ),
      (show Fin (m + 1 + 1) → ℂ from mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
          ((v₁, u) : (Fin m → ℂ) × (ℂ × ℂ))) =
        mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) F q₀
          ((v₁, (1 + N q.2) u) : (Fin m → ℂ) × (ℂ × ℂ)) := fun v₁ u =>
    ((ContinuousLinearMap.ext_iff.1 hFd (v₁, (1 + N q.2) u)).trans
      (congrArg (fun w : ℂ × ℂ => mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
        ((v₁, w) : (Fin m → ℂ) × (ℂ × ℂ))) (ContinuousLinearMap.ext_iff.1 hN2 u))).symm
  refine (hHF (Complex.I • v.1) (conjI (N q.2) v.2)).trans ?_
  rw [hHF v.1 v.2, ← hFI]
  exact congrArg _ (Prod.ext rfl (ContinuousLinearMap.ext_iff.1
    (one_add_mul_conjI (isUnit_one_add_of_norm_le (hN.norm_le _ hb))) v.2))

end FurtherTheory.FloerNaturality

end
