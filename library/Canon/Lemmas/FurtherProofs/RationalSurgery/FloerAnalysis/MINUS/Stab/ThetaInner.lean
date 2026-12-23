/-
The map to the split model of a long neck at the inner tuples.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ThetaInnerCharts

/-!
# The map at the inner tuples

An inner tuple with a point of the torus near the cross goes to the tuple of its far points with
the pair of points inside the unit circle that the chart of the pairs gives.  This extends the map
at the outer tuples and carries the path of the disjoint union to a path on the model that is `i`
off the annulus and the conjugate by the blend on it.

## Main results

* `FloerAnalysis.Stab.IsShrunkCoordinate.exists_innerMap`: the map.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c c₀ : BoundaryCoordinates X 1} {B ε M r l : ℝ} {β : ℂ → ℝ}

omit [Nonempty X] [RiemannSurface X] in
/-- A point of the torus whose blend with a point deep in the neck is near the cross is off the
centre. -/
theorem IsShrunkCoordinate.offLattice_of_torusBlend_mem (hc : IsShrunkCoordinate c c₀ l)
    (hβ : IsNeckCutoff β B r) (hlr : 8 * l ≤ r) {ζ : ℂ} {e : AngleTorus} (hζ : r / 2 ≤ ‖ζ‖)
    (he : (torusBlend (l / 4) β (ζ, e)).2 ∈ crossNbhd 1) :
    centredLift e ∈ offLattice torusPeriods 1 ∧ e ∈ (newMap c).source := by
  have h2 := mem_offLattice_of_proj_mem (C := crossNbhd 1)
    (fun y hy => centredLift_mem_offLattice_crossNbhd hy)
    (s := centredLift e + (β ζ : ℂ) * (((l / 4 : ℝ) : ℂ) / ζ)) he
  have hsh := norm_shift_le hβ hc.pos.le hlr hζ
  have hmem : centredLift e ∈ offLattice torusPeriods 1 :=
    offLattice_mono (by norm_num : (1 : ℝ) ≤ 2 - 1 / 16) (mem_offLattice_of_norm_sub_le h2
      (by rwa [sub_add_cancel_left, norm_neg]))
  refine ⟨hmem, ?_⟩
  rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le]
  have h1 := mem_offLattice.1 hmem 0 (zero_mem _)
  rw [sub_zero] at h1
  linarith

/-- **The map at the inner tuples.** -/
theorem IsShrunkCoordinate.exists_innerMap {d m : ℕ} (hd : d = m + 1)
    (hc : IsShrunkCoordinate c c₀ l) (h : IsPairScale B ε M (l / 4) r β) (hlr : 8 * l ≤ r)
    (hl : 8 * l ≤ 1) {O : Set (SymmetricProductSpace X d)} (hO : IsOpen O)
    (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
      points x = b ::ₘ points x₃ ∧ (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧
        ∀ a ∈ points x₃, a ∈ farSide c₀) :
    ∃ Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
        (SymmetricProductSpace (ModelSurface c) (d + 1)),
      Θ.source = (fun p : SymmetricProductSpace X d × AngleTorus => sumTuple p.1 p.2) ''
        (innerTuples c₀ O ×ˢ crossNbhd 1) ∧
      Θ.target = innerTargets c c₀ l β O ∧
      (∀ x ∈ innerTuples c₀ O, x ∈ outerTuples c₀ r → ∀ e ∈ crossNbhd 1,
        Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e)) ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target ∧
      (∀ y ∈ Θ.source, ∀ a ∈ (oldMap c).source, oldMap c a ∉ innerSide c c₀ 1 →
        (oldMap c a ∈ points (Θ y) ↔ Sum.inl a ∈ points y)) ∧
      ∀ (J : ℝ → ∀ x : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (J' : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
          TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y),
        IsThetaPath c c₀ r l β O J J' →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
          mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumPath J s y v) =
            J' s (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v) := by
  classical
  subst hd
  have hC : ∀ y ∈ crossNbhd 1, centredLift y ∈ offLattice torusPeriods 2 :=
    fun y hy => centredLift_mem_offLattice_crossNbhd hy
  obtain ⟨G, hGs, hGv, hGt, hG, hG', hGI, hGJ⟩ := exists_sumInnerChart hsplit hc.target₀ hO
  obtain ⟨e₂, E, H, he₂, hEd, hEi, hEs, hEn, hHs, hHp, hHt, hH, hH', hHI⟩ :=
    hc.exists_modelInnerChart hsplit h (by linarith [hc.pos]) hl hO
  set Θ := G.symm.trans H with hΘ
  have hGH : ∀ q, q ∈ G.source ↔ q ∈ H.source := fun q => by rw [hGs, hHs]
  have hsrc : Θ.source = G.target := by
    rw [hΘ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, inter_eq_left]
    exact fun y hy => (hGH _).1 (G.map_target hy)
  have htgt : Θ.target = H.target := by
    rw [hΘ, OpenPartialHomeomorph.trans_target, inter_eq_left]
    exact fun y hy => (hGH _).2 (H.map_target hy)
  have hval : ∀ q ∈ G.source, Θ (G q) = H q := fun q hq => by
    show H (G.symm (G q)) = _
    rw [G.left_inv hq]
  have hsm : ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ Θ Θ.source := by
    rw [hsrc]
    exact hH.comp hG' fun y hy => (hGH _).1 (G.map_target hy)
  have hdata : ∀ q ∈ G.source, (∀ a ∈ points q.1, a ∈ farSide c₀ ∧ a ∈ (oldMap c).source ∧
      oldMap c a ∉ innerSide c c₀ 1) ∧ ‖q.2.1‖ < 1 ∧ q.2.1 ∈ (c₀.coord 0).target ∧
      q.2.2 ∈ crossNbhd 1 ∧ e₂.symm q.2 ∈ e₂.source := by
    intro q hq
    rw [hGs] at hq
    have hζ : ‖q.2.1‖ < 1 := mem_ball_zero_iff.1 hq.2.1
    refine ⟨fun a ha => ?_, hζ, by rw [hc.target₀, mem_ball_zero_iff]; linarith, hq.2.2,
      e₂.map_target (he₂.target_eq ▸ hq.2)⟩
    have hf := mem_farSide_of_mem_othersTuples hsplit hq.1 a ha
    have ha' : a ∈ (oldMap c).source := hc.mem_oldMap_source fun h' => by
      linarith [norm_coord_of_mem_farSide hf h'.1, h'.2, hc.le_one]
    exact ⟨hf, ha', fun hi => (collapseDisc_of_mem_farSide hf).1
      ((hc.oldMap_mem_innerSide_iff (by linarith) ha').1 hi)⟩
  have hdeep : ∀ (x : SymmetricProductSpace X m) (ζ : ℂ) (e : AngleTorus), r / 2 ≤ ‖ζ‖ →
      ‖ζ‖ < 1 → (torusBlend (l / 4) β (ζ, e)).2 ∈ crossNbhd 1 →
      H (x, torusBlend (l / 4) β (ζ, e)) =
        gluePoint (oldMap c) (appendPoint (x, (c₀.coord 0).symm ζ), newMap c e) := by
    intro x ζ e hζ h1 hmem
    obtain ⟨hp, hv⟩ := he₂.apply_blend ζ e hζ h1 hmem
    obtain ⟨-, hen⟩ := hc.offLattice_of_torusBlend_mem h.cutoff hlr hζ hmem
    refine SymmetricProductSpace.ext ?_
    rw [hHp, ← hv, e₂.left_inv hp, points_gluePoint, points_appendPoint, Multiset.map_cons,
      points_mk]
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    show (points x).map (oldMap c) + Multiset.map E (↑[centredProj (((l / 4 : ℝ) : ℂ) / ζ), e]) = _
    rw [Multiset.map_coe, List.map_cons, List.map_cons, List.map_nil,
      hEd ζ (by linarith [hc.pos]) h1, hEn hen, ← Multiset.cons_coe, ← Multiset.cons_coe,
      Multiset.coe_nil, Multiset.cons_zero, Multiset.add_cons, add_comm, Multiset.singleton_add,
      Multiset.cons_swap]
  refine ⟨Θ, by rw [hsrc, hGt], by rw [htgt, hHt], fun x hx hxo e he => ?_, hsm, ?_,
    fun y hy a ha hai => ?_, fun J J' hJ' hJ s hs y hy v => ?_⟩
  · have hy : sumTuple x e ∈ G.target := hGt ▸ ⟨(x, e), ⟨hx, he⟩, rfl⟩
    obtain ⟨q, hq, hqy⟩ : ∃ q ∈ G.source, G q = sumTuple x e :=
      ⟨_, G.map_target hy, G.right_inv hy⟩
    obtain ⟨hfar, hζ, hζt, hqe, -⟩ := hdata q hq
    set Zs := splitChart (d := m + 1) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X)
    have hmem : ∀ (z : SymmetricProductSpace X (m + 1)) (w : AngleTorus),
        (z, Sum.inr w) ∈ Zs.source := fun z w =>
      (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, w, rfl⟩
    have hinj := Zs.injOn (hmem _ q.2.2) (hmem x e) ((hGv q).symm.trans hqy)
    obtain ⟨rfl, he'⟩ := Prod.mk.inj hinj
    obtain rfl := Sum.inr_injective he'
    have hout := (notMem_disc_iff hc.target₀ (by linarith [h.le_eighth])).1
      (hxo _ (by rw [points_appendPoint]; exact Multiset.mem_cons_self _ _))
      ((c₀.coord 0).map_target hζt)
    rw [(c₀.coord 0).right_inv hζt] at hout
    have hblend : torusBlend (l / 4) β (q.2.1, q.2.2) = q.2 :=
      torusBlend_of_eq_zero _ (h.cutoff.eq_zero _ hout.le)
    rw [← hqy, hval q hq]
    have := hdeep q.1 q.2.1 q.2.2 (by linarith [h.cutoff.pos]) hζ (hblend.symm ▸ hqe)
    rwa [hblend] at this
  · rw [htgt]
    exact hG.comp hH' fun y hy => (hGH _).2 (H.map_target hy)
  · rw [hsrc] at hy
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ G.source, G q = y := ⟨_, G.map_target hy, G.right_inv hy⟩
    obtain ⟨hfar, hζ, hζt, -, hP⟩ := hdata q hq
    rw [hval q hq, hHp, hGv, sumTuple, points_gluePoint, points_appendPoint, Multiset.map_cons,
      Multiset.mem_add, Multiset.mem_cons, Multiset.mem_cons]
    constructor
    · rintro (hm | hm)
      · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 hm
        obtain rfl := (oldMap c).injOn (hfar b hb).2.1 ha hba
        exact Or.inr (Or.inr (Multiset.mem_map_of_mem _ hb))
      · obtain ⟨z, hz, hza⟩ := Multiset.mem_map.1 hm
        refine absurd (hza ▸ hEi z ?_) hai
        rw [he₂.source_eq] at hP
        rw [hEs]
        exact hP.1 z hz
    · rintro (h' | h' | h')
      · exact absurd h' Sum.inl_ne_inr
      · obtain rfl := Sum.inl_injective h'
        exact absurd ((hc.oldMap_mem_innerSide_iff (by linarith) ha).2
          ⟨(c₀.coord 0).map_target hζt, by rw [(c₀.coord 0).right_inv hζt]; exact hζ⟩) hai
      · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 h'
        obtain rfl := Sum.inl_injective hba
        exact Or.inl (Multiset.mem_map_of_mem _ hb)
  · rw [hsrc] at hy
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ G.source, G q = y := ⟨_, G.map_target hy, G.right_inv hy⟩
    obtain ⟨hfar, hζ, hζt, hqe, hP⟩ := hdata q hq
    have hqH := (hGH q).1 hq
    have key : ∀ u : (Fin m → ℂ) × (ℂ × ℂ),
        mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
            (Complex.I • u : (Fin m → ℂ) × (ℂ × ℂ)) =
          J' s (H q) (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q u) := by
      intro u
      by_cases hband : HasBandPoint (l / 4) r (e₂.symm q.2)
      swap
      · rw [hHI q hqH hband u]
        refine (hJ'.eq_I_of_two s hs _ ?_ (fun a ha ha₀ h1 h2 hmem => hband ?_) _).symm
        · exact ((hHt ▸ H.map_source hqH) : H q ∈ innerTargets c c₀ l β O).1
        · rw [hHp, Multiset.mem_add] at hmem
          rcases hmem with hm | hm
          · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 hm
            obtain rfl := (oldMap c).injOn (hfar b hb).2.1 ha hba
            linarith [norm_coord_of_mem_farSide (hfar b hb).1 ha₀, h.le_eighth]
          · obtain ⟨z, hz, hza⟩ := Multiset.mem_map.1 hm
            have hP' := hP
            rw [he₂.source_eq] at hP'
            have hzs : z ∈ E.source := by rw [hEs]; exact hP'.1 z hz
            set ξ := c₀.coord 0 a with hξ
            have hl4 : 0 < l / 4 := by linarith [hc.pos]
            have hξ0 : 0 < ‖ξ‖ := h.r_pos.trans_le h1
            have hn : ‖((l / 4 : ℝ) : ℂ) / ξ‖ = l / 4 / ‖ξ‖ := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl4.le]
            have hlift : centredLift (centredProj (((l / 4 : ℝ) : ℂ) / ξ)) =
                ((l / 4 : ℝ) : ℂ) / ξ := centredLift_centredProj (by
              rw [hn, div_lt_iff₀ hξ0]
              nlinarith [Real.pi_gt_three, hc.pos])
            have hms : centredProj (((l / 4 : ℝ) : ℂ) / ξ) ∈ E.source := by
              rw [hEs]
              show l / 4 < _
              rw [hlift, hn, lt_div_iff₀ hξ0]
              nlinarith [h.le_eighth]
            have hze : z = centredProj (((l / 4 : ℝ) : ℂ) / ξ) := E.injOn hzs hms (by
              rw [hza, hEd ξ (by linarith [hc.pos]) (by linarith [h.le_eighth]), hξ,
                (c₀.coord 0).left_inv ha₀])
            refine ⟨z, hz, ?_⟩
            rw [hze, hlift, hn, div_div_cancel₀ hl4.ne']
            exact ⟨h1, h2⟩
      obtain ⟨z, hz, hz1, hz2⟩ := hband
      set η := centredLift z with hη
      set ζ₀ : ℂ := ((l / 4 : ℝ) : ℂ) / η with hζ₀
      have hl4 : 0 < l / 4 := by linarith [hc.pos]
      have hζn : ‖ζ₀‖ = l / 4 / ‖η‖ := by
        rw [hζ₀, norm_div, Complex.norm_real, Real.norm_of_nonneg hl4.le]
      have hη0 : 0 < ‖η‖ := by
        by_contra! h0
        rw [le_antisymm h0 (norm_nonneg _), div_zero] at hz1
        linarith [h.r_pos]
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hz
      obtain ⟨e₀, rfl⟩ : ∃ e₀, R = {e₀} := Multiset.card_eq_one.1 (by
        have := congrArg Multiset.card hR
        rw [card_points, Multiset.card_cons] at this
        omega)
      have hPmk : e₂.symm q.2 = SymmetricProductSpace.mk ![z, e₀] := SymmetricProductSpace.ext (by
        rw [hR, points_mk]
        simp [List.ofFn_succ]
        rfl)
      have hPn : SymmetricProductSpace.mk ![z, e₀] ∈ neckPairs (l / 4) β (crossNbhd 1) := by
        rw [← hPmk, ← he₂.source_eq]
        exact hP
      have hηε : ‖η‖ < ε := by
        have h1 : r * ‖η‖ ≤ l / 4 := (le_div_iff₀ hη0).1 hz1
        have h2 := (div_le_iff₀ h.r_pos).1 h.div_le
        nlinarith [h.range.pos, h.r_pos]
      have hblend2 : (torusBlend (l / 4) β (ζ₀, e₀)).2 ∈ crossNbhd 1 :=
        squeezeSum_eq_blend h hC hPn hηε ▸ hPn.2
      have hinv : ((l / 4 : ℝ) : ℂ) / ζ₀ = η :=
        div_div_cancel₀ (Complex.ofReal_ne_zero.2 hl4.ne')
      have hζr : r ≤ ‖ζ₀‖ ∧ ‖ζ₀‖ ≤ 2 * r := hζn ▸ ⟨hz1, hz2⟩
      have hζ1 : ‖ζ₀‖ < 1 := by linarith [hζr.2, h.le_eighth]
      have hζh : r / 2 < ‖ζ₀‖ := by linarith [hζr.1, h.r_pos]
      obtain ⟨-, hv⟩ := he₂.apply_blend ζ₀ e₀ hζh.le hζ1 hblend2
      rw [hinv, hη, centredProj_centredLift, ← hPmk,
        e₂.right_inv (he₂.target_eq ▸ (hHs ▸ hqH).2)] at hv
      obtain ⟨hoff, hen⟩ := hc.offLattice_of_torusBlend_mem h.cutoff hlr hζh.le hblend2
      have hsmall : l / 4 ≤ ε * ‖ζ₀‖ := by
        rw [hζn, ← mul_div_assoc, le_div_iff₀ hη0]
        nlinarith [h.range.pos]
      obtain ⟨-, -, D, hD, -, -⟩ := h.range.close (l / 4) β ζ₀ (centredLift e₀) hl4
        (norm_pos_iff.1 (by linarith [h.r_pos])) hsmall hoff (h.cutoff.mem_Icc _)
        (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
      rw [centredProj_centredLift] at hD
      set q₀ : SymmetricProductSpace X m × (ℂ × AngleTorus) := (q.1, (ζ₀, e₀)) with hq₀
      set F := fun p : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        gluePoint (oldMap c) (appendPoint (p.1, (c₀.coord 0).symm p.2.1), newMap c p.2.2) with hF
      have hbase : (q₀.1, torusBlend (l / 4) β q₀.2) = q := Prod.ext rfl hv.symm
      have hev : F =ᶠ[𝓝 q₀] fun p => H (p.1, torusBlend (l / 4) β p.2) := by
        have hc2 : ContinuousAt (torusBlend (l / 4) β) q₀.2 := hD.1
        have hcs : ContinuousAt
            (fun p : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
              (torusBlend (l / 4) β p.2).2) q₀ :=
          continuousAt_snd.comp (hc2.comp continuousAt_snd)
        have hcn : ContinuousAt
            (fun p : SymmetricProductSpace X m × (ℂ × AngleTorus) => ‖p.2.1‖) q₀ :=
          (continuous_fst.comp continuous_snd).norm.continuousAt
        filter_upwards [hcs.preimage_mem_nhds ((isOpen_crossNbhd 1).mem_nhds hblend2),
          hcn.eventually (eventually_gt_nhds hζh), hcn.eventually (eventually_lt_nhds hζ1)]
          with p hp1 hp2 hp3
        exact (hdeep p.1 p.2.1 p.2.2 (le_of_lt hp2) hp3 hp1).symm
      have hHd : HasMFDerivAt (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H
          (q₀.1, torusBlend (l / 4) β q₀.2)
          (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q) := by
        rw [hbase]
        exact ((hH.mdifferentiableOn (by simp)).mdifferentiableAt
          (H.open_source.mem_nhds hqH)).hasMFDerivAt
      have hΓd : HasMFDerivAt (zoneModel m) (zoneModel m)
          (fun p : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
            (p.1, torusBlend (l / 4) β p.2)) q₀
          ((ContinuousLinearMap.fst ℝ (Fin m → ℂ) (ℂ × ℂ)).prod
            ((ContinuousLinearMap.id ℝ (ℂ × ℂ) + D).comp
              (ContinuousLinearMap.snd ℝ (Fin m → ℂ) (ℂ × ℂ)))) :=
        (hasMFDerivAt_fst q₀).prodMk (hD.comp q₀ (hasMFDerivAt_snd q₀))
      have hFd := ((HasMFDerivAt.comp q₀ hHd hΓd).congr_of_eventuallyEq hev).mfderiv
      have hΓ : ∀ w, ∃ a, (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) a = w := fun w => by
        have hb := bijective_mfderiv_torusBlend h hζh.le hoff
        rw [hD.mfderiv] at hb
        exact hb.2 w
      obtain ⟨a, ha⟩ := hΓ u.2
      obtain ⟨b, hb⟩ := hΓ (Complex.I • u.2)
      have hzone := hJ'.eq_zone s hs (fun p => appendPoint p) (fun p => points_appendPoint p) q₀
        (hHs ▸ hqH).1 hζr.1 hζr.2 hblend2 u.1 a b (by
          rw [hD.mfderiv]
          exact hb.trans (congrArg (Complex.I • ·) ha).symm)
      have hFq : F q₀ = H q := by
        have := hdeep q₀.1 ζ₀ e₀ hζh.le hζ1 hblend2
        rw [hbase] at this
        exact this.symm
      have e1 : mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) F q₀
          ((u.1, a) : (Fin m → ℂ) × (ℂ × ℂ)) =
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q u :=
        (ContinuousLinearMap.ext_iff.1 hFd (u.1, a)).trans
          (congrArg (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q) (Prod.ext rfl ha))
      have e2 : mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) F q₀
          ((Complex.I • u.1, b) : (Fin m → ℂ) × (ℂ × ℂ)) =
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q
            (Complex.I • u : (Fin m → ℂ) × (ℂ × ℂ)) :=
        (ContinuousLinearMap.ext_iff.1 hFd (Complex.I • u.1, b)).trans
          (congrArg (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) H q) (Prod.ext rfl hb))
      rw [← e2, ← e1, ← hFq]
      exact hzone.symm
    refine Manifold.mfderiv_intertwines_of_comp_eq
      (a := fun u : (Fin m → ℂ) × (ℂ × ℂ) => Complex.I • u)
      (b := fun u => sumPath J s (G q) u) (c := fun u => J' s (Θ (G q)) u) (g := H)
      ((hG.mdifferentiableOn (by simp)).mdifferentiableAt (G.open_source.mem_nhds hq))
      ((hsm.mdifferentiableOn (by simp)).mdifferentiableAt
        (Θ.open_source.mem_nhds (hsrc ▸ G.map_source hq)))
      ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn G hG hG'
        hq).mfderivToContinuousLinearEquiv
        (by simp)).surjective ?_ (fun u => ?_) (fun u => ?_) v
    · filter_upwards [G.open_source.mem_nhds hq] with p hp
      exact hval p hp
    · exact (hGI q hq u).trans (hGJ J s (hJ s hs) (fun x hx => hJ'.eq_I s hs x hx) _
        (G.map_source hq) _).symm
    · rw [hval q hq]
      exact key u

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
