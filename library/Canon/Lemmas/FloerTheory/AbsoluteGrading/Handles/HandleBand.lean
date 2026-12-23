/-
The space between the two new circles of a one-handle lies in the piece.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.PointedHandle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.ThinBand

/-!
# The lunes of a one-handle

When the new circles of a one-handle are the core and the wave of a band, the two open lunes
between them are components of the complement of all circles without basepoint.  A point of a lune
off the piece would come from a component of the first surface; this is either the region of the
basepoint, which would bring the basepoint into the lune, or its frontier brings another circle
there.  So the band between core and wave lies in the piece, and the part of the handle off one new
circle over a connected open set about the feet is connected.

## Main results

* `FloerTheory.AbsoluteGrading.IsPointedHandle.band_mem_piece`: the lunes.
* `FloerTheory.AbsoluteGrading.IsPointedHandle.isPreconnected_diff_lower`: the handle off a circle.
-/

open scoped Manifold ContDiff Real Topology
open Set Function FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {E E' : PointedDiagram} {f : OpenPartialHomeomorph E.Surface E'.Surface}
  {P : Set E.Surface} {K : Set E'.Surface} {a b : Fin E'.d}

/-- The other circles are the carried ones. -/
theorem IsPointedHandle.mem_otherCircles (h : IsPointedHandle E E' f P K a b) {z : E.Surface}
    (hz : z ∈ Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper) (hzP : z ∉ P) :
    f z ∈ otherCircles E'.lower ∅ a ∪ otherCircles E'.upper ∅ b := by
  rcases hz with hz | hz
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨j, hj⟩ : range (f ∘ E.lower i) ∈ range (range ∘ E'.lower) :=
      h.range_lower ▸ mem_insert_of_mem _ ⟨i, rfl⟩
    have hu : f (E.lower i u) ∈ range (E'.lower j) := by
      rw [show range (E'.lower j) = range (f ∘ E.lower i) from hj]
      exact ⟨u, rfl⟩
    exact Or.inl (Or.inr (mem_biUnion
      (fun e : j = a => h.isCarrier.apply_notMem hzP (h.lower_subset (e ▸ hu))) hu))
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨j, hj⟩ : range (f ∘ E.upper i) ∈ range (range ∘ E'.upper) :=
      h.range_upper ▸ mem_insert_of_mem _ ⟨i, rfl⟩
    have hu : f (E.upper i u) ∈ range (E'.upper j) := by
      rw [show range (E'.upper j) = range (f ∘ E.upper i) from hj]
      exact ⟨u, rfl⟩
    exact Or.inr (Or.inr (mem_biUnion
      (fun e : j = b => h.isCarrier.apply_notMem hzP (h.upper_subset (e ▸ hu))) hu))

/-- The circles after the handle are new or carried. -/
theorem IsPointedHandle.mem_image_or_mem_piece (h : IsPointedHandle E E' f P K a b)
    {y : E'.Surface} (hy : y ∈ Manifold3.circleSet E'.lower ∪ Manifold3.circleSet E'.upper) :
    y ∈ f '' (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper) ∨ y ∈ K := by
  rcases hy with hy | hy <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  · have hmem := h.range_lower ▸ mem_range_self (f := range ∘ E'.lower) j
    rcases hmem with e | ⟨i, e⟩
    · exact Or.inr (h.lower_subset (by rw [← e]; exact hj))
    · obtain ⟨u, hu⟩ := (e.symm.subst (motive := fun s : Set E'.Surface => y ∈ s) hj :)
      exact Or.inl ⟨_, Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), hu⟩
  · have hmem := h.range_upper ▸ mem_range_self (f := range ∘ E'.upper) j
    rcases hmem with e | ⟨i, e⟩
    · exact Or.inr (h.upper_subset (by rw [← e]; exact hj))
    · obtain ⟨u, hu⟩ := (e.symm.subst (motive := fun s : Set E'.Surface => y ∈ s) hj :)
      exact Or.inl ⟨_, Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩), hu⟩

/-- **The lunes lie in the piece.** -/
theorem IsPointedHandle.band_mem_piece (h : IsPointedHandle E E' f P K a b)
    {G : ℝ × ℝ → E'.Surface} (hG : IsTranslateBand E' a b G) {p : ℝ × ℝ}
    (hp : p.2 ∈ uIcc 0 (wave (1 / 4, 0) p.1)) : G p ∈ K := by
  set w := wave ((1 / 4 : ℝ), (0 : ℝ))
  have hw : ∀ s, w s = 1 / 4 * Real.sin s := fun s => by simp [w, wave]
  have hwp : Periodic w (2 * π) := fun s => by rw [hw, hw, Real.sin_add_two_pi]
  have hwc : Continuous w := (Isotopy.contDiff_wave _).continuous
  have hwb : ∀ s, |w s| ≤ 1 / 4 := fun s => by
    rw [hw, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
    nlinarith [Real.abs_sin_le_one s]
  have hlt : ∀ q : ℝ × ℝ, q.2 ∈ uIcc 0 (w q.1) → |q.2| < 1 := fun q hq => by
    have h' := abs_sub_left_of_mem_uIcc hq
    rw [sub_zero, sub_zero] at h'
    exact (h'.trans (hwb _)).trans_lt (by norm_num)
  set Z := G '' {q | q.2 ∈ uIcc 0 (w q.1)}
  have hZc : IsClosed Z := by
    suffices e : Z = (fun q : ℝ × ℝ => G (q.1, q.2 * w q.1)) ''
        (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) by
      rw [e]
      exact ((isCompact_Icc.prod isCompact_Icc).image (hG.isBand.contMDiff.continuous.comp
        (continuous_fst.prodMk (continuous_snd.mul (hwc.comp continuous_fst))))).isClosed
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, t⟩, ht, rfl⟩
      set n := toIcoDiv Real.two_pi_pos 0 s
      have hs : s - n * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := Ico_subset_Icc_self (by
        simpa [n, zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 s)
      have hper : G (s - n * (2 * π), t) = G (s, t) :=
        Periodic.sub_int_mul_eq (f := fun x => G (x, t)) (fun x => hG.isBand.periodic x t) n
      rw [mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image'] at ht
      obtain ⟨r, hr, e⟩ := ht
      simp only [zero_add, sub_zero, smul_eq_mul] at e
      refine ⟨(s - n * (2 * π), r), ⟨hs, hr⟩, ?_⟩
      show G (s - n * (2 * π), r * w (s - n * (2 * π))) = _
      rw [hwp.sub_int_mul_eq n, e, hper]
    · rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
      refine ⟨(s, r * w s), ?_, rfl⟩
      show r * w s ∈ uIcc 0 (w s)
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨r, hr, by simp⟩
  -- off all circles the band between core and wave is open
  set C := Manifold3.circleSet E'.lower ∪ Manifold3.circleSet E'.upper
  set Q := G '' {q | 0 < q.2 ∧ q.2 < w q.1 ∨ w q.1 < q.2 ∧ q.2 < 0}
  have hQo : IsOpen Q := by
    have ho : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < w q.1 ∨ w q.1 < q.2 ∧ q.2 < 0} :=
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (hwc.comp continuous_fst))).union
      ((isOpen_lt (hwc.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
    exact isOpen_image_band hG.isBand ho fun q hq => hlt q (hq.elim
      (fun h => Icc_subset_uIcc ⟨h.1.le, h.2.le⟩) fun h => Icc_subset_uIcc' ⟨h.1.le, h.2.le⟩)
  have hsplit : ∀ y ∈ Z, y ∈ Q ∨ y ∈ range (E'.lower a) ∪ range (E'.upper b) := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases h0 : q.2 = 0
    · exact Or.inr (Or.inl (hG.range_core ▸ ⟨q.1, by rw [← h0]⟩))
    by_cases h1 : q.2 = w q.1
    · exact Or.inr (Or.inr (hG.range_wave ▸ ⟨q.1, congrArg G (Prod.ext rfl h1.symm)⟩))
    refine Or.inl ⟨q, ?_, rfl⟩
    rcases mem_uIcc.1 hq with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h2.lt_of_ne (Ne.symm h0), h3.lt_of_ne h1⟩
    · exact Or.inr ⟨h2.lt_of_ne (Ne.symm h1), h3.lt_of_ne h0⟩
  obtain hpQ | hpc := hsplit (G p) (mem_image_of_mem G hp)
  swap
  · exact hpc.elim (fun h' => h.lower_subset h') fun h' => h.upper_subset h'
  by_contra hx
  have hxt : G p ∈ f.target := h.isCarrier.target_eq ▸ hx
  set y := f.symm (G p)
  have hfy : f y = G p := f.right_inv hxt
  have hyP : y ∉ P := fun hy => by
    have := f.map_target hxt
    rw [h.isCarrier.source_eq] at this
    exact this hy
  set D := Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper
  have hQC : Disjoint Q C := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hqC
    have hqlt : |q.2| < 1 := hlt q (hq.elim
      (fun h => Icc_subset_uIcc ⟨h.1.le, h.2.le⟩) fun h => Icc_subset_uIcc' ⟨h.1.le, h.2.le⟩)
    rcases hqC with hqC | hqC <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hqC
    · by_cases e : j = a
      · obtain ⟨s, hs⟩ := hG.range_core ▸ e ▸ hj
        obtain ⟨h2, -⟩ := hG.isBand.injective _ _ (by simp) hqlt hs
        simp only at h2
        rcases hq with h' | h' <;> linarith [h'.1, h'.2]
      · exact hG.notMem q hqlt (Or.inr (Or.inl (Or.inr (mem_biUnion e hj))))
    · by_cases e : j = b
      · obtain ⟨s, hs⟩ := hG.range_wave ▸ e ▸ hj
        obtain ⟨h2, k, hk⟩ := hG.isBand.injective (s, w s) q
          ((hwb s).trans_lt (by norm_num)) hqlt hs
        simp only at h2 hk
        have hws : w s = w q.1 := by
          rw [show s = q.1 + k * (2 * π) by linarith, hwp.int_mul k q.1]
        rcases hq with h' | h' <;> linarith [h'.1, h'.2]
      · exact hG.notMem q hqlt (Or.inr (Or.inr (Or.inr (mem_biUnion e hj))))
  have hyD : y ∉ D := fun hy => by
    refine disjoint_left.1 hQC (hfy ▸ hpQ) ?_
    rcases h.mem_otherCircles hy hyP with h' | h' <;>
      rcases h' with h' | h' <;> first | exact h'.elim | skip
    · exact Or.inl (iUnion₂_subset_iUnion _ _ h')
    · exact Or.inr (iUnion₂_subset_iUnion _ _ h')
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have hDc : IsClosed D :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      (E.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      (E.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed)
  set R := connectedComponentIn Dᶜ y
  have hRo : IsOpen R := hDc.isOpen_compl.connectedComponentIn
  have hyR : y ∈ R := mem_connectedComponentIn hyD
  -- the carried component stays among the points off the circles, so in the lune
  have hoff : ∀ z ∈ R, z ∉ P → f z ∉ C := fun z hz hzP hzC => by
    rcases h.mem_image_or_mem_piece hzC with ⟨z', hz', e⟩ | hK
    · have hz'P : z' ∉ P := fun hP' => connectedComponentIn_subset _ _
        (h.mem_region z' hP' ⟨0, by rw [h.k_eq]; exact one_pos⟩) hz'
      exact connectedComponentIn_subset _ _ hz (h.isCarrier.injOn hzP hz'P e.symm ▸ hz')
    · exact h.isCarrier.apply_notMem hzP hK
  have hlune : f '' (R \ P) ⊆ Q := by
    refine (h.isCarrier.isPreconnected_image hRo isPreconnected_connectedComponentIn
      ).subset_left_of_subset_union (v := Zᶜ) hQo hZc.isOpen_compl ?_ ?_
      ⟨G p, ⟨y, ⟨hyR, hyP⟩, hfy⟩, hpQ⟩
    · rw [disjoint_compl_right_iff_subset]
      exact image_mono fun q hq => hq.elim
        (fun h => Icc_subset_uIcc ⟨h.1.le, h.2.le⟩) fun h => Icc_subset_uIcc' ⟨h.1.le, h.2.le⟩
    · rintro _ ⟨z, ⟨hz, hzP⟩, rfl⟩
      by_cases hzZ : f z ∈ Z
      · refine (hsplit _ hzZ).imp_right fun hc => ?_
        exact absurd (show f z ∈ C from hc.elim (fun h' => Or.inl (mem_iUnion.2 ⟨a, h'⟩))
          fun h' => Or.inr (mem_iUnion.2 ⟨b, h'⟩)) (hoff z hz hzP)
      · exact Or.inr hzZ
  have hQw : ∀ q ∈ Q, q ∉ range E'.w ∪ (otherCircles E'.lower ∅ a ∪ otherCircles E'.upper ∅ b) := by
    rintro _ ⟨q, hq, rfl⟩
    exact hG.notMem q (hlt q (hq.elim
      (fun h => Icc_subset_uIcc ⟨h.1.le, h.2.le⟩) fun h => Icc_subset_uIcc' ⟨h.1.le, h.2.le⟩))
  by_cases hP : ∃ x ∈ P, x ∈ R
  · -- the region of the basepoint
    obtain ⟨x, hxP, hxR⟩ := hP
    have m : Fin E.k := ⟨0, by rw [h.k_eq]; exact one_pos⟩
    have hwR : E.w m ∈ R := by
      have hx' := h.mem_region x hxP m
      show E.w m ∈ connectedComponentIn Dᶜ y
      rw [connectedComponentIn_eq hxR, ← connectedComponentIn_eq hx']
      exact mem_connectedComponentIn (E.w_notMem m)
    refine hQw _ (hlune ⟨_, ⟨hwR, h.notMem_w m⟩, rfl⟩) (Or.inl ?_)
    exact h.map_w ▸ mem_image_of_mem f (mem_range_self m)
  · push Not at hP
    obtain ⟨z, hz, hzR⟩ : ∃ z ∈ closure R, z ∉ R := by
      by_contra hne
      push Not at hne
      have hc : IsClosed R := isClosed_of_closure_subset hne
      have hu := (IsClopen.eq_univ ⟨hc, hRo⟩ ⟨y, hyR⟩)
      have hmem : E.lower ⟨0, E.d_pos⟩ 1 ∈ R := by
        rw [hu]
        exact mem_univ _
      exact (connectedComponentIn_subset Dᶜ y) hmem
        (Or.inl (mem_iUnion.2 ⟨_, mem_range_self _⟩))
    have hzD : z ∈ D := by
      by_contra hzD
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hz _ hDc.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hzD)
      refine hzR ?_
      show z ∈ connectedComponentIn Dᶜ y
      rw [connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
      exact mem_connectedComponentIn hzD
    have hzP : z ∉ P := fun hP' =>
      connectedComponentIn_subset _ _ (h.mem_region z hP' ⟨0, by rw [h.k_eq]; exact one_pos⟩) hzD
    have hfz : f z ∈ Z := hZc.closure_subset_iff.2
      (show f '' R ⊆ Z from by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨q, hq, e⟩ := hlune ⟨x, ⟨hx, fun hx' => hP x hx' hx⟩, rfl⟩
        exact ⟨q, hq.elim (fun h => Icc_subset_uIcc ⟨h.1.le, h.2.le⟩)
          fun h => Icc_subset_uIcc' ⟨h.1.le, h.2.le⟩, e⟩)
      (mem_closure_image (f.continuousAt (by rw [h.isCarrier.source_eq]; exact hzP)) hz)
    obtain ⟨q, hq, e⟩ := hfz
    exact hG.notMem q (hlt q hq) (Or.inr (e ▸ h.mem_otherCircles hzD hzP))

/-- **The handle off a new circle.**  Over a connected open set that holds the feet, the handle
less the new lower circle is connected. -/
theorem IsPointedHandle.isPreconnected_diff_lower (h : IsPointedHandle E E' f P K a b)
    {B : Set E.Surface} (hB : IsOpen B) (hBc : IsPreconnected B) (hPB : P ⊆ B) :
    IsOpen (f '' Bᶜ)ᶜ ∧ K ⊆ (f '' Bᶜ)ᶜ ∧
      IsPreconnected ((f '' Bᶜ)ᶜ \ range (E'.lower a)) := by
  have hBs : Bᶜ ⊆ f.source := fun x hx => h.isCarrier.source_eq ▸ fun hP => hx (hPB hP)
  have hFc : IsClosed (f '' Bᶜ) :=
    (hB.isClosed_compl.isCompact.image_of_continuousOn (f.continuousOn.mono hBs)).isClosed
  have hKN : K ⊆ (f '' Bᶜ)ᶜ := fun y hy ⟨x, hx, e⟩ =>
    h.isCarrier.apply_notMem (fun hP => hx (hPB hP)) (e ▸ hy)
  refine ⟨hFc.isOpen_compl, hKN, ?_⟩
  have : LocallyConnectedSpace E'.Surface := ChartedSpace.locallyConnectedSpace ℂ E'.Surface
  set A := range (E'.lower a)
  have hA : IsClosed A :=
    (isCompact_range (E'.lower_isSmoothEmbedding a).isEmbedding.continuous).isClosed
  set V := (f '' Bᶜ)ᶜ \ A
  have hVo : IsOpen V := hFc.isOpen_compl.sdiff hA
  set T := f '' (B \ P)
  have hT : IsPreconnected T := h.isCarrier.isPreconnected_image hB hBc
  have hTV : T ⊆ V := by
    rintro _ ⟨x, ⟨hxB, hxP⟩, rfl⟩
    refine ⟨?_, fun hA' => h.isCarrier.apply_notMem hxP (h.lower_subset hA')⟩
    rintro ⟨x', hx', e⟩
    exact hx' (h.isCarrier.injOn (fun hP => hx' (hPB hP)) hxP e ▸ hxB)
  -- a component in the piece would be one off the lower circles without a basepoint
  have m : Fin E'.k := ⟨0, by rw [h.k_eq']; exact one_pos⟩
  have hmeet : ∀ x ∈ V, (connectedComponentIn V x ∩ T).Nonempty := by
    intro x hx
    set O := connectedComponentIn V x
    by_contra hne
    have hOK : O ⊆ K := fun y hy => by
      by_contra hyK
      have hyt : y ∈ f.target := h.isCarrier.target_eq ▸ hyK
      have hs := f.map_target hyt
      rw [h.isCarrier.source_eq] at hs
      refine hne ⟨y, hy, f.symm y, ⟨?_, hs⟩, f.right_inv hyt⟩
      by_contra hB'
      exact (connectedComponentIn_subset _ _ hy).1 ⟨_, hB', f.right_inv hyt⟩
    set L := Manifold3.circleSet E'.lower
    have hclosed : IsClosed (O ∪ A) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      rw [closure_union, hA.closure_eq] at hy
      refine hy.elim (fun hy => ?_) Or.inr
      by_cases hyA : y ∈ A
      · exact Or.inr hyA
      have hyV : y ∈ V := ⟨hKN (closure_minimal hOK h.isCarrier.isCompact.isClosed hy), hyA⟩
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy _ hVo.connectedComponentIn
        (mem_connectedComponentIn hyV)
      refine Or.inl ?_
      show y ∈ connectedComponentIn V x
      rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
      exact mem_connectedComponentIn hyV
    have hxL : x ∉ L := fun hxL => by
      rcases h.mem_image_or_mem_piece (Or.inl hxL) with ⟨z, hz, e⟩ | -
      · have hzP : z ∉ P := fun hP' =>
          connectedComponentIn_subset _ _ (h.mem_region z hP' ⟨0, by rw [h.k_eq]; exact one_pos⟩) hz
        exact h.isCarrier.apply_notMem hzP (e ▸ hOK (mem_connectedComponentIn hx))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hxL
        have hxK := hOK (mem_connectedComponentIn hx)
        rcases h.range_lower ▸ mem_range_self (f := range ∘ E'.lower) j with e | ⟨i, e⟩
        · exact hx.2 (show x ∈ A from by rw [show A = range (E'.lower j) from e.symm]; exact hj)
        · obtain ⟨u, hu⟩ := (e.symm.subst (motive := fun s : Set E'.Surface => x ∈ s) hj :)
          have hP' : E.lower i u ∉ P := fun hP' => connectedComponentIn_subset _ _
            (h.mem_region _ hP' ⟨0, by rw [h.k_eq]; exact one_pos⟩)
            (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩))
          exact h.isCarrier.apply_notMem hP' (show f (E.lower i u) ∈ K from
            (show f (E.lower i u) = x from hu).symm ▸ hxK)
    obtain ⟨m', hm', -⟩ := E'.lower_component x hxL
    have hsub : connectedComponentIn Lᶜ x ⊆ O :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (O ∪ A)ᶜ)
        hVo.connectedComponentIn hclosed.isOpen_compl
        (disjoint_compl_right.mono_left subset_union_left)
        (fun y hy => (em (y ∈ O ∪ A)).elim (fun h' => h'.elim Or.inl fun h'' => absurd
          (mem_iUnion.2 ⟨a, h''⟩) (connectedComponentIn_subset _ _ hy)) Or.inr)
        ⟨x, mem_connectedComponentIn hxL, mem_connectedComponentIn hx⟩
    obtain ⟨w₀, ⟨m₀, rfl⟩, e⟩ := h.map_w.symm ▸ mem_range_self (f := E'.w) m'
    exact h.isCarrier.apply_notMem (h.notMem_w m₀) (e ▸ hOK (hsub hm'))
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  exact ⟨connectedComponentIn V x ∪ T ∪ connectedComponentIn V y,
    union_subset (union_subset (connectedComponentIn_subset _ _) hTV)
      (connectedComponentIn_subset _ _),
    Or.inl (Or.inl (mem_connectedComponentIn hx)), Or.inr (mem_connectedComponentIn hy),
    (isPreconnected_connectedComponentIn.union' (hmeet x hx) hT).union'
      ((hmeet y hy).mono fun z hz => ⟨Or.inr hz.2, hz.1⟩) isPreconnected_connectedComponentIn⟩

end FloerTheory.AbsoluteGrading

end
