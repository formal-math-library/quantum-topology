/-
The framed arcs of a star at an end of a piece.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Pieces

/-!
# The ends of the pieces of a set of framed points

A set of oriented framed points that locally consists of framed arcs is cut by finitely many of
its points into pieces.  At each of these points the ends of pieces there correspond to the arcs
of a star: each of these arcs begins in a piece, whose arc is there the arc of the star up to a
change of times.

## Main definitions

* `FurtherTheorems.SLnInjective.IsGerm`: an arc of a star begins in a set.

## Main results

* `FurtherTheorems.SLnInjective.Star.exists_isGerm`: every arc of a star begins in a piece.
* `FurtherTheorems.SLnInjective.IsGerm.exists_lift`: the change of times.
* `FurtherTheorems.SLnInjective.IsGerm.eq_of_side_eq`: two arcs of a star do not begin at one end of a
  piece.
* `FurtherTheorems.SLnInjective.IsPieceArc.exists_isGerm`: at every end of a piece an arc begins.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {p : S × ℝ}
  {Q C C' : Set (S × ℝ)} {γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The arc `k` of a star begins at its centre in the set `C`. -/
def IsGerm (s : Star A p) (k : Fin s.num) (C : Set (S × ℝ)) : Prop :=
  ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Icc (endLo (s.side k) δ) (endHi (s.side k) δ),
    t ≠ endTime (s.side k) → (s.arm k t).proj ∈ C

theorem endTime_mem_Icc_endLo_endHi {b : Bool} {δ : ℝ} (h : 0 ≤ δ) :
    endTime b ∈ Icc (endLo b δ) (endHi b δ) :=
  mem_Icc_endLo_endHi (endTime_mem_Icc b) (by simpa using h)

/-- The outer end of the part of length `δ` of an arc at its end `b`. -/
def farTime (b : Bool) (δ : ℝ) : ℝ := if b then 1 - δ else δ

theorem farTime_mem {b : Bool} {δ : ℝ} (h : 0 < δ) :
    farTime b δ ∈ Icc (endLo b δ) (endHi b δ) ∧ farTime b δ ≠ endTime b := by
  cases b
  · exact ⟨⟨h.le, le_rfl⟩, h.ne'⟩
  · refine ⟨⟨le_rfl, ?_⟩, ?_⟩
    · simp only [farTime, endHi, if_true]
      linarith
    · simp only [farTime, endTime, if_true]
      linarith

theorem Icc_endLo_endHi_mono {b : Bool} {δ δ' : ℝ} (h : δ ≤ δ') :
    Icc (endLo b δ) (endHi b δ) ⊆ Icc (endLo b δ') (endHi b δ') := by
  cases b
  · exact Icc_subset_Icc_right h
  · exact Icc_subset_Icc_left (by simp only [endLo, if_true]; linarith)

theorem isPreconnected_sdiff_endTime (b : Bool) (δ : ℝ) :
    IsPreconnected (Icc (endLo b δ) (endHi b δ) \ {endTime b}) := by
  cases b
  · have : Icc (endLo false δ) (endHi false δ) \ {endTime false} = Ioc 0 δ := Icc_sdiff_left
    rw [this]
    exact isPreconnected_Ioc
  · have : Icc (endLo true δ) (endHi true δ) \ {endTime true} = Ico (1 - δ) 1 := Icc_sdiff_right
    rw [this]
    exact isPreconnected_Ico

omit [IsManifold I ∞ S] in
/-- Pieces with a common point are equal. -/
theorem eq_of_mem_pieces (hC : C ∈ pieces A Q) (hC' : C' ∈ pieces A Q) {x : S × ℝ} (hx : x ∈ C)
    (hx' : x ∈ C') : C = C' := by
  obtain ⟨y, hy, rfl⟩ := hC
  obtain ⟨y', hy', rfl⟩ := hC'
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm

omit [IsManifold I ∞ S] in
theorem subset_of_mem_pieces (hC : C ∈ pieces A Q) : C ⊆ Sigma.fst '' A \ Q := by
  obtain ⟨y, hy, rfl⟩ := hC
  exact connectedComponentIn_subset _ _

/-- Every arc of a star begins in a piece. -/
theorem Star.exists_isGerm (s : Star A p) (hQ : Q.Finite) (k : Fin s.num) :
    ∃ C ∈ pieces A Q, IsGerm s k C := by
  obtain ⟨U, hUo, hp, hU, δ₀, hδ₀, hδU⟩ := s.exists_nhds
  have hT : {t ∈ Icc (0 : ℝ) 1 | (s.arm k t).proj ∈ Q}.Finite :=
    Set.Finite.of_finite_image (f := fun t => (s.arm k t).proj)
      (hQ.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)) ((s.injOn k).mono fun t ht => ht.1)
  have hT' := hT.sdiff (t := {endTime (s.side k)})
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhds_iff.1 (hT'.isClosed.isOpen_compl.mem_nhds
    (show endTime (s.side k) ∈ _ from fun h => h.2 rfl))
  obtain ⟨δ, hδ, hd0, hd1, hd2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ < δ₁ ∧ δ ≤ 1 := by
    refine ⟨min (min δ₀ δ₁) 1 / 2, by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (min δ₀ δ₁) 1, min_le_left δ₀ δ₁, lt_min (lt_min hδ₀ hδ₁) one_pos]
    · linarith [min_le_left (min δ₀ δ₁) 1, min_le_right δ₀ δ₁, lt_min (lt_min hδ₀ hδ₁) one_pos]
    · linarith [min_le_right (min δ₀ δ₁) 1]
  set D := Icc (endLo (s.side k) δ) (endHi (s.side k) δ) \ {endTime (s.side k)}
  have hD : ∀ t ∈ D, t ∈ Icc (0 : ℝ) 1 := fun t ht => Icc_endLo_endHi_subset hd2 ht.1
  have hsub : (fun t => (s.arm k t).proj) '' D ⊆ Sigma.fst '' A \ Q := by
    rintro _ ⟨t, ht, rfl⟩
    have habs := abs_sub_endTime_le ht.1
    refine ⟨⟨_, (hU _ ?_).2 ⟨k, self_mem_framedPoints _ (hD t ht)⟩, rfl⟩, fun htQ => ?_⟩
    · exact hδU k t (hD t ht) (habs.trans_lt hd0)
    · exact h1 (by rw [Metric.mem_ball, Real.dist_eq]; exact habs.trans_lt hd1)
        ⟨⟨hD t ht, htQ⟩, ht.2⟩
  have hfar : farTime (s.side k) δ ∈ D := farTime_mem hδ
  refine ⟨_, ⟨(s.arm k (farTime (s.side k) δ)).proj, hsub ⟨_, hfar, rfl⟩, rfl⟩, δ, hδ, hd2,
    fun t ht hne => ?_⟩
  exact ((isPreconnected_sdiff_endTime (s.side k) δ).image _
    ((s.framed k).1.continuousOn.mono hD)).subset_connectedComponentIn ⟨_, hfar, rfl⟩ hsub
    ⟨t, ⟨ht, hne⟩, rfl⟩

/-- An arc of a star begins in one piece only. -/
theorem IsGerm.unique {s : Star A p} {k : Fin s.num} (h : IsGerm s k C) (h' : IsGerm s k C')
    (hC : C ∈ pieces A Q) (hC' : C' ∈ pieces A Q) : C = C' := by
  obtain ⟨δ, hδ, -, h1⟩ := h
  obtain ⟨δ', hδ', -, h1'⟩ := h'
  have h0 := farTime_mem (b := s.side k) (lt_min hδ hδ')
  exact eq_of_mem_pieces hC hC' (h1 _ (Icc_endLo_endHi_mono (min_le_left _ _) h0.1) h0.2)
    (h1' _ (Icc_endLo_endHi_mono (min_le_right _ _) h0.1) h0.2)

/-- A positive factor. -/
private theorem pos_of_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V} {d a : ℝ}
    (hv : v ≠ 0) (h : v = d • w) (ha : 0 < a) (hw : w = a • v) : 0 < d := by
  rw [hw, smul_smul] at h
  have h1 : (d * a - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  have h2 : d * a = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hv)
  nlinarith

variable [T2Space S]

/-- **An arc of a star that begins in a piece is there the arc of the piece up to a change of
times**, and the piece has its end of the same kind at the centre. -/
theorem IsGerm.exists_lift {s : Star A p} {k : Fin s.num} (h : IsGerm s k C)
    (hγ : IsPieceArc A Q C γ) (hpQ : p ∈ Q) (hCQ : Disjoint C Q) :
    ∃ (δ : ℝ) (φ : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ContDiffOn ℝ ∞ φ (Icc (endLo (s.side k) δ) (endHi (s.side k) δ)) ∧
      StrictMonoOn φ (Icc (endLo (s.side k) δ) (endHi (s.side k) δ)) ∧
      φ (endTime (s.side k)) = endTime (s.side k) ∧
      (∀ t ∈ Icc (endLo (s.side k) δ) (endHi (s.side k) δ), φ t ∈ Icc (0 : ℝ) 1 ∧
        (γ (φ t)).proj = (s.arm k t).proj) ∧
      ∀ t ∈ Icc (endLo (s.side k) δ) (endHi (s.side k) δ),
        0 < derivWithin φ (Icc (endLo (s.side k) δ) (endHi (s.side k) δ)) t := by
  obtain ⟨U, hUo, hp, hU, δ₀, hδ₀, hδU⟩ := s.exists_nhds
  obtain ⟨δ₁, hδ₁, hδ₁1, hC⟩ := h
  obtain ⟨δ, hδ, hd0, hd1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ ≤ δ₁ :=
    ⟨min δ₀ δ₁ / 2, by positivity, by linarith [min_le_left δ₀ δ₁, lt_min hδ₀ hδ₁],
      by linarith [min_le_right δ₀ δ₁, lt_min hδ₀ hδ₁]⟩
  have hd2 : δ ≤ 1 := hd1.trans hδ₁1
  set b := s.side k with hb
  set D := Icc (endLo b δ) (endHi b δ) with hDdef
  have hlt : endLo b δ < endHi b δ := endLo_lt_endHi hδ
  have hD : D ⊆ Icc (0 : ℝ) 1 := Icc_endLo_endHi_subset hd2
  have heD : endTime b ∈ D := endTime_mem_Icc_endLo_endHi hδ.le
  have hcont : ContinuousOn (fun t => (s.arm k t).proj) D := (s.framed k).1.continuousOn.mono hD
  have hK : _root_.IsClosed ((fun t => (γ t).proj) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hγ.framed.1.continuousOn).isClosed
  have hne : (𝓝[D \ {endTime b}] endTime b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have h1 : Ioo (endLo b δ) (endHi b δ) ⊆ D \ {endTime b} := fun t ht =>
      ⟨Ioo_subset_Icc_self ht, ne_endTime_of_mem_Ioo ht⟩
    have h2 := closure_mono h1
    rw [closure_Ioo hlt.ne] at h2
    exact h2 heD
  have hmem : ∀ t ∈ D, ∃ u ∈ Icc (0 : ℝ) 1, (γ u).proj = (s.arm k t).proj := by
    have hin : ∀ t ∈ D \ {endTime b}, (s.arm k t).proj ∈ (fun t => (γ t).proj) '' Icc 0 1 := by
      rintro t ⟨ht, hne⟩
      have := hC t (Icc_endLo_endHi_mono hd1 ht) hne
      rw [← hγ.image_eq] at this
      exact image_mono Ioo_subset_Icc_self this
    intro t ht
    by_cases hte : t = endTime b
    · subst hte
      exact hK.mem_of_tendsto ((hcont _ heD).mono sdiff_subset)
        (eventually_nhdsWithin_of_forall hin)
    · exact hin t ⟨ht, hte⟩
  choose! φ hφ hφγ using hmem
  have hφc : ContinuousOn φ D := by
    have hemb : Topology.IsClosedEmbedding fun t : Icc (0 : ℝ) 1 => (γ t).proj :=
      (continuousOn_iff_continuous_domRestrict.1 hγ.framed.1.continuousOn).isClosedEmbedding
        fun t t' ht => Subtype.ext (hγ.injOn t.2 t'.2 ht)
    rw [continuousOn_iff_continuous_domRestrict] at hcont ⊢
    have h1 : Continuous fun t : D => (⟨φ t, hφ t t.2⟩ : Icc (0 : ℝ) 1) :=
      hemb.isInducing.continuous_iff.2 (hcont.congr fun t => (hφγ t t.2).symm)
    exact continuous_subtype_val.comp h1
  have hφs : ContDiffOn ℝ ∞ φ D := contDiffOn_of_proj_eq (uniqueDiffOn_Icc hlt)
    uniqueDiffOn_Icc_zero_one ((s.framed k).1.mono hD) hγ.framed.1
    (fun r hr => hγ.framed.velocity_ne_zero hr) hφc hφ hφγ
  have hpos : ∀ t ∈ Ioo (endLo b δ) (endHi b δ), 0 < deriv φ t := by
    intro t ht
    have htD := Ioo_subset_Icc_self ht
    have hDn : D ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    obtain ⟨k', t', ht', a, b', c, ha, -, he⟩ := (hU _ (by
      show (γ (φ t)).proj ∈ U
      rw [hφγ t htD]
      exact hδU k t (hD htD) ((abs_sub_endTime_le htD).trans_lt hd0))).1
      (hγ.subset (self_mem_framedPoints γ (hφ t htD)))
    have hp' : (s.arm k t).proj = (s.arm k' t').proj :=
      (hφγ t htD).symm.trans (congrArg Sigma.fst he)
    rcases s.embedded k k' t (hD htD) t' ht' hp' with ⟨rfl, rfl⟩ | h1
    swap
    · exact absurd h1.1 (ne_endTime_of_mem_Ioo ht)
    have hv₁ : @Eq (E × ℝ) (curveVelocity γ (Icc 0 1) (φ t))
        (a • (show E × ℝ from curveVelocity (s.arm k) (Icc 0 1) t)) :=
      congrArg (fun x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2.1)) he
    have hv₂ := curveVelocity_eq_smul (F := s.arm k) (G := γ) (φ := φ) (s := D) (u := Icc 0 1)
      (uniqueDiffOn_Icc hlt t htD) htD
      ((hγ.framed.1 _ (hφ t htD)).mdifferentiableWithinAt (by simp))
      (hφs.differentiableOn (by simp) t htD) hφ hφγ
    have hv₃ : @Eq (E × ℝ) (curveVelocity (s.arm k) D t)
        (curveVelocity (s.arm k) (Icc 0 1) t) :=
      (SLnCut.curveVelocity_of_mem_nhds hDn).trans
        (SLnCut.curveVelocity_of_mem_nhds (mem_of_superset hDn hD)).symm
    rw [← derivWithin_of_mem_nhds hDn]
    exact pos_of_smul ((s.framed k).velocity_ne_zero (hD htD)) (hv₃.symm.trans hv₂) ha hv₁
  have hmono : StrictMonoOn φ D := strictMonoOn_of_deriv_pos (convex_Icc _ _) hφc fun t ht =>
    hpos t (by rwa [interior_Icc] at ht)
  have hpos' : ∀ t ∈ D, 0 < derivWithin φ D t := by
    intro t htD
    have hv₂ := curveVelocity_eq_smul (F := s.arm k) (G := γ) (φ := φ) (s := D) (u := Icc 0 1)
      (uniqueDiffOn_Icc hlt t htD) htD
      ((hγ.framed.1 _ (hφ t htD)).mdifferentiableWithinAt (by simp))
      (hφs.differentiableOn (by simp) t htD) hφ hφγ
    have hv₃ : @Eq (E × ℝ) (curveVelocity (s.arm k) D t)
        (curveVelocity (s.arm k) (Icc 0 1) t) :=
      curveVelocity_eq_of_eqOn (((s.framed k).1.mono hD t htD).mdifferentiableWithinAt (by simp))
        (((s.framed k).1 t (hD htD)).mdifferentiableWithinAt (by simp)) subset_rfl hD
        (fun _ _ => rfl) htD (uniqueDiffOn_Icc hlt t htD).uniqueMDiffWithinAt
    refine lt_of_le_of_ne hmono.monotoneOn.derivWithin_nonneg fun h0 => ?_
    rw [← h0, zero_smul] at hv₂
    exact (s.framed k).velocity_ne_zero (hD htD) (hv₃.symm.trans hv₂)
  refine ⟨δ, φ, hδ, hd2, hφs, hmono, ?_, fun t ht => ⟨hφ t ht, hφγ t ht⟩, hpos'⟩
  have hend : φ (endTime b) = 0 ∨ φ (endTime b) = 1 := by
    by_contra hcon
    rw [not_or] at hcon
    have h1 : (γ (φ (endTime b))).proj ∈ C := by
      rw [← hγ.image_eq]
      exact ⟨_, ⟨lt_of_le_of_ne (hφ _ heD).1 (Ne.symm hcon.1), lt_of_le_of_ne (hφ _ heD).2 hcon.2⟩,
        rfl⟩
    rw [hφγ _ heD, s.proj_end k] at h1
    exact disjoint_left.1 hCQ h1 hpQ
  obtain ⟨hf, hfe⟩ := farTime_mem (b := b) hδ
  have hφf := hφ _ hf
  clear_value b
  cases b
  · rcases hend with h1 | h1
    · exact h1
    · have := hmono heD hf (show (0 : ℝ) < δ from hδ)
      rw [h1] at this
      exact absurd hφf.2 (not_le.2 this)
  · rcases hend with h1 | h1
    · have := hmono hf heD (show 1 - δ < 1 by linarith)
      rw [h1] at this
      exact absurd hφf.1 (not_le.2 this)
    · exact h1

/-- The piece in which an arc of a star begins has an end of the same kind at the centre. -/
theorem IsGerm.proj_end {s : Star A p} {k : Fin s.num} (h : IsGerm s k C)
    (hγ : IsPieceArc A Q C γ) (hpQ : p ∈ Q) (hCQ : Disjoint C Q) :
    (γ (endTime (s.side k))).proj = p := by
  obtain ⟨δ, φ, hδ, -, -, -, h0, h1, -⟩ := h.exists_lift hγ hpQ hCQ
  have := (h1 _ (endTime_mem_Icc_endLo_endHi hδ.le)).2
  rw [h0] at this
  exact this.trans (s.proj_end k)

/-- Two arcs of a star do not begin at one end of a piece. -/
theorem IsGerm.eq_of_side_eq {s : Star A p} {k k' : Fin s.num} (h : IsGerm s k C)
    (h' : IsGerm s k' C) (hγ : IsPieceArc A Q C γ) (hpQ : p ∈ Q) (hCQ : Disjoint C Q)
    (hside : s.side k = s.side k') : k = k' := by
  obtain ⟨δ, φ, hδ, hδ1, hφs, hφm, hφ0, hφ, -⟩ := h.exists_lift hγ hpQ hCQ
  obtain ⟨δ', φ', hδ', hδ1', hφs', hφm', hφ0', hφ', -⟩ := h'.exists_lift hγ hpQ hCQ
  rw [← hside] at hφs' hφm' hφ0' hφ'
  set b := s.side k with hb
  -- a common value of the two changes of times, not at the end
  obtain ⟨t, ht, t', ht', hte, he⟩ : ∃ t ∈ Icc (endLo b δ) (endHi b δ),
      ∃ t' ∈ Icc (endLo b δ') (endHi b δ'), t ≠ endTime b ∧ φ t = φ' t' := by
    have hf := farTime_mem (b := b) hδ
    have hf' := farTime_mem (b := b) hδ'
    have he := endTime_mem_Icc_endLo_endHi (b := b) hδ.le
    have he' := endTime_mem_Icc_endLo_endHi (b := b) hδ'.le
    clear_value b
    cases b
    · have h1 : φ 0 < φ δ := hφm he hf.1 hδ
      have h1' : φ' 0 < φ' δ' := hφm' he' hf'.1 hδ'
      have h0 : φ 0 = 0 := hφ0
      have h0' : φ' 0 = 0 := hφ0'
      rcases le_total (φ δ) (φ' δ') with h2 | h2
      · obtain ⟨t', ht', h3⟩ := intermediate_value_Icc hδ'.le hφs'.continuousOn
          (show φ δ ∈ Icc (φ' 0) (φ' δ') from ⟨by linarith, h2⟩)
        exact ⟨δ, hf.1, t', ht', hf.2, h3.symm⟩
      · obtain ⟨t, ht, h3⟩ := intermediate_value_Icc hδ.le hφs.continuousOn
          (show φ' δ' ∈ Icc (φ 0) (φ δ) from ⟨by linarith, h2⟩)
        refine ⟨t, ht, δ', hf'.1, ?_, h3⟩
        rintro rfl
        rw [show endTime false = 0 from rfl] at h3
        linarith
    · have h1 : φ (1 - δ) < φ 1 := hφm hf.1 he (show 1 - δ < 1 by linarith)
      have h1' : φ' (1 - δ') < φ' 1 := hφm' hf'.1 he' (show 1 - δ' < 1 by linarith)
      have h0 : φ 1 = 1 := hφ0
      have h0' : φ' 1 = 1 := hφ0'
      rcases le_total (φ (1 - δ)) (φ' (1 - δ')) with h2 | h2
      · obtain ⟨t, ht, h3⟩ := intermediate_value_Icc (show 1 - δ ≤ 1 by linarith)
          hφs.continuousOn
          (show φ' (1 - δ') ∈ Icc (φ (1 - δ)) (φ 1) from ⟨h2, by linarith⟩)
        refine ⟨t, ht, 1 - δ', hf'.1, ?_, h3⟩
        rintro rfl
        rw [show endTime true = 1 from rfl] at h3
        linarith
      · obtain ⟨t', ht', h3⟩ := intermediate_value_Icc (show 1 - δ' ≤ 1 by linarith)
          hφs'.continuousOn
          (show φ (1 - δ) ∈ Icc (φ' (1 - δ')) (φ' 1) from ⟨h2, by linarith⟩)
        exact ⟨1 - δ, hf.1, t', ht', hf.2, h3.symm⟩
  have h1 : (s.arm k t).proj = (s.arm k' t').proj := by
    rw [← (hφ t ht).2, ← (hφ' t' ht').2, he]
  rcases s.embedded k k' t (Icc_endLo_endHi_subset hδ1 ht) t' (Icc_endLo_endHi_subset hδ1' ht') h1
    with h2 | h2
  · exact h2.1
  · exact absurd h2.1 hte

/-- At every end of a piece an arc of the star there begins. -/
theorem IsPieceArc.exists_isGerm (hγ : IsPieceArc A Q C γ) (s : Star A p) (hQ : Q.Finite)
    (hC : C ∈ pieces A Q) {b : Bool} (hb : (γ (endTime b)).proj = p) :
    ∃ k, s.side k = b ∧ IsGerm s k C := by
  have hpQ : p ∈ Q := hb ▸ hγ.mem_end b
  have hCQ : Disjoint C Q := disjoint_left.2 fun x hx => (subset_of_mem_pieces hC hx).2
  obtain ⟨U, hUo, hp, hU, δ₀, hδ₀, hδU⟩ := s.exists_nhds
  choose C' hC' hg using fun k => s.exists_isGerm hQ k
  choose δ hδ hδ1 hδC using hg
  set K : Set (S × ℝ) := ⋃ k, (fun t => (s.arm k t).proj) ''
    (Icc 0 1 \ {t | |t - endTime (s.side k)| < δ k})
  have hK : _root_.IsClosed K := isClosed_iUnion_of_finite fun k => s.isClosed_image k
    (isClosed_Icc.sdiff (isOpen_lt (by fun_prop) continuous_const)) sdiff_subset
  have hpK : p ∉ K := by
    intro hc
    obtain ⟨k, t, ht, he⟩ := mem_iUnion.1 hc
    rw [s.eq_endTime k ht.1 he] at ht
    exact ht.2 (by simpa using hδ k)
  -- an inner time of the arc near its end
  obtain ⟨t, ht, htU⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, (γ t).proj ∈ U \ K := by
    have h1 := hγ.framed.1.continuousOn _ (endTime_mem_Icc b)
    have h2 : ∀ᶠ t in 𝓝[Icc 0 1] endTime b, (γ t).proj ∈ U \ K :=
      h1 ((hUo.sdiff hK).mem_nhds (hb.symm ▸ ⟨hp, hpK⟩ : (γ (endTime b)).proj ∈ U \ K))
    have h3 : (𝓝[Ioo 0 1] endTime b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact endTime_mem_Icc b
    exact ((eventually_mem_nhdsWithin.and
      (h2.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self))).exists)
  have htC : (γ t).proj ∈ C := by
    rw [← hγ.image_eq]
    exact ⟨t, ht, rfl⟩
  obtain ⟨k, t', ht', a, b', c, -, -, he⟩ := (hU _ htU.1).1
    (hγ.subset (self_mem_framedPoints γ (Ioo_subset_Icc_self ht)))
  have he' : (γ t).proj = (s.arm k t').proj := congrArg Sigma.fst he
  have hclose : |t' - endTime (s.side k)| < δ k := by
    by_contra hne
    exact htU.2 (mem_iUnion.2 ⟨k, t', ⟨ht', hne⟩, he'.symm⟩)
  have hte : t' ≠ endTime (s.side k) := by
    rintro rfl
    rw [s.proj_end k] at he'
    exact disjoint_left.1 hCQ htC (he' ▸ hpQ)
  have hCk : C = C' k := eq_of_mem_pieces hC (hC' k) htC
    (he' ▸ hδC k t' (mem_Icc_endLo_endHi ht' hclose.le) hte)
  have hgk : IsGerm s k C := ⟨δ k, hδ k, hδ1 k, fun t ht hne => hCk ▸ hδC k t ht hne⟩
  refine ⟨k, ?_, hgk⟩
  have h4 := hγ.injOn (endTime_mem_Icc _) (endTime_mem_Icc b)
    ((hgk.proj_end hγ hpQ hCQ).trans hb.symm)
  rcases hk : s.side k with _ | _ <;> rcases b with _ | _ <;> simp_all [endTime]

end FurtherTheorems.SLnInjective
