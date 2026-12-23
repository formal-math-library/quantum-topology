/-
Families of metrics and perturbations on an orbifold with a long neck, glued from families on its
halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluePerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.EndSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms

/-!
# Glued families

Let the halves of an orbifold with a long neck have families of metrics and perturbations, which
only change off the ends.  They are parts of one family, whose parameters are the pairs of theirs.

## Main definition

* `FurtherProofs.Orbifold.Family.IsLocalOver P π`: the perturbations at a point only depend
  on the connection on the fibre of `π` through this point.

## Main result

* `FurtherProofs.Orbifold.LongNeck.exists_family`: the glued family.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Matrix
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open PropertyP (FormSpace exists_abs_deriv_halfCut_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] [I'.Boundaryless] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [I''.Boundaryless] {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {Λ Λ' Λ'' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

section Metrics

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {j : OpenPartialHomeomorph L M} {G : Λ → T'.Stretch}

/-- The metrics of a smooth family, carried over by an identification. -/
theorem MetricFrame.IsIdentification.contMDiffAt_turned (h : T'.IsIdentification T j)
    (hG : MetricFrame.IsSmoothFamily G) {k : T.cover.Index} {l : Λ} {y : Cover I M}
    (hy : proj y ∈ j.target) (hk : y ∈ T.cover.source k) (i m : Fin n) :
    ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : Λ × Cover I M => (T.cover.turn k z.2 *
      (G z.1).toFun (j.symm (proj z.2)) * (T.cover.turn k z.2)ᵀ) i m) (l, y) := by
  have h1 : (MetricBundle.trivial T' ℝ).forms.forms.IsSmoothFamily univ fun l x =>
      MetricFrame.tensor ((G l).toFun x) := fun q => by
    refine ContMDiffOn.congr ?_ fun z _ => MetricFrame.read_tensor q ((G z.1).toFun ∘ proj) z.2
    intro z hz
    refine (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp_contMDiffWithinAt z
      (contMDiffWithinAt_pi_space.2 fun a => (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt
        |>.comp_contMDiffWithinAt z (contMDiffWithinAt_pi_space.2 fun b => hG q a b z hz))
  have h2 := ((h.symm.trivial (V := ℝ)).forms.forms.contMDiffOn_read h1 k).contMDiffAt
    (prod_mem_nhds univ_mem (((j.open_target.preimage continuous_proj).inter
      (T.cover.isOpen_source k)).mem_nhds ⟨hy, hk⟩)) (x := (l, y))
  have h3 := ((PiLp.proj 2 (fun _ : Fin n => ℝ) m : _ →L[ℝ] ℝ) ∘L
    (PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i)).contMDiff.contMDiffAt.comp
      (l, y) h2
  refine h3.congr_of_eventuallyEq (.of_forall fun z => ?_)
  exact (congrArg (fun p : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ => p i m)
    (MetricFrame.read_tensor (T := T) k ((G z.1).toFun ∘ j.symm ∘ proj) z.2)).symm

/-- **Metrics glue** if they are not changed on the ends. -/
theorem LongNeck.exists_isSmoothFamily (X : LongNeck T' s T'' s' T r) {G' : Λ' → T'.Stretch}
    {G'' : Λ'' → T''.Stretch} (hG' : MetricFrame.IsSmoothFamily G')
    (hG'' : MetricFrame.IsSmoothFamily G'') (h' : ∀ l x, 0 ≤ s x → (G' l).toFun x = 1)
    (h'' : ∀ l x, 0 ≤ s' x → (G'' l).toFun x = 1) :
    ∃ G : Λ' × Λ'' → T.Stretch, MetricFrame.IsSmoothFamily G ∧ ∀ l y,
      (X.time y < r → (G l).toFun y = (G' l.1).toFun (X.left.symm y)) ∧
        (-r < X.time y → (G l).toFun y = (G'' l.2).toFun (X.right.symm y)) := by
  classical
  let g (l : Λ' × Λ'') (y : M) : Matrix (Fin n) (Fin n) ℝ :=
    if X.time y < r then (G' l.1).toFun (X.left.symm y) else (G'' l.2).toFun (X.right.symm y)
  have h1 (l y) (hy : X.time y < r) : g l y = (G' l.1).toFun (X.left.symm y) := if_pos hy
  have h2 (l y) (hy : -r < X.time y) : g l y = (G'' l.2).toFun (X.right.symm y) := by
    by_cases hy' : X.time y < r
    · have h3 := (X.isNeckHalf_left.apply_symm hy').2
      have h4 := (X.isNeckHalf_right.apply_symm (y := y) (by linarith)).2
      rw [h1 l y hy', h' _ _ (by linarith), h'' _ _ (by linarith)]
    · exact if_neg hy'
  have hσ : Continuous X.time := X.isNeckTime.contMDiff.continuous
  have hσ' : Continuous fun y : Cover I M => X.time (proj y) := hσ.comp continuous_proj
  have key (k : T.cover.Index) (i m : Fin n) : ContMDiffOn (𝓘(ℝ, Λ' × Λ'').prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (Λ' × Λ'') × Cover I M => (T.cover.turn k z.2 * g z.1 (proj z.2) *
        (T.cover.turn k z.2)ᵀ) i m) (univ ×ˢ T.cover.source k) :=
    fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    rcases lt_or_ge (X.time (proj z.2)) r with hy | hy
    · refine (X.isNeckHalf_left.toIsIdentification.contMDiffAt_turned (hG'.comp contDiff_fst)
        (X.isNeckHalf_left.apply_symm hy).1 hz.2 i m).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt hσ' continuous_const).eventually_mem hy).prod_inr_nhds z.1]
        with w hw
      rw [h1 _ _ hw]
      rfl
    · have hy' : -r < X.time (proj z.2) := by linarith [X.pos]
      refine (X.isNeckHalf_right.toIsIdentification.contMDiffAt_turned (hG''.comp contDiff_snd)
        (X.isNeckHalf_right.apply_symm (by linarith)).1 hz.2 i m).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_const hσ').eventually_mem hy').prod_inr_nhds z.1]
        with w hw
      rw [h2 _ _ hw]
      rfl
  refine ⟨fun l => ⟨g l, fun y => ?_, fun k i m => (key k i m).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => ⟨mem_univ l, hy⟩⟩, key,
      fun l y => ⟨h1 l y, h2 l y⟩⟩
  by_cases hy : X.time y < r
  · exact (congrArg Matrix.det (h1 l y hy)).symm ▸ (G' l.1).det_pos _
  · exact (congrArg Matrix.det (h2 l y (by linarith [X.pos]))).symm ▸ (G'' l.2).det_pos _

end Metrics

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E''] [BorelSpace E'']
  [MeasurableSpace R] [BorelSpace R] {T : MetricFrame I M 4} {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''}

variable [T2Space L] [T2Space R]

/-- Perturbations which vanish on parts that are identified are the same there. -/
theorem Perturbation.IsCarriedBy.of_disjoint {P' : Perturbation F'} {P'' : Perturbation F''}
    {π : L → ℝ} {j : OpenPartialHomeomorph L R} (h' : Disjoint j.source P'.support)
    (h'' : Disjoint j.target P''.support) : P'.IsCarriedBy P'' π j where
  toFun_eq _ _ hx _ := (P''.eq_zero (disjoint_left.1 h'' (j.map_source hx))).trans
    (P'.eq_zero (disjoint_left.1 h' hx)).symm
  deriv_eq hA ha hB hb hx _ _ :=
    (P''.deriv_eq_zero_of_isOpen hA ha j.open_target
      (fun _ _ _ hx => P''.eq_zero (disjoint_left.1 h'' hx)) (j.map_source hx)).trans
        (P'.deriv_eq_zero_of_isOpen hB hb j.open_source
          (fun _ _ _ hx => P'.eq_zero (disjoint_left.1 h' hx)) hx).symm

/-- The perturbations of the family at a point only depend on the connection on the fibre of `π`
through this point. -/
structure Family.IsLocalOver (P : Family F Λ) (π : M → ℝ) : Prop where
  fixedTerm : P.fixedTerm.IsLocalOver π
  localTerm (m : P.Index) : (P.localTerm m).IsLocalOver π

/-- **Families of metrics and perturbations glue.** -/
theorem LongNeck.exists_family (X : LongNeck T' s T'' s' T r)
    {P' : Family F' Λ'} {P'' : Family F'' Λ''} (hr : 2 ≤ r)
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hk : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (hc' : ∀ x ∈ P'.core, s x < 0) (hc'' : ∀ x ∈ P''.core, s' x < 0)
    (hl' : P'.IsLocalOver fun x => max 0 (s x)) (hl'' : P''.IsLocalOver fun x => max 0 (s' x))
    (hP : P'.fixedTerm.IsCarriedBy P''.fixedTerm (fun x => max 0 (s x))
      (X.left.trans X.right.symm)) :
    ∃ P : Family F (Λ' × Λ''), X.IsGluedPerturbation P.fixedTerm P'.fixedTerm P''.fixedTerm ∧
      P.fixedTerm.majorant.bound = P'.fixedTerm.majorant.bound + P''.fixedTerm.majorant.bound ∧
      X.IsGluedProblem (P.problem fun _ _ => (0 : Unit × Unit))
        (P'.problem fun _ _ => (0 : Unit)) (P''.problem fun _ _ => (0 : Unit)) ∧
      P.core = X.left '' P'.core ∪ X.right '' P''.core ∧
      (∀ {π π' π''}, X.IsCoarser π π' π'' → P'.IsLocalOver π' → P''.IsLocalOver π'' →
        P.IsLocalOver π) ∧
      ∀ {C}, P'.IsWithin {x | s x < r + 1 → X.left x ∈ C} →
        P''.IsWithin {x | s' x < r + 1 → X.right x ∈ C} → P.IsWithin C := by
  obtain ⟨D, hD⟩ := exists_abs_deriv_halfCut_le
  obtain ⟨Q, hQ, hQb, -, hQs, -, hQl, hQw⟩ :=
    X.exists_perturbation hr hl hk hl'.fixedTerm hl''.fixedTerm hP hD
  -- the local terms vanish on the neck
  have hn' (m) : Disjoint (X.left.trans X.right.symm).source (P'.localTerm m).support :=
    disjoint_left.2 fun x hx h =>
      (hc' x (P'.support_subset m h)).not_gt (X.mem_source_trans_iff.1 hx).1
  have hn'' (m) : Disjoint (X.left.trans X.right.symm).target (P''.localTerm m).support :=
    disjoint_left.2 fun x hx h => (hc'' x (P''.support_subset m h)).not_gt <| by
      rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] at hx
      exact (X.swap.mem_source_trans_iff.1 hx).1
  have h' (m) := X.exists_perturbation hr hl hk (hl'.localTerm m) (P'' := 0)
    Perturbation.isLocalOver_zero (.of_disjoint (hn' m) (disjoint_empty _)) hD
  have h'' (m) := X.exists_perturbation hr hl hk (P' := 0) Perturbation.isLocalOver_zero
    (hl''.localTerm m) (.of_disjoint (disjoint_empty _) (hn'' m)) hD
  choose Q' hQ' _ _ hQs' hQc' hQl' hQw' using h'
  choose Q'' hQ'' _ _ hQs'' hQc'' hQl'' hQw'' using h''
  obtain ⟨G, hG, hG1⟩ := X.exists_isSmoothFamily P'.isSmoothFamily_metric P''.isSmoothFamily_metric
    (fun l x hx => P'.metric_eq_one l fun h => (hc' x h).not_ge hx)
    fun l x hx => P''.metric_eq_one l fun h => (hc'' x h).not_ge hx
  have hσ : Continuous X.time := X.isNeckTime.contMDiff.continuous
  have h0 : 0 < 2 * r := mul_pos two_pos X.pos
  have hs {x} (hx : s x < 2 * r) : x ∈ X.left.source := by rwa [X.isNeckHalf_left.source_eq]
  have hs' {x} (hx : s' x < 2 * r) : x ∈ X.right.source := by rwa [X.isNeckHalf_right.source_eq]
  have ht {y} (hy : X.time y ≤ 0) : y ∈ X.left.target :=
    (X.isNeckHalf_left.apply_symm (hy.trans_lt X.pos)).1
  have ht' {y} (hy : 0 < X.time y) : y ∈ X.right.target :=
    (X.isNeckHalf_right.apply_symm ((neg_neg_of_pos hy).trans X.pos)).1
  have hG0 (l) {y} (hy : |X.time y| < r) : (G l).toFun y = 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    rw [(hG1 l y).1 h2]
    exact P'.metric_eq_one _ fun h => (hc' _ h).not_gt (by
      rw [(X.isNeckHalf_left.apply_symm h2).2]
      linarith)
  let P : Family F (Λ' × Λ'') :=
    { metric := G
      isSmoothFamily_metric := hG
      core := X.left '' P'.core ∪ X.right '' P''.core
      isCompact_core := (P'.isCompact_core.image_of_continuousOn (X.left.continuousOn.mono
        fun x hx => hs ((hc' x hx).trans h0))).union (P''.isCompact_core.image_of_continuousOn
          (X.right.continuousOn.mono fun x hx => hs' ((hc'' x hx).trans h0)))
      metric_eq_one := fun l {y} hy => by
        rcases le_or_gt (X.time y) 0 with h | h
        · rw [(hG1 l y).1 (h.trans_lt X.pos)]
          exact P'.metric_eq_one _ fun h' => hy (.inl ⟨_, h', X.left.right_inv (ht h)⟩)
        · rw [(hG1 l y).2 (by linarith)]
          exact P''.metric_eq_one _ fun h' => hy (.inr ⟨_, h', X.right.right_inv (ht' h)⟩)
      fixedTerm := Q
      Index := P'.Index ⊕ P''.Index
      localTerm := Sum.elim Q' Q''
      hasCompactDomain := Sum.rec
        (fun m => hQc' m (P'.hasCompactDomain m) Perturbation.hasCompactDomain_zero)
        fun m => hQc'' m Perturbation.hasCompactDomain_zero (P''.hasCompactDomain m)
      support_subset := Sum.rec
        (fun m y hy => by
          rcases le_or_gt (X.time y) 0 with h | h
          · exact .inl ⟨_, P'.support_subset m (((hQs' m y).1 h).1 hy), X.left.right_inv (ht h)⟩
          · exact (((hQs' m y).2 h).1 hy).elim)
        fun m y hy => by
          rcases le_or_gt (X.time y) 0 with h | h
          · exact (((hQs'' m y).1 h).1 hy).elim
          · exact .inr ⟨_, P''.support_subset m (((hQs'' m y).2 h).1 hy), X.right.right_inv (ht' h)⟩
      coefficient := Sum.elim (fun m l => P'.coefficient m l.1) fun m l => P''.coefficient m l.2
      contDiff_coefficient := Sum.rec (fun m => (P'.contDiff_coefficient m).comp contDiff_fst)
        fun m => (P''.contDiff_coefficient m).comp contDiff_snd }
  have hsum (l A y) : P.term l A y = Q.toFun A y + (∑ m, P'.coefficient m l.1 • (Q' m).toFun A y +
      ∑ m, P''.coefficient m l.2 • (Q'' m).toFun A y) :=
    congrArg (Q.toFun A y + ·) (Fintype.sum_sum_type _)
  refine ⟨P, hQ, hQb, ⟨⟨hl, fun l x hx => ?_, fun l A A' x hA hA' hx h => ?_,
    fun _ _ _ _ _ _ => rfl⟩, hk, fun l x hx => ?_, fun l A A' x hA hA' hx h => ?_,
    fun _ _ _ _ _ _ => rfl⟩, rfl, fun hπ h' h'' =>
      ⟨hQl hπ h'.fixedTerm h''.fixedTerm, Sum.rec
        (fun m => hQl' m hπ (h'.localTerm m) Perturbation.isLocalOver_zero)
        fun m => hQl'' m hπ Perturbation.isLocalOver_zero (h''.localTerm m)⟩,
    fun h' h'' => ⟨hQw h'.fixedTerm h''.fixedTerm, Sum.rec
      (fun m => hQw' m (h'.localTerm m) ⟨empty_subset _, fun _ _ _ => rfl⟩)
      fun m => hQw'' m ⟨empty_subset _, fun _ _ _ => rfl⟩ (h''.localTerm m)⟩⟩
  · refine ((hG1 l _).1 ?_).trans (congrArg (P'.metric l.1).toFun (X.left.left_inv (hs hx)))
    rw [X.isNeckHalf_left.apply_eq x hx]
    linarith
  · refine (hsum l A _).trans ?_
    rw [hQ.isCarriedBy_left.toFun_eq hA hA' (hs hx) h,
      Finset.sum_congr rfl fun m _ => congrArg (P'.coefficient m l.1 • ·)
        ((hQ' m).isCarriedBy_left.toFun_eq hA hA' (hs hx) h),
      Finset.sum_eq_zero fun m _ => (congrArg (P''.coefficient m l.2 • ·)
        ((hQ'' m).isCarriedBy_left.toFun_eq hA hA' (hs hx) h)).trans (smul_zero _), add_zero]
    rfl
  · refine ((hG1 l _).2 ?_).trans (congrArg (P''.metric l.2).toFun (X.right.left_inv (hs' hx)))
    have h1 := X.isNeckHalf_right.apply_eq x hx
    show -r < X.time (X.right x)
    linarith
  · refine (hsum l A (X.right x)).trans ?_
    rw [hQ.isCarriedBy_right.toFun_eq hA hA' (hs' hx) h,
      Finset.sum_congr rfl fun m _ => congrArg (P''.coefficient m l.2 • ·)
        ((hQ'' m).isCarriedBy_right.toFun_eq hA hA' (hs' hx) h),
      Finset.sum_eq_zero fun m _ => (congrArg (P'.coefficient m l.1 • ·)
        ((hQ' m).isCarriedBy_right.toFun_eq hA hA' (hs' hx) h)).trans (smul_zero _), zero_add]
    rfl

end FurtherProofs.Orbifold
