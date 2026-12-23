/-
Families near a face of their parameters.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RegularParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Complete
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems

/-!
# Families near a face

The parameters of a family of metrics and perturbations on a four-orbifold tend to infinity along a
face.  There a neck becomes longer and longer, and the family is joined from complete families on
the halves.  Then it looks complete near the face: its solutions are regular up to the dimension
one, and those of dimension zero do not come near the face, even if they break.  The neck may belong
to another metric, which is one on the ends.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.IsJoinedAlong.eventually_isRegularTo`: solutions on
  long necks are regular if those on the halves are.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.hasDimensionsAlong`: the dimensions near a face.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.isCompleteAlong`: **families near a face**.
-/

open scoped ContDiff NNReal
open Set Filter Module
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceTime faceMap contDiff_faceMap faceMap_faceTime
  faceTime_faceMap symm_faceMap_fst)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck.JoinsEnds

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L]
  [MeasurableSpace L] [BorelSpace L] [T2Space L] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I R] [MeasurableSpace R] [BorelSpace R] [T2Space R] {T : MetricFrame I M 4}
  {T' : MetricFrame I L 4}
  {T'' : MetricFrame I R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ' κ'' : Type}
  [Finite η] [Finite κ'] [Finite κ''] {K : η → SliceDatum J} {N' : κ' → SliceDatum J}
  {N'' : κ'' → SliceDatum J} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => 1) ε')}
  {W'' : F''.Ends (Sum.elim K N'') (Sum.elim (fun _ => -1) ε'')} {Λ Λ' Λ'' : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  {P' : Family F' Λ'} {P'' : Family F'' Λ''} {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ} {g : Λ' × Λ'' → ℝ}
  {S : Slab r} {a ρ c : ℝ} {ν ν' : ℕ} (hg : ContDiff ℝ ∞ g) (hK : ∀ k, (K k).IsMorse)
  (hN' : ∀ k, (N' k).IsMorse) (hN'' : ∀ k, (N'' k).IsMorse) (hL : HasIndexStep ν I L)
  (hR : HasIndexStep ν' I R)
  (hWL : ∀ U : Set L, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hWR : ∀ U : Set R, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hJ : ∀ a b, W'.CanBeJoined W'' a b)
  (h1' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
  (h1'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) (hρ : 0 < ρ)

section Frames

variable {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : Family F Λ}

omit [T2Space M] in
/-- There are no solutions over the empty set. -/
private theorem isRegularOver_empty (hP : P.IsCylindrical W) :
    P.IsRegularOver W (fun _ _ => ()) ∅ 0 where
  isCylindrical := hP
  isCondition := F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()
  isOpen := isOpen_empty
  isCompact_closure := by simp
  isRegularTo _ _ hz := absurd hz.2.2 (by simp)
  isRegularTo_neg _ _ hz := absurd hz.2.2 (by simp)
  notMem_frontier _ _ _ := by simp

variable {G : T.Stretch} {hG : ∀ x, 0 < W.time x → G.toFun x = 1}
  {V : (F.stretch G).Ends (Sum.elim N' N'') (Sum.elim ε' ε'')} {i : κ' ⊕ κ'' ≃ κ}
  {Q : Perturbation F}

omit [J.Boundaryless] [Finite κ'] [Finite κ''] in
/-- The perturbation of the slices in other frames. -/
private theorem isAdapted_inFrames (hV : V.IsReindexed (W.inFrames hG) i)
    (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c) (hP : P.IsOver W Q) :
    (P.inFrames W hG).IsAdapted V := by
  have h0 : (P.inFrames W hG).fixedTerm = Q.inFrames W hG :=
    congrArg (fun Q : Perturbation F => Q.inFrames W hG) hP.fixedTerm_eq
  exact ⟨max (c - 0) 0, by
    rw [h0]
    exact hV.isSliceTermAfter_iff.2 fun k => W.isSliceTermAfter_stretch le_rfl hG (hQc k)⟩

end Frames

include hg hK hN' hN'' hL hR hWL hWR hJ h1' h1'' hρ

/-- **Solutions on long necks** are regular if those on the halves are. -/
theorem IsJoinedAlong.eventually_isRegularTo {X : LongNeck T' s T'' s' T r}
    {W : F.Ends (Sum.elim N' N'') (Sum.elim ε' ε'')} {hX : X.JoinsEnds F W' W''}
    {hW : X.HasOuterEnds W' W'' W} {P : Family F Λ} (h : hX.IsJoinedAlong hW S P P' P'' e g a)
    {Q : Perturbation F} (hQ : ∀ x ∈ Q.support, ρ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c) {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0) :
    ∀ᶠ t : ℝ≥0 in atTop, (∀ l x, IsStraight ((P.metric (faceMap e g t l)).toFun x)) ∧
      ∀ x, ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I R
  have (k : η) := (hK k).connectedSpace
  have (k : κ') : Finite (N' k).CriticalClass := (hN' k).finite
  have (k : κ'') : Finite (N'' k).CriticalClass := (hN'' k).finite
  obtain ⟨b, d, hd, s₁, s₁', P₀, r', Y, h₀, hP₀, hj, -⟩ := hX.exists_isStretching hW S
    (l := atTop) (a := fun t : ℝ≥0 => (t : ℝ)) (fun t => t.2)
    (NNReal.tendsto_coe_atTop.2 tendsto_id) hρ hQ hQl hQc hU'.isCylindrical hU''.isCylindrical
    h1' h1''
  have h0 : finrank ℝ Unit < ν :=
    finrank_zero_of_subsingleton.trans_lt (Nat.pos_of_dvd_of_pos hL.dvd (by norm_num))
  have h0' : finrank ℝ Unit < ν' :=
    finrank_zero_of_subsingleton.trans_lt (Nat.pos_of_dvd_of_pos hR.dvd (by norm_num))
  -- the families on the halves with later ends
  have hU₁ := hU'.of_withLimits h₀.isCylindrical_left fun x =>
    ⟨x, (W'.isShift_late hd).withLimits_eq x⟩
  have hU₂ := hU''.of_withLimits h₀.isCylindrical_right fun x =>
    ⟨x, (W''.isShift_late hd).withLimits_eq x⟩
  have hWL' := (W'.isShift_late hd).exists_time_pos hWL
  have hWR' := (W''.isShift_late hd).exists_time_pos hWR
  have h1 : ∀ᶠ i in comap Subtype.val atTop, ∀ (x : ∀ k, (N' k).CriticalClass)
      (y : ∀ k, (N'' k).CriticalClass), _ :=
    eventually_all.2 fun x => eventually_all.2 fun y =>
      h₀.eventually_isRegular_of_hasPairLimits hU₁ hU₂ (h₀.hasPairLimits hK hN' hN'' hL hR hWL' hWR'
        h0 h0' hU₁ hU₂ (x := x) (y := y) fun u v =>
          (hJ u v).of_isShift (W'.isShift_late hd) (W''.isShift_late hd)) hK hN' hN''
        (fun U hU => hWL' U (isClopenOnStrata hU)) fun U hU => hWR' U (isClopenOnStrata hU)
  filter_upwards [eventually_comap.1 h1, eventually_ge_atTop b.toNNReal,
    eventually_ge_atTop a.toNNReal] with t h1 hb ha
  let i : {t : ℝ≥0 // b ≤ t} := ⟨t, Real.toNNReal_le_iff_le_coe.1 hb⟩
  have h2 (m : Λ' × Λ'') : (P.comp (contDiff_faceMap e hg t)).CoincidesAt m (P₀ i) m := by
    refine .of_stretch (IsJoinedAt.coincidesAt ?_
      (hX.joinsEnds_lengthened S t.2).isIdentification_left
      (hX.joinsEnds_lengthened S t.2).isIdentification_right (hj i m.1 m.2))
    obtain ⟨c, hc, hcr, h3, h4⟩ := h t t.2 (Real.toNNReal_le_iff_le_coe.1 ha) m.1 m.2
    exact ⟨c, hc, hcr, ⟨h3.metric_eq, h3.term_eq⟩, ⟨h4.metric_eq, h4.term_eq⟩⟩
  refine ⟨fun m y => ?_, fun x => (Family.coincides h2).isRegularTo_iff.2 ?_⟩
  · exact (congrArg (fun G => IsStraight (G.toFun y)) (h2 m).1).mpr ((hP₀ i).isStraight m y)
  · refine ((P₀ i).isRegularTo_stretch_iff (W.isEndSystem.isCompact_le 0)
      (fun x hx => hX.longer_eq_one_of_time_pos S t.2 hW x (not_le.1 hx))
      (hX.longer_eq_one_of_time_pos S t.2 hW)).1 ?_
    rw [← ((hX.longerEnds hW S t.2).isShift_late hd).withLimits_eq]
    refine Family.isRegularTo_of_subsingleton (C := fun _ _ => ((), ())) fun z hz D hD hF hn => ?_
    have h3 : (Sum.rec (fun k => x (.inl k)) fun k => x (.inr k) :
      ∀ k, (Sum.elim N' N'' k).CriticalClass) = x := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    obtain ⟨⟨D', hD', e, rfl⟩, -⟩ := h1 i rfl (fun k => x (.inl k)) (fun k => x (.inr k)) z
      ⟨h3.symm ▸ hz, _, hn, D, hD, hF, rfl⟩
    rw [hD.eq hD']
    exact e.surjective

variable {κ : Type} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {G : T.Stretch}
  {hG : ∀ x, 0 < W.time x → G.toFun x = 1} {X : LongNeck T' s T'' s' (T.stretch G) r}
  {V : (F.stretch G).Ends (Sum.elim N' N'') (Sum.elim ε' ε'')} {i : κ' ⊕ κ'' ≃ κ}
  {Q : Perturbation F} {P : Family F Λ}

/-- Dimensions in the frames of the metric `G`. -/
private theorem hasDimensionsAlong_of_inFrames (hX : X.JoinsEnds (F.stretch G) W' W'')
    (hW : X.HasOuterEnds W' W'' V) (hV : V.IsReindexed (W.inFrames hG) i) (hN : ∀ k, (N k).IsMorse)
    (hQ : ∀ x ∈ Q.support, ρ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c) (hP : P.IsOver W Q)
    (hP' : P'.IsCylindrical W') (hP'' : P''.IsCylindrical W'')
    (h : hX.IsJoinedAlong hW S (P.inFrames W hG) P' P'' e g a) {ℱ : Filter Λ} {n : ℤ}
    (hn : (P.inFrames W hG).HasDimensionsAlong V ℱ n) : P.HasDimensionsAlong W ℱ n := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  have (k : κ) := (hN k).connectedSpace
  have hVt : V.time = W.time := hV.time_eq.trans (funext fun x => sub_zero _)
  -- the metrics on long necks are straight in these frames
  obtain ⟨t, ht, -⟩ := (h.eventually_isRegularTo hg hK hN' hN'' hL hR hWL hWR hJ h1' h1'' hρ
    (Q := Q.inFrames W hG) (fun x hx => (hQ x hx).trans_eq (congrFun hVt x).symm)
    (by rw [hVt]; exact hQl.stretch _ _)
    (hV.isSliceTermAfter_iff.2 fun k => W.isSliceTermAfter_stretch le_rfl hG (hQc k))
    (isRegularOver_empty hP') (isRegularOver_empty hP'')).exists
  intro ι l z hz
  refine HasIndicesFrom.of_stretch (fun k => (hN k).isRegular) (G := fun _ => G) (fun _ => hG)
    (fun hne => ?_) (fun _ => hP.isAdapted) (hV.symm.hasIndicesFrom (hn l hz))
  filter_upwards [eventually_all.2 fun k => (N k).eventually_hasGap] with δ hδ _
  exact innerPart_stretch (fun k => (hN k).isRegular) hP.isAdapted (hP.isStraight _) hG (ht 0) hne
    hδ

/-- **The dimensions near a face** are at least the sums of those on both halves, and one more.
The neck belongs to the metric `G`. -/
theorem hasDimensionsAlong (hX : X.JoinsEnds (F.stretch G) W' W'') (hW : X.HasOuterEnds W' W'' V)
    (hV : V.IsReindexed (W.inFrames hG) i) (hN : ∀ k, (N k).IsMorse)
    (hQ : ∀ x ∈ Q.support, ρ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c) (hP : P.IsOver W Q)
    (hP' : P'.IsCylindrical W') (hP'' : P''.IsCylindrical W'')
    (h : hX.IsJoinedAlong hW S (P.inFrames W hG) P' P'' e g a) {ℱ' : Filter Λ'} {ℱ'' : Filter Λ''}
    {n' n'' : ℤ} (h' : P'.HasDimensionsAlong W' ℱ' n') (h'' : P''.HasDimensionsAlong W'' ℱ'' n'') :
    P.HasDimensionsAlong W (comap (faceTime e g) atTop ⊓
      comap (fun l => (e.symm l).1) (ℱ' ×ˢ ℱ'')) (n' + n'' + 1) :=
  hasDimensionsAlong_of_inFrames hg hK hN' hN'' hL hR hWL hWR hJ h1' h1'' hρ hX hW hV hN hQ hQl hQc
    hP hP' hP'' h (h.hasDimensionsAlong hK hN' hN'' (isAdapted_inFrames hV hQc hP) hP' hP'' h' h'')

section Complete

variable (hX : X.JoinsEnds (F.stretch G) W' W'') (hW : X.HasOuterEnds W' W'' V)
  (hV : V.IsReindexed (W.inFrames hG) i) (hN : ∀ k, (N k).IsMorse)
  (hQ : ∀ x ∈ Q.support, ρ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
  (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c) (hP : P.IsOver W Q)
  (hP' : P'.IsCylindrical W') (hPc' : P'.IsAlmostComplete W') (hP'' : P''.IsCylindrical W'')
  (hPc'' : P''.IsAlmostComplete W'') (h : hX.IsJoinedAlong hW S (P.inFrames W hG) P' P'' e g a)
include hX hW hV hN hQ hQl hQc hP hP' hPc' hP'' hPc'' h

/-- **One long neck**: the solutions are regular up to the dimension zero, and those of this
dimension lie over those on both halves.  The neck belongs to the metric `G`. -/
theorem eventually_isRegularTo {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0)
    (g1 : P'.HasDimensionsAlong W' (𝓟 U'ᶜ) 1) (g2 : P''.HasDimensionsAlong W'' (𝓟 U''ᶜ) 1) :
    ∀ᶠ t in atTop, (∀ x, ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ W.withLimits x} 0) ∧ ∀ l ∉ U' ×ˢ U'',
      (P.single (faceMap e g t l)).HasDimensionsFrom W univ (1 - finrank ℝ (Λ' × Λ'')) := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  have (k : κ) := (hN k).connectedSpace
  have hK₀ := W.isEndSystem.isCompact_le 0
  have hG₀ (x) (hx : x ∉ {x | W.time x ≤ 0}) : G.toFun x = 1 := hG x (not_le.1 hx)
  have hVt : V.time = W.time := hV.time_eq.trans (funext fun x => sub_zero _)
  have h1 := h.eventually_isRegularTo hg hK hN' hN'' hL hR hWL hWR hJ h1' h1'' hρ
    (Q := Q.stretch hK₀ hG₀) (fun x hx => (hQ x hx).trans_eq (congrFun hVt x).symm)
    (by rw [hVt]; exact hQl.stretch hK₀ hG₀)
    (hV.isSliceTermAfter_iff.2 fun k => W.isSliceTermAfter_stretch le_rfl hG (hQc k)) hU' hU''
  have h2 := eventually_inf_principal.1 ((hasDimensionsAlong_of_inFrames hg hK hN' hN'' hL hR hWL
    hWR hJ h1' h1'' hρ hX hW hV hN hQ hQl hQc hP hP' hP'' h (h.hasDimensionsAlong_two hK hN' hN''
      (isAdapted_inFrames hV hQc hP) hP' hP'' hL hR hWL hWR hPc' hPc'' g1 g2)).eventually_single hN
        (.of_forall fun l => ⟨fun _ => hP.isStraight l, hP.isAdapted, hP.exists_isLocalOver⟩))
  filter_upwards [Real.tendsto_toNNReal_atTop.eventually h1, eventually_ge_atTop 0,
    eventually_comap.1 h2] with t h1 ht h2
  rw [Real.coe_toNNReal t ht] at h1
  have h3 (l) (hl : l ∉ U' ×ˢ U'') : (P.single (faceMap e g t l)).HasDimensionsFrom W univ
      (1 - finrank ℝ (Λ' × Λ'')) := by
    have h4 := h2 (faceMap e g t l) (faceTime_faceMap e l) (by rwa [symm_faceMap_fst])
    rw [← e.toLinearEquiv.finrank_eq, finrank_prod, finrank_self] at h4
    convert h4 using 1
    push_cast
    ring
  refine ⟨fun x z hz D hD hF hd => ?_, h3⟩
  by_cases hl : z.1 ∈ U' ×ˢ U''
  · have h4 := h1.2 (hV.symm.limits x)
    rw [← hV.symm.withLimits_eq (hV.symm.heq_limits x)] at h4
    exact (((P.comp (contDiff_faceMap e hg t)).isRegularTo_stretch_iff hK₀ hG₀ hG).1 h4) z
      ⟨hz.1, hz.2, subset_closure hl.1, subset_closure hl.2⟩ D hD hF hd
  · have h4 := Family.hasDimensionsFrom_of_single hN (P := P.comp (contDiff_faceMap e hg t))
      (l := z.1) ⟨fun _ => hP.isStraight _, hP.isAdapted, hP.exists_isLocalOver⟩ (h3 _ hl)
    exact absurd (h4 z ⟨hz.1, hz.2, D, hD, hF, rfl⟩ rfl) (by omega)

/-- **Near a face** between complete families a family looks complete.  The neck belongs to the
metric `G`. -/
theorem isCompleteAlong : P.IsCompleteAlong W (comap (faceTime e g) atTop) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I R
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨U', -, hU', g1⟩ := hPc'.exists_isRegularOver hL (Sum.rec hK hN') hP' hWL isCompact_empty
  obtain ⟨U'', -, hU'', g2⟩ := hPc''.exists_isRegularOver hR (Sum.rec hK hN'') hP'' hWR
    isCompact_empty
  refine ⟨?_, hasDimensionsAlong_of_inFrames hg hK hN' hN'' hL hR hWL hWR hJ h1' h1'' hρ hX hW hV hN
    hQ hQl hQc hP hP' hP'' h (h.hasDimensionsAlong_one hK hN' hN'' (isAdapted_inFrames hV hQc hP)
      hP' hP'' hL hR hWL hWR hPc' hPc'')⟩
  filter_upwards [tendsto_comap.eventually (eventually_isRegularTo hg hK hN' hN'' hL hR hWL hWR hJ
    h1' h1'' hρ hX hW hV hN hQ hQl hQc hP hP' hPc' hP'' hPc'' h hU' hU'' g1 g2)] with l h1 x
  have h2 := Family.isRegularTo_of_comp (fun k => (hN k).isRegular) hP.toIsCylindrical
    (contDiff_faceMap e hg (faceTime e g l)) (l := (e.symm l).1) (x := x) (k := 0)
    ((h1.1 x).mono fun z hz => hz.1)
  rw [faceMap_faceTime, show finrank ℝ Λ = finrank ℝ (Λ' × Λ'') + 1 by
    rw [← e.toLinearEquiv.finrank_eq, finrank_prod, finrank_self]] at h2
  convert h2 using 1
  push_cast
  ring

end Complete

end FurtherProofs.Orbifold.LongNeck.JoinsEnds
