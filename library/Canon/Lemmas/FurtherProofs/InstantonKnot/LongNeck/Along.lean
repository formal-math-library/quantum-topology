/-
Families which are joined along a face of their parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Along
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.OneNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularParameters
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniversalSign
import Canon.Lemmas.FurtherProofs.SingularCube.FaceMaps

/-!
# Families joined along a face

The parameters of a family of metrics and perturbations on a four-manifold tend to infinity along a
face.  There a neck becomes longer and longer, and the family is joined from two families on the
halves.  The lower bounds of the dimensions of solutions on the halves have a sum.  If both families
are complete, then near the face the solutions are regular up to the dimension one, and on the face
their number is a sum of products.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.IsJoinedAlong`: families joined along a face.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsJoinedAt.isHalfAt`: the halves of joined data.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.IsJoinedAlong.hasDimensionsAlong`: **the
  dimensions near a face**.
* `FurtherProofs.InstantonKnot.LongNeck.IsNeckSign.eventually_number_face_eq`: **the number of
  solutions on a face**.
* `FurtherProofs.InstantonKnot.LongNeck.IsNeckSign.eventually_isRegularTo`: regular solutions.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter Module
open FurtherProofs.SingularCube (faceTime faceMap contDiff_faceMap faceMap_faceTime)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  [MeasurableSpace R] [BorelSpace R] {T : MetricFrame I M 4} {T' : MetricFrame I L 4}
  {T'' : MetricFrame I R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- **Families joined along a face.**  Near one face of its parameters the family `P` is joined from
`P'` and `P''`: at the distance `t ≥ a` the neck is longer by `t`. -/
def JoinsEnds.IsJoinedAlong (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r)
    (P : Family F Λ) (P' : Family F' Λ') (P'' : Family F'' Λ'') (e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ)
    (g : Λ' × Λ'' → ℝ) (a : ℝ) : Prop :=
  ∀ t (ht : 0 ≤ t), a ≤ t → ∀ l' l'', (hX.lengthened S ht).IsJoinedAt
    (hX.longerFrames hW S ht P) (faceMap e g t (l', l'')) P' l' P'' l''

variable {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r}
  {P P₁ : Family F Λ} {P' : Family F' Λ'} {P'' : Family F'' Λ''} {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ}
  {g : Λ' × Λ'' → ℝ} {a : ℝ}

/-- A change over a compact set does no harm. -/
theorem JoinsEnds.IsJoinedAlong.exists_congr (h : hX.IsJoinedAlong hW S P P' P'' e g a)
    (hg : Continuous g) (hP : ∀ᶠ l in cocompact Λ, P₁.AgreesAt l P l) :
    ∃ b, hX.IsJoinedAlong hW S P₁ P' P'' e g b := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (eventually_comap.1 (SingularCube.comap_faceTime_le_cocompact e hg hP))
  refine ⟨max a b, fun t ht hat l' l'' => ?_⟩
  obtain ⟨c, hc, hcr, h1, h2⟩ := h t ht ((le_max_left _ _).trans hat) l' l''
  have h3 := hb t ((le_max_right _ _).trans hat) (faceMap e g t (l', l''))
    (SingularCube.faceTime_faceMap e _)
  have h4 : (hX.longerFrames hW S ht P).CoincidesAt (faceMap e g t (l', l''))
      (hX.longerFrames hW S ht P₁) (faceMap e g t (l', l'')) := by
    refine ⟨congrArg (X.longer S t).relative h3.1.symm, fun A _ => ?_⟩
    rw [← (X.longer S t).components_components_inv A, P.term_stretch, P₁.term_stretch, h3.2]
  exact ⟨c, hc, hcr, h1.congr_whole h4, h2.congr_whole h4⟩

variable [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I R]
  [SigmaCompactSpace R] [T2Space R] [J.Boundaryless] [Finite κ] [Finite κ']

omit [T2Space M] in
/-- **Joined data have the given halves** up to the time after which these are cylindrical. -/
theorem IsJoinedAt.isHalfAt [Finite η] [∀ k, ConnectedSpace (K k).Slice] {l : Λ} {l' : Λ'}
    {l'' : Λ''} (h : X.IsJoinedAt P l P' l' P'' l'') (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) {c : ℝ} (hP' : P'.IsCylindricalAfter W' c)
    (hP'' : P''.IsCylindricalAfter W'' c) (hc : 0 < c) (hr : c + 2 ≤ r) :
    X.IsHalfAt c P l P' l' ∧ X.swap.IsHalfAt c P l P'' l'' := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + c := ⟨r - c, (sub_add_cancel _ _).symm⟩
  obtain ⟨s₁, hs₁⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ)
  obtain ⟨s₁', hs₁'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ')
  obtain ⟨P₀, h1, -⟩ := hX.exists_family hW (by linarith) hc hs₁ hs₁' hP' hP''
  have h2 : P₀.CoincidesAt (l', l'') P l := (h1.isJoinedAt (l' := l') (l'' := l'')).coincidesAt
    hX.isIdentification_left hX.isIdentification_right h
  exact ⟨(h1.isHalfAt (l'' := l'')).1.congr_whole h2, (h1.isHalfAt (l' := l')).2.congr_whole h2⟩

variable [I.Boundaryless] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']

section Dimensions

variable [Finite η] (h : hX.IsJoinedAlong hW S P P' P'' e g a) (hK : ∀ k, (K k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse) (hE : finrank ℝ E = 4)
  (hE' : finrank ℝ E' = 3) (hP : P.IsAdapted W) (hP' : P'.IsCylindrical W')
  (hP'' : P''.IsCylindrical W'')
include h hK hN hN' hE hE' hP hP' hP''

namespace JoinsEnds.IsJoinedAlong

/-- **The dimensions near a face** are at least the sums of those on both halves, and one more. -/
theorem hasDimensionsAlong {ℱ' : Filter Λ'} {ℱ'' : Filter Λ''} {n' n'' : ℤ}
    (h' : P'.HasDimensionsAlong W' ℱ' n') (h'' : P''.HasDimensionsAlong W'' ℱ'' n'') :
    P.HasDimensionsAlong W (comap (faceTime e g) atTop ⊓
      comap (fun l => (e.symm l).1) (ℱ' ×ˢ ℱ'')) (n' + n'' + 1) := by
  intro ι l z hz
  obtain ⟨c, hc', hc'', hc⟩ :=
    (hP'.eventually.and (hP''.eventually.and (eventually_gt_atTop 0))).exists
  have hz1 : Tendsto (fun i => faceTime e g (z i)) l atTop :=
    tendsto_comap_iff.1 (hz.mono_right inf_le_left)
  have hz2 : Tendsto (fun i => (e.symm (z i)).1) l (ℱ' ×ˢ ℱ'') :=
    (tendsto_comap_iff (f := z)).1 (hz.mono_right inf_le_right)
  -- long necks
  let b : ℝ := max (max 0 a) (2 * (c + 2 - r))
  let t (i : ι) : ℝ := max (faceTime e g (z i)) b
  have ht (i : ι) : 0 ≤ t i := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hta (i : ι) : a ≤ t i :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have htc (i : ι) : 2 * (c + 2 - r) ≤ t i := (le_max_right _ _).trans (le_max_right _ _)
  have ht' : Tendsto t l atTop := tendsto_atTop_mono (fun _ => le_max_left _ _) hz1
  let z' (i : ι) : Λ := faceMap e g (t i) (e.symm (z i)).1
  have hzz' : ∀ᶠ i in (l : Filter ι), z' i = z i := by
    filter_upwards [hz1.eventually_ge_atTop b] with i hi
    show faceMap e g (max _ _) _ = _
    rw [max_eq_left hi, faceMap_faceTime]
  -- the dimensions in the frames of the long necks
  have (k : η) := (hK k).connectedSpace
  have h1 (i : ι) := (h (t i) (ht i) (hta i) (e.symm (z i)).1.1 (e.symm (z i)).1.2).isHalfAt
    (hX.joinsEnds_lengthened S (ht i)) (hX.hasOuterEnds_lengthened S (ht i) hW) hc' hc'' hc
      (by linarith [htc i])
  have hP₁ (i : ι) : (hX.longerFrames hW S (ht i) (P.single (z' i))).IsAdapted
      (hX.longerEnds hW S (ht i)) := by
    obtain ⟨R, hR⟩ := hP
    exact ⟨_, fun k => W.isSliceTermAfter_stretch le_rfl
      (hX.longer_eq_one_of_time_pos S (ht i) hW) (hR k)⟩
  have h2 := LongNeck.hasIndicesFrom_add (l := l) (X := fun i => hX.lengthened S (ht i))
    (P := fun i => hX.longerFrames hW S (ht i) (P.single (z' i)))
    (P' := fun i => P'.single (e.symm (z i)).1.1) (P'' := fun i => P''.single (e.symm (z i)).1.2)
    (tendsto_atTop_add_const_left _ r (ht'.atTop_div_const two_pos))
    (fun i => hX.joinsEnds_lengthened S (ht i)) (fun i => hX.hasOuterEnds_lengthened S (ht i) hW)
    hE hE' hK hN hN' hP₁ (fun i => ⟨fun _ => hc'.posDef _, hc'.time_le, hc'.isSliceTermAfter,
      hc'.isLocalOver, hc'.isLocalOver_localTerm⟩) (fun i => ⟨fun _ => hc''.posDef _, hc''.time_le,
        hc''.isSliceTermAfter, hc''.isLocalOver, hc''.isLocalOver_localTerm⟩)
    (fun i => ⟨(h1 i).1.metric_eq, (h1 i).1.term_eq⟩)
    (fun i => ⟨(h1 i).2.metric_eq, (h1 i).2.term_eq⟩) (h' l (tendsto_fst.comp hz2))
    (h'' l (tendsto_snd.comp hz2))
  have h3 := (h2.of_stretch hE hE' (Sum.rec (fun k => (hN k).isRegular) fun k => (hN' k).isRegular)
    (fun i => hX.longer_eq_one_of_time_pos S (ht i) hW) ?_ fun _ => hP).congr
      (P' := fun i => P.single (z i)) (fun _ => rfl) (hzz'.mono fun i hi =>
        ⟨congrArg P.metric hi.symm, congrArg P.term hi.symm⟩)
  · convert h3 using 1
    have h4 : finrank ℝ Λ = finrank ℝ Λ' + finrank ℝ Λ'' + 1 := by
      rw [← e.toLinearEquiv.finrank_eq, finrank_prod, finrank_prod, finrank_self]
    rw [h4]
    push_cast
    ring
  · filter_upwards [eventually_all.2 fun k => (K k).eventually_hasGap, eventually_all.2 fun k =>
      (N k).eventually_hasGap, eventually_all.2 fun k => (N' k).eventually_hasGap] with δ g1 g2 g3 i
    rw [hX.innerPart_eq_add hW g1 g2 g3, (hX.joinsEnds_lengthened S (ht i)).innerPart_eq_add
      (hX.hasOuterEnds_lengthened S (ht i) hW) g1 g2 g3]

variable (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (h' : P'.IsComplete W') (h'' : P''.IsComplete W'')
include hL hR h' h''

/-- **Between complete families** the dimensions near a face are at least one. -/
theorem hasDimensionsAlong_one : P.HasDimensionsAlong W (comap (faceTime e g) atTop) 1 := by
  have h1 := h.hasDimensionsAlong hK hN hN' hE hE' hP hP' hP''
    (h'.hasDimensionsAlong_top hE hE' (Sum.rec hK hN) hP' hL)
    (h''.hasDimensionsAlong_top hE hE' (Sum.rec hK hN') hP'' hR)
  simpa [prod_top] using h1

/-- Near a face the solutions of dimension one lie over those of dimension zero on both halves. -/
theorem hasDimensionsAlong_two {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.HasDimensionsAlong W' (𝓟 U'ᶜ) 1) (hU'' : P''.HasDimensionsAlong W'' (𝓟 U''ᶜ) 1) :
    P.HasDimensionsAlong W
      (comap (faceTime e g) atTop ⊓ 𝓟 {l | (e.symm l).1 ∉ U' ×ˢ U''}) 2 := by
  have h1 := h.hasDimensionsAlong hK hN hN' hE hE' hP hP' hP'' hU'
    (h''.hasDimensionsAlong_top hE hE' (Sum.rec hK hN') hP'' hR)
  have h2 := h.hasDimensionsAlong hK hN hN' hE hE' hP hP' hP''
    (h'.hasDimensionsAlong_top hE hE' (Sum.rec hK hN) hP' hL) hU''
  refine (Family.HasDimensionsAlong.iSup (β := Bool) (ℱ := fun b => cond b _ _)
    (Bool.rec h2 h1)).mono ?_ le_rfl
  rw [iSup_bool_eq, cond_true, cond_false, ← inf_sup_left]
  refine inf_le_inf_left _ ?_
  rw [← principal_univ, ← principal_univ, prod_principal_principal, prod_principal_principal,
    comap_principal, comap_principal, sup_principal, principal_mono]
  intro l hl
  by_cases hl' : (e.symm l).1.1 ∈ U'
  · exact .inr ⟨mem_univ _, fun h => hl ⟨hl', h⟩⟩
  · exact .inl ⟨hl', mem_univ _⟩

end JoinsEnds.IsJoinedAlong

end Dimensions

variable {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs} {Q : Perturbation F}
  {Q' : Perturbation F'} {Q'' : Perturbation F''} [Unique η] {σ : W.SignSystem Q q d o}
  {σ' : W'.SignSystem Q' q' d' o'} {σ'' : W''.SignSystem Q'' q'' d'' o''} {χ : ℝ≥0 → ℤ}
  (hχ : IsNeckSign hX hW S atTop (fun t : ℝ≥0 => t.2) σ σ' σ'' χ)
  (h : hX.IsJoinedAlong hW S P P' P'' e g a) (hg : ContDiff ℝ ∞ g) {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
  (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
  (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hE : finrank ℝ E = 4)
  (hE' : finrank ℝ E' = 3) (hP : P.IsOver W Q) (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
  (h1' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
  (h1'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1)
include hχ h hρ₀ hQ hQl hQ₁ hK hN hN' hL hR hM hE hE' hP' hP'' h1' h1''

/-- **The number of solutions on a face** is a sum of products. -/
theorem IsNeckSign.eventually_number_face_eq {U' : Set Λ'} {U'' : Set Λ''}
    (hU' : P'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hU'' : P''.IsRegularOver W'' (fun _ _ => ()) U'' 0) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ (hP : (P.comp (contDiff_faceMap e hg t)).IsOver W Q)
      (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass),
      ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ W.withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      σ.number hP (U' ×ˢ U'') (Sum.rec x y) =
        productSign Λ' Λ'' * (χ t * ∑ᶠ u : ∀ k, (K k).CriticalClass,
          σ'.number hP' U' (Sum.rec u x) * σ''.number hP'' U'' (Sum.rec u y)) := by
  have (k : η) := (hK k).connectedSpace
  filter_upwards [hχ.eventually_number_eq (NNReal.tendsto_coe_atTop.2 tendsto_id) hρ₀ hQ hQl hQ₁ hK
    hN hN' hL hR hM hE hE hE hE' hP' hP'' h1' h1'' hU' hU'', eventually_ge_atTop a.toNNReal]
    with t h2 ht hP
  refine h2 _ hP fun l' l'' => ?_
  obtain ⟨c, hc, hcr, h3, h4⟩ := h t t.2 (Real.toNNReal_le_iff_le_coe.1 ht) l' l''
  exact ⟨c, hc, hcr, ⟨h3.metric_eq, h3.term_eq⟩, ⟨h4.metric_eq, h4.term_eq⟩⟩

include hg hP

/-- **Near a face** the family is regular up to the dimension one. -/
theorem IsNeckSign.eventually_isRegularTo (h' : P'.IsComplete W') (h'' : P''.IsComplete W'') :
    ∀ᶠ l in comap (faceTime e g) atTop, ∀ x,
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = l} 1 := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  obtain ⟨U', -, hU', g1⟩ := h'.exists_isRegularOver hE hE' (Sum.rec hK hN) hP'.toIsCylindrical hL
    isCompact_empty
  obtain ⟨U'', -, hU'', g2⟩ := h''.exists_isRegularOver hE hE' (Sum.rec hK hN')
    hP''.toIsCylindrical hR isCompact_empty
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hχ.eventually_number_face_eq h hg hρ₀ hQ hQl hQ₁ hK hN hN'
    hL hR hM hE hE' hP' hP'' h1' h1'' hU' hU'')
  have h1 := eventually_inf_principal.1 ((h.hasDimensionsAlong_two hK hN hN' hE hE' hP.isAdapted
    hP'.toIsCylindrical hP''.toIsCylindrical hL hR h' h'' g1 g2).eventually hE hE'
      (Sum.rec hN hN') hP.toIsCylindrical)
  have (k : κ ⊕ κ') : ConnectedSpace (Sum.elim N N' k).Slice :=
    Sum.rec (fun k => (hN k).connectedSpace) (fun k => (hN' k).connectedSpace) k
  filter_upwards [h1, tendsto_comap.eventually_ge_atTop (b : ℝ)] with l h1 hl x
  by_cases hlU : (e.symm l).1 ∈ U' ×ˢ U''
  · have h2 := (hb ⟨faceTime e g l, b.2.trans hl⟩ hl (hP.comp _) (fun k => x (.inl k))
      fun k => x (.inr k)).1
    have h3 := Family.isRegularTo_of_comp hE hE'
      (Sum.rec (fun k => (hN k).isRegular) fun k => (hN' k).isRegular) hP.toIsCylindrical
      (contDiff_faceMap e hg (faceTime e g l)) (l := (e.symm l).1) (x := x) (k := 0) (h2.mono ?_)
    · have h4 : finrank ℝ Λ = finrank ℝ (Λ' × Λ'') + 1 := by
        rw [← e.toLinearEquiv.finrank_eq, finrank_prod, finrank_self]
      rw [faceMap_faceTime, h4] at h3
      convert h3 using 1
      push_cast
      ring
    · rintro z ⟨hz, hzl⟩
      have h4 : (Sum.rec (fun k => x (.inl k)) fun k => x (.inr k) :
        ∀ k, (Sum.elim N N' k).CriticalClass) = x := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      exact ⟨h4.symm ▸ hz, hzl ▸ ⟨subset_closure hlU.1, subset_closure hlU.2⟩⟩
  · intro z hz L hL hF hd
    have h2 := h1 hlU z ⟨hz.1, hz.2.1, L, hL, hF, rfl⟩ hz.2.2
    omega

end FurtherProofs.InstantonKnot.LongNeck
