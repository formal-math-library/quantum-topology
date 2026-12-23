/-
Perturbations of the equation of anti-self-duality on longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line

/-!
# Perturbations on longer and longer necks

The ends of two four-manifolds are joined in longer and longer necks.  Perturbations on both of
them, which far out are those of the slices, are parts of perturbations on the whole manifolds.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsCylindrical.exists_perturbation`: the term of a family for
  one parameter is a perturbation which is that of the slices far out.
* `FurtherProofs.InstantonKnot.LongNeck.exists_isStretching`: the perturbations on longer and
  longer necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- **The term for one parameter** of a cylindrical family is a cylindrical perturbation. -/
theorem Family.IsCylindrical.exists_perturbation {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    (hP : P.IsCylindrical W) (l : Λ) :
    ∃ Q : Perturbation F, Q.toFun = P.term l ∧ (Q.family Unit).IsCylindrical W := by
  obtain ⟨R, hR, hR'⟩ := hP.exists_isLocalOver
  obtain ⟨R₁, -, -, h1⟩ := hP.isAdapted.exists_isSliceTermAfter
  have h (s : Finset P.Index) : ∃ Q : Perturbation F,
      Q.IsLocalOver (fun x => max R (W.time x)) ∧ ∀ A x, Q.toFun A x =
        P.fixedTerm.toFun A x + ∑ m ∈ s, P.coefficient m l • (P.localTerm m).toFun A x := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨P.fixedTerm, hR, fun A x => (add_zero _).symm⟩
    | cons m s hm ih =>
      obtain ⟨Q, hQ, h⟩ := ih
      refine ⟨Q + P.coefficient m l • P.localTerm m, fun f g x hfg =>
        congrArg₂ (· + ·) (hQ f g x hfg) (congrArg (_ * ·) (hR' m f g x hfg)), fun A x => ?_⟩
      rw [Finset.sum_cons, add_left_comm, ← h, add_comm]
      rfl
  obtain ⟨Q, hQ, h⟩ := h Finset.univ
  have h2 : Q.toFun = P.term l := funext₂ h
  exact ⟨Q, h2, fun _ _ => Matrix.PosDef.one, ⟨R₁, fun k => h2 ▸ h1 l k⟩, R, hQ, Empty.rec⟩

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s s₀ : L → ℝ} {s' s₀' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {a : ℝ}
  [J.Boundaryless] {η : Type} [Finite η] {κ κ' : Type*} [Finite κ] [Finite κ']
  {K : η → SliceDatum J} [∀ k, ConnectedSpace (K k).Slice] {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {P' : Perturbation F'} {P'' : Perturbation F''}

/-- **Perturbations on longer and longer necks** whose parts on the halves are given.  They are
sliced if these are. -/
theorem exists_isStretching {X : ∀ i, LongNeck T' s₀ T'' s₀' (T i) (r i + a)}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hW : ∀ i, (X i).HasOuterEnds W' W'' (W i)) (hr : Tendsto r l atTop) (hr' : ∀ i, 2 ≤ r i)
    (ha : 0 < a) (hs : IsEndTime (fun k => ((W'.late ha.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late ha.le).toEnd (.inl k)).toEnd) s')
    (h' : (P'.family Unit).IsCylindricalAfter W' a)
    (h'' : (P''.family Unit).IsCylindricalAfter W'' a) :
    ∃ P : ∀ i, Perturbation (F i), IsStretching l
        (fun i => (X i).later (two_pos.trans_le (hr' i)) ha.le
          ((hX i).isEndTime_left.isLaterTime ha hs) ((hX i).isEndTime_right.isLaterTime ha hs')
            hs.toIsNeckTime hs'.toIsNeckTime)
        (W'.late ha.le) (W''.late ha.le) (fun i => (W i).late ha.le) (P'.family Unit)
        (P''.family Unit) (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ())
        (fun _ _ _ => ((), ())) ∧
      (∀ i, ((P i).family Unit).IsCylindrical ((W i).late ha.le)) ∧
        ∀ R₁, (P'.family Unit).IsSlicedAfter W' 0 R₁ → (P''.family Unit).IsSlicedAfter W'' 0 R₁ →
          ∀ i, ((P i).family Unit).IsSlicedAfter (W i) 0 R₁ := by
  choose Q hQ hQc hQs using fun i => (hX i).exists_family (hW i) (hr' i) ha hs hs' h' h''
  choose P hP hPc using fun i => (hQc i).isCylindrical.exists_perturbation ((), ())
  refine ⟨P, ⟨hr, fun i => (hX i).later (two_pos.trans_le (hr' i)) ha hs hs', fun i =>
    (hW i).later (two_pos.trans_le (hr' i)) ha.le ((hX i).isEndTime_left.isLaterTime ha hs)
      ((hX i).isEndTime_right.isLaterTime ha hs') hs.toIsNeckTime hs'.toIsNeckTime, fun i => ?_,
    (h'.late ha.le).isCylindrical, (h''.late ha.le).isCylindrical,
    F'.theory.isCondition_of_contDiff contDiff_const,
    F''.theory.isCondition_of_contDiff contDiff_const,
    fun i => (F i).theory.isCondition_of_contDiff contDiff_const⟩, hPc, fun R₁ h1 h2 i l => ?_⟩
  · have h1 (A : M i → FormSpace) (x : M i) : ((P i).family (Unit × Unit)).term ((), ()) A x =
        (Q i).term ((), ()) A x :=
      congrFun₂ (((P i).family_term ((), ())).trans (hP i)) A x
    exact ⟨⟨(hQ i).left.isIdentification, fun _ _ _ => rfl, fun _ _ _ _ hA hA' hx h =>
        (h1 _ _).trans ((hQ i).left.term_eq _ hA hA' hx h), fun _ _ _ _ _ _ => rfl⟩,
      (hQ i).right.isIdentification, fun _ _ _ => rfl, fun _ _ _ _ hA hA' hx h =>
        (h1 _ _).trans ((hQ i).right.term_eq _ hA hA' hx h), fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨θ, Ω, t, O, J', h3, -, h4⟩ := hQs i R₁ h1 h2 ((), ())
    have h5 : (Q i).metric ((), ()) = 1 := MetricFrame.Stretch.ext <| funext fun y => by
      set Y := (X i).later (two_pos.trans_le (hr' i)) ha.le
        ((hX i).isEndTime_left.isLaterTime ha hs) ((hX i).isEndTime_right.isLaterTime ha hs')
          hs.toIsNeckTime hs'.toIsNeckTime
      have hr := Y.pos
      rcases le_or_gt (Y.time y) 0 with hy | hy
      · obtain ⟨h6, h7⟩ := Y.isNeckHalf_left.apply_symm (y := y) (by linarith)
        rw [← Y.left.right_inv h6]
        exact (hQ i).left.metric_eq ((), ()) (by linarith)
      · obtain ⟨h6, h7⟩ := Y.isNeckHalf_right.apply_symm (y := y) (by linarith)
        rw [← Y.right.right_inv h6]
        exact (hQ i).right.metric_eq ((), ()) (by linarith)
    have h6 : (F i).IsSliced Ω t O (P i).toFun := hP i ▸ h4
    exact ⟨θ, Ω, t, O, J', h5.subst (motive := fun G => (W i).IsProductSystem G 0 R₁ Ω t O J') h3,
      h6, ((P i).family_term l).symm ▸ h6⟩

end LongNeck

end FurtherProofs.InstantonKnot
