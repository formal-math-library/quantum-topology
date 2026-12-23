/-
Families over orbifolds which are joined along a face of their parameters.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.WallData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.FormerLayers
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedLayers
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NestedNecks
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RowClass
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems
import Canon.Lemmas.FurtherProofs.SingularCube.FaceMaps

/-!
# Families with a neck which becomes longer along a face

Families of metrics and perturbations are given on the halves of a neck in a four-orbifold. They are
parts of one family, which has one more parameter: along a face of the parameters the neck becomes
longer. The neck may belong to another metric than the given one.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_isJoinedTimes`: the family.
-/

open scoped ContDiff
open Real (smoothTransition)
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [MeasurableSpace L] [BorelSpace L]
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s : L → ℝ} {s' : R → ℝ} {r c ρ : ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] {P' : Family F' Λ'} {P'' : Family F'' Λ''} {C' : Set L} {C'' : Set R}

namespace LongNeck

omit [I.Boundaryless] [MeasurableSpace R] [BorelSpace R] in
/-- The metric on the left half is the given one where this is so on the half. -/
private theorem IsHalfAt.mem_or_metric_eq_one {X : LongNeck T' s T'' s' T r} {P : Family F Λ}
    {l : Λ} {l' : Λ'} (h : X.IsHalfAt c P l P' l') (hc : c < r) {U : Set M}
    (hC' : ∀ x ∈ X.left.source, X.left x ∈ U ∨ x ∈ C')
    (h' : ∀ x ∈ C', (P'.metric l').toFun x = 1) {y : M} (hy : X.time y ≤ 0) :
    y ∈ U ∨ (P.metric l).toFun y = 1 := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (hy.trans_lt X.pos)
  refine X.left.right_inv h1 ▸ (hC' _ (X.left.map_target h1)).imp_right fun h3 => ?_
  rw [h.metric_eq (by linarith), h' _ h3]

omit [I.Boundaryless] in
/-- Joined metrics are the given one where this is so on the halves. -/
private theorem IsJoinedAt.mem_or_metric_eq_one {X : LongNeck T' s T'' s' T r} {P : Family F Λ}
    {l : Λ} {l' : Λ'} {l'' : Λ''} (h : X.IsJoinedAt P l P' l' P'' l'') {U : Set M}
    (hC' : ∀ x ∈ X.left.source, X.left x ∈ U ∨ x ∈ C')
    (hC'' : ∀ x ∈ X.right.source, X.right x ∈ U ∨ x ∈ C'')
    (h' : ∀ x ∈ C', (P'.metric l').toFun x = 1) (h'' : ∀ x ∈ C'', (P''.metric l'').toFun x = 1)
    (y : M) : y ∈ U ∨ (P.metric l).toFun y = 1 := by
  obtain ⟨c, -, hc, h1, h2⟩ := h
  rcases le_total (X.time y) 0 with hy | hy
  · exact h1.mem_or_metric_eq_one hc hC' h' hy
  · exact h2.mem_or_metric_eq_one hc hC'' h'' (neg_nonpos.2 hy)

variable [J.Boundaryless] [T2Space M] [T2Space L] [T2Space R] {η κ κ' κ'' : Type} [Finite η]
  [Finite κ'] [Finite κ''] {K : η → SliceDatum J} [∀ k, ConnectedSpace (K k).Slice]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {N'' : κ'' → SliceDatum J} {ε'' : κ'' → ℝ} {W : F.Ends N ε}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => 1) ε')}
  {W'' : F''.Ends (Sum.elim K N'') (Sum.elim (fun _ => -1) ε'')} {G : T.Stretch}
  {X : LongNeck T' s T'' s' (T.stretch G) r}
  {V : (F.stretch G).Ends (Sum.elim N' N'') (Sum.elim ε' ε'')} {i : κ' ⊕ κ'' ≃ κ}
  {hG : ∀ x, 0 < W.time x → G.toFun x = 1} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {C : Set M}

/-- **Families on the halves** of a neck, which becomes longer along a face of the parameters, are
parts of one family.  The neck belongs to the metric `G`. -/
theorem JoinsEnds.exists_isJoinedTimes (hX : X.JoinsEnds (F.stretch G) W' W'')
    (hW : X.HasOuterEnds W' W'' V) (hV : V.IsReindexed (W.inFrames hG) i) (S : Slab r)
    (hGS : ∀ a, 0 ≤ a → ∀ x, IsStraight ((X.longer S a).toFun x * G.toFun x))
    -- the sets where the metrics are the given ones
    (hC' : ∀ x ∈ X.left.source, G.toFun (X.left x) = 1 ∨ x ∈ C')
    (hC'' : ∀ x ∈ X.right.source, G.toFun (X.right x) = 1 ∨ x ∈ C'')
    (hC : ∀ x ∈ C, G.toFun x = 1 ∧ r ≤ |X.time x|)
    (hCl : ∀ x ∈ X.left.source, X.left x ∈ C → x ∈ C')
    (hCr : ∀ x ∈ X.right.source, X.right x ∈ C → x ∈ C'')
    (hc : 0 < c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 3)
    (hQ : ∀ x ∈ Q.support, ρ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c)
    (hP' : P'.IsIn W' Q' (W'.wallData ρ C')) (hPc' : P'.IsCylindricalAfter W' c)
    (hP'' : P''.IsIn W'' Q'' (W''.wallData ρ C'')) (hPc'' : P''.IsCylindricalAfter W'' c)
    (e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ) {g : Λ' × Λ'' → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ P : Family F Λ, P.IsIn W Q (W.wallData ρ C) ∧ P.IsCylindricalAfter W (c + 5) ∧
      ∀ t, 1 ≤ t → ∀ l' l'', X.IsJoinedTimes (X.longer S t) (P.inFrames W hG)
        (faceMap e g t (l', l'')) P' l' P'' l'' := by
  -- the joined family
  obtain ⟨P₁, h1, hj⟩ : ∃ P₁ : Family (F.stretch G) (Λ' × Λ''), P₁.IsCylindricalAfter V (c + 3) ∧
      ∀ l : Λ' × Λ'', X.IsHalfAt c P₁ l P' l.1 ∧ X.swap.IsHalfAt c P₁ l P'' l.2 := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + c := ⟨r - c, (sub_add_cancel r c).symm⟩
    obtain ⟨σ, hσ⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ')
    obtain ⟨σ', hσ'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ'')
    obtain ⟨P₁, h1, h2, -⟩ := hX.exists_family hW (by linarith) hc hσ hσ' hPc' hPc''
    exact ⟨P₁, add_comm c 3 ▸ h2.of_late, fun l => h1.isHalfAt⟩
  have hj' (l : Λ' × Λ'') : X.IsJoinedAt P₁ l P' l.1 P'' l.2 := ⟨c, hc.le, by linarith, hj l⟩
  have h2' (x) (hx : c < s x) (l) : (P'.metric l).toFun x = 1 :=
    hPc'.metric_eq_one (hX.isEndTime_left.lt_time hc.le hx)
  have h2 (l) {y : M} (hy : X.time y + r ∈ Set.Ioo S.lower S.upper) : (P₁.metric l).toFun y = 1 :=
    (hj l).1.metric_eq_one_of_mem_slab hS (by linarith) (fun x hx => h2' x hx _) hy
  -- the length of the neck
  let a (l : Λ) : ℝ := faceTime e g l * smoothTransition (faceTime e g l)
  have ha0 (l) : 0 ≤ a l := by
    rcases le_total (faceTime e g l) 0 with h | h
    · exact ((congrArg _ (smoothTransition.zero_of_nonpos h)).trans (mul_zero _)).ge
    · exact mul_nonneg h (smoothTransition.nonneg _)
  have ha : ContDiff ℝ ∞ a := (contDiff_faceTime e hg).mul
    (smoothTransition.contDiff.comp (contDiff_faceTime e hg))
  let f (l : Λ) : Λ' × Λ'' := (e.symm l).1
  have hf : ContDiff ℝ ∞ f := contDiff_fst.comp e.symm.contDiff
  have hfl (t l) : f (faceMap e g t l) = l := symm_faceMap_fst e l
  have hat (t) (ht : 1 ≤ t) (l) : a (faceMap e g t l) = t := by
    simp [a, smoothTransition.one_of_one_le ht]
  let P₂ : Family (F.stretch G) Λ :=
    { P₁.comp hf with
      metric := fun l => X.longer S (a l) * P₁.metric (f l)
      isSmoothFamily_metric :=
        ((X.isSmoothFamily_longer S).comp ha).mul (P₁.isSmoothFamily_metric.comp hf)
      core := P₁.core ∪ {x | V.time x ≤ 0}
      isCompact_core := P₁.isCompact_core.union (V.isEndSystem.isCompact_le 0)
      metric_eq_one := fun l {x} hx => by
        show (X.longer S (a l)).toFun x * (P₁.metric (f l)).toFun x = 1
        rw [hX.longer_eq_one_of_time_pos S (ha0 l) hW x (not_le.1 fun h => hx (.inr h)),
          P₁.metric_eq_one _ fun h => hx (.inl h), one_mul]
      support_subset := fun m => (P₁.support_subset m).trans Set.subset_union_left }
  have h3 (l y) : IsStraight ((P₂.metric l).toFun y) := by
    show IsStraight ((X.longer S (a l)).toFun y * (P₁.metric (f l)).toFun y)
    by_cases hy : X.time y + r ∈ Set.Ioo S.lower S.upper
    · rw [h2 _ hy, mul_one]
      exact (X.isNeckTime.posDef_slowed _ _ y).isStraight
    · rw [X.longer_eq_one S (ha0 l) hy, one_mul]
      exact h1.isStraight _ y
  have hP₂ : P₂.IsCylindricalAfter V (c + 3) := ⟨h3, fun hx => hx.elim h1.time_le fun hx =>
    le_trans hx (by linarith), h1.isSliceTermAfter, h1.isLocalOver, h1.isLocalOver_localTerm⟩
  -- the family in the given frames
  obtain ⟨P₃, h4, h5, h6, -⟩ := (hV.symm.isCylindricalAfter hP₂).exists_former (by linarith)
    fun l y => by
      rcases (hj' (f l)).mem_or_metric_eq_one (U := {y | G.toFun y = 1}) hC' hC'' (hP'.mem _).2
        (hP''.mem _).2 y with hy | hy
      · rw [show G.toFun y = 1 from hy, mul_one]
        exact h3 l y
      · show IsStraight ((X.longer S (a l)).toFun y * (P₁.metric (f l)).toFun y * G.toFun y)
        rw [hy, mul_one]
        exact hGS _ (ha0 l) y
  have h7 (l) : (P₃.metric l, P₃.term l) ∈ W.layeredData ρ :=
    QuaternionBundle.Ends.mem_layeredData_of_stretch (hV.symm.layeredData_subset
      (hX.longerFamily_mem_layeredData hW (ha0 l) hc.le (by linarith) (hj (f l)).1 (hj (f l)).2
        hρ hρ' (hP'.mem _).1 (hP''.mem _).1)) (h5 l) (h6 l)
  -- the given fixed term
  obtain ⟨P, h8, h9, h10, -⟩ := h4.exists_isOver_support_subset (by linarith) (R := ρ)
    (fun {x} hx => by
      filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
        (hρ.trans_le hx)] with y hy l
      exact QuaternionBundle.Ends.eq_one_of_mem_layeredData (h7 l) hy) hQ hQl
    fun k A hA t y ht => hQc k A hA t y (lt_trans (by linarith) ht)
  refine ⟨P, ⟨h8, fun l => ⟨(h10 l).1.symm ▸
    QuaternionBundle.Ends.mem_layeredData_congr (h7 l) (h10 l).2, fun x hx => ?_⟩⟩,
    h9.mono (by linarith), fun t ht l' l'' => ⟨P₁.comp (f := fun _ : Unit => (l', l''))
      contDiff_const, ⟨c, hc.le, by linarith, ⟨(hj (l', l'')).1.1, (hj (l', l'')).1.2⟩,
        (hj (l', l'')).2.1, (hj (l', l'')).2.2⟩, ?_, fun A hA => ?_⟩⟩
  · obtain ⟨k1, k2⟩ := hC x hx
    show (P.metric l).toFun x = 1
    rw [(h10 l).1, h5, k1, mul_one]
    show (X.longer S (a l)).toFun x * (P₁.metric (f l)).toFun x = 1
    rw [((hj' (f l)).mem_or_metric_eq_one (U := Cᶜ) (fun y hy => imp_iff_not_or.1 (hCl y hy))
      (fun y hy => imp_iff_not_or.1 (hCr y hy)) (hP'.mem _).2 (hP''.mem _).2 x).resolve_left
        (not_not_intro hx), mul_one]
    refine X.longer_eq_one S (ha0 l) fun k3 => ?_
    rcases le_abs.1 k2 with k | k
    · linarith [k3.2]
    · linarith [k3.1, S.nonneg]
  · refine MetricFrame.Stretch.ext (funext fun y => ?_)
    show (P.metric _).toFun y * (G.toFun y)⁻¹ = _
    rw [(h10 _).1, h5, Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos y).ne'.isUnit]
    show (X.longer S (a _)).toFun y * (P₁.metric (f _)).toFun y = _
    rw [hat t ht, hfl]
    rfl
  · rw [← G.components_components_inv A] at hA ⊢
    rw [P.term_stretch, (h10 _).2 _ ((F.isConnection_components G).1 hA), h6]
    show P₁.term (f _) _ = _
    rw [hfl]
    rfl

end LongNeck

end FurtherProofs.Orbifold
