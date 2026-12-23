/-
The signs of constant connections on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.EquationSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSlicewise
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# Constant connections have the sign one

A constant connection on a cylinder does not change if it is cut at a late time.  So for coherent
signs its sign is its own square.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isSplitting_fieldOperator`: the linearised
  equation is cut far out on an end.
* `FurtherProofs.InstantonKnot.SliceDatum.IsCoherent.sign_constant`: the sign of a constant
  connection.
* `FurtherProofs.InstantonKnot.SliceDatum.IsCoherent.number_eq`: **the numbers of solutions** on a
  cylinder are the entries of the unit matrix.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot.SliceDatum (limits)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

private theorem norm_sub_self_le {V : Type*} [SeminormedAddCommGroup V] (x : V) {ε : ℝ}
    (hε : 0 < ε) : ‖x - x‖ ≤ ε := by
  rw [sub_self, norm_zero]
  exact hε.le

/-- **Far out on an end** the equation is that on the manifold and that on the cylinder. -/
theorem QuaternionBundle.Ends.isGluedProblem_endNeck (hP : P.IsCylindricalAfter W 0) (k : κ) {r : ℝ}
    (hr : 0 < r) : (W.endNeck k hr).IsGluedProblem
      ((P.comp (ContinuousLinearMap.fst ℝ Λ Unit).contDiff).problem fun _ _ => ((), ()))
      (P.problem fun _ _ => ()) (((N k).family Unit).problem fun _ _ => ()) where
  left := isHalfProblem_endNeck k hP (.fst ℝ Λ Unit) hr (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
  right :=
    have h := isHalfProblem_swap_endNeck k hP (.fst ℝ Λ Unit) hr (π' := .snd ℝ Λ Unit)
      (ϖ := .id ℝ ℝ) (c := fun _ A => W.clock (N k).term 0 (1 + (2 * r + 4)) A - 0) zero_lt_one
      (fun _ _ => rfl) (c' := fun _ A => InstantonKnot.clock 0 1 (fun t => (N k).term.function
        fun y => WithLp.toLp 2 fun i : Fin 3 => A (ε k * (t + 1), y) i.succ) - 0) fun _ => rfl
    ⟨h.1, h.2, h.3, fun _ _ _ _ _ _ => rfl⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ Λ]

omit [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ Λ] in
/-- The linearised equation with one more parameter and one more condition, both trivial. -/
private theorem _root_.FurtherProofs.InstantonKnot.Problem.IsLinearization.prodUnit {l : Λ}
    {A : M → FormSpace} {D : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hD : (P.problem fun _ _ => ()).IsLinearization (l, A) D) :
    ((P.comp (ContinuousLinearMap.fst ℝ Λ Unit).contDiff).problem fun _ _ =>
      ((), ())).IsLinearization ((l, ()), A) ((.fst ℝ (Lp (ImaginaryForm 4) 2 T.volume) Unit ∘L D ∘L
          (ContinuousLinearMap.fst ℝ Λ Unit).prodMap (.id ℝ F.imaginaryForms.jets)).prod 0) := by
  have h0 : ((P.problem fun _ _ => ()).comp Prod.fst).IsLinearization ((l, ()), A)
      (D ∘L (ContinuousLinearMap.fst ℝ Λ Unit).prodMap (.id ℝ F.imaginaryForms.jets)) :=
    hD.comp (f := Prod.fst) (l' := (l, ())) (π := .fst ℝ Λ Unit) fun _ => rfl
  exact fun m K w hK => ⟨(h0 m K w hK).1, hasDerivAt_const _ _⟩

/-- **The linearised equation is cut** far out on an end. -/
theorem QuaternionBundle.Ends.isSplitting_fieldOperator (hP : P.IsCylindricalAfter W 0) {k : κ}
    (hk : ε k = 1) {l : Λ} {A : M → FormSpace} {B : ℝ × (N k).Slice → FormSpace}
    (hA : F.theory.IsField A) (hB : (N k).bundle.cylinder.theory.IsField B)
    (hAB : ∀ {r : ℝ} (hr : 0 < r) p, A ((W.endNeck k hr).right p) = B p)
    {D : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    {D' : Unit × (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume × Unit}
    (hD : (P.problem fun _ _ => ()).IsLinearization (l, A) D)
    (hD' : (((N k).family Unit).problem fun _ _ => ()).IsLinearization ((), B) D')
    {S : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {S' : (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (hS : ∀ K, (D (0, K)).1 = S K) (hS' : ∀ K, (D' (0, K)).1 = S' K) :
    IsSplitting atTop (W.pieces k) (fun _ => S) (S.prodMap S') := by
  have hr := (map_val_Ioi_atTop (0 : ℝ)).le
  have hg (r : Ioi (0 : ℝ)) := isGluedProblem_endNeck hP k r.2
  have hs := LongNeck.isSlicewise_of_isGluedProblem hg hr fun r => W.joinsEnds_endNeck k r.2 hk
  have h2 (ε : ℝ) (hε : 0 < ε) (r : Ioi (0 : ℝ)) :
      (W.endNeck k r.2).IsLinearizedNear (P.problem fun _ _ => ()) l A D ε :=
    ⟨A, D, hA, fun _ _ => rfl, hD, norm_sub_self_le D hε⟩
  have h3 (ε : ℝ) (hε : 0 < ε) (r : Ioi (0 : ℝ)) : (W.endNeck k r.2).swap.IsLinearizedNear
      (((N k).family Unit).problem fun _ _ => ()) () A D' ε :=
    ⟨B, D', hB, fun p _ => hAB r.2 p, hD', norm_sub_self_le D' hε⟩
  have h4 := LongNeck.isSplitting_linearization hg hr hs.1 hs.2 (z := fun _ => ((l, ()), A))
    (.of_forall fun _ => hA) (.of_forall fun _ => hD.prodUnit) (fun ε hε => .of_forall (h2 ε hε))
    (fun ε hε => .of_forall (h3 ε hε)) (hs.1.commutesWithTime (z := (l, A))
      (W.endNeck k one_pos).isNeckTime_left.contMDiff.continuous hA.1 hD)
    (hs.2.commutesWithTime (z := ((), B))
      (W.endNeck k one_pos).isNeckTime_right.contMDiff.continuous hB.1 hD')
  intro ε hε
  filter_upwards [h4 ε hε] with r h5
  rw [← pieces_endNeck r.2 (hg r).left.isIdentification_imaginaryForms
    (hg r).right.isIdentification_imaginaryForms]
  refine ⟨fun u => (congrArg norm ?_).trans_le (((norm_fst_le _).trans (h5.comm_cut
    (u, 0))).trans_eq (congrArg (ε * ·) (by simp))), fun v => (congrArg norm ?_).trans_le
      (((norm_fst_le _).trans (h5.comm_glue (v, 0))).trans_eq (congrArg (ε * ·) (by simp)))⟩
  · exact congrArg₂ (· - ·) (Prod.ext (hS _).symm (hS' _).symm) (congrArg _ (hS u).symm)
  · exact congrArg₂ (· - ·) (hS _).symm (congrArg _ (Prod.ext (hS _).symm (hS' _).symm))

omit [FiniteDimensional ℝ Λ] in
/-- The same with the cylinder in the first place. -/
private theorem QuaternionBundle.Ends.isSplitting_piecesSwap {k : κ}
    {S : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {S' : (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (h : IsSplitting atTop (W.pieces k) (fun _ => S) (S.prodMap S')) :
    IsSplitting atTop (W.piecesSwap k) (fun _ => S) (S'.prodMap S) := by
  have h1 (r : Ioi (0 : ℝ)) : W.piecesSwap k r = (W.pieces k r).swap :=
    W.isEndSystem.piecesSwap_eq (ImaginaryForm 4) _ _ r
  exact fun ε hε => (h ε hε).mono fun r h => h1 r ▸ h.swap

namespace SliceDatum

variable {N : SliceDatum J} {d : N.CriticalClass → ZMod 2} {o : N.Signs}

/-- The connections which are constant far out. -/
private theorem constant_mem_near (b : {b // N.term.IsCritical b}) :
    (pathForm fun _ => b.1) ∈ N.cylinder.near fun | .inl _ => b | .inr _ => b := by
  refine ⟨_, 0, b.2.1.path.isConnection_pathForm, .refl _ _, fun k => ?_⟩
  rcases k with k | k
  exacts [fun t y _ => rfl, fun t y _ => rfl]

omit [J.Boundaryless] in
private theorem changeSign_cylinder {δ x k s} :
    N.cylinder.changeSign (fun _ => 0) δ x k s = 1 := by
  simp [QuaternionBundle.Ends.changeSign]

private theorem isSplitting_constant {b : {b // N.term.IsCritical b}}
    {D : Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × Unit}
    (hD : ((N.family Unit).problem fun _ _ => ()).IsLinearization ((), pathForm fun _ => b.1) D) :
    IsSplitting atTop (N.cylinder.piecesSwap (.inr 0))
      (fun _ => ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm fun _ => b.1))
      ((((N.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm fun _ => b.1)).prodMap
        (((N.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm fun _ => b.1))) := by
  have hb := isField_constant b.2.1
  have hT (K) : (D (0, K)).1 = ((N.family Unit).problem fun _ _ => ()).fieldOperator
      ((), pathForm fun _ => b.1) K := DFunLike.congr_fun (hD.fieldOperator_eq hb).symm K
  exact QuaternionBundle.Ends.isSplitting_piecesSwap <|
    QuaternionBundle.Ends.isSplitting_fieldOperator (W := N.cylinder) (P := N.family Unit)
    N.isCylindricalAfter_family (k := .inr 0) (l := ()) (A := pathForm fun _ => b.1)
    (B := pathForm fun _ => b.1) rfl hb hb (fun _ _ => rfl) hD hD hT hT

private theorem isInvertible_fieldOperator {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.theory.IsField A)
    {D : Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × Unit}
    (hD : ((N.family Unit).problem fun _ _ => ()).IsLinearization ((), A) D)
    (hi : D.IsInvertible) :
    (((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A)).IsInvertible :=
  (hD.fieldOperator_eq hA).symm ▸ isInvertible_fst_comp_inr hi

private theorem corner_bordered_linearization {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.theory.IsField A)
    {D : Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × Unit}
    (hD : ((N.family Unit).problem fun _ _ => ()).IsLinearization ((), A) D) :
    corner (bordered (((N.family Unit).problem fun _ _ => ()).linearization ((), A))) =
      ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A) :=
  (corner_bordered _).trans ((congrArg (fun L : Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × Unit => .fst ℝ _ Unit ∘L L ∘L .inr ℝ Unit _)
        hD.linearization_eq).trans (hD.fieldOperator_eq hA).symm)

/-- The linearised equation at a constant connection is an isomorphism. -/
theorem isInvertible_fieldOperator_constant (b : {b // N.term.IsCritical b})
    (hker : ∀ v, N.term.hessian b.2.1 v = 0 → v = 0) : (((N.family Unit).problem fun _ _ =>
      ()).fieldOperator ((), pathForm fun _ => b.1)).IsInvertible :=
  let ⟨_, hD, hi⟩ := isRegular_constant (C := fun _ _ => ()) b.2 hker ()
  isInvertible_fieldOperator (isField_constant b.2.1) hD hi

/-- **The sign of a constant connection** is one. -/
theorem IsCoherent.sign_constant (h : N.IsCoherent d o) (b : {b // N.term.IsCritical b})
    (hker : ∀ v, N.term.hessian b.2.1 v = 0 → v = 0) :
    (o (limits ⟦b⟧ ⟦b⟧)).sign ⟨((), pathForm fun _ => b.1), constant_mem_withLimits b⟩
      ((((N.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm fun _ => b.1)).prodMap
        (.id ℝ (Fin 0 → ℝ))) = 1 := by
  obtain ⟨D, hD, -⟩ := isRegular_constant (C := fun _ _ => ()) b.2 hker ()
  let B : ∀ k, {b // (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).term.IsCritical b} :=
    fun | .inl _ => b | .inr _ => b
  obtain ⟨U, hU, h1⟩ := h.outgoing () B (k := .inr 0) (B (.inr 0)) rfl
  have hB : limits ⟦b⟧ ⟦b⟧ = fun k => ⟦B k⟧ := by
    funext k
    rcases k with k | k <;> rfl
  have hB' {i : DecidableEq (Fin 1 ⊕ Fin 1)} : @update _ _ i B (.inr 0) (B (.inr 0)) = B :=
    update_eq_self _ _
  rw [hB'] at h1
  have hm : (pathForm fun _ => b.1) ∈ N.cylinder.near B := constant_mem_near b
  have hm' := constant_mem_withLimits b
  have hs {x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
      (hx : x = limits ⟦b⟧ ⟦b⟧) (h : (pathForm fun _ => b.1) ∈ N.cylinder.withLimits x) {p q : ℕ}
      (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)) :
      (o x).sign ⟨((), pathForm fun _ => b.1), h⟩ S =
        (o (limits ⟦b⟧ ⟦b⟧)).sign ⟨((), pathForm fun _ => b.1), hm'⟩ S := by
    subst hx
    rfl
  exact sign_eq_one h1 (isInvertible_fieldOperator_constant b hker) (isSplitting_constant hD)
    (z := fun _ => ⟨((), pathForm fun _ => b.1), mem_of_mem_nhds hU, hm⟩)
    (z₁ := ⟨((), pathForm fun _ => b.1), trivial, hm⟩)
    (z₂ := ⟨((), pathForm fun _ => b.1), mem_of_mem_nhds hU, hm⟩)
    (o := o (limits ⟦b⟧ ⟦b⟧)) (w := ⟨((), pathForm fun _ => b.1), hm'⟩) (fun _ => rfl) rfl rfl
    (fun _ => changeSign_cylinder) rfl (fun _ _ _ S => hs hB.symm _ S)
    (fun S => hs hB.symm _ S) fun S => hs hB.symm _ S

/-- The sign of a constant connection for the linearised equation. -/
theorem IsCoherent.sgn_constant (h : N.IsCoherent d o) (b : {b // N.term.IsCritical b})
    (hker : ∀ v, N.term.hessian b.2.1 v = 0 → v = 0) :
    (o (limits ⟦b⟧ ⟦b⟧)).sgn ((), pathForm fun _ => b.1)
      (((N.family Unit).problem fun _ _ => ()).linearization ((), pathForm fun _ => b.1)) = 1 := by
  obtain ⟨D, hD, -⟩ := isRegular_constant (C := fun _ _ => ()) b.2 hker ()
  let z : N.frame.cylinder.FieldSpace
      {z : Unit × (ℝ × N.Slice → FormSpace) | z.2 ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b⟧)} :=
    ⟨((), pathForm fun _ => b.1), constant_mem_withLimits b⟩
  exact (dif_pos (constant_mem_withLimits b)).trans ((sign_eq_of_eq_zero (o (limits ⟦b⟧ ⟦b⟧)) z
    Module.finrank_zero_of_subsingleton Module.finrank_zero_of_subsingleton
    (corner_bordered_linearization (isField_constant b.2.1) hD)).trans (h.sign_constant b hker))

private theorem IsCoherent.sgn_eq (h : N.IsCoherent d o)
    {x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
    {A B : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.theory.IsField A)
    (hB : N.bundle.cylinder.theory.IsField B) (hA' : A ∈ N.cylinder.withLimits x)
    (hB' : B ∈ N.cylinder.withLimits x) (hAB : N.bundle.cylinder.IsGaugeEquivalent A B)
    (hr : ((N.family Unit).problem fun _ _ => ()).IsRegular ((), A)) :
    (o x).sgn ((), A) (((N.family Unit).problem fun _ _ => ()).linearization ((), A)) =
      (o x).sgn ((), B) (((N.family Unit).problem fun _ _ => ()).linearization ((), B)) :=
  ((h.isInvariant x).sgn_eq (z := ((), A)) (w := ((), B))
    (N.bundle.cylinder.theory.isCondition_of_subsingleton _) hA hB hA' hB' rfl hAB hr).2

/-- **The numbers of solutions** on a cylinder are the entries of the unit matrix. -/
theorem IsCoherent.number_eq [DecidableEq N.CriticalClass] (h : N.IsCoherent d o)
    (hker : ∀ b : {b // N.term.IsCritical b}, ∀ v, N.term.hessian b.2.1 v = 0 → v = 0)
    (s t : N.CriticalClass) : ((N.family Unit).problem fun _ _ => ()).number
      {z | z.2 ∈ N.cylinder.withLimits (limits s t)} (o (limits s t)).sgn =
        (1 : Matrix N.CriticalClass N.CriticalClass ℤ) s t := by
  by_cases hst : s = t
  · subst hst
    induction s using Quotient.inductionOn with | h b
    rw [Matrix.one_apply_eq]
    exact (count_eq b (hker b) () h.sgn_eq).trans (h.sgn_constant b (hker b))
  · rw [Matrix.one_apply_ne hst]
    exact count_eq_zero hst _

end SliceDatum

end FurtherProofs.InstantonKnot
