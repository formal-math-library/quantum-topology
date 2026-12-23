/-
Functions of connections over the parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Restrictions

/-!
# Functions of connections over the parts

Let a closed three-orbifold be the disjoint union of finitely many parts, and let the function of a
slice term be the sum of functions of the restrictions of a connection to the parts.  Then its
gradient restricts to the gradients of these functions, and critical connections over the parts fit
together.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.areRestrictions_of_function`: the gradients.
* `FurtherProofs.Orbifold.SliceTerm.AreRestrictions.exists_isCritical`: critical connections.
-/

open scoped Quaternion RealInnerProductSpace
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : κ → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, OrbifoldSpace I' (N k)]
  {T : MetricFrame I M 3} {T' : ∀ k, MetricFrame I' (N k) 3} {F : QuaternionBundle T}
  {F' : ∀ k, QuaternionBundle (T' k)} {j : ∀ k, OpenPartialHomeomorph (N k) M}

/-- The parts are closed and open. -/
theorem MetricFrame.AreParts.isClopenPart (h : MetricFrame.AreParts T' T j)
    (hF : ∀ k, (F' k).IsIdentification F.toMetricBundle (j k)) (k : κ) :
    F.toMetricBundle.IsClopenPart (F' k).toMetricBundle (j k) :=
  ⟨hF k, h.source_eq k, h.isClosed_target k⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [∀ k, MeasurableSpace (N k)] [∀ k, BorelSpace (N k)]

namespace SliceTerm

/-- The derivative of the function along a line. -/
private theorem hasDerivAt_function_line [CompactSpace M] {S : SliceTerm F}
    {a b : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (hb : F.IsConnection b) :
    HasDerivAt (fun s : ℝ => S.function (a + s • b)) (∫ x, ⟪S.toFun a x, b x⟫ ∂T.volume) 0 := by
  have h1 := S.hasDerivAt_function 0 (ha.line hb)
  have h2 (x : M) : _root_.deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simpa only [h2, zero_smul, add_zero] using h1

variable [I.Boundaryless] [I'.Boundaryless] {S' : ∀ k, SliceTerm (F' k)} {S : SliceTerm F}

/-- **Slice terms whose function is a sum** of functions over the parts. -/
theorem areRestrictions_of_function [Fintype κ] [CompactSpace M] [∀ k, CompactSpace (N k)]
    (h : MetricFrame.AreParts T' T j)
    (hF : ∀ k, (F' k).IsIdentification F.toMetricBundle (j k))
    (hS : ∀ a, F.IsConnection a → S.function a = ∑ k, (S' k).function (a ∘ j k)) :
    AreRestrictions S' S j where
  areParts := h
  isIdentification := hF
  toFun_comp k {a} ha := by
    classical
    have hk := h.isClopenPart hF
    have ha' := (hk k).isConnection_comp ha
    set u := SmoothSection.mk (F' k).forms _ ((S' k).isConnection ha').1
    set v := SmoothSection.mk (F' k).forms _ ((hk k).isConnection_comp (S.isConnection ha)).1
    have hw : (F' k).IsConnection (u - v) :=
      ((S' k).isConnection ha').sub ((hk k).isConnection_comp (S.isConnection ha))
    set b := Function.extend (j k) (u - v) 0
    have hb : F.IsConnection b := (hk k).isConnection_extend hw
    have hbk : b ∘ j k = u - v := Function.extend_comp (hk k).injective _ _
    have h1 (l : κ) : HasDerivAt (fun s : ℝ => (S' l).function ((a + s • b) ∘ j l))
        (if l = k then ⟪u, u - v⟫ else 0) 0 := by
      split_ifs with hl
      · subst hl
        have h1 := (S' l).hasDerivAt_function_line ha' hw
        rw [← hbk] at h1
        exact h1.congr_deriv (by rw [SmoothSection.inner_def, hbk]; rfl)
      · have h1 : b ∘ j l = 0 := funext fun x => Function.extend_apply' _ _ _ fun ⟨y, hy⟩ =>
          hl ((h.existsUnique (j l x)).unique (h.mem_target x) (hy ▸ h.mem_target y))
        refine (hasDerivAt_const (0 : ℝ) ((S' l).function (a ∘ j l))).congr_of_eventuallyEq
          (.of_forall fun s => congrArg (S' l).function (funext fun x => ?_))
        have h2 : b (j l x) = 0 := congrFun h1 x
        simp [h2]
    have h2 : ∫ x, ⟪S.toFun a x, b x⟫ ∂T.volume = ⟪v, u - v⟫ := by
      rw [SmoothSection.inner_def, ← (hk k).integral_extend]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : ∃ y, j k y = x
      · obtain ⟨y, rfl⟩ := hx
        exact (congrArg (⟪S.toFun a (j k y), ·⟫) (congrFun hbk y)).trans
          ((hk k).injective.extend_apply (fun x => ⟪v x, (u - v) x⟫) 0 y).symm
      · refine Eq.trans ?_ (Function.extend_apply' _ _ _ hx).symm
        exact (congrArg (⟪S.toFun a x, ·⟫) (Function.extend_apply' _ _ _ hx)).trans
          (inner_zero_right _)
    have h3 := (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => h1 l).congr_of_eventuallyEq
      (.of_forall fun s => hS _ ((ha.line hb).isConnection s))
    rw [Fintype.sum_ite_eq' k] at h3
    have h4 := h3.unique (S.hasDerivAt_function_line ha hb)
    rw [h2, ← sub_eq_zero, ← inner_sub_left] at h4
    exact congrArg DFunLike.coe (sub_eq_zero.1 (inner_self_eq_zero.1 h4))

/-- **Critical connections** over the parts are the restrictions of a critical connection. -/
theorem AreRestrictions.exists_isCritical (h : AreRestrictions S' S j)
    {b : ∀ k, N k → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : ∀ k, (S' k).IsCritical (b k)) :
    ∃ a, S.IsCritical a ∧ ∀ k, a ∘ j k = b k := by
  choose l hl using fun y => (h.areParts.existsUnique y).exists
  have hs {k : κ} (x : N k) : x ∈ (j k).source := h.areParts.source_eq k ▸ mem_univ x
  have h1 (k : κ) : (fun y => b (l y) ((j (l y)).symm y)) ∘ j k = b k := funext fun x => by
    have h1 : ∀ m, m = k → b m ((j m).symm (j k x)) = b k x := by
      rintro _ rfl
      rw [(j _).left_inv (hs x)]
    exact h1 _ ((h.areParts.existsUnique _).unique (hl _) (h.areParts.mem_target x))
  have hj (y : M) : ∃ k x, j k x = y := ⟨l y, _, (j (l y)).right_inv (hl y)⟩
  have hk := h.areParts.isClopenPart h.isIdentification
  have h2 : F.IsConnection fun y => b (l y) ((j (l y)).symm y) :=
    ⟨(MetricBundle.IsClopenPart.isSmooth_iff_forall (fun k => (hk k).forms) hj).2 fun k =>
      (h1 k).symm ▸ (hb k).1.1, fun y => (hb _).1.2 _⟩
  refine ⟨_, S.isCritical_iff.2 ⟨h2, fun y => ?_⟩, h1⟩
  obtain ⟨k, x, rfl⟩ := hj y
  refine (congrFun (h.gradient_comp (k := k) h2) x).symm.trans ?_
  rw [h1, ((S' k).isCritical_iff.1 (hb k)).2]

end SliceTerm

end FurtherProofs.Orbifold
