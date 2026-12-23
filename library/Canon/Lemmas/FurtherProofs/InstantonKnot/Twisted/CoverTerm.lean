/-
Perturbations of the Chern-Simons function over a framed covering.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction

/-!
# Perturbations over a framed covering

A function of the connections of a quotient of a trivial bundle is one of the twisted connections on
the covering.  Then the gradients correspond, and their derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.TwistedCover.Carries C S P`: the terms `S` and `P` correspond.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.carries_smul_of_function`: it suffices that the
  functions correspond.
* `FurtherProofs.InstantonKnot.TwistedCover.Carries.isCritical_iff`: critical connections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.TwistedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I M 3} {G : Type*} [Group G] [MulAction G N]
  {e : Fin 3 → (x : N) → TangentSpace I' x} {F : QuaternionBundle T}
  {he : IsLocalFrameOn I' E ∞ e univ} {q : G → ℍ[ℝ]} (C : TwistedCover F he q)
  {S : SliceTerm F} {P : PropertyP.SliceTerm he q} {A a : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The velocity of a line. -/
private theorem deriv_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v w : V) (t : ℝ) :
    _root_.deriv (fun s : ℝ => v + s • w) t = w := by
  simpa using (((hasDerivAt_id t).smul_const w).const_add v).deriv

/-- The gradient `S` is the gradient `P` of the connections on the covering. -/
def Carries (S : SliceTerm F) (P : PropertyP.SliceTerm he q) : Prop :=
  ∀ A, F.IsConnection A → C.pullForm (S.toFun A) = P.toFun (C.pullForm A)

variable {C}

/-- **The derivatives of the gradients.** -/
theorem Carries.pullForm_deriv (h : C.Carries S P) (hA : F.IsConnection A) (ha : F.IsConnection a) :
    C.pullForm (S.deriv A a) = P.deriv (C.pullForm A) (C.pullForm a) := by
  funext i x
  have hA' := C.isConnection_pullForm_iff.2 hA
  have ha' := C.isConnection_pullForm_iff.2 ha
  have h1 := P.hasDerivAt 0 i x (hA'.line ha')
  have h2 := S.hasDerivAt 0 (C.toFun x) (hA.line ha)
  have h3 (y : M) : _root_.deriv (fun s : ℝ => (A + s • a) y) 0 = a y := deriv_line _ _ _
  have h4 (j : Fin 3) (y : N) :
      _root_.deriv (fun s : ℝ => (C.pullForm A + s • C.pullForm a) j y) 0 = C.pullForm a j y :=
    deriv_line _ _ _
  simp only [h3, h4, zero_smul, add_zero] at h1 h2
  have h5 := (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i) ∘L
    formMap (C.turn x) ((C.fibre x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0 h2)
  refine h5.unique ?_
  refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have hs : F.IsConnection (A + s • a) := (hA.line ha).isConnection s
  show _ = P.toFun (C.pullForm A + s • C.pullForm a) i x
  rw [← pullForm_smul, ← pullForm_add, ← h _ hs]
  rfl

variable [BoundarylessManifold I' N]

section

variable [BoundarylessManifold I M] [T2Space N]

/-- **Critical connections.** -/
theorem Carries.isCritical_iff (h : C.Carries S P) :
    P.IsCritical (C.pullForm A) ↔ S.IsCritical A := by
  rw [PropertyP.SliceTerm.IsCritical, SliceTerm.IsCritical, C.isConnection_pullForm_iff]
  refine and_congr_right fun hA => ?_
  have h1 (i : Fin 3) (x : N) : PropertyP.curvature he (C.pullForm A) (i + 1) (i + 2) x +
      P.toFun (C.pullForm A) i x = C.pullForm (F.starCurvature A + S.toFun A) i x := by
    rw [C.curvature_pullForm (MetricBundle.isSmooth_iff.1 hA.1 _), ← h A hA, pullForm_add]
    rfl
  have h2 : (∀ i x, F.curvature A (i + 1) (i + 2) x + S.toFun A x i = 0) ↔
      F.starCurvature A + S.toFun A = 0 :=
    ⟨fun h => funext fun x => PiLp.ext fun i => h i x, fun h i x => congrArg (· i) (congrFun h x)⟩
  have h3 : C.pullForm 0 = 0 := by simpa using C.pullForm_smul 0 0
  simp only [h1, h2]
  rw [← C.pullForm_injective.eq_iff, h3]
  exact ⟨fun h => funext fun i => funext fun x => h i x, fun h i x => congrFun (congrFun h i) x⟩

end

variable [T2Space M] [CompactSpace M] [CompactSpace N] [I.Boundaryless] [Finite G]

/-- Vectors with proportional products. -/
private theorem eq_smul_of_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {u v : X} {r k : ℝ} (hr : r * k = 1) (h : ⟪v, u - r • v⟫ = k * ⟪u, u - r • v⟫) : u = r • v := by
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  rw [inner_sub_left, real_inner_smul_left, h, ← mul_assoc, hr, one_mul, sub_self]

/-- **The gradients correspond if the functions do**, up to the order of the group. -/
theorem carries_smul_of_function {c r : ℝ} (hr : r * Nat.card G = 1)
    (h : ∀ a, F.IsConnection a → S.function a = c + P.function (C.pullForm a)) :
    C.Carries (r • S) P := fun A hA => by
  have hA' := C.isConnection_pullForm_iff.2 hA
  have hP := P.isConnection hA'
  have hD : C.pullForm (C.pushForm (P.toFun (C.pullForm A))) = P.toFun (C.pullForm A) :=
    C.pullForm_pushForm fun i => (hP i).2.2
  set D := C.pushForm (P.toFun (C.pullForm A))
  have hDc : F.IsConnection D := C.isConnection_pullForm_iff.1 (hD ▸ hP)
  have hσ := S.isConnection hA
  set u : SmoothSection F.forms := .mk _ D hDc.1
  set v : SmoothSection F.forms := .mk _ (S.toFun A) hσ.1
  have h1 (w : SmoothSection F.forms) (hw : F.IsConnection w) :
      ⟪v, w⟫ = Nat.card G * ⟪u, w⟫ := by
    have hw' := C.isConnection_pullForm_iff.2 hw
    have h2 := S.hasDerivAt_function 0 (hA.line hw)
    have h3 := P.hasDerivAt_function (hA'.line hw') 0
    have h4 (y : M) : _root_.deriv (fun s : ℝ => (A + s • ⇑w) y) 0 = w y := deriv_line _ _ _
    have h5 (j : Fin 3) (y : N) :
        _root_.deriv (fun s : ℝ => (C.pullForm A + s • C.pullForm w) j y) 0 = C.pullForm w j y :=
      deriv_line _ _ _
    have h6 (s : ℝ) : S.function (A + s • ⇑w) =
        c + P.function (C.pullForm A + s • C.pullForm w) := by
      rw [h _ ((hA.line hw).isConnection s), pullForm_add, pullForm_smul]
    simp only [h4, h5, h6, zero_smul, add_zero] at h2 h3
    rw [SmoothSection.inner_def, SmoothSection.inner_def]
    show _ = (Nat.card G : ℝ) • ∫ y, ⟪D y, w y⟫ ∂T.volume
    rw [← C.integral_comp (hDc.1.contMDiff_inner hw.1).continuous.aestronglyMeasurable]
    refine h2.unique ((h3.const_add c).congr_deriv (integral_congr_ae (.of_forall fun x => ?_)))
    rw [← hD]
    exact C.sum_inner_pullForm D w x
  have h2 : F.IsConnection ⇑(u - r • v) := ⟨(u - r • v).isSmooth, fun x i => by
    rw [SmoothSection.coe_sub, SmoothSection.coe_smul]
    show (D x i - r • S.toFun A x i).re = 0
    rw [Quaternion.re_sub, Quaternion.re_smul, hDc.2 x i, hσ.2 x i, smul_zero, sub_zero]⟩
  have h3 : u = r • v := eq_smul_of_inner hr (h1 _ h2)
  have h4 : D = r • S.toFun A := by
    have h5 := congrArg (fun w : SmoothSection F.forms => (w : M → _)) h3
    rwa [SmoothSection.coe_smul] at h5
  rw [← hD, h4]
  rfl

end FurtherProofs.InstantonKnot.TwistedCover
