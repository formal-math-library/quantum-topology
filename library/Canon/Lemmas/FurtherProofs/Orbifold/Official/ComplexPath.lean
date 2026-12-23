/-
The complex linear operators along a path of connections over a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultPath
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PathsBetween

/-!
# Complex linear operators over a bifold

The complex linear part of the linearised equation along a path of connections over a closed
three-dimensional bifold is moved to the operator `∂̄ + ∂̄*` of the path at another time.  All
operators are complex linear, so complex framings are carried to complex framings.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldSlice.complexPath`: the operators.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldSlice.exists_isFamily_complexPath`: they are a family of
  operators whose terms depend on two times.
* `FurtherProofs.Orbifold.Official.BifoldSlice.exists_isComplexFraming`: complex framings exist.
* `FurtherProofs.Orbifold.Official.BifoldSlice.transportSign_iff_of_isComplexFraming`: **complex
  framings** are carried to each other with the sign one.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module InstantonWeb FarTopology GaugeAnalysis
open FarTopology.Excision (OrbifoldField PairPaths dolbeaultHomotopy dolbeaultHomotopy_zero
  dolbeaultSwitch orientingSections pathOperator pointEvaluations restrictToCharts)
open FarTopology.Excision.TwistedFloerData (slideTime)
open InstantonWeb.Dolbeault (cylinderOperator)
open FurtherProofs.InstantonKnot (IsPathOperator switchTime withEnds)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {S : SliceTerm N.quaternions}
  {w : Set N.Space} (π : InstantonWeb.Perturbation N.atlas univ w)
  (L : SpinLift N.bundle (univ \ (N.singular ∪ w)))

/-- The complex linear operators along the path `a` with the limits `Y` and `Z`: the complex linear
part of the linearised equation is moved to `∂̄ + ∂̄*` at another time. -/
def complexPath (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p q : EReal) :
    PairPaths N.atlas → PairPaths N.atlas :=
  dolbeaultHomotopy ξ π L
    (fun t => N.form + ofForm N.metric N.convex_domain N.bundle (withEnds Y Z a (t + q)))
    (fun _ => 1) fun t => switchTime (t + p)

/-- The operators after a change of time. -/
theorem complexPath_translate (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (T r : ℝ) (u : PairPaths N.atlas) :
    complexPath ξ π L Y Z a (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (Excision.translate (-T) u) =
      Excision.translate (-T) (dolbeaultHomotopy ξ π L
        (fun t => N.form + ofForm N.metric N.convex_domain N.bundle (a (slideTime T r t)))
        (fun _ => 1) (fun t => Real.smoothTransition (-slideTime (-T) r t)) u) := by
  have h1 (t : ℝ) : withEnds Y Z a ((t + -T : ℝ) + (2 * T * r : ℝ)) = a (slideTime T r t) :=
    congrArg a (by rw [slideTime]; ring)
  have h2 (t : ℝ) : switchTime ((t + -T : ℝ) + (2 * T * (1 - r) : ℝ)) =
      Real.smoothTransition (-slideTime (-T) r t) :=
    congrArg (fun t => Real.smoothTransition (-t)) (by rw [slideTime]; ring)
  rw [complexPath, dolbeaultHomotopy_translate]
  simp only [h1, h2]

private theorem isPathOperator_of_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {T H₀ : End ℝ V}
    {H C G : ℝ → End ℝ V} {r : ℝ → ℝ} {Φ : U →ₗ[ℝ] ℝ → V} {D : X → X}
    (h : IsPathOperator T (fun t => (1 - (1 : ℝ)) • H t + (1 : ℝ) • ((1 - r t) • C t + r t • G t) +
      -H₀) Φ D) :
    IsPathOperator T (fun t => (1 - r t) • (C t - H₀) + r t • (G t - H₀)) Φ D := by
  refine (congrArg (IsPathOperator T · Φ D) (funext fun t => ?_)).mp h
  module

variable {π L} (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
  {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The operators** are a family of complex linear operators whose terms depend on two times. -/
theorem exists_isFamily_complexPath (h : (N.datum S).bundle.IsPathBetween Y Z a) : ∃ k K,
    (slowOperators ξ hS).IsFamily ((isSmooth_unitForm ξ S).complexTerm h) k K
      (complexPath ξ π L Y Z a) := by
  refine (slowOperators ξ hS).exists_isFamily_complexTerm h fun p q => ?_
  have h0 (t : ℝ) := h.isConnection_withEnds (t + q)
  have h1 := isPathOperator_dolbeaultHomotopy ξ hS (fun t => isConnection_add_ofForm N.metric
    N.isOriented N.convex_domain N.isConnection (h0 t)) (fun _ => 1) (fun t => switchTime (t + p))
      (-N.quaternions.hessian N.quaternions.isConnection_zero.1)
  simp only [dolbeaultHessian, toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain
    N.isConnection (h0 _)] at h1
  exact isPathOperator_of_eq h1

section Framings

private theorem dolbeaultHomotopy_one_one (B : ℝ → FrameOneForm N.atlas) :
    dolbeaultHomotopy ξ π L B (fun _ => 1) (fun _ => 1) =
      fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t) := by
  have h {V : Type _} [AddCommGroup V] [Module ℝ V] (x y z : V) :
      (1 - (1 : ℝ)) • x + (1 : ℝ) • ((1 - (1 : ℝ)) • y + (1 : ℝ) • z) = z := by
    simp
  exact funext fun u => funext fun t => h (V := FramePair N.atlas) _ _ _

variable {α β : FrameOneForm N.atlas} {B : ℝ → FrameOneForm N.atlas}
  (hα : N.bundle.IsConnection α) (hβ : N.bundle.IsConnection β)
  (hB : ∀ t, N.bundle.IsConnection (B t))

private theorem switchTime_add : ((fun t : ℝ => switchTime (t + ⊤)) = fun _ => 0) ∧
    ((fun t : ℝ => switchTime (t + ⊥)) = fun _ => 1) ∧
      (fun t : ℝ => switchTime (t + 0)) = fun t => Real.smoothTransition (-t) :=
  ⟨funext fun t => congrArg switchTime (EReal.coe_add_top t),
    funext fun t => congrArg switchTime (EReal.add_bot (t : EReal)),
    funext fun t => congrArg switchTime (add_zero (t : EReal))⟩

include hα hβ hB

/-- The operators at late, early and finite times. -/
private theorem complexPath_eq :
    (complexPath ξ π L (read α) (read β) (fun t => read (B t)) ⊤ 0 =
        pathOperator ξ π L B fun _ => 1) ∧
      (complexPath ξ π L (read α) (read β) (fun t => read (B t)) ⊥ 0 =
        fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t)) ∧
      complexPath ξ π L (read α) (read β) (fun t => read (B t)) 0 ⊥ = dolbeaultSwitch ξ π L α ∧
        complexPath ξ π L (read α) (read β) (fun t => read (B t)) 0 ⊤ =
          dolbeaultSwitch ξ π L β := by
  obtain ⟨h1, h2, h3⟩ := switchTime_add
  have e0 : (fun t : ℝ => N.form + ofForm N.metric N.convex_domain N.bundle
      (withEnds (read α) (read β) (fun t => read (B t)) (t + 0))) = B := funext fun t => by
    rw [add_zero]
    exact form_add_ofForm_read (hB t)
  have e1 : (fun t : ℝ => N.form + ofForm N.metric N.convex_domain N.bundle
      (withEnds (read α) (read β) (fun t => read (B t)) (t + ⊥))) = fun _ => α :=
    funext fun t => by
      rw [EReal.add_bot]
      exact form_add_ofForm_read hα
  have e2 : (fun t : ℝ => N.form + ofForm N.metric N.convex_domain N.bundle
      (withEnds (read α) (read β) (fun t => read (B t)) (t + ⊤))) = fun _ => β :=
    funext fun t => by
      rw [EReal.coe_add_top]
      exact form_add_ofForm_read hβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [complexPath, e0, h1, dolbeaultHomotopy_zero]
  · rw [complexPath, e0, h2, dolbeaultHomotopy_one_one]
  · rw [complexPath, e1, h3]
    rfl
  · rw [complexPath, e2, h3]
    rfl

variable (h : (N.datum S).bundle.IsPathBetween (read α) (read β) fun t => read (B t))

include hS h

/-- **Complex framings** of the operators exist. -/
theorem exists_isComplexFraming :
    (∃ b : Border (PairPaths N.atlas) (PairPaths N.atlas), b.IsComplexFraming
      (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas)) ∧
    (∃ b : Border (PairPaths N.atlas) (PairPaths N.atlas), b.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t))
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas)) ∧
    ∃ c : Border (PairPaths N.atlas) (PairPaths N.atlas), c.IsComplexFraming
      (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas) := by
  obtain ⟨k, K, h1⟩ := exists_isFamily_complexPath (π := π) (L := L) ξ hS h
  obtain ⟨e1, e2, e3, -⟩ := complexPath_eq (π := π) (L := L) ξ hα hβ hB
  have h2 {p q : EReal} := h1.exists_isComplexFraming (p := p) (q := q)
    fun t => (isSmooth_unitForm ξ S).isComplexTerm_complexTerm h _ _
  exact ⟨e1 ▸ h2, e2 ▸ h2, e3 ▸ h2⟩

/-- **Complex framings** of the two complex linear operators are carried to each other with the sign
one. -/
theorem transportSign_iff_of_isComplexFraming
    {b c b' c' : Border (PairPaths N.atlas) (PairPaths N.atlas)}
    (hb : b.IsComplexFraming (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections N.bundle) (orientingSections N.bundle)
      (pointEvaluations N.atlas))
    (hc : c.IsComplexFraming (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections N.bundle) (orientingSections N.bundle)
      (pointEvaluations N.atlas))
    (hb' : b'.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator N.metric ξ.toFun B u t))
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections N.bundle)
      (orientingSections N.bundle) (pointEvaluations N.atlas))
    (hc' : c'.IsComplexFraming (dolbeaultSwitch ξ π L β) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections N.bundle) (orientingSections N.bundle)
      (pointEvaluations N.atlas)) {τ : ℤ} :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
      (fun r => dolbeaultHomotopy ξ π L (fun t => B (slideTime T r t)) (fun _ => 1)
        fun t => Real.smoothTransition (-slideTime (-T) r t))
      (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas)
      ((b.transport (Excision.translate T) (Excision.translate (-T))).append
        (c.transport (Excision.translate (-T)) (Excision.translate T)))
      ((b'.transport (Excision.translate (-T)) (Excision.translate T)).append
        (c'.transport (Excision.translate T) (Excision.translate (-T)))) τ) ↔ τ = 1 := by
  obtain ⟨k, K, h1⟩ := exists_isFamily_complexPath (π := π) (L := L) ξ hS h
  obtain ⟨e1, e2, e3, e4⟩ := complexPath_eq (π := π) (L := L) ξ hα hβ hB
  refine h1.slides_iff_of_isComplexFraming (O := fun T r => dolbeaultHomotopy ξ π L
      (fun t => B (slideTime T r t)) (fun _ => 1)
        fun t => Real.smoothTransition (-slideTime (-T) r t))
    (fun T r u => (complexPath_translate ξ π L _ _ _ T r u).trans ?_)
    ((isSmooth_unitForm ξ S).isComplexTerm_complexTerm h) (e1 ▸ hb) (e3 ▸ hc) (e2 ▸ hb')
    (e4 ▸ hc') τ
  simp only [form_add_ofForm_read (hB _)]
  rfl

end Framings

end FurtherProofs.Orbifold.Official.BifoldSlice
