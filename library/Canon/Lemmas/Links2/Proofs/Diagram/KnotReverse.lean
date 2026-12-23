import Canon.Lemmas.Diagram.WitnessTools
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Topology.Knot.Diagram.Basic

/-!
# Reversed knot diagrams

A knot diagram `KnotDiagram` is a generic map of the circle to the plane with the set of its over
strands, that is a plane diagram `Diagram.PlaneDiagram` with one component. Reversing a code
`Canon.LinkDiagram` of a knot diagram reverses the knot diagram.

## Main results

* `planeDiagramEquiv`: knot diagrams are plane diagrams with one component.
* `planeDiagramEquiv_reverse`: the reversals correspond.
* `isCodeOf_knotDiagram_reverse_iff`: the reversed code is the code of the reversed knot diagram.
-/

noncomputable section

namespace Published2.Links.Diagram

open _root_.Diagram Real

/-- The coordinates of a vector of the plane. -/
def coordPair : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- Two parameters of the only circle give the same point exactly when their exponentials agree. -/
theorem sameParam_iff_exp {i j : Fin 1} {s t : ℝ} :
    SameParam i j s t ↔ Circle.exp s = Circle.exp t := by
  rw [Circle.exp_eq_exp]
  exact ⟨fun ⟨_, k, h⟩ => ⟨k, by linarith⟩, fun ⟨k, h⟩ => ⟨Subsingleton.elim _ _, k, by linarith⟩⟩

/-- The determinant of two vectors of the plane given by their coordinates. -/
theorem planeDet_coordPair_symm (u v : ℝ × ℝ) :
    planeDet (coordPair.symm u) (coordPair.symm v) = u.1 * v.2 - u.2 * v.1 := by
  simp [planeDet, coordPair]

/-- The velocity of a curve given by its coordinates. -/
theorem deriv_coordPair_symm {f : ℝ → ℝ × ℝ} {t : ℝ} :
    deriv (fun t => coordPair.symm (f t)) t = coordPair.symm (deriv f t) := by
  have h := coordPair.symm.comp_fderiv (f := f) (x := t)
  exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1) h

/-- The determinant of two vectors of the plane in coordinates. -/
theorem planeDet_coordPair (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v = (coordPair u).1 * (coordPair v).2 - (coordPair u).2 * (coordPair v).1 := rfl

/-- The coordinates of the velocity of a curve. -/
theorem deriv_coordPair {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    deriv (fun t => coordPair (f t)) t = coordPair (deriv f t) := by
  have h := coordPair.comp_fderiv (f := f) (x := t)
  exact congrArg (fun A : ℝ →L[ℝ] ℝ × ℝ => A 1) h

/-- A knot diagram as a plane diagram with one component, the circle being run through by
`t ↦ e ^ (i t)`. -/
def toPlaneDiagram (K : KnotDiagram) : PlaneDiagram 1 where
  toFun _ t := coordPair.symm (K.toFun (Circle.exp t))
  contDiff' _ := coordPair.symm.contDiff.comp K.contDiff'
  periodic' _ t := congrArg (fun z => coordPair.symm (K.toFun z)) (Circle.periodic_exp t)
  deriv_ne_zero' _ t := by
    rw [deriv_coordPair_symm]
    exact (map_ne_zero_iff _ coordPair.symm.injective).2 (K.deriv_ne_zero' t)
  transversal' i j s t h hne := by
    apply linearIndependent_of_planeDet_ne_zero
    rw [deriv_coordPair_symm, deriv_coordPair_symm, planeDet_coordPair_symm]
    exact K.transversal' s t (fun h => hne (sameParam_iff_exp.2 h)) (coordPair.symm.injective h)
  no_triple' i j k s t u h h' := by
    simp only [sameParam_iff_exp]
    have h₁ := coordPair.symm.injective h
    rcases K.double' _ _ _ h₁ (h₁.trans (coordPair.symm.injective h')) with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  IsOver _ t := Circle.exp t ∈ K.over
  isOver_periodic' _ t := by rw [Circle.periodic_exp t]
  isOver_crossing' i s h := by
    obtain ⟨w, hw, he⟩ := K.over_subset' _ h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact ⟨i, t, congrArg _ he.symm, fun h => hw (sameParam_iff_exp.1 h).symm⟩
  isOver_xor' i j s t h hne :=
    K.over_iff' _ _ (fun h => hne (sameParam_iff_exp.2 h)) (coordPair.symm.injective h)

/-- The argument of a point of the circle is one of its parameters. -/
theorem sameParam_arg_exp (t : ℝ) : SameParam (0 : Fin 1) 0 (Complex.arg (Circle.exp t)) t :=
  sameParam_iff_exp.2 (Circle.exp_arg _)

/-- A plane diagram with one component as a knot diagram. -/
def ofPlaneDiagram (E : PlaneDiagram 1) : KnotDiagram :=
  have hE : (fun t => coordPair (E 0 (Complex.arg (Circle.exp t)))) = fun t => coordPair (E 0 t) :=
    funext fun t => congrArg coordPair (E.apply_eq_of_sameParam (sameParam_arg_exp t))
  have hs : ∀ {z w : Circle}, z ≠ w → ¬ SameParam (0 : Fin 1) 0 (Complex.arg z) (Complex.arg w) :=
    fun h h' => h ((Circle.exp_arg _).symm.trans
      ((sameParam_iff_exp.1 h').trans (Circle.exp_arg _)))
  ⟨fun z => coordPair (E 0 (Complex.arg z)), by
      rw [hE]
      exact coordPair.contDiff.comp (E.contDiff 0),
    fun t => by
      rw [hE, deriv_coordPair]
      exact (map_ne_zero_iff _ coordPair.injective).2 (E.deriv_ne_zero 0 t),
    fun z w v h h' => by
      have h₁ := coordPair.injective h
      have h₂ := coordPair.injective h'
      by_contra! hne
      rcases E.no_triple h₁ (h₁.symm.trans h₂) with h | h | h
      · exact hs hne.1 h
      · exact hs hne.2.2 h
      · exact hs hne.2.1 h,
    fun t s h h' => by
      rw [hE, deriv_coordPair, deriv_coordPair, ← planeDet_coordPair]
      have h₂ := congrFun hE t
      have h₃ := congrFun hE s
      exact E.planeDet_deriv_ne_zero (coordPair.injective (h₂.symm.trans (h'.trans h₃)))
        fun h₁ => h (sameParam_iff_exp.1 h₁),
    {z | E.IsOver 0 (Complex.arg z)},
    fun z w h h' => E.isOver_xor (coordPair.injective h') (hs h),
    fun z h => by
      obtain ⟨j, t, h₁, h₂⟩ := E.isOver_crossing h
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine ⟨Circle.exp t, fun h => h₂ ?_, ?_⟩
      · rw [← h]
        exact sameParam_arg_exp t
      · exact (congrFun hE t).trans (congrArg coordPair h₁.symm)⟩

/-- Knot diagrams with the same curve and the same over strands are equal. -/
theorem knotDiagram_ext {K K' : KnotDiagram} (h : K.toFun = K'.toFun) (ho : K.over = K'.over) :
    K = K' := by
  cases K; cases K'; cases h; cases ho; rfl

/-- **Knot diagrams** are the plane diagrams with one component: the curve and the branches that
pass over are kept. -/
def planeDiagramEquiv : KnotDiagram ≃ PlaneDiagram 1 where
  toFun := toPlaneDiagram
  invFun := ofPlaneDiagram
  left_inv K := by
    refine knotDiagram_ext (funext fun z => ?_) (Set.ext fun z => ?_)
    · exact (coordPair.apply_symm_apply _).trans (congrArg K.toFun (Circle.exp_arg z))
    · exact iff_of_eq (congrArg (· ∈ K.over) (Circle.exp_arg z))
  right_inv E := by
    refine PlaneDiagram.ext (fun i t => ?_) fun i t => ?_
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (coordPair.symm_apply_apply _).trans (E.apply_eq_of_sameParam (sameParam_arg_exp t))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact E.over_iff_of_sameParam (sameParam_arg_exp t)

/-- **Reversals of knot diagrams agree.** -/
theorem planeDiagramEquiv_reverse (K : KnotDiagram) :
    planeDiagramEquiv K.reverse = (planeDiagramEquiv K).reverse :=
  PlaneDiagram.ext
    (fun _ t => congrArg (fun z => coordPair.symm (K.toFun z)) (Circle.exp_neg t).symm)
    fun _ t => iff_of_eq (congrArg (· ∈ K.over) (Circle.exp_neg t).symm)

/-- **Reversals agree**: the reversed code is the code of the reversed knot diagram. -/
theorem isCodeOf_knotDiagram_reverse_iff {D : Canon.LinkDiagram} {K : KnotDiagram} :
    IsCodeOf D.reverse (planeDiagramEquiv K.reverse) ↔ IsCodeOf D (planeDiagramEquiv K) := by
  rw [planeDiagramEquiv_reverse, isCodeOf_reverse_iff]

end Published2.Links.Diagram
