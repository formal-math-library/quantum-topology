import Canon.Skein.SLnWeb.Trace
import Canon.Lemmas.Skein.GraphResolution.LoopRelations
import Canon.Lemmas.Skein.SLnWeb.TraceHom

/-!
# The graphs `L_g`

A graph without vertices is the product of the classes `L_g` of its circles, and two graphs `L_g`,
`L_h` in a path connected space are the same graph exactly when `g` and `h` are conjugate.

## Main results

* `FurtherTheory.SLnWebLoop.of_mk_eq_prod_loop`: a graph without vertices.
* `FurtherTheory.SLnWebLoop.loopGraph_eq_iff_isConj`: the graph `L_g` is the conjugacy class.
* `FurtherTheory.SLnWebLoop.loop_eq_one`: for one strand every `L_g` is `1`.
* `FurtherTheory.SLnWebLoop.loop_inv_two`: for two strands `L_g` does not depend on the
  direction of the circle.
-/

universe u v

open unitInterval FundamentalGroup InvariantTheory Skein SikoraGraph SLnWeb

noncomputable section

namespace FurtherTheory.SLnWebLoop

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- A graph without vertices is the product of the classes `L_g` of its circles, the element of
each circle taken along any path from the base point. -/
theorem of_mk_eq_prod_loop (R : Type v) [CommRing R] (D : GraphRep X n) [IsEmpty D.graph.V]
    [Fintype D.graph.L] (α : D.BasePaths x₀) :
    GraphSkeinAlgebra.of X R n (Quot.mk _ D) =
      ∏ l, GraphSkeinAlgebra.loop X R n (D.circleClass α l) := by
  rw [GraphRep.mk_eq_atBase D α.vertex α.circle, GraphSkeinAlgebra.of_atBase_eq_prod]
  refine Finset.prod_congr rfl fun l _ ↦ congrArg (GraphSkeinAlgebra.loop X R n) ?_
  show _ = Concat.mk (((α.circle l).trans (D.circlePath l)).trans (α.circle l).symm)
  refine congrArg MulOpposite.op (congrArg fromPath ?_)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- The conjugacy classes of the circles of a graph in a space, for chosen paths to all points. -/
def circleConjClasses (c : ∀ x : X, Path.Homotopic.Quotient x₀ x) (a : GraphIn X n) :
    Set (ConjClasses (Concat X x₀)) :=
  Quot.lift
    (fun f : GraphRep X n ↦ Set.range fun l ↦
      ConjClasses.mk (curveClass c (cell f.map (.inr l))))
    (fun f g h ↦ by
      obtain ⟨φ, ⟨H⟩⟩ := h
      have key : ∀ l, ConjClasses.mk (curveClass c (cell g.map (.inr (φ.L l)))) =
          ConjClasses.mk (curveClass c (cell f.map (.inr l))) := fun l ↦ by
        let S : C(I × I, X) := H.toContinuousMap.comp
          ((ContinuousMap.id I).prodMap ⟨f.graph.cellPoint (.inr l), continuous_cellPoint _⟩)
        have h0 : S.comp (.prodMk (.const I 0) (.id I)) = cell g.map (.inr (φ.L l)) :=
          ContinuousMap.ext fun t ↦ H.apply_zero (f.graph.cellPoint (.inr l) t)
        have h1 : S.comp (.prodMk (.const I 1) (.id I)) = cell f.map (.inr l) :=
          ContinuousMap.ext fun t ↦ H.apply_one (f.graph.cellPoint (.inr l) t)
        have h2 : S.comp (.prodMk (.id I) (.const I 1)) = S.comp (.prodMk (.id I) (.const I 0)) :=
          ContinuousMap.ext fun s ↦
            congrArg (fun p ↦ H (s, p)) (cellPoint_loop l).symm
        have hs := curveClass_square c S
        rw [h0, h1, h2] at hs
        exact (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2
          ⟨curveClass c (S.comp (.prodMk (.id I) (.const I 0))),
            (eq_mul_inv_iff_mul_eq.2 hs).symm⟩)).symm
      refine Eq.trans (congrArg Set.range (funext fun l ↦ (key l).symm)) ?_
      exact φ.L.surjective.range_comp fun l ↦
        ConjClasses.mk (curveClass c (cell g.map (.inr l)))) a

/-- The circle of the graph `L_g` has the class of a conjugate of `g`. -/
theorem circleConjClasses_loopGraph (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)
    (g : Concat X x₀) : circleConjClasses c (loopGraph n g) = {ConjClasses.mk g} := by
  have h : ∀ l : circle.L, ConjClasses.mk (curveClass c (cell (circleLoopMap (loopRep g))
      (.inr l))) = ConjClasses.mk g := fun l ↦ by
    exact (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨MulOpposite.op (fromPath (c x₀)),
      ((congrArg (curveClass c) (ContinuousMap.ext fun _ ↦ rfl)).trans
        (curveClass_loop c g)).symm⟩)).symm
  refine (congrArg Set.range (funext h)).trans ?_
  exact @Set.range_const _ _ (inferInstanceAs (Nonempty Unit)) _

/-- **The graph `L_g` is the conjugacy class of `g`.** -/
theorem loopGraph_eq_iff_isConj [PathConnectedSpace X] (g h : Concat X x₀) :
    loopGraph n g = loopGraph n h ↔ IsConj g h := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦
      .mk (PathConnectedSpace.somePath x₀ x)
    have e' := congrArg (circleConjClasses c) e
    rw [circleConjClasses_loopGraph, circleConjClasses_loopGraph,
      Set.singleton_eq_singleton_iff] at e'
    exact ConjClasses.mk_eq_mk_iff_isConj.1 e'
  · obtain ⟨a, rfl⟩ := isConj_iff.1 e
    exact (loopGraph_conj g a).symm

/-- For one strand every class `L_g` is `1`: a one by one matrix of determinant one has trace
one. -/
theorem loop_eq_one [PathConnectedSpace X] (R : Type v) [CommRing R] (g : Concat X x₀) :
    GraphSkeinAlgebra.loop X R 1 g = 1 := by
  have h := GraphSkeinAlgebra.altTrace_loop_const (n := 1) (R := R) g
  rw [altTrace_relabel _ _ (finSuccEquiv 0).symm, altTrace_option] at h
  simpa [altTrace, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1, permTrace_of_isEmpty,
    GraphSkeinAlgebra.loop] using h

/-- For two strands the classes of `g` and of its inverse agree up to two-torsion. -/
theorem two_mul_loop_inv [PathConnectedSpace X] (R : Type v) [CommRing R] (g : Concat X x₀) :
    (2 : GraphSkeinAlgebra X R 2) * GraphSkeinAlgebra.loop X R 2 g⁻¹ =
      2 * GraphSkeinAlgebra.loop X R 2 g := by
  let t : Concat X x₀ → GraphSkeinAlgebra X R 2 := fun a ↦
    GraphSkeinAlgebra.of X R 2 (loopGraph 2 a)
  let s : Option (Fin 2) → Concat X x₀ := fun o ↦ o.elim g⁻¹ fun _ ↦ g
  have h0 : altTrace t (GraphSkeinAlgebra.loopGraph_mul_comm R) s = 0 := by
    rw [altTrace_relabel _ _ (finSuccEquiv 2)]
    exact GraphSkeinAlgebra.altTrace_loop_eq_zero R two_pos (by simp) _
  have hgg : altTrace t (GraphSkeinAlgebra.loopGraph_mul_comm R) (fun _ : Fin 2 ↦ g) = 2 := by
    simpa using GraphSkeinAlgebra.altTrace_loop_const (n := 2) (R := R) g
  have hone : ∀ a : Fin 2, altTrace t (GraphSkeinAlgebra.loopGraph_mul_comm R)
      (Function.update (fun _ ↦ g) a 1) = t g := fun a ↦ by
    obtain ⟨b, hb⟩ := exists_ne a
    have hu : Function.update (fun _ : Fin 2 ↦ g) a 1 = Function.update (fun _ ↦ 1) b g := by
      funext i
      fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
    rw [hu, altTrace_update_one t _ (N := 2) (GraphSkeinAlgebra.of_loopGraph_one R x₀) g 1
      one_lt_two b]
    simp
  rw [altTrace_option] at h0
  simp only [s, Function.comp_def, Option.elim_some, Option.elim_none, mul_inv_cancel, hgg, hone,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h0
  linear_combination (norm := (simp only [t, GraphSkeinAlgebra.loop]; ring)) h0

/-- For two strands, where two is invertible, the classes of `g` and of its inverse agree. -/
theorem loop_inv_two [PathConnectedSpace X] (R : Type v) [CommRing R] (h2 : IsUnit (2 : R))
    (g : Concat X x₀) :
    GraphSkeinAlgebra.loop X R 2 g⁻¹ = GraphSkeinAlgebra.loop X R 2 g := by
  refine IsUnit.mul_left_cancel ?_ (two_mul_loop_inv R g)
  exact map_ofNat (algebraMap R (GraphSkeinAlgebra X R 2)) 2 ▸ h2.map _

end FurtherTheory.SLnWebLoop

end
