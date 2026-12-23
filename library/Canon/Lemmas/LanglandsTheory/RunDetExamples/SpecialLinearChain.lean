import Canon.Lemmas.LanglandsTheory.RunDetExamples.AdjointTwist
import Canon.Lemmas.LanglandsTheory.RunDetExamples.LoopChain
import Canon.Lemmas.LanglandsTheory.RunDetExamples.SeriesDisc

/-!
# The modification of the trivial `SL₂`-bundle by `diag(t, t⁻¹)`

On the disc `k⟦t⟧` of a point of a curve let one step glue two trivial `SL₂`-bundles by
`diag(t, t⁻¹)` off the point.  In the basis `e, h, f` the agreeing adjoint sections are the pairs
`(t² a, b, c)`, `(a, b, t² c)`.

## Main definitions

* `LanglandsTheory.RunDetExamples.sl2Chain`: the chain of one step glued by a diagonal loop.
* `LanglandsTheory.RunDetExamples.stepRun`: the run of the step.

## Main results

* `LanglandsTheory.RunDetExamples.mem_agreeing_sl2Chain_iff`
* `LanglandsTheory.RunDetExamples.exists_loop_agreeing`
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra InfinityCat
open ClassicalLanglands hiding associatedBundle
open scoped MonObj PowerSeries LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunDetExamples

open LanglandsStatement FactorisationOperation SatakeTheory
open LanglandsStatement.DiscSections (globalHom)
open SpecialLinearFunctions (generic)
open SpecialLinearWeight (diagonalPoint pointInverse_diagonal)

/-- The step reaches the label. -/
theorem reaches_oneStep :
    ∀ a ∈ heckeInputs oneStep.{w}, ∀ j, Reaches oneStep.{w} a j := fun a ha j => by
  obtain ⟨a', h, i, -, e⟩ := oneStep.{w}.hom.exists_eq_label oneStep.{w}.root rfl j
  obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) a a'
  exact ⟨h, i, e⟩

/-- The run of the step. -/
def stepRun : RootSet oneStep.{w} where
  carrier := Set.univ
  subset_heckeInputs a _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) a 0)⟩
  nonempty := ⟨(0 : Fin 1), trivial⟩
  mem_of_between _ _ _ _ := trivial

/-- The run is at the only label. -/
theorem labels_stepRun : stepRun.{w}.labels = (Set.univ : Set (Label oneStep.{w})) :=
  Set.eq_univ_of_forall fun j =>
    ⟨(0 : Fin 1), trivial, reaches_oneStep.{w} _ (stepRun.{w}.subset_heckeInputs trivial) j⟩

section Chain

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  (u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ)

variable (x) in
/-- The global functions off the point. -/
abbrev DiscFunctions : Type :=
  globalFunctions
    (testScheme (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)))

omit [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom] in
/-- The unit as a global function off the point. -/
def globalUnit : (DiscFunctions.{w} x)ˣ where
  val := globalHom (offNode.{w}.disc fun _ => x) u
  inv := globalHom (offNode.{w}.disc fun _ => x) ↑u⁻¹
  val_inv := (map_mul (globalHom (offNode.{w}.disc fun _ => x)) _ _).symm.trans
    ((congrArg _ u.mul_inv).trans (map_one _))
  inv_val := (map_mul (globalHom (offNode.{w}.disc fun _ => x)) _ _).symm.trans
    ((congrArg _ u.inv_mul).trans (map_one _))

/-- The loop `diag(u, u⁻¹)`. -/
def sl2Loop : Loop.{0, w} (G := hopfGroup k (SpecialLinearFunctions k 2)) x :=
  globalPointsEquiv _ (toConv (diagonalPoint (globalUnit u : DiscFunctions.{w} x)
    ↑(globalUnit u)⁻¹ (globalUnit u).mul_inv))

/-- **The chain of one step that glues trivial `SL₂`-bundles by `diag(u, u⁻¹)`.** -/
def sl2Chain : ChainPoint.{0, w} X (hopfGroup k (SpecialLinearFunctions k 2)) :=
  loopPoint x (sl2Loop u)

/-- The basis `e, h, f` of the adjoint sections at a node. -/
abbrev stepBasis (L : Set (Label oneStep.{w})) (n : ChainNode oneStep.{w}) :
    Module.Basis (Fin 3) (PuncturedDiscData.functionsFunctor.obj ((sl2Chain u).discOn L))
      ((sl2Chain u).SectionsOn L n) :=
  loopBasis (sl2Loop u) (sl2Basis k) L n

/-- **Agreeing sections across the step** have coefficients of `e, h, f` differing by
`u⁻², 1, u²` off the point. -/
theorem mem_agreeing_sl2Chain_iff {n n' : ChainNode oneStep.{w}} (hn : n.inputs = ∅)
    (hn' : n'.inputs.Nonempty) (h : ChainNode.AgreesOff n n' Set.univ)
    (s : (sl2Chain u).SectionsOn Set.univ n) (t : (sl2Chain u).SectionsOn Set.univ n') :
    (s, t) ∈ (sl2Chain u).agreeing h ↔
      ∀ i, (PuncturedDiscData.functionsFunctor.map
            (ChainNode.discHom (disjoint_point x) (n'.around_le_offPoints Set.univ))).hom
          ((stepBasis u Set.univ n).repr s i) *
            (show PuncturedDiscData.functionsFunctor.obj
              ((n'.offPoints Set.univ).disc fun _ => x) from
              ![((u⁻¹ : _ˣ) : PuncturedDiscData.functionsFunctor.obj
                  (offNode.{w}.disc fun _ => x)) ^ 2, 1,
                (u : PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)) ^ 2] i) =
        (PuncturedDiscData.functionsFunctor.map
            (ChainNode.discHom (disjoint_point x) (n'.around_le_offPoints Set.univ))).hom
          ((stepBasis u Set.univ n').repr t i) := by
  refine mem_agreeing_loopPoint_iff (sl2Loop u) (sl2Basis k)
    (toConv (diagonalPoint (globalUnit u : DiscFunctions.{w} x) ↑(globalUnit u)⁻¹
      (globalUnit u).mul_inv)) rfl _ (fun i => ?_) hn hn' h s t
  rw [pointInverse_diagonal]
  refine (coefficientTwist_diagonal (s := (↑(globalUnit u)⁻¹ : DiscFunctions.{w} x))
    (t := globalUnit u) (toConv (diagonalPoint _ _ (globalUnit u).inv_mul))
    (Matrix.ext fun a b => ?_) (globalUnit u).inv_mul i).trans ?_
  · exact SpecialLinearFunctions.lift_entry (k := k)
      !![(↑(globalUnit u)⁻¹ : DiscFunctions.{w} x), 0;
      0, (globalUnit u : DiscFunctions.{w} x)] (by simp [Matrix.det_fin_two]) a b
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine congrArg (· ⊗ₜ[k] _) ?_
  fin_cases i
  · exact (map_pow (globalHom (offNode.{w}.disc fun _ => x)) _ 2).symm
  · exact (map_one (globalHom (offNode.{w}.disc fun _ => x))).symm
  · exact (map_pow (globalHom (offNode.{w}.disc fun _ => x)) _ 2).symm

end Chain

section Series

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  (x : testScheme (CommAlgCat.of k k) ⟶ X)
  [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]

omit [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom] in
/-- Moving the square of an inverse across an equation. -/
theorem mul_sq_eq_iff {R : Type*} [CommRing R] {a b v w : R} (h : v * w = 1) :
    a * v ^ 2 = b ↔ a = w ^ 2 * b := by
  constructor <;> rintro rfl
  · linear_combination (-a * (v * w + 1)) * h
  · linear_combination (b * (v * w + 1)) * h

/-- **The agreeing adjoint sections of the step glued by `diag(t, t⁻¹)`, in power series**: some
loop gives the pairs `(t² a, b, c)`, `(a, b, t² c)`, the ideal of the graph being that of `t`. -/
theorem exists_loop_agreeing :
    ∃ (u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ)
      (φ : (PuncturedDiscData.functionsFunctor.obj ((sl2Chain u).discOn Set.univ) : Type) ≃+* k⟦X⟧),
      (∀ r : k, φ (PuncturedDiscData.baseHom ((sl2Chain u).discOn Set.univ) r) =
        PowerSeries.C r) ∧
      (⨅ i, pointDiscIdeal ((sl2Chain u).discOn Set.univ).tuple i).map
          (toPuncturedAt ((sl2Chain u).discOn Set.univ).tuple
            ((sl2Chain u).discOn Set.univ).puncturedLabels).hom =
        Ideal.span {φ.symm PowerSeries.X} ∧
      ∀ {n n' : ChainNode oneStep.{w}}, n.inputs = ∅ → n'.inputs.Nonempty →
        ∀ (h : ChainNode.AgreesOff n n' Set.univ) s t,
          (s, t) ∈ (sl2Chain u).agreeing h ↔
            φ ((stepBasis u Set.univ n).repr s 0) =
                PowerSeries.X ^ 2 * φ ((stepBasis u Set.univ n').repr t 0) ∧
              φ ((stepBasis u Set.univ n).repr s 1) =
                φ ((stepBasis u Set.univ n').repr t 1) ∧
              φ ((stepBasis u Set.univ n').repr t 2) =
                PowerSeries.X ^ 2 * φ ((stepBasis u Set.univ n).repr s 2) := by
  have : Subsingleton {q // q ∈ ChainNode.pointsAt (ρ := oneStep.{w}) (fun _ => x) Set.univ} :=
      ⟨fun a b => by
    obtain ⟨_, -, hi⟩ := (ChainNode.mem_pointsAt _).1 a.2
    obtain ⟨_, -, hj⟩ := (ChainNode.mem_pointsAt _).1 b.2
    exact Subtype.ext (hi.symm.trans hj)⟩
  let i : {q // q ∈ ChainNode.pointsAt (ρ := oneStep.{w}) (fun _ => x) Set.univ} :=
    ⟨x, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩⟩
  obtain ⟨φ, ψ, hφ, hJ, hres⟩ := exists_series_graph
    (ChainNode.pointsAt (ρ := oneStep.{w}) (fun _ => x) Set.univ) ⟨i.1, i.2⟩
    (Q := ChainNode.pointsAt (ρ := oneStep.{w}) (fun _ => x) ∅)
    (fun q hq => by obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq; exact hi.elim)
    (Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq; exact hi.elim)
  let T : k⸨X⸩ˣ := ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp, by simp⟩
  let u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ :=
    Units.map ψ.symm.toRingHom.toMonoidHom T
  refine ⟨u, φ, hφ, (congrArg (Ideal.map _) ((ciInf_subsingleton i _).trans
    (pointDiscIdeal_eq_discKer_of_subsingleton (R := k) _ i))).trans hJ,
    fun {n n'} hn hn' h s t => ?_⟩
  have hu : ψ (u : PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)) =
      HahnSeries.ofPowerSeries ℤ k PowerSeries.X := by
    rw [HahnSeries.ofPowerSeries_X]
    exact ψ.apply_symm_apply _
  have hui : ψ ((u⁻¹ : _ˣ) : PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)) *
      HahnSeries.ofPowerSeries ℤ k PowerSeries.X = 1 := by
    rw [← hu, ← map_mul, u.inv_mul, map_one]
  rw [mem_agreeing_sl2Chain_iff u hn hn' h s t]
  have hf : ∀ a, ψ ((PuncturedDiscData.functionsFunctor.map (ChainNode.discHom
      (disjoint_point x) (n'.around_le_offPoints Set.univ))).hom a) =
        HahnSeries.ofPowerSeries ℤ k (φ a) := fun a => hres _ rfl a
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← ψ.injective.eq_iff, map_mul, hf, hf, ← hinj.eq_iff, map_mul, map_pow]
    simp only [Matrix.cons_val_zero, map_pow]
    exact mul_sq_eq_iff hui
  · rw [← ψ.injective.eq_iff, map_mul, hf, hf, ← hinj.eq_iff]
    exact iff_of_eq (congrArg (· = _) ((congrArg (_ * ·) (map_one ψ)).trans (mul_one _)))
  · rw [← ψ.injective.eq_iff, map_mul, hf, hf, ← hinj.eq_iff, map_mul, map_pow, ← hu]
    refine Iff.trans (iff_of_eq (congrArg (· = _) ?_)) eq_comm
    exact (congrArg (_ * ·) (map_pow ψ _ 2)).trans (mul_comm _ _)

/-- The nodes at the ends of the step are before and after it. -/
theorem inputs_stepRun :
    stepRun.{w}.before.inputs = ∅ ∧ stepRun.{w}.after.inputs.Nonempty :=
  ⟨Set.eq_empty_of_forall_notMem fun _ ha => ha.1 trivial,
    ⟨(0 : Fin 1), Or.inr trivial⟩⟩

/-- The run of the step in the chain. -/
abbrev chainRun
    (u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ) :
    RootSet (sl2Chain u).operation :=
  stepRun.{w}

end Series

end LanglandsTheory.RunDetExamples

end
