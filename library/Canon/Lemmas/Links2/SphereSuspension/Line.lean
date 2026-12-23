/-
A spectrum of real lines, whose infinite loop space has points told apart by their values.
-/
import Canon.CobordismProgram.InfiniteLoop
import Mathlib.Topology.Algebra.Ring.Real

/-!
# A spectrum of real lines

All spaces of the spectrum are the real line, and the structure maps multiply with a function on the
interval that has the value `1` at `1 / 3`. Hence the value of a loop at the point with all
coordinates `1 / 3` only depends on the class of the loop in the infinite loop space.

## Main definitions

* `Published2.SphereSuspension.line`: the spectrum.
* `Published2.SphereSuspension.value`: the value, on the infinite loop space.
* `Published2.SphereSuspension.unsuspend`: the map from the smash product with the circle.
* `Published2.SphereSuspension.one`, `Published2.SphereSuspension.circle`: a point of the spectrum
  and the loop that belongs to it in the smash product with the circle.
-/

open CategoryTheory Limits CobordismProgram
open scoped unitInterval Topology

noncomputable section

namespace Published2.SphereSuspension

/-- A function on the interval that vanishes at the ends. -/
def weight : C(I, ℝ) :=
  ⟨fun t => 27 / 4 * t * (1 - t) ^ 2, by fun_prop⟩

/-- The spectrum of real lines with the structure maps `(t, x) ↦ weight t * x`. -/
def line : SequentialSpectrum.{0} where
  space _ := ℝ
  base _ := 0
  structMap _ := ⟨fun p => weight p.1 * p.2, by fun_prop⟩
  structMap_zero _ _ := by simp [weight]
  structMap_one _ _ := by simp [weight]
  structMap_base _ _ := mul_zero _

/-- The point `1 / 3` of the interval. -/
def third : I :=
  ⟨1 / 3, by norm_num, by norm_num⟩

/-- The function has the value `1` at `1 / 3`. -/
theorem weight_third : weight third = 1 := by
  norm_num [weight, third]

/-- The value of a loop at the point with all coordinates `1 / 3`. -/
def valueStage (q : ℕ) : loopStage line q ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨fun γ => γ.1 fun _ => third,
    (continuous_eval_const _).comp continuous_subtype_val⟩

/-- The suspension of loops keeps the value. -/
theorem loopStageSucc_valueStage (q : ℕ) :
    loopStageSucc line q ≫ valueStage (q + 1) = valueStage q := by
  refine ConcreteCategory.hom_ext _ _ fun γ => ?_
  exact (congrArg (· * (show ℝ from γ.1 fun _ => third)) weight_third).trans (one_mul _)

/-- The values, as a cocone. -/
def valueCocone : Cocone (loopSystem line) where
  pt := TopCat.toSSet.obj (TopCat.of ℝ)
  ι := NatTrans.ofSequence (fun q => TopCat.toSSet.map (valueStage q)) fun q => by
    simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (Functor.map_comp _ _ _).symm.trans (congrArg _ (loopStageSucc_valueStage q))

/-- The value of a class of loops. -/
def value : infiniteLoop.obj line ⟶ TopCat.toSSet.obj (TopCat.of ℝ) :=
  colimit.desc _ valueCocone

/-- The map `line ∧ S^1 → line` that multiplies with the function of the coordinate. -/
def unsuspend : line.smashPair (Fin 1 → I) (Cube.boundary (Fin 1)) 0 ⟶ line where
  app q := ⟨Quot.lift (fun p : ℝ × (Fin 1 → I) => weight (p.2 0) * p.1) fun p p' h => by
      have key (r : ℝ × (Fin 1 → I)) (hr : line.IsCollapsed _ (Cube.boundary (Fin 1)) q r) :
          weight (r.2 0) * r.1 = 0 := by
        obtain hr | ⟨i, hr⟩ := hr
        · rw [show r.1 = 0 from hr, mul_zero]
        · rw [Subsingleton.elim i 0] at hr
          obtain hr | hr := hr <;> simp [weight, hr]
      exact (key p h.1).trans (key p' h.2).symm,
    continuous_quot_lift _
      ((weight.continuous.comp ((continuous_apply 0).comp continuous_snd)).mul continuous_fst)⟩
  app_base _ := mul_zero (weight 0)
  app_structMap _ t := Quot.ind fun p =>
    mul_left_comm (weight (p.2 0)) (weight t) (show ℝ from p.1)

/-- Families of loops in `line ∧ S^1` with the same classes have the same values. -/
theorem unsuspend_eq {q : ℕ} {T : TopCat.{0}}
    {γ δ : T ⟶ loopStage (line.smashPair (Fin 1 → I) (Cube.boundary (Fin 1)) 0) q}
    (h : TopCat.toSSet.map γ ≫ colimit.ι (loopSystem _) q =
      TopCat.toSSet.map δ ≫ colimit.ι (loopSystem _) q) (t : T) :
    SequentialSpectrum.Hom.app unsuspend q ((γ t).1 fun _ => third) =
      SequentialSpectrum.Hom.app unsuspend q ((δ t).1 fun _ => third) := by
  have e : colimit.ι (loopSystem _) q ≫ infiniteLoop.map unsuspend ≫ value =
      TopCat.toSSet.map (loopStageMap unsuspend q ≫ valueStage q) := by
    refine (ι_colimMap_assoc (loopSystemMap unsuspend) q value).trans ?_
    exact (congrArg (_ ≫ ·) (colimit.ι_desc valueCocone q)).trans (TopCat.toSSet.map_comp _ _).symm
  have k := congrArg (· ≫ infiniteLoop.map unsuspend ≫ value) h
  have k' : TopCat.toSSet.map (γ ≫ loopStageMap unsuspend q ≫ valueStage q) =
      TopCat.toSSet.map (δ ≫ loopStageMap unsuspend q ≫ valueStage q) := by
    refine (TopCat.toSSet.map_comp _ _).trans (.trans ?_ (TopCat.toSSet.map_comp _ _).symm)
    rw [← e]
    exact (Category.assoc _ _ _).symm.trans (k.trans (Category.assoc _ _ _))
  exact congrArg (fun f : TopCat.toSSet.obj T ⟶ TopCat.toSSet.obj (TopCat.of ℝ) =>
    TopCat.toSSetObjEquiv _ _ (f.app (.op (.mk 0))
      ((TopCat.toSSetObjEquiv T _).symm (ContinuousMap.const _ t))) (stdSimplex.vertex 0)) k'

/-- The number `1` as a loop of length `0` in the shifted spectrum. -/
def one : TopCat.of PUnit ⟶ loopStage (spectrumShift line 1) 0 :=
  TopCat.ofHom (.const _ ⟨.const _ (1 : ℝ), fun _ ⟨i, _⟩ => i.elim0⟩)

/-- The loop of the points `[1, t]` in `line ∧ S^1`. -/
def circle : TopCat.of PUnit ⟶
    loopStage (line.smashPair (Fin 1 → I) (Cube.boundary (Fin 1)) 0) (1 + 0) :=
  TopCat.ofHom (.const _ ⟨⟨fun z => Quot.mk _ ((1 : ℝ), z),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩,
    fun _ hz => line.smashSpace_eq_base 0 (.inr hz)⟩)

end Published2.SphereSuspension
