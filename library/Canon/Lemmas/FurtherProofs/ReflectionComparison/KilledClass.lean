import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.FurtherProofs.ReflectionComparison.FrameTurn

/-!
# The inclusion of the sphere in the oriented Thom spectrum kills the Hopf map

For the stabilization `SO(1) ⊂ SO(2) ⊂ ⋯` the map `Σ⁰ MTH_0 → MTH` takes an element of `π_1` other
than the identity, the class of the Hopf map, to the identity.

## Main results

* `FurtherProofs.ReflectionComparison.exists_ne_one_lowerToStable_eq_one`
-/

open StiefelThom Matrix CategoryTheory SymmetryType
open scoped unitInterval ComplexConjugate

noncomputable section

namespace FurtherProofs.ReflectionComparison

/-- The rotation by a complex number of norm one has determinant one. -/
theorem turn_mem (l : Circle) : turn l ∈ specialOrthogonalGroup (Fin 4) ℝ := by
  have hl := Circle.normSq_coe l
  rw [Complex.normSq_apply] at hl
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | linear_combination hl
  · rw [turn, Matrix.det_succ_row_zero]
    have h : ![(0 : ℝ), 0, 0, 1] (Fin.succAbove 1 2) = 1 := rfl
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, h]
    linear_combination hl

/-- The rotations as elements of the special orthogonal group, with the matrix of the inverse. -/
def turnGroup (l : Circle) : specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨turn l, turn_mem l⟩⁻¹

/-- The rotations depend continuously on the number. -/
theorem continuous_turnGroup : Continuous turnGroup := by
  have := isTopologicalGroup_specialOrthogonalGroup 4
  refine continuous_inv.comp (Continuous.subtype_mk ?_ _)
  have hr : Continuous fun l : Circle => (l : ℂ).re := Complex.continuous_re.comp (by fun_prop)
  have hi : Continuous fun l : Circle => (l : ℂ).im := Complex.continuous_im.comp (by fun_prop)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact continuous_const
    | exact hr
    | exact hi
    | exact hi.neg

/-- The map of Thom spectra from a point to `Σ⁰ MTH_0`. -/
def pointToLower : pointThom ⟶ (Stabilization.special (0 + 1)).lowerSpectrum 0 :=
  spectrumMap (φ := (1 : Unit →* (Stabilization.special (0 + 1)).lowerGroup 0))
    (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0))
    (f := fun _ => MilnorJoin.vertex 1) (fun _ _ => (one_smul _ _).symm) continuous_const true

/-- The map from a point to `Σ⁰ MTH_0` is injective on homotopy groups. -/
theorem injective_pointToLower (n : ℤ) : Function.Injective (pointToLower.homotopyGroupMap n) := by
  let g : (Stabilization.special (0 + 1)).lowerSpectrum 0 ⟶ pointThom :=
    spectrumMap (φ := (1 : (Stabilization.special (0 + 1)).lowerGroup 0 →* Unit))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => ()) (fun _ _ => rfl)
      continuous_const true
  have hig : pointToLower ≫ g = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  refine Function.LeftInverse.injective (g := g.homotopyGroupMap n) fun z => ?_
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, hig]
  exact SequentialSpectrum.Hom.homotopyGroupMap_id n z

/-- The map `Σ⁰ MTH_0 → Σ⁴ MTH_4`, before `Σ⁴ MTH_4 → MTH`. -/
def lowerToFour : (Stabilization.special (0 + 1)).lowerSpectrum 0 ⟶
    (Stabilization.special (0 + 1)).madsenTillmannSuspension 3 :=
  let T := Stabilization.special (0 + 1)
  spectrumExtend (ρ := (T.lowerRep 0).toMonoidHom) (ρ' := T.ρ 3) true (Nat.zero_le 4)
    (φ := T.lowerToGroup 0) (T.ρ_lowerToGroup 0) (f := MilnorJoin.mapFun (T.lowerToGroup 0))
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_lowerToGroup 0))

/-- The class of the Hopf map goes to the identity of `π_1 (Σ⁴ MTH_4)`. -/
theorem lowerToFour_eq_one :
    (pointToLower ≫ lowerToFour).homotopyGroupMap 1
      (pointThom.homotopyGroupOf 1 0 (Quotient.mk _ hopfLoop)) = 1 := by
  let T := Stabilization.special (0 + 1)
  have := T.isTopologicalGroup 3
  let p : MilnorJoin.Point (T.group 3) := MilnorJoin.mapFun (T.lowerToGroup 0) (MilnorJoin.vertex 1)
  let g : Circle → T.group 3 := turnGroup
  have hgc : Continuous fun l => g l • p :=
    (continuous_smul (M := T.group 3) (X := MilnorJoin.Point (T.group 3))).comp
      ((show Continuous g from continuous_turnGroup).prodMk continuous_const)
  have hg : ∀ l, (T.ρ 3 (g l)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) = turn l := fun l =>
    congrArg (fun x : T.group 3 => (T.ρ 3 x : Matrix (Fin 4) (Fin 4) ℝ)) (inv_inv _)
  exact homotopyGroupMap_hopfLoop_eq_one (P := MilnorJoin.Point (T.group 3)) (T.ρ 3) p hgc hg
    (pointToLower ≫ lowerToFour) fun x => rfl

/-- **The inclusion of the sphere in the oriented Thom spectrum is not injective** on `π_1`: it
takes the class of the Hopf map to the identity. -/
theorem exists_ne_one_lowerToStable_eq_one :
    ∃ t : ((Stabilization.special (0 + 1)).lowerSpectrum 0).homotopyGroup 1, t ≠ 1 ∧
      ((Stabilization.special (0 + 1)).lowerToStable 0).homotopyGroupMap 1 t = 1 := by
  have h : (Stabilization.special (0 + 1)).lowerToStable 0 =
      lowerToFour ≫ (Stabilization.special (0 + 1)).stabilization 3 := rfl
  refine ⟨pointToLower.homotopyGroupMap 1 (pointThom.homotopyGroupOf 1 0 (Quotient.mk _ hopfLoop)),
    fun h1 => homotopyGroupOf_hopfLoop_ne_one
      (injective_pointToLower 1 (h1.trans (map_one _).symm)), ?_⟩
  rw [h, SequentialSpectrum.Hom.homotopyGroupMap_comp,
    ← SequentialSpectrum.Hom.homotopyGroupMap_comp pointToLower, lowerToFour_eq_one, map_one]

end FurtherProofs.ReflectionComparison
