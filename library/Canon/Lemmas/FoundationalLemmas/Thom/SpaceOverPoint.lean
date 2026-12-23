/-
The Thom space of a vector space over a point.
-/
import Canon.Lemmas.FoundationalLemmas.Thom.TrivialBundle
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Equiv

/-!
# The Thom space of a vector space over a point

For `B` a point the space `B₊ ∧ S^V` is the one-point compactification `S^V` of `V`, so the Thom
space of a finite-dimensional real normed space over a point is homotopy equivalent, relative to
the base point, to `S^V`, and so to a sphere; the Thom space of the line over a point is a circle
up to homotopy.

## Main definitions

* `FoundationalLemmas.Thom.pointSmashHomeo`: `Unit₊ ∧ S^V ≃ₜ S^V`.

## Main results

* `FoundationalLemmas.Thom.exists_pointed_homotopy_inverse_onePoint`
* `FoundationalLemmas.Thom.nonempty_homotopyEquiv_sphere`
* `FoundationalLemmas.Thom.nonempty_homotopyEquiv_circle`
* `FoundationalLemmas.Thom.not_simplyConnectedSpace_line`,
  `FoundationalLemmas.Thom.not_contractibleSpace_line`
-/

universe u

open Bundle VectorBundle Topology
open scoped OnePoint

noncomputable section

namespace FoundationalLemmas.Thom

variable (V : Type u) [NormedAddCommGroup V]

/-- Over a point `B₊ ∧ S^V` is `S^V`. -/
def pointSmashHomeo : PlusSmashSphere Unit V ≃ₜ OnePoint V where
  toFun := Quot.lift
    (fun p : (Unit ⊕ Unit) × OnePoint V => Sum.elim (fun _ => p.2) (fun _ => ∞) p.1)
    fun p q h => by
      have key : ∀ r : (Unit ⊕ Unit) × OnePoint V, (r.1 = Sum.inr () ∨ r.2 = ∞) →
          Sum.elim (fun _ => r.2) (fun _ => (∞ : OnePoint V)) r.1 = ∞ := by
        rintro ⟨b | b, x⟩ (h | h) <;> simp_all
      exact (key p h.1).trans (key q h.2).symm
  invFun x := smashMk () x
  left_inv x := by
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨⟨⟩ | ⟨⟩, x⟩ := p
      · rfl
      · exact Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
  right_inv _ := rfl
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 <| by
    refine Continuous.congr ((continuous_snd.sumElim (continuous_const (y := ∞))).comp
      Homeomorph.sumProdDistrib.continuous) fun p => ?_
    obtain ⟨b | b, x⟩ := p <;> rfl
  continuous_invFun := continuous_smashMk.comp (continuous_const.prodMk continuous_id)

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Thom space of a finite-dimensional real normed space over a point is homotopy equivalent,
relative to the base point, to the one-point compactification: there are based maps both ways,
one composite is the identity and the other is homotopic to it relative to the base point. -/
theorem exists_pointed_homotopy_inverse_onePoint :
    ∃ (f : C((thomSpace V (Trivial Unit V)).right, OnePoint V))
      (g : C(OnePoint V, (thomSpace V (Trivial Unit V)).right)),
      (∀ x, f ((thomSpace V (Trivial Unit V)).hom x) = ∞) ∧
        (∀ x, g ∞ = (thomSpace V (Trivial Unit V)).hom x) ∧
        (∀ v : TotalSpace V (Trivial Unit V),
          f (ThomSpace.ofTotalSpace v) = ((v.2 : V) : OnePoint V)) ∧
        f.comp g = ContinuousMap.id _ ∧
        (g.comp f).HomotopicRel (ContinuousMap.id _)
          (Set.range (thomSpace V (Trivial Unit V)).hom) := by
  obtain ⟨f, g, hf, hg, hv, hfg, hH⟩ := exists_pointed_homotopy_inverse_smash Unit V
  set e := pointSmashHomeo V
  refine ⟨(e : C(_, _)).comp f, g.comp (e.symm : C(_, _)), fun x => ?_, fun x => ?_, fun v => ?_,
    ContinuousMap.ext fun x => ?_, ?_⟩
  · exact congrArg e (hf x)
  · exact (congrArg g (smashMk_infty ())).trans (hg x)
  · exact congrArg e (hv v)
  · exact (congrArg e (ContinuousMap.congr_fun hfg (e.symm x))).trans (e.apply_symm_apply x)
  · convert hH using 1
    exact ContinuousMap.ext fun x => congrArg g (e.symm_apply_apply (f x))

variable {V}

/-- The homotopy equivalence of the Thom space with the one-point compactification. -/
theorem nonempty_homotopyEquiv_onePoint :
    Nonempty (ContinuousMap.HomotopyEquiv (thomSpace V (Trivial Unit V)).right (OnePoint V)) := by
  obtain ⟨f, g, -, -, -, hfg, H⟩ := exists_pointed_homotopy_inverse_onePoint V
  exact ⟨⟨f, g, ⟨H.some.toHomotopy⟩, hfg ▸ ContinuousMap.Homotopic.refl _⟩⟩

/-- The Thom space of `ℝ^n` over a point is homotopy equivalent to the `n`-sphere. -/
theorem nonempty_homotopyEquiv_sphere (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (thomSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))).right
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  ⟨(nonempty_homotopyEquiv_onePoint (V := Fin n → ℝ)).some.trans
    (onePointEquivSphereOfFinrankEq (by simp)).toHomotopyEquiv⟩

/-- The unit sphere of the plane is the circle. -/
def planeSphereHomeoCircle :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
  (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).subtype fun x => by
    rw [mem_sphere_zero_iff_norm]
    exact (Eq.congr_left (Complex.orthonormalBasisOneI.repr.symm.norm_map x).symm).trans
      mem_sphere_zero_iff_norm.symm

/-- The Thom space of the line over a point is homotopy equivalent to the circle. -/
theorem nonempty_homotopyEquiv_circle :
    Nonempty (ContinuousMap.HomotopyEquiv (thomSpace ℝ (Trivial Unit ℝ)).right Circle) :=
  ⟨(nonempty_homotopyEquiv_onePoint (V := ℝ)).some.trans
    ((onePointEquivSphereOfFinrankEq (ι := Fin 2) (by simp)).trans
      planeSphereHomeoCircle).toHomotopyEquiv⟩

/-- The Thom space of the line over a point is not simply connected. -/
theorem not_simplyConnectedSpace_line :
    ¬ SimplyConnectedSpace (thomSpace ℝ (Trivial Unit ℝ)).right := fun _ =>
  Circle.not_simplyConnectedSpace
    (nonempty_homotopyEquiv_circle.some.simplyConnectedSpace_iff.1 inferInstance)

/-- The Thom space of the line over a point is not contractible. -/
theorem not_contractibleSpace_line :
    ¬ ContractibleSpace (thomSpace ℝ (Trivial Unit ℝ)).right := fun _ =>
  not_simplyConnectedSpace_line inferInstance

end FoundationalLemmas.Thom
