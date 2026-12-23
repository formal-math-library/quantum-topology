/-
Links turned upside down.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.TripleOrder

/-!
# Links turned upside down

The turn of space by `π` about the first axis reverses the heights and reflects the plane, so in a
family of links it takes a triple point to one whose upper branch is the old lower one, and the
determinant of two projected velocities to its opposite.

## Main definitions

* `FloerLinks.CyclicThird.turnLink`: the turned link.

## Main results

* `FloerLinks.CyclicThird.isTripleTime_turnLink`: turned triple points.
* `FloerLinks.CyclicThird.planeDet_deriv_turnLink`: the determinants.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Knot
open Diagram (planeDet vertProj IsTripleTime)

namespace FloerLinks.CyclicThird

/-- The turn of space by `π` about the first axis. -/
def turnOver : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofInvolutive
    { toFun := fun p => !₂[p 0, -p 1, -p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a p => by ext i; fin_cases i <;> simp }
    fun p => by ext i; fin_cases i <;> simp

/-- The reflection of the plane in the first axis. -/
def reflectPlane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofInvolutive
    { toFun := fun q => !₂[q 0, -q 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a p => by ext i; fin_cases i <;> simp }
    fun q => by ext i; fin_cases i <;> simp

/-- The coordinates of a reflected vector. -/
theorem reflectPlane_apply (q : EuclideanSpace ℝ (Fin 2)) : reflectPlane q = !₂[q 0, -q 1] := rfl

/-- The coordinates of a turned point. -/
theorem turnOver_apply (p : EuclideanSpace ℝ (Fin 3)) : turnOver p = !₂[p 0, -p 1, -p 2] := rfl

/-- The height of a turned point. -/
theorem turnOver_apply_two (p : EuclideanSpace ℝ (Fin 3)) : turnOver p 2 = -p 2 := rfl

/-- Turning twice gives the point back. -/
theorem turnOver_turnOver (p : EuclideanSpace ℝ (Fin 3)) : turnOver (turnOver p) = p := by
  ext i
  fin_cases i <;> simp [turnOver_apply]

/-- The projection of a turned point. -/
theorem vertProj_turnOver (p : EuclideanSpace ℝ (Fin 3)) :
    vertProj (turnOver p) = reflectPlane (vertProj p) := by
  ext i
  fin_cases i <;> simp [turnOver_apply, reflectPlane_apply, vertProj]

variable {n : ℕ}

/-- The link turned upside down. -/
def turnLink (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map turnOver turnOver.contDiff.contMDiff turnOver.injective fun x => by
    rw [mfderiv_eq_fderiv, turnOver.fderiv]
    exact turnOver.injective

/-- The components of a turned link. -/
theorem turnLink_apply (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : turnLink L i t = turnOver (L i t) := by
  simp [turnLink]

/-- Turning twice gives the link back. -/
theorem turnLink_turnLink (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    turnLink (turnLink L) = L :=
  Link.ext fun i t => by rw [turnLink_apply, turnLink_apply, turnOver_turnOver]

/-- The projection of a component of a turned link. -/
theorem vertProj_turnLink (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) :
    (fun t => vertProj (turnLink L i t)) = fun t => reflectPlane (vertProj (L i t)) :=
  funext fun t => by rw [turnLink_apply, vertProj_turnOver]

/-- The velocity of a reflected curve. -/
theorem deriv_reflectPlane_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun t => reflectPlane (γ t)) t = reflectPlane (deriv γ t) := by
  have h : fderiv ℝ (⇑reflectPlane ∘ γ) t =
      (reflectPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp (fderiv ℝ γ t) :=
    reflectPlane.comp_fderiv
  simp only [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T 1) h

/-- Reflection reverses the determinant. -/
theorem planeDet_reflectPlane (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (reflectPlane u) (reflectPlane v) = -planeDet u v := by
  simp [planeDet, reflectPlane_apply]
  exact neg_add_eq_sub _ _

/-- The determinant of two velocities of a turned link. -/
theorem planeDet_deriv_turnLink
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n)
    (s t : ℝ) :
    planeDet (deriv (fun t => vertProj (turnLink L i t)) s)
        (deriv (fun t => vertProj (turnLink L j t)) t) =
      planeDet (deriv (fun t => vertProj (L j t)) t) (deriv (fun t => vertProj (L i t)) s) := by
  rw [vertProj_turnLink, vertProj_turnLink, deriv_reflectPlane_comp, deriv_reflectPlane_comp,
    planeDet_reflectPlane]
  simp only [planeDet]
  ring

/-- A family turned upside down has the turned triple points. -/
theorem isTripleTime_turnLink
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : ℝ}
    {i j k : Fin n} {s t r : ℝ}
    (h : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s t r) :
    IsTripleTime (fun u i t => vertProj (turnLink (F u) i t)) e i j k s t r := by
  rw [show (fun u i t => vertProj (turnLink (F u) i t)) =
      fun u i t => reflectPlane (vertProj (F u i t)) from
    funext fun u => funext fun i => vertProj_turnLink (F u) i]
  refine ⟨h.not_sameParam₁₂, h.not_sameParam₁₃, h.not_sameParam₂₃, congrArg _ h.eq₁₂,
    congrArg _ h.eq₂₃, ?_, fun l q hq => ?_, fun l m q q' hq hne hdet => ?_,
    fun l q hq => h.sameParam_of_eq l q (reflectPlane.injective hq),
    fun l m o q q' q'' h₁ h₂ h₃ h₄ h₅ => congrArg _ (h.eq_of_triple l m o q q' q''
      (reflectPlane.injective h₁) (reflectPlane.injective h₂) h₃ h₄ h₅)⟩
  · have e' : (fun x : ℝ × ℝ × ℝ × ℝ =>
        (reflectPlane (vertProj (F x.1 i x.2.1)) - reflectPlane (vertProj (F x.1 j x.2.2.1)),
          reflectPlane (vertProj (F x.1 j x.2.2.1)) - reflectPlane (vertProj (F x.1 k x.2.2.2)))) =
        ⇑(reflectPlane.prodCongr reflectPlane) ∘ fun x : ℝ × ℝ × ℝ × ℝ =>
          (vertProj (F x.1 i x.2.1) - vertProj (F x.1 j x.2.2.1),
            vertProj (F x.1 j x.2.2.1) - vertProj (F x.1 k x.2.2.2)) :=
      funext fun x => Prod.ext (map_sub reflectPlane _ _).symm (map_sub reflectPlane _ _).symm
    rw [e', ContinuousLinearEquiv.comp_fderiv]
    exact (reflectPlane.prodCongr reflectPlane).injective.comp h.injective_fderiv
  · rw [deriv_reflectPlane_comp] at hq
    exact h.deriv_ne_zero l q ((map_eq_zero_iff _ reflectPlane.injective).1 hq)
  · refine h.transversal l m q q' (reflectPlane.injective hq) hne ?_
    rw [deriv_reflectPlane_comp, deriv_reflectPlane_comp, planeDet_reflectPlane, neg_eq_zero]
      at hdet
    exact hdet

end FloerLinks.CyclicThird

end
