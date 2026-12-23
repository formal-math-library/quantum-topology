/-
Linking numbers of a closed curve with continuous loops of space, for use without subtypes.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.PeriodicLoop

/-!
# Closed curves as loops, and their linking

## Main definitions

* `Knot.linkingWith`: the linking number of a closed curve with a loop of `ℝ³` that misses it.

## Main results

* `Knot.linkingWith_eq_of_homotopy`, `Knot.linkingWith_symm`, `Knot.linkingWith_mul_eq`,
  `Knot.linkingHom_eq_linkingWith`.
-/

open scoped unitInterval
open Set

noncomputable section

namespace Knot

/-- Every point of the circle is `exp (i t)` for some real `t`. -/
theorem exists_exp_eq (z : Circle) : ∃ t : ℝ, Circle.exp t = z :=
  ⟨Complex.arg z, Circle.exp_arg z⟩

/-- The points of the loop of a curve are the points of the curve. -/
theorem curveLoop_mem_range {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (z : Circle) : curveLoop γ hc hp z ∈ range γ := by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  exact ⟨t, (curveLoop_exp γ hc hp t).symm⟩

variable {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
  (hp : Function.Periodic K (2 * Real.pi))

/-- The linking number of a closed curve with a loop of `ℝ³` that misses it. -/
def linkingWith (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range K) : ℤ :=
  loopLinking hK hp ⟨fun z => ⟨ℓ z, hℓ z⟩, ℓ.continuous.subtype_mk _⟩

/-- Equal loops have equal linking with a curve. -/
theorem linkingWith_congr {ℓ ℓ' : C(Circle, EuclideanSpace ℝ (Fin 3))} (h : ℓ = ℓ')
    (hℓ : ∀ z, ℓ z ∉ range K) (hℓ' : ∀ z, ℓ' z ∉ range K) :
    linkingWith hK hp ℓ hℓ = linkingWith hK hp ℓ' hℓ' := by
  subst h; rfl

/-- Equal curves have equal linking with a loop. -/
theorem linkingWith_congr_curve {K' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : K = K')
    (hK' : ContDiff ℝ 1 K') (hp' : Function.Periodic K' (2 * Real.pi))
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range K)
    (hℓ' : ∀ z, ℓ z ∉ range K') : linkingWith hK hp ℓ hℓ = linkingWith hK' hp' ℓ hℓ' := by
  subst h; rfl

/-- The linking number does not change along a homotopy that misses the curve. -/
theorem linkingWith_eq_of_homotopy {ℓ ℓ' : C(Circle, EuclideanSpace ℝ (Fin 3))}
    (hℓ : ∀ z, ℓ z ∉ range K) (hℓ' : ∀ z, ℓ' z ∉ range K)
    (H : C(I × Circle, EuclideanSpace ℝ (Fin 3))) (hH : ∀ p, H p ∉ range K)
    (h0 : ∀ z, H (0, z) = ℓ z) (h1 : ∀ z, H (1, z) = ℓ' z) :
    linkingWith hK hp ℓ hℓ = linkingWith hK hp ℓ' hℓ' :=
  loopLinking_eq_of_homotopic hK hp
    ⟨{ toFun := fun p => ⟨H p, hH p⟩
       continuous_toFun := H.continuous.subtype_mk _
       map_zero_left := fun z => Subtype.ext (h0 z)
       map_one_left := fun z => Subtype.ext (h1 z) }⟩

/-- The linking number of a curve with a differentiable loop is the Gauss integral. -/
theorem linkingWith_mul_eq {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range K)
    (hℓγ : ∀ t, ℓ (Circle.exp t) = γ t) :
    (linkingWith hK hp ℓ hℓ : ℝ) * (4 * Real.pi) = linkingIntegral K γ :=
  loopLinking_mul_eq_linkingIntegral hK hp hγ
    (fun u t h => hℓ (Circle.exp t) ⟨u, by rw [hℓγ, h]⟩) _ fun _ => hℓγ _

/-- The linking number of two closed curves is the linking number with the loop of the second. -/
theorem curveLinkingNumber_eq_linkingWith {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range K)
    (hℓγ : ∀ t, ℓ (Circle.exp t) = γ t) : curveLinkingNumber K γ = linkingWith hK hp ℓ hℓ := by
  rw [curveLinkingNumber, ← linkingWith_mul_eq hK hp hγ ℓ hℓ hℓγ, mul_div_assoc,
    div_self (by positivity), mul_one, round_intCast]

/-- A constant loop does not link. -/
theorem linkingWith_const {x : EuclideanSpace ℝ (Fin 3)}
    {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))} (hℓ : ∀ z, ℓ z ∉ range K) (h : ∀ z, ℓ z = x) :
    linkingWith hK hp ℓ hℓ = 0 := by
  have h1 := linkingWith_mul_eq hK hp (γ := fun _ => x) contDiff_const ℓ hℓ fun t => h _
  rw [linkingIntegral_const_right] at h1
  rcases mul_eq_zero.1 h1 with h1 | h1
  · exact_mod_cast h1
  · exact absurd h1 (by positivity)

/-- The linking number is symmetric. -/
theorem linkingWith_symm {J : ℝ → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 1 J)
    (hpJ : Function.Periodic J (2 * Real.pi))
    (ℓK ℓJ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓJ : ∀ z, ℓJ z ∉ range K)
    (hℓK : ∀ z, ℓK z ∉ range J) (hKe : ∀ t, ℓK (Circle.exp t) = K t)
    (hJe : ∀ t, ℓJ (Circle.exp t) = J t) :
    linkingWith hK hp ℓJ hℓJ = linkingWith hJ hpJ ℓK hℓK := by
  have h1 := linkingWith_mul_eq hK hp hJ ℓJ hℓJ hJe
  have h2 := linkingWith_mul_eq hJ hpJ hK ℓK hℓK hKe
  rw [linkingIntegral_symm hK hJ fun s t h => hℓJ (Circle.exp t) ⟨s, by rw [hJe, h]⟩] at h1
  exact_mod_cast mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) (h1.trans h2.symm)

/-- The linking homomorphism of a curve on an element of a fundamental group mapped to its
complement is the linking number with a loop representing the element. -/
theorem linkingHom_eq_linkingWith {X : Type*} [TopologicalSpace X] {b : X}
    (f : C(X, ↥(range K)ᶜ)) {g : FundamentalGroup X b} {γ : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g γ) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ range K) (hℓγ : ∀ z, ℓ z = f (γ z)) :
    linkingHom hK hp (f b) (FundamentalGroup.map f b g) =
      Multiplicative.ofAdd (linkingWith hK hp ℓ hℓ) := by
  obtain ⟨q, hq⟩ := hg.map f
  rw [← linkingHom_mulEquivOfPath hK hp q, hq, linkingHom_fromPath_circleLoop]
  congr 1
  refine congrArg (loopLinking hK hp) (ContinuousMap.ext fun z => Subtype.ext ?_)
  exact (hℓγ z).symm

end Knot
