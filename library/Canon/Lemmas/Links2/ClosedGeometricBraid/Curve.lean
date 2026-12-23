/-
Closed curves of unordered configurations of the plane.
-/
import Canon.Agreement.Braid.ArtinPresentation
import Canon.Lemmas.Checks.GeometricBraid.WordLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Closed curves of unordered configurations

The points of a closed braid over the angle `θ` run through a closed curve of the space of unordered
configurations, and a deformation of closed braids is a free homotopy of these curves.

## Main results

* `Published2.ClosedGeometricBraid.exists_homotopic_curves`: the closed curves of a deformation.
* `Published2.ClosedGeometricBraid.exists_isHalfTwistIso`,
  `Published2.ClosedGeometricBraid.eq_of_isHalfTwistIso`: the isomorphism of the braid group with
  the fundamental group of the configurations.
* `Published2.ClosedGeometricBraid.exists_squareRoot_curve`: the closed curve of the two square
  roots of a point of the circle is freely homotopic to a half twist.
-/

open Function UnorderedConfigurationSpace MulOpposite
open Checks.GeometricBraid
open scoped unitInterval

noncomputable section

namespace Published2.ClosedGeometricBraid

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- A continuous family of periodic functions is a homotopy of closed curves. -/
theorem exists_homotopic_of_periodic {X : Type*} [TopologicalSpace X] {F : I × ℝ → X}
    (hF : Continuous F) (hp : ∀ u, Periodic (fun θ => F (u, θ)) (2 * Real.pi)) :
    ∃ γ₀ γ₁ : C(Circle, X), γ₀.Homotopic γ₁ ∧ (∀ θ, γ₀ (Circle.exp θ) = F (0, θ)) ∧
      ∀ θ, γ₁ (Circle.exp θ) = F (1, θ) := by
  obtain ⟨K, hK⟩ := FundamentalGroup.exists_cylinder_of_square
    (⟨fun p => F (p.1, 2 * Real.pi * p.2), by fun_prop⟩ : C(I × I, X))
    fun u => by simpa using (hp u 0).symm
  have key : ∀ u θ, K (u, Circle.exp θ) = F (u, θ) := by
    intro u θ
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have ht : Int.fract (θ / (2 * Real.pi)) ∈ I := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hθ : θ = 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) +
        ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Int.fract]
      field_simp
      ring
    have h1 : F (u, θ) = F (u, 2 * Real.pi * Int.fract (θ / (2 * Real.pi))) := by
      conv_lhs => rw [hθ]
      exact (hp u).int_mul _ _
    have h2 : Circle.exp θ = Circle.exp (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) := by
      conv_lhs => rw [hθ]
      exact Circle.periodic_exp.int_mul _ _
    rw [h1, h2]
    exact hK u ⟨_, ht⟩
  refine ⟨⟨fun z => K (0, z), by fun_prop⟩, ⟨fun z => K (1, z), by fun_prop⟩,
    ⟨{ toFun := K, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩,
    key 0, key 1⟩

/-- The closed curves of a deformation of closed braids are homotopic. -/
theorem exists_homotopic_curves {Y : I → Fin n → ℝ → ℂ}
    (hc : ∀ a, Continuous fun p : I × ℝ => Y p.1 a p.2)
    (hinj : ∀ u θ, Injective fun a => Y u a θ)
    (hπ : ∀ u a θ, Y u a (θ + 2 * Real.pi) = Y u (π a) θ) :
    ∃ γ₀ γ₁ : C(Circle, UnorderedConfigurationSpace (Fin n) ℂ), γ₀.Homotopic γ₁ ∧
      (∀ θ : ℝ, γ₀ (Circle.exp θ) = mk ⟨fun a => Y 0 a θ, hinj 0 θ⟩) ∧
        ∀ θ : ℝ, γ₁ (Circle.exp θ) = mk ⟨fun a => Y 1 a θ, hinj 1 θ⟩ :=
  exists_homotopic_of_periodic
    (F := fun p : I × ℝ => mk ⟨fun a => Y p.1 a p.2, hinj p.1 p.2⟩)
    (continuous_mk.comp (continuous_tuple hc))
    fun u θ => (mk_eq_mk_iff.2 ⟨π, funext fun a => hπ u a θ⟩).symm

/-- Two maps of the circle with the same values at the angles are equal. -/
theorem curve_ext {X : Type*} [TopologicalSpace X] {γ γ' : C(Circle, X)}
    (h : ∀ θ, γ (Circle.exp θ) = γ' (Circle.exp θ)) : γ = γ' :=
  ContinuousMap.ext fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact h θ

/-- The isomorphism of the braid group with the fundamental group of the configurations that sends
the generators to half twists, and the braid of a word to the loop of its strands. -/
theorem exists_isHalfTwistIso (n : ℕ) : ∃ e : Braid.BraidGroup n ≃* Braid.ConfigBraidGroup n,
    RefAgreement.Braid.IsHalfTwistIso e ∧ ∀ w : List (Fin (n - 1) × Bool),
      e (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
        op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (wordLoop w))) := by
  obtain ⟨φ, hφ, hw⟩ := exists_hom_wordLoop n
  refine ⟨MulEquiv.ofBijective φ hφ, fun i => ?_, hw⟩
  refine (hw [(i, true)]).trans ?_
  rw [Path.Homotopic.Quotient.eq.2 (homotopic_wordLoop_true i)]
  rfl

/-- The isomorphism that sends the generators to half twists is unique. -/
theorem eq_of_isHalfTwistIso {e e' : Braid.BraidGroup n ≃* Braid.ConfigBraidGroup n}
    (he : RefAgreement.Braid.IsHalfTwistIso e) (he' : RefAgreement.Braid.IsHalfTwistIso e') :
    e = e' := by
  have h : e.toMonoidHom = e'.toMonoidHom :=
    PresentedGroup.ext fun i => (he i).trans (he' i).symm
  exact MulEquiv.ext fun x => DFunLike.congr_fun h x

/-- Braids are conjugate exactly when the classes of loops that correspond to them are. -/
theorem isConj_iff_isConj_unop (e : Braid.BraidGroup n ≃* Braid.ConfigBraidGroup n)
    {β β' : Braid.BraidGroup n} : IsConj β β' ↔ IsConj (e β).unop (e β').unop := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨(e c).unop⁻¹, by simp [mul_assoc]⟩
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨e.symm (op c⁻¹), e.injective (unop_injective ?_)⟩
    simp [← hc, mul_assoc]

/-- The two square roots of a point of the circle run through a closed curve that is freely
homotopic to a half twist. -/
theorem exists_squareRoot_curve : ∃ γ : C(Circle, UnorderedConfigurationSpace (Fin 2) ℂ),
    FundamentalGroup.RepresentsLoop (Braid.halfTwistClass (n := 2) 0).unop γ ∧
      ∀ θ : ℝ, ∃ h : Injective fun a : Fin 2 =>
          (if a = 0 then -1 else 1) * Complex.exp (θ / 2 * Complex.I),
        γ (Circle.exp θ) = mk ⟨_, h⟩ := by
  have hinj : ∀ (u : I) (θ : ℝ), Injective fun a : Fin 2 => ((1 - (u : ℝ)) * (3 / 2) : ℂ) +
      (1 + (u : ℝ)) / 2 * ((if a = 0 then -1 else 1) * Complex.exp (θ / 2 * Complex.I)) := by
    intro u θ a b hab
    have hu : ((1 + (u : ℝ)) / 2 : ℂ) ≠ 0 := by
      have : (1 + (u : ℝ)) / 2 ≠ 0 := by have := u.2.1; positivity
      exact_mod_cast this
    have h := mul_right_cancel₀ (Complex.exp_ne_zero _) (mul_left_cancel₀ hu (add_left_cancel hab))
    revert h
    fin_cases a <;> fin_cases b <;> norm_num
  have hshift : ∀ (u : unitInterval) (a : Fin 2) (θ : ℝ), ((1 - (u : ℝ)) * (3 / 2) : ℂ) +
      (1 + (u : ℝ)) / 2 * ((if a = 0 then -1 else 1) *
        Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) / 2 * Complex.I)) =
      ((1 - (u : ℝ)) * (3 / 2) : ℂ) + (1 + (u : ℝ)) / 2 *
        ((if Equiv.swap 0 1 a = 0 then -1 else 1) * Complex.exp (θ / 2 * Complex.I)) := by
    intro u a θ
    have h : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) / 2 * Complex.I) =
        -Complex.exp (θ / 2 * Complex.I) := by
      rw [← Complex.exp_add_pi_mul_I]
      push_cast
      ring_nf
    rw [h]
    fin_cases a <;> simp
  have hc : ∀ a : Fin 2, Continuous fun p : unitInterval × ℝ => ((1 - (p.1 : ℝ)) * (3 / 2) : ℂ) +
      (1 + (p.1 : ℝ)) / 2 * ((if a = 0 then -1 else 1) * Complex.exp (p.2 / 2 * Complex.I)) :=
    fun a => by fun_prop
  obtain ⟨γ₀, γ₁, hγ, h0, h1⟩ := exists_homotopic_curves hc hinj hshift
  refine ⟨γ₁, FundamentalGroup.RepresentsLoop.of_homotopic ?_ hγ, fun θ => ⟨fun a b hab => ?_, ?_⟩⟩
  · refine FundamentalGroup.representsLoop_fromPath (Braid.halfTwistLoop 0) γ₀ fun t => ?_
    rw [h0]
    refine congrArg mk (Subtype.ext (funext fun a => ?_))
    have h : ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) / 2 * Complex.I = Real.pi * (t : ℝ) * Complex.I := by
      push_cast
      ring
    simp only [h]
    fin_cases a <;> simp [Braid.halfTwistPoints, Braid.slot] <;> ring
  · exact hinj 1 θ (congrArg
      (fun w => ((1 - ((1 : I) : ℝ)) * (3 / 2) : ℂ) + (1 + ((1 : I) : ℝ)) / 2 * w) hab)
  · rw [h1]
    exact congrArg mk (Subtype.ext (funext fun a => by simp))

end Published2.ClosedGeometricBraid
