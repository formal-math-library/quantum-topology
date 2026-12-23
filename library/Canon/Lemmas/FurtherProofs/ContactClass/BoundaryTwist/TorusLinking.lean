/-
The linking numbers of the curves on a torus with a core.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Topology.TorusExponential

/-!
# Linking numbers on a torus

The linking number with a closed curve is additive on the curves of a torus off it.

## Main result

* `FurtherProofs.ContactClass.exists_linkingWith_eq`
-/

open Set Function Knot
open scoped Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Linking numbers on a torus.**  The curve `z ↦ τ (z ^ p, z ^ q)` on a torus links a closed
curve off the torus `p a + q c` times, where `c` is the linking number of `z ↦ τ (1, z)`. -/
theorem exists_linkingWith_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ 1 κ)
    (hp : Periodic κ (2 * π)) (τ : C(Circle × Circle, EuclideanSpace ℝ (Fin 3)))
    (hτ : ∀ x, τ x ∉ range κ) :
    ∃ a : ℤ, ∀ (p q : ℤ) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ z, ℓ z ∉ range κ),
      (∀ z, ℓ z = τ (z ^ p, z ^ q)) → linkingWith hκ hp ℓ hℓ =
        p * a + q * linkingWith hκ hp (τ.comp Torus.loopSnd) fun _ => hτ _ := by
  set f : C(Circle × Circle, Circle) := (solidAngleCircle hκ hp).comp
    ⟨fun x => ⟨τ x, hτ x⟩, τ.continuous.subtype_mk _⟩
  obtain ⟨G, hG⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp f
  refine ⟨Circle.degree (f.comp Torus.loopFst), fun p q ℓ hℓ h => ?_⟩
  set a := Circle.degree (f.comp Torus.loopFst)
  set c := Circle.degree (f.comp Torus.loopSnd)
  show _ = p * a + q * c
  have hexp : ∀ (n : ℤ) (t : ℝ), Circle.exp t ^ n = Circle.exp (n * t) := fun n t => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  have hper : ∀ (n : ℤ) (t : ℝ), Circle.exp (n * (t + 2 * π)) = Circle.exp (n * t) := fun n t => by
    rw [mul_add, Circle.exp_eq_exp]
    exact ⟨n, rfl⟩
  refine Circle.degree_eq_of_lift (F := fun t => (p * a + q * c : ℤ) * t +
    G (Circle.exp (p * t), Circle.exp (q * t))) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · have h1 : (solidAngleCircle hκ hp).comp ⟨fun z => ⟨ℓ z, hℓ z⟩, ℓ.continuous.subtype_mk _⟩
        (Circle.exp t) = f (Circle.exp t ^ p, Circle.exp t ^ q) :=
      congrArg (solidAngleCircle hκ hp) (Subtype.ext (h _))
    rw [h1, hG, hexp, hexp, hexp, hexp, ← Circle.exp_add, ← Circle.exp_add]
    congr 1
    push_cast
    ring
  · simp only [hper]
    push_cast
    ring

end FurtherProofs.ContactClass

end
