/-
Arcs on three systems of circles along which no map to the circle turns in total.
-/
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs

/-!
# Arcs on three systems of circles

When every loop of a closed surface pairs with the maps to the circle as a combination of the
circles of two of three systems, three corners on the tori of the systems have arcs along which no
map to the circle turns in total.  Whole turns that no map sees keep this property.

## Main results

* `FloerTheory.GradingAgreement.exists_angles_triple`: the arcs.
* `FloerTheory.GradingAgreement.sum_lift_add_turns`: the effect of whole turns.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open scoped Real

namespace FloerTheory.GradingAgreement

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b c e : Fin d → Circle → S}

/-- Whole turns at the ends of arcs add the degrees along their curves. -/
theorem sum_lift_add_turns (he : ∀ k, Continuous (e k)) {u : C(S, Circle)} {H : Fin d → ℝ → ℝ}
    (hH : ∀ k, IsCircleLift u (e k) (H k)) (s t : Fin d → ℝ) (j : Fin d → ℤ) :
    ∑ k, (H k (t k + j k * (2 * π)) - H k (s k)) = ∑ k, (H k (t k) - H k (s k)) +
      ((∑ k, j k * Circle.degree (u.comp ⟨e k, he k⟩) : ℤ) : ℝ) * (2 * π) := by
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Circle.lift_add_int_mul (hH k).1 (f := u.comp ⟨e k, he k⟩) (hH k).2]
  ring

variable [PathConnectedSpace S] {x p v : SymmetricProductSpace S d}

/-- **Arcs from a span.**  When every loop pairs with the maps to the circle as a combination of
the curves of `b` and `c`, the corners `x`, `v`, `p` have arcs on `a`, `c` and `b` from `x`
round to `x` along which no map to the circle turns in total. -/
theorem exists_angles_triple (ha : ∀ k, Continuous (a k)) (hb : ∀ k, Continuous (b k))
    (hc : ∀ k, Continuous (c k))
    (hspan : ∀ γ : C(Circle, S), ∃ n m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp γ) = ∑ k, n k * Circle.degree (u.comp ⟨b k, hb k⟩) +
        ∑ k, m k * Circle.degree (u.comp ⟨c k, hc k⟩))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hp : p ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∃ sa ea sb eb sc ec : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = v ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) = p ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = p ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (eb k))) = x ∧
      ∀ (u : C(S, Circle)) (Ha Hb Hc : Fin d → ℝ → ℝ),
        (∀ k, IsCircleLift u (a k) (Ha k)) → (∀ k, IsCircleLift u (b k) (Hb k)) →
        (∀ k, IsCircleLift u (c k) (Hc k)) →
        ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) +
          ∑ k, (Hc k (ec k) - Hc k (sc k)) = 0 := by
  have hlift : ∀ {e : Fin d → Circle → S}, ∀ w ∈ torus (range ∘ e),
      ∃ ϑ : Fin d → ℝ, SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k))) = w := by
    rintro e w ⟨q, hq, rfl⟩
    choose u hu using hq
    choose ϑ hϑ using fun k => Circle.exp_surjective (u k)
    exact ⟨ϑ, congrArg _ (funext fun k => by rw [hϑ, hu])⟩
  obtain ⟨sa, hsa⟩ := hlift x hx.1
  obtain ⟨ea, hea⟩ := hlift v hv.1
  obtain ⟨sc, hsc⟩ := hlift v hv.2
  obtain ⟨ec, hec⟩ := hlift p hp.2
  obtain ⟨sb, hsb⟩ := hlift p hp.1
  obtain ⟨eb, heb⟩ := hlift x hx.2
  set τ : ∀ w, Path (PathConnectedSpace.nonempty (X := S)).some w :=
    fun w => PathConnectedSpace.somePath _ w
  set φ : C(S, Circle) → S → ℝ := fun u w => Circle.displacement u (τ w)
  have harc : ∀ {e : Circle → S}, Continuous e → ∀ s t : ℝ, ∃ n m : Fin d → ℤ,
      ∀ u H, IsCircleLift u e H → H t - H s =
        ((∑ k, n k * Circle.degree (u.comp ⟨b k, hb k⟩) +
          ∑ k, m k * Circle.degree (u.comp ⟨c k, hc k⟩) : ℤ) : ℝ) * (2 * π) +
        φ u (e (Circle.exp t)) * (2 * π) - φ u (e (Circle.exp s)) * (2 * π) := by
    intro e he s t
    obtain ⟨γ, hγ⟩ := Joined.exists_circle_degree
      (((τ _).trans (curvePath e he s t)).trans (τ _).symm)
    obtain ⟨n, m, hnm⟩ := hspan γ
    refine ⟨n, m, fun u H hH => ?_⟩
    have h := hγ u
    rw [Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm,
      displacement_curvePath he hH, hnm u] at h
    simp only [φ]
    field_simp at h ⊢
    linarith
  choose na ma hA using fun k => harc (ha k) (sa k) (ea k)
  choose nb mb hB using fun k => harc (hb k) (sb k) (eb k)
  choose nc mc hC using fun k => harc (hc k) (sc k) (ec k)
  set N : Fin d → ℤ := ∑ i, (na i + nb i + nc i) with hN
  set M : Fin d → ℤ := ∑ i, (ma i + mb i + mc i) with hM
  have hshift : ∀ {e : Fin d → Circle → S} {ϑ : Fin d → ℝ} (K : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k + K k * (2 * π)))) =
        SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k))) := fun K =>
    congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨K k, rfl⟩))
  refine ⟨sa, ea, sb, fun k => eb k + (-N) k * (2 * π), sc, fun k => ec k + (-M) k * (2 * π),
    hsa, hea, hsc, (hshift _).trans hec, hsb, (hshift _).trans heb, fun u Ha Hb Hc la lb lc => ?_⟩
  rw [sum_lift_add_turns hb lb, sum_lift_add_turns hc lc]
  simp only [fun k => hA k u _ (la k), fun k => hB k u _ (lb k), fun k => hC k u _ (lc k),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Joined.sum_eq_of_mk_eq (φ u) (hea.trans hsc.symm),
    Joined.sum_eq_of_mk_eq (φ u) (hsa.trans heb.symm),
    Joined.sum_eq_of_mk_eq (φ u) (hsb.trans hec.symm)]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Pi.neg_apply, Int.cast_neg, hN, hM, Finset.sum_apply, Pi.add_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i => (na k i : ℝ) * _ * _),
    Finset.sum_comm (f := fun k i => (nb k i : ℝ) * _ * _),
    Finset.sum_comm (f := fun k i => (nc k i : ℝ) * _ * _),
    Finset.sum_comm (f := fun k i => (ma k i : ℝ) * _ * _),
    Finset.sum_comm (f := fun k i => (mb k i : ℝ) * _ * _),
    Finset.sum_comm (f := fun k i => (mc k i : ℝ) * _ * _)]
  ring

end FloerTheory.GradingAgreement

end
