/-
Classes of triangles with a given middle arc when the outer families span the surface.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ArcDegrees

/-!
# Classes with a given middle arc

Let every loop of the surface pair with the maps to the circle as an integral combination of the
curves of the first and the third family.  Then any arcs on the middle family between two common
points complete to a class of triangles with any third corner: arcs on the other two families
close them to a cycle of tuples, the turns along it are such a combination, and moving ends of the
outer arcs by whole turns removes them.

## Main results

* `KnotFloer.SurgeryFormula.exists_hasArcs_of_span`: the class.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

omit [ChartedSpace ℂ S] in
/-- A tuple of a torus by angles. -/
theorem exists_torus_angles {d : ℕ} {c : Fin d → Circle → S} {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (range ∘ c)) :
    ∃ s : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  choose v hv using hw
  choose s hs using fun k => Circle.exp_surjective (v k)
  exact ⟨s, congrArg _ (funext fun k => by rw [hs, hv])⟩

omit [ChartedSpace ℂ S] in
/-- A lift grows along an arc by the turns along it. -/
private theorem lift_sub_eq {g : C(S, Circle)} {c : Circle → S} {H : ℝ → ℝ}
    (hc : Continuous c) (hH : IsCircleLift g c H) (s t : ℝ) :
    H t - H s = 2 * π * Circle.displacement g (curvePath c hc s t) := by
  rw [Circle.displacement_eq g _ ⟨fun r : unitInterval => H ((1 - (r : ℝ)) * s + r * t),
    by have := hH.1; fun_prop⟩ fun r => hH.2 _]
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self, zero_mul, one_mul,
    zero_add, sub_zero, add_zero]
  field_simp

variable [RiemannSurface S] [Nonempty S] {g d : ℕ} {a b c : Fin d → Circle → S} {p : S}
  {x θ v : SymmetricProductSpace S d}

/-- **A class with a given middle arc.** -/
theorem exists_hasArcs_of_span (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hspan : ∀ ℓ : C(Circle, S), ∃ i j : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ℓ) = ∑ k, i k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
        ∑ k, j k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩))
    {sb eb : Fin d → ℝ} (hsb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = θ)
    (heb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (eb k))) = x)
    (hx : x ∈ torus (range ∘ a)) (hθ : θ ∈ torus (range ∘ c))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∃ Δa Δc m, HasArcs a b c p x θ v Δa (eb - sb) Δc m := by
  have := hS.pathConnectedSpace
  obtain ⟨sa, hsa⟩ := exists_torus_angles hx
  obtain ⟨ea, hea⟩ := exists_torus_angles hv.1
  obtain ⟨sc, hsc⟩ := exists_torus_angles hv.2
  obtain ⟨ec, hec⟩ := exists_torus_angles hθ
  obtain ⟨o⟩ := ‹Nonempty S›
  set τ : ∀ z, Path o z := fun z => PathConnectedSpace.somePath o z
  choose cA hA using fun k => Joined.exists_circle_degree
    (((τ _).trans (curvePath (a k) (ha.continuous k) (sa k) (ea k))).trans (τ _).symm)
  choose cB hB using fun k => Joined.exists_circle_degree
    (((τ _).trans (curvePath (b k) (hb.continuous k) (sb k) (eb k))).trans (τ _).symm)
  choose cC hC using fun k => Joined.exists_circle_degree
    (((τ _).trans (curvePath (c k) (hc.continuous k) (sc k) (ec k))).trans (τ _).symm)
  choose iA jA hiA using fun k => hspan (cA k)
  choose iB jB hiB using fun k => hspan (cB k)
  choose iC jC hiC using fun k => hspan (cC k)
  set I : Fin d → ℤ := fun k => ∑ l, (iA l k + iB l k + iC l k)
  set J : Fin d → ℤ := fun k => ∑ l, (jA l k + jB l k + jC l k)
  have hshift : ∀ {e : Fin d → Circle → S} {s : Fin d → ℝ} (K : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (s k + K k * (2 * π)))) =
        SymmetricProductSpace.mk (fun k => e k (Circle.exp (s k))) := fun K =>
    congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨K k, rfl⟩))
  suffices H : _ from (exists_hasArcs (p := p) ha hb hc hab hbc hac hS hd hsa
    ((hshift (s := ea) (-I)).trans hea) hsb heb hsc ((hshift (s := ec) (-J)).trans hec)
    H).elim fun m hm => ⟨_, _, m, hm⟩
  intro u Ha Hb Hc hHa hHb hHc
  set φ : S → ℝ := fun z => Circle.displacement u (τ z)
  have hloop : ∀ {e : Circle → S} (he : Continuous e) {H : ℝ → ℝ}, IsCircleLift u e H →
      ∀ {s t : ℝ} {C : C(Circle, S)}, (Circle.displacement u
        (((τ _).trans (curvePath e he s t)).trans (τ _).symm) = Circle.degree (u.comp C)) →
      H t - H s = 2 * π * ((Circle.degree (u.comp C) : ℝ) + φ (e (Circle.exp t)) -
        φ (e (Circle.exp s))) := fun he H hH s t C hC => by
    rw [lift_sub_eq he hH, ← hC, Circle.displacement_trans, Circle.displacement_trans,
      Circle.displacement_symm]
    simp only [φ]
    ring
  have hdeg : ∀ {e : Fin d → Circle → S} (he : IsCurveFamily e) {H : Fin d → ℝ → ℝ},
      (∀ k, IsCircleLift u (e k) (H k)) → ∀ (k : Fin d) (s : ℝ) (l : ℤ),
      H k (s + l * (2 * π)) = H k s +
        (l * Circle.degree (u.comp ⟨e k, he.continuous k⟩) : ℤ) * (2 * π) :=
    fun {e} he {H} hH k s l => by
      have h := Joined.displacement_curvePath_add u ⟨e k, he.continuous k⟩ s s l
      have h0 := lift_sub_eq (he.continuous k) (hH k) s s
      have h1 := lift_sub_eq (he.continuous k) (hH k) s (s + l * (2 * π))
      simp only [ContinuousMap.coe_mk] at h
      rw [h] at h1
      push_cast
      linarith
  simp only [Pi.neg_apply, hdeg ha hHa, hdeg hc hHc]
  simp only [add_sub_right_comm, Finset.sum_add_distrib,
    fun k => hloop (ha.continuous k) (hHa k) (hA k u),
    fun k => hloop (hb.continuous k) (hHb k) (hB k u),
    fun k => hloop (hc.continuous k) (hHc k) (hC k u),
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Joined.sum_eq_of_mk_eq φ (hea.trans hsc.symm), Joined.sum_eq_of_mk_eq φ (hec.trans hsb.symm),
    Joined.sum_eq_of_mk_eq φ (heb.trans hsa.symm)]
  have key : (∑ k, Circle.degree (u.comp (cA k)) + ∑ k, Circle.degree (u.comp (cB k)) +
      ∑ k, Circle.degree (u.comp (cC k)) : ℤ) =
      ∑ k, I k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
        ∑ k, J k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) := by
    simp only [fun k => hiA k u, fun k => hiB k u, fun k => hiC k u, I, J, Finset.sum_mul, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun l k => iA l k * _), Finset.sum_comm (f := fun l k => jA l k * _),
      Finset.sum_comm (f := fun l k => iB l k * _), Finset.sum_comm (f := fun l k => jB l k * _),
      Finset.sum_comm (f := fun l k => iC l k * _), Finset.sum_comm (f := fun l k => jC l k * _)]
    ring
  have key' := congrArg (fun z : ℤ => (z : ℝ) * (2 * π)) key
  push_cast at key' ⊢
  simp only [neg_mul, Finset.sum_neg_distrib] at key' ⊢
  linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
