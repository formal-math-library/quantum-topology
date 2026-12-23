/-
Parts read on lifts of maps to the circle along arcs of the circles.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges

/-!
# Classes and increases of lifts

Two common points of two tori of circles are joined by a class of discs exactly when they have
angles on the circles between which, for each map to the circle, the increases of its lifts add up
to zero.  Along a segment of a band that lies on an embedded circle the lifts on the circle and on
the band increase alike.

## Main results

* `FloerTheory.TorsionNonvanishing.nonempty_whitneyClass_iff_angles`: classes.
* `FloerTheory.TorsionNonvanishing.exists_angle_of_segment`: segments on a circle.
* `FloerTheory.TorsionNonvanishing.eq_of_mk_eq`: tuples on disjoint circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- Two tuples with entries on disjoint sets, in order, are equal when their classes are. -/
theorem eq_of_mk_eq {S : Type*} [TopologicalSpace S] {d : ℕ} {C : Fin d → Set S}
    (hC : Pairwise (Disjoint on C)) {p q : Fin d → S} (hp : ∀ a, p a ∈ C a) (hq : ∀ a, q a ∈ C a)
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) : p = q := by
  obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  funext a
  have hq' : q a = p (e a) := congrFun he a
  have : e a = a := by
    by_contra hne
    exact disjoint_left.1 (hC hne) (hp (e a)) (hq' ▸ hq a)
  rw [hq', this]

section Classes

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- **Classes are angles with no increase in total.** -/
theorem nonempty_whitneyClass_iff_angles (hS : _root_.Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) ↔
      ∃ sa ea sb eb : Fin d → ℝ,
        SymmetricProductSpace.mk (fun q => a q (Circle.exp (sa q))) = x ∧
        SymmetricProductSpace.mk (fun q => a q (Circle.exp (ea q))) = y ∧
        SymmetricProductSpace.mk (fun q => b q (Circle.exp (sb q))) = y ∧
        SymmetricProductSpace.mk (fun q => b q (Circle.exp (eb q))) = x ∧
        ∀ (u : C(S, Circle)) (Ha Hb : Fin d → ℝ → ℝ), (∀ q, IsCircleLift u (a q) (Ha q)) →
          (∀ q, IsCircleLift u (b q) (Hb q)) →
          ∑ q, (Ha q (ea q) - Ha q (sa q)) + ∑ q, (Hb q (eb q) - Hb q (sb q)) = 0 := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨f, sa, ea, sb, eb, -, -, hA, hB, hsum⟩ := exists_disc_edges ha hb φ
    exact ⟨sa, ea, sb, eb, hA.start, hA.finish, hB.start, hB.finish, hsum⟩
  · rintro ⟨sa, ea, sb, eb, h₁, h₂, h₃, h₄, hsum⟩
    refine exists_whitneyClass_of_angles hS hd ha hb h₁ h₂ h₃ h₄ fun u => ?_
    choose Ha hHa using fun q => exists_isCircleLift u (ha.continuous q)
    choose Hb hHb using fun q => exists_isCircleLift u (hb.continuous q)
    simp only [displacement_curvePath _ (hHa _), displacement_curvePath _ (hHb _),
      ← Finset.sum_div, ← add_div]
    rw [hsum u Ha Hb hHa hHb, zero_div]

end Classes

/-- **A segment on a circle.**  Along a vertical segment of a band that lies on an embedded circle
a lift along the circle increases as a lift on the band does. -/
theorem exists_angle_of_segment {S : Type*} [TopologicalSpace S] {c : Circle → S}
    (hc : Topology.IsEmbedding c) {G : ℝ × ℝ → S} (hG : Continuous G) {x t t' : ℝ}
    (hmem : ∀ r ∈ uIcc t t', G (x, r) ∈ range c) {θ : ℝ} (hθ : c (Circle.exp θ) = G (x, t)) :
    ∃ θ', c (Circle.exp θ') = G (x, t') ∧
      ∀ (u : C(S, Circle)) (H : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ), IsCircleLift u c H → Continuous Φ →
        (∀ p, Circle.exp (Φ p) = u (G p)) → H θ' - H θ = Φ (x, t') - Φ (x, t) := by
  set r : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * (t' - t) + t with hr
  have hrc : Continuous r := by fun_prop
  have hr0 : r 0 = t := by simp [hr]
  have hr1 : r 1 = t' := by simp [hr]
  have hrm : ∀ s, r s ∈ uIcc t t' := fun s => by
    obtain ⟨h₀, h₁⟩ := (projIcc (0 : ℝ) 1 zero_le_one s).2
    rcases le_total t t' with h | h
    · rw [uIcc_of_le h]; constructor <;> simp only [hr] <;> nlinarith
    · rw [uIcc_of_ge h]; constructor <;> simp only [hr] <;> nlinarith
  obtain ⟨K, hK, hKφ⟩ := exists_continuous_exp_eq
    (φ := fun s => hc.toHomeomorph.symm ⟨G (x, r s), hmem _ (hrm s)⟩)
    (hc.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk (hG.comp (continuous_const.prodMk hrc)) _))
  have hKc : ∀ s, c (Circle.exp (K s)) = G (x, r s) := fun s => by
    rw [hKφ]
    exact congrArg Subtype.val
      (hc.toHomeomorph.apply_symm_apply ⟨G (x, r s), hmem _ (hrm s)⟩)
  have hshift : ∀ s, Circle.exp (K s + (θ - K 0)) = Circle.exp (K s) := fun s => by
    have h0 : Circle.exp θ = Circle.exp (K 0) := hc.injective (by rw [hθ, hKc, hr0])
    rw [Circle.exp_add, Circle.exp_sub, h0, div_self', mul_one]
  refine ⟨K 1 + (θ - K 0), by rw [hshift, hKc, hr1], fun u H Φ hH hΦ hΦu => ?_⟩
  have h := sub_eq_sub_of_exp_eq (P := fun s => H (K s + (θ - K 0)))
    (Q := fun s => Φ (x, r s)) (a := 0) (b := 1) isPreconnected_univ
    (hH.1.comp (hK.add continuous_const)).continuousOn
    (hΦ.comp (continuous_const.prodMk hrc)).continuousOn
    (fun s _ => by rw [hH.2, hshift, hKc, hΦu]) trivial trivial
  simp only [hr0, hr1, add_sub_cancel] at h
  linarith

end FloerTheory.TorsionNonvanishing

end
