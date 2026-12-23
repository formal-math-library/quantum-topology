import Canon.Lemmas.Diagram.SurfaceDoublePoints
import Canon.Lemmas.Knot.SingularLink

/-!
# Singular links and transversal double points on manifolds

A singular link is usually introduced without any list of its double points: it is an immersion of
circles all of whose multiple points are transversal double points.  For curves in the interior of
any Hausdorff smooth manifold, among them `ℝ³` and the 3-sphere, this is the same as to be the
components of a `Knot.SingularLink`: by compactness the double points are finite in number.

## Main results

* `Knot.SingularLink.exists_iff_forall_doublePoint`: the equivalence.
* `Knot.SingularLink.ncard_doublePoints`: the number of double points is the one named in the type.
-/

open scoped Manifold ContDiff

namespace Knot.SingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-- **The number of double points** of a singular link, the points of the manifold that are the
image of two different points of the circles, is `k`. -/
theorem ncard_doublePoints (K : SingularLink I M n k) :
    {x | ∃ p q : Fin n × ℝ, K.toFun p.1 p.2 = x ∧ K.toFun q.1 q.2 = x ∧ ¬ SameParam p q}.ncard =
      k := by
  obtain ⟨br, hbr⟩ := K.exists_marking
  let S : MarkedSingularLink I M n k := ⟨K, br, hbr⟩
  have h : {x | ∃ p q : Fin n × ℝ, S p.1 p.2 = x ∧ S q.1 q.2 = x ∧ ¬ SameParam p q} =
      Set.range fun j => S (S.branch j true).1 (S.branch j true).2 := by
    ext x
    constructor
    · rintro ⟨p, q, rfl, h, hne⟩
      obtain ⟨j, b, hp, -⟩ := S.exists_branch_of_eq h.symm hne
      refine ⟨j, ?_⟩
      rw [S.apply_eq_of_sameParam hp]
      exact S.apply_branch_eq_iff.2 rfl
    · rintro ⟨j, rfl⟩
      exact ⟨S.branch j true, S.branch j false, rfl, (S.apply_branch j).symm,
        S.not_sameParam_branch j⟩
  have hinj : Function.Injective fun j => S (S.branch j true).1 (S.branch j true).2 :=
    fun j j' h => S.apply_branch_eq_iff.1 h
  refine (congrArg Set.ncard h).trans ?_
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Singular links are the immersions of circles with only transversal double points.**  Curves
`γ i` in a Hausdorff smooth manifold are the components of a singular link, for some number of
double points, exactly when they are smooth, of period `2π`, with nowhere vanishing differential, in
the interior of the manifold, and whenever two different points of the circles have the same image,
their velocities are linearly independent and no third point has this image. -/
theorem exists_iff_forall_doublePoint [IsManifold I ∞ M] [T2Space M] (γ : Fin n → ℝ → M) :
    (∃ (k : ℕ) (K : SingularLink I M n k), K.toFun = γ) ↔
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) ∧ (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
        (∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0) ∧ (∀ i t, I.IsInteriorPoint (γ i t)) ∧
        ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 → ¬ SameParam p q →
          LinearIndependent ℝ ![velocity I (γ p.1) p.2, velocity I (γ q.1) q.2] ∧
            ∀ r : Fin n × ℝ, γ r.1 r.2 = γ p.1 p.2 → SameParam r p ∨ SameParam r q := by
  classical
  constructor
  · rintro ⟨k, K, rfl⟩
    obtain ⟨br, hbr⟩ := K.exists_marking
    let S : MarkedSingularLink I M n k := ⟨K, br, hbr⟩
    refine ⟨K.contMDiff, S.periodic, K.mfderiv_ne_zero, K.isInteriorPoint, fun p q h hne =>
      ⟨S.linearIndependent_velocity_of_eq h hne, fun r hr => ?_⟩⟩
    rcases S.sameParam_or_of_eq hr (hr.trans h) with h1 | h1 | h1
    exacts [.inl h1, .inr h1, absurd h1 hne]
  · rintro ⟨hγ, hper, hd, hint, hdp⟩
    have hsame : ∀ {p q : Fin n × ℝ}, SameParam p q → γ p.1 p.2 = γ q.1 q.2 := by
      rintro ⟨i, s⟩ ⟨j, t⟩ ⟨rfl, m, hm⟩
      rw [show s = t + m * (2 * Real.pi) by linarith]
      exact (hper i).int_mul m t
    -- the double points are finite in number
    let P : Set M := {x | ∃ i j s t, γ i s = x ∧ γ j t = x ∧
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))}
    have hfin : P.Finite :=
      Diagram.finite_doublePoints_of_contMDiff Real.two_pi_pos (fun i => (hγ i).of_le (by simp))
        hper hd fun i j s t h hne => (hdp (i, s) (j, t) h hne).1
    -- two preimages of each double point
    have hex : ∀ x : P, ∃ c : Bool → Fin n × ℝ, (∀ b, γ (c b).1 (c b).2 = x) ∧
        ¬ SameParam (c true) (c false) := by
      rintro ⟨x, i, j, s, t, hs, ht, hne⟩
      exact ⟨fun b => bif b then (i, s) else (j, t), Bool.forall_bool.2 ⟨ht, hs⟩, hne⟩
    choose c hc hne using hex
    have := hfin.fintype
    let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
    refine ⟨Fintype.card P, ⟨γ, hγ, hd, hint, fun j => c (e j), fun p q => ⟨fun h => ?_, ?_⟩,
      fun j b j' b' h => ?_, fun j => (hdp _ _ ((hc _ _).trans (hc _ _).symm) (hne _)).1⟩, rfl⟩
    · by_cases hpq : SameParam p q
      · exact .inl hpq
      obtain ⟨j, hj⟩ := e.surjective ⟨γ p.1 p.2, p.1, q.1, p.2, q.2, rfl, h.symm, hpq⟩
      have hj' : γ p.1 p.2 = γ (c (e j) true).1 (c (e j) true).2 :=
        (congrArg Subtype.val hj).symm.trans (hc _ _).symm
      have h3 := (hdp _ _ ((hc (e j) true).trans (hc (e j) false).symm) (hne _)).2
      rcases h3 p hj' with hp | hp <;> rcases h3 q (h.symm.trans hj') with hq | hq
      exacts [absurd (hp.trans hq.symm) hpq, .inr ⟨j, true, hp, hq⟩, .inr ⟨j, false, hp, hq⟩,
        absurd (hp.trans hq.symm) hpq]
    · rintro (h | ⟨j, b, h1, h2⟩)
      exacts [hsame h, (hsame h1).trans ((hc _ _).trans ((hc _ _).symm.trans (hsame h2).symm))]
    · obtain rfl : j = j' :=
        e.injective (Subtype.ext ((hc _ b).symm.trans ((hsame h).trans (hc _ b'))))
      refine ⟨rfl, ?_⟩
      cases b <;> cases b'
      exacts [rfl, absurd h.symm (hne _), absurd h (hne _), rfl]

end Knot.SingularLink
