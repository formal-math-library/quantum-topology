import Canon.Lemmas.Diagram.PlaneArcCrossings
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.Crossings
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Skein.MarkedReidemeister.LayeredMove

/-!
# The signs of the vertices of a second move

In a second move two disjoint arcs in a disc become arcs which meet in two points.  Read in the
disc, the two vertices have opposite signs: the pairs of velocities of the two arcs are oriented
differently.

## Main results

* `Published2.Links.MarkedDiagram.planeDet_pos_iff_not`
-/

open Set Function Filter
open scoped Real Manifold ContDiff Topology

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc)
open Diagram (planeDet planeToComplex)
open ComplexCurve (cross endValue)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n m : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D D' : Diagram.MarkedDiagram J F n}
  {comp : Fin m → Fin n} {lo hi : Fin m → ℝ}

/-- A map that is smooth near a compact interval agrees near it with a smooth map. -/
private theorem exists_contDiff_eventuallyEq {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ g ∧ ∀ x ∈ Icc a b, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (U := interior {y | ContDiffAt ℝ ∞ f y}) isCompact_Icc isOpen_interior
    fun x hx => mem_interior_iff_mem_nhds.2 (hf x hx)
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · exact hχ.contDiffAt.smul (interior_subset (hCU hx))
    · exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq
        ((hC.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => by simp [hχ0 y hy])
  · exact (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [hy]

/-- The value at the ends of two arcs in a disc which determines the sum of their signs. -/
noncomputable def endDifference (D : Diagram.MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (comp : Fin m → Fin n)
    (lo hi : Fin m → ℝ) (κ μ : Fin m) : ℂ :=
  let z : Fin m → ℝ → ℂ := fun κ u => planeToComplex (e (D (comp κ) u))
  endValue 0 (z κ (hi κ)) (z μ (lo μ)) (z μ (hi μ)) -
    endValue 0 (z κ (lo κ)) (z μ (lo μ)) (z μ (hi μ))

/-- The sum of the signs of the vertices of two arcs in a disc which run in the open disc except for
their ends is determined by the ends. -/
theorem two_pi_mul_I_mul_sum_sign (he : IsDiscChart J e) (hN : IsNeat D e comp lo hi)
    (hlt : ∀ κ, lo κ < hi κ) (hsrc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), D (comp κ) u ∈ e.source)
    {κ μ : Fin m} (hκμ : ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      ¬ Diagram.SameParam (comp κ) (comp μ) u v)
    (hself : D.arcSelfMeet (comp μ) (lo μ) (hi μ) = ∅) {S : Finset (ℝ × ℝ)}
    (hS : D.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = S) :
    2 * π * Complex.I * ∑ p ∈ S, (Real.sign (planeDet (deriv (fun u => e (D (comp μ) u)) p.2)
      (deriv (fun u => e (D (comp κ) u)) p.1)) : ℂ) = endDifference D e comp lo hi κ μ := by
  -- the arcs in the chart, continued to the line
  have hext : ∀ κ, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ γ ∧
      ∀ u ∈ Icc (lo κ) (hi κ), γ =ᶠ[𝓝 u] fun u => e (D (comp κ) u) := fun κ =>
    exists_contDiff_eventuallyEq fun u hu => by
      filter_upwards [(D.contMDiff (comp κ)).continuous.continuousAt.eventually
        (e.open_source.mem_nhds (hsrc κ u hu))] with v hv using D.contDiffAt_chart he.1 _ hv
  choose γ hγ hγe using hext
  have hd : ∀ κ t,
      HasDerivAt (fun u => planeToComplex (γ κ u)) (planeToComplex (deriv (γ κ) t)) t :=
    fun κ t => planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((hγ κ).differentiable (by simp) t).hasDerivAt
  have hv : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), γ κ u = e (D (comp κ) u) := fun κ u hu =>
    (hγe κ u hu).self_of_nhds
  have hnorm : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ‖planeToComplex (γ κ u) - 0‖ ≤ 1 := fun κ u hu => by
    rw [sub_zero, Diagram.norm_planeToComplex, hv κ u hu]
    rcases eq_or_ne u (lo κ) with rfl | h1
    · exact (hN.norm_eq κ _ (by simp)).le
    rcases eq_or_ne u (hi κ) with rfl | h2
    · exact (hN.norm_eq κ _ (by simp)).le
    exact (hN.norm_lt κ u ⟨lt_of_le_of_ne hu.1 h1.symm, lt_of_le_of_ne hu.2 h2⟩).le
  have hend : ∀ κ, ∀ u ∈ ({lo κ, hi κ} : Set ℝ), ‖planeToComplex (γ κ u) - 0‖ = 1 :=
    fun κ u hu => by
      rw [sub_zero, Diagram.norm_planeToComplex, hv κ u (by
        rcases hu with rfl | rfl
        exacts [left_mem_Icc.2 (hlt κ).le, right_mem_Icc.2 (hlt κ).le]), hN.norm_eq κ u hu]
  have hmem : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Icc (lo κ) (hi κ) ∧ p.2 ∈ Icc (lo μ) (hi μ) ∧
      D (comp κ) p.1 = D (comp μ) p.2 := fun p => by
    rw [← Finset.mem_coe, ← hS]
    rfl
  have hinner : ∀ p ∈ S, p.1 ∈ Ioo (lo κ) (hi κ) ∧ p.2 ∈ Ioo (lo μ) (hi μ) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
    have hne := hκμ _ h1 _ h2
    have k1 : ∀ u ∈ ({lo κ, hi κ} : Set ℝ), p.1 ≠ u := fun u hu h =>
      hne (hN.sameParam κ _ (h ▸ hu) _ _ h3)
    have k2 : ∀ u ∈ ({lo μ, hi μ} : Set ℝ), p.2 ≠ u := fun u hu h =>
      hne (hN.sameParam μ _ (h ▸ hu) _ _ h3.symm).symm
    exact ⟨⟨lt_of_le_of_ne h1.1 (k1 _ (by simp)).symm, lt_of_le_of_ne h1.2 (k1 _ (by simp))⟩,
      ⟨lt_of_le_of_ne h2.1 (k2 _ (by simp)).symm, lt_of_le_of_ne h2.2 (k2 _ (by simp))⟩⟩
  have hinj : ∀ {κ u μ v}, u ∈ Icc (lo κ) (hi κ) → v ∈ Icc (lo μ) (hi μ) →
      planeToComplex (γ κ u) = planeToComplex (γ μ v) → D (comp κ) u = D (comp μ) v :=
    fun {κ u μ v} hu hv' h => e.injOn (hsrc κ u hu) (hsrc μ v hv') (by
      rw [← hv κ u hu, ← hv μ v hv']
      exact Diagram.planeToComplex_injective h)
  refine Eq.trans ?_ ((ComplexCurve.two_pi_mul_I_mul_sum_sign_cross (S := S) (c := 0) (r := 1)
    (hd κ) (hd μ) (planeToComplex.continuous.comp ((hγ μ).continuous_deriv (by simp))) (hlt κ).le
    (hlt μ).le (hnorm κ) (hnorm μ) (hend κ _ (by simp)) (hend κ _ (by simp)) (hend μ _ (by simp))
    (hend μ _ (by simp)) (fun u hu v hv h => ?_) (fun s hs t ht h => ?_) fun p hp => ?_).trans ?_)
  · refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨h1, h2, -⟩ := (hmem p).1 hp
    rw [Diagram.cross_planeToComplex, (hγe μ _ h2).deriv_eq, (hγe κ _ h1).deriv_eq]
  · exact Diagram.MarkedDiagram.eq_of_arcSelfMeet_eq_empty hself hu hv (hinj hu hv h)
  · exact (hmem _).2 ⟨hs, ht, hinj hs ht h⟩
  · obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
    refine ⟨(hinner p hp).1, (hinner p hp).2, ?_, ?_⟩
    · rw [hv κ _ h1, hv μ _ h2, h3]
    · rw [Diagram.cross_planeToComplex, (hγe μ _ h2).deriv_eq, (hγe κ _ h1).deriv_eq]
      exact planeDet_deriv_ne_zero he h3.symm (fun h => hκμ _ h1 _ h2 h.symm) (hsrc μ _ h2)
  · rw [hv κ _ (right_mem_Icc.2 (hlt κ).le), hv κ _ (left_mem_Icc.2 (hlt κ).le),
      hv μ _ (right_mem_Icc.2 (hlt μ).le), hv μ _ (left_mem_Icc.2 (hlt μ).le)]
    rfl

/-- The ends of the arcs of a change in a disc are the same in both diagrams. -/
theorem IsDiscChange.apply_end_eq (h : IsDiscChange D D' e comp lo hi) {κ : Fin m} {u : ℝ}
    (hu : u ∈ ({lo κ, hi κ} : Set ℝ)) : D' (comp κ) u = D (comp κ) u := by
  have hmem : u ∈ Icc (lo κ) (hi κ) := by
    rcases hu with rfl | rfl
    exacts [left_mem_Icc.2 (h.lo_lt_hi κ).le, right_mem_Icc.2 (h.lo_lt_hi κ).le]
  refine (h.eq_off _ _ fun μ hμ => ?_).1
  by_cases hκμ : κ = μ
  · subst hκμ
    rcases hu with rfl | rfl
    exacts [Diagram.PlaneDiagram.not_inArc_left (h.hi_lt κ) hμ,
      Diagram.PlaneDiagram.not_inArc_right (h.hi_lt κ) hμ]
  · exact h.not_onArc κ μ hκμ _ _ (Diagram.PlaneDiagram.onArc_of_mem hmem) hμ.onArc

/-- **The two vertices of a second move have opposite signs.** If two arcs in a disc are disjoint in
one diagram and meet in two points in another diagram, which agrees with the first outside the open
arcs, then the pairs of velocities of the arcs at these two points are oriented differently. -/
theorem planeDet_pos_iff_not (h : IsDiscChange D D' e comp lo hi) (hN : IsNeat D e comp lo hi)
    (hN' : IsNeat D' e comp lo hi) {κ μ : Fin m} (hκμ : κ ≠ μ)
    (hself : D.arcSelfMeet (comp μ) (lo μ) (hi μ) = ∅)
    (hself' : D'.arcSelfMeet (comp μ) (lo μ) (hi μ) = ∅)
    (h0 : D.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = ∅) {p q : ℝ × ℝ} (hpq : p ≠ q)
    (h2 : D'.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) = {p, q}) :
    0 < planeDet (deriv (fun u => e (D' (comp κ) u)) p.1) (deriv (fun u => e (D' (comp μ) u)) p.2) ↔
      ¬ 0 < planeDet (deriv (fun u => e (D' (comp κ) u)) q.1)
        (deriv (fun u => e (D' (comp μ) u)) q.2) := by
  classical
  have hsame : ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      ¬ Diagram.SameParam (comp κ) (comp μ) u v := fun u hu v hv ⟨hc, k, hk⟩ =>
    h.not_onArc κ μ hκμ (comp κ) u (Diagram.PlaneDiagram.onArc_of_mem hu)
      ⟨hc, -k, by push_cast; rwa [show u + -k * (2 * π) = v by linarith]⟩
  have hsrc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), D (comp κ) u ∈ e.source := fun κ u hu =>
    ((mem_disc_iff_norm_le h.isDiscChart).1
      ((h.mem_disc_iff _ _).2 ⟨κ, Diagram.PlaneDiagram.onArc_of_mem hu⟩)).1
  have hsrc' : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), D' (comp κ) u ∈ e.source := fun κ u hu =>
    ((mem_disc_iff_norm_le h.isDiscChart).1
      ((h.mem_disc_iff' _ _).2 ⟨κ, Diagram.PlaneDiagram.onArc_of_mem hu⟩)).1
  -- the ends of the arcs are the same in both diagrams
  have hends : endDifference D' e comp lo hi κ μ = endDifference D e comp lo hi κ μ := by
    have hz : ∀ κ, D' (comp κ) (lo κ) = D (comp κ) (lo κ) ∧
        D' (comp κ) (hi κ) = D (comp κ) (hi κ) := fun κ =>
      ⟨h.apply_end_eq (by simp), h.apply_end_eq (by simp)⟩
    simp only [endDifference, (hz κ).1, (hz κ).2, (hz μ).1, (hz μ).2]
  have e1 := two_pi_mul_I_mul_sum_sign h.isDiscChart hN h.lo_lt_hi hsrc hsame hself (S := ∅)
    (by rw [h0, Finset.coe_empty])
  have e2 := two_pi_mul_I_mul_sum_sign h.isDiscChart hN' h.lo_lt_hi hsrc' hsame hself'
    (S := {p, q}) (by rw [h2, Finset.coe_pair])
  rw [hends, ← e1, Finset.sum_empty, mul_zero, Finset.sum_pair hpq, mul_eq_zero_iff_left
    (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero)] at e2
  have key : ∀ r ∈ ({p, q} : Set (ℝ × ℝ)), planeDet (deriv (fun u => e (D' (comp κ) u)) r.1)
      (deriv (fun u => e (D' (comp μ) u)) r.2) ≠ 0 := fun r hr => by
    rw [← h2] at hr
    exact planeDet_deriv_ne_zero h.isDiscChart hr.2.2 (hsame _ hr.1 _ hr.2.1) (hsrc' κ _ hr.1)
  have hp := key p (by simp)
  have hq := key q (by simp)
  rw [Diagram.planeDet_swap, Diagram.planeDet_swap _ (deriv (fun u => e (D' (comp μ) u)) q.2)] at e2
  generalize planeDet (deriv (fun u => e (D' (comp κ) u)) p.1)
    (deriv (fun u => e (D' (comp μ) u)) p.2) = x at *
  generalize planeDet (deriv (fun u => e (D' (comp κ) u)) q.1)
    (deriv (fun u => e (D' (comp μ) u)) q.2) = y at *
  have e3 : Real.sign (-x) + Real.sign (-y) = 0 := by exact_mod_cast e2
  rcases lt_or_gt_of_ne hp with hx | hx <;> rcases lt_or_gt_of_ne hq with hy | hy
  · rw [Real.sign_of_pos (neg_pos.2 hx), Real.sign_of_pos (neg_pos.2 hy)] at e3
    norm_num at e3
  · exact iff_of_false hx.not_gt (not_not.2 hy)
  · exact iff_of_true hx hy.not_gt
  · rw [Real.sign_of_neg (neg_lt_zero.2 hx), Real.sign_of_neg (neg_lt_zero.2 hy)] at e3
    norm_num at e3

end Published2.Links.MarkedDiagram
