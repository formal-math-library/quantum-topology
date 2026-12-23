/-
The two groups of components of a split link.
-/
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Menasco.SplitColourings
import Canon.Lemmas.Knot.SplitUnionUnique
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.UnlinkBalls

/-!
# The sublinks of a split link

A split link is isotopic to a link in two separated half spaces, with a diagram in which the two
groups do not meet, and it is trivial when the sublinks of both groups are.

## Main results

* `FloerLinks.Detection.Reduction.exists_slab_diagram`: the position and the diagram.
* `FloerLinks.Detection.Reduction.isotopicB_trivialLink_of_slab`: trivial groups.
-/

open scoped Manifold
open Metric Set

namespace FloerLinks.Detection.Reduction

open Knot Diagram

variable {m : ℕ}

/-- A split link has a position in two half spaces and a diagram in which the groups do not
meet. -/
theorem exists_slab_diagram {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : L.IsSplitLink) :
    ∃ (L₂ L₃ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (D : PlaneDiagram m) (S : Set (Fin m))
      (c : ℝ),
      L.IsotopicB L₂ ∧ L₂.IsotopicB L₃ ∧ D.IsProjectionOf L₃ ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∀ i ∈ S, ∀ t, c + 1 < L₂ i t 0) ∧ (∀ i ∉ S, ∀ t, L₂ i t 0 < c - 1) ∧
          ∀ i ∈ S, ∀ j ∉ S, ∀ s t, D i s ≠ D j t := by
  obtain ⟨L₂, S, c, hL₂, hne, hne', hhigh, hlow⟩ := h.exists_isotopicB_slab
  obtain ⟨R, hR, hbound⟩ := L₂.exists_forall_norm_le
  -- directions so steep that the first coordinate moves by less than one
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 2 ≠ 0} ∩ {v | R * |v 0| < |v 2| / 2}
  have hU : IsOpen U :=
    (isOpen_ne_fun (RegularProjection.coord 2).continuous continuous_const).inter
      (isOpen_lt (continuous_const.mul (RegularProjection.coord 0).continuous.abs)
        ((RegularProjection.coord 2).continuous.abs.div_const 2))
  obtain ⟨v, ⟨hv0, hv⟩, r₁, r₂, r₃⟩ := (RegularProjection.dense_regular_directions
    (γ := fun i => L₂ i) fun i => (L₂.contDiff i).of_le (WithTop.coe_le_coe.2 le_top))
      |>.inter_open_nonempty U hU
      ⟨EuclideanSpace.single 2 1, by simp [U]⟩
  obtain ⟨L₃, hL₃, happ, q₁, q₂, q₃⟩ :=
    RegularProjection.exists_isotopic_shear_regular L₂ hv0 r₁ r₂ r₃
  refine ⟨L₂, L₃, PlaneDiagram.ofLink L₃ q₁ q₂ q₃, S, c, hL₂, hL₃,
    PlaneDiagram.isProjectionOf_ofLink L₃ q₁ q₂ q₃, hne, hne', hhigh, hlow,
    fun i hi j hj s t he => ?_⟩
  have hmove : ∀ k u, |vertProj (L₃ k u) 0 - L₂ k u 0| < 1 := by
    intro k u
    have hz : |L₂ k u 2| ≤ R :=
      le_trans (by simpa using PiLp.norm_apply_le (L₂ k u) 2) (hbound k u)
    have e : vertProj (L₃ k u) 0 - L₂ k u 0 = -(L₂ k u 2 * (v 0 / v 2)) := by
      rw [happ]
      simp [vertProj, RegularProjection.shear_apply]
    rw [e, abs_neg, abs_mul, abs_div, mul_div_assoc', div_lt_one (abs_pos.2 hv0)]
    have h1 := mul_le_mul_of_nonneg_right hz (abs_nonneg (v 0))
    have h2 : R * |v 0| < |v 2| / 2 := hv
    have h3 := abs_nonneg (v 2)
    linarith
  simp only [PlaneDiagram.ofLink_apply] at he
  obtain ⟨-, hs⟩ := abs_lt.1 (hmove j t)
  obtain ⟨ht, -⟩ := abs_lt.1 (hmove i s)
  rw [he] at ht
  linarith [hhigh i hi s, hlow j hj t]

/-- A bounded set beyond a plane lies in a ball beyond this plane. -/
theorem exists_closedBall_beyond (c R : ℝ) :
    ∃ (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R → c + 1 < x 0 → x ∈ closedBall p r) ∧
      ∀ x ∈ closedBall p r, c < x 0 := by
  set T : ℝ := 2 * |R| ^ 2 + |c| + |R| + 1 with hT
  refine ⟨EuclideanSpace.single 0 (c + T), T - 1 / 2, fun x hx h0 => ?_, fun x hx => ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have hR : R ≤ |R| := le_abs_self R
    have hsq : ‖x‖ ^ 2 ≤ |R| ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hx.trans hR) 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    have hx0 : |x 0| ≤ |R| := le_trans (by simpa using PiLp.norm_apply_le x 0) (hx.trans hR)
    obtain ⟨hx0', hx0''⟩ := abs_le.1 hx0
    have hc := neg_abs_le c
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by nlinarith [abs_nonneg R, abs_nonneg c])]
    simp [Fin.sum_univ_three]
    have h1 : (1 : ℝ) ≤ x 0 - c := by linarith
    have h2 : x 0 - c ≤ |R| + |c| := by linarith [le_abs_self c, neg_abs_le c]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans (by nlinarith [sq_nonneg R] :
      |R| + |c| ≤ T)) (by linarith : (0 : ℝ) ≤ x 0 - c - 1), sq_abs R, sq_nonneg (x 0),
      mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ x 0 - c)]
  · rw [mem_closedBall, dist_eq_norm] at hx
    have e : |x 0 - (c + T)| =
        ‖(x - EuclideanSpace.single 0 (c + T) : EuclideanSpace ℝ (Fin 3)) 0‖ := by simp
    have h := (abs_le.1 (e.trans_le ((PiLp.norm_apply_le _ 0).trans hx))).1
    linarith

/-- **A link in two half spaces with trivial groups is trivial.** -/
theorem isotopicB_trivialLink_of_slab {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} 
    {S : Set (Fin m)} {c : ℝ}
    (hhigh : ∀ i ∈ S, ∀ t, c + 1 < L i t 0) (hlow : ∀ i ∉ S, ∀ t, L i t 0 < c - 1) {a b : ℕ}
    (f : Fin a ↪ Fin m) (g : Fin b ↪ Fin m) (hf : Set.range f = S) (hg : Set.range g = Sᶜ)
    (htf : (L.sublink f).IsotopicB (trivialLink a))
    (htg : (L.sublink g).IsotopicB (trivialLink b)) : L.IsotopicB (trivialLink m) := by
  have hbij : Function.Bijective (Fin.addCases f g) := by
    constructor
    · intro x y h
      induction x using Fin.addCases <;> induction y using Fin.addCases <;>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
      · rw [f.injective h]
      · exact absurd (hf ▸ mem_range_self _) (h ▸ (hg ▸ mem_range_self _ : g _ ∈ Sᶜ))
      · exact absurd (hf ▸ mem_range_self _) (h.symm ▸ (hg ▸ mem_range_self _ : g _ ∈ Sᶜ))
      · rw [g.injective h]
    · intro k
      by_cases hk : k ∈ S
      · obtain ⟨i, rfl⟩ := hf.symm ▸ hk
        exact ⟨Fin.castAdd b i, by simp⟩
      · obtain ⟨i, rfl⟩ : k ∈ Set.range g := hg.symm ▸ hk
        exact ⟨Fin.natAdd a i, by simp⟩
  obtain rfl : a + b = m := by simpa using Fintype.card_of_bijective hbij
  let σ : Equiv.Perm (Fin (a + b)) := Equiv.ofBijective _ hbij
  obtain ⟨R, -, hR⟩ := L.exists_forall_norm_le
  obtain ⟨p, r, hp, hp'⟩ := exists_closedBall_beyond c R
  obtain ⟨q, s, hq, hq'⟩ := exists_closedBall_beyond (-c) R
  have hdisj : Disjoint (closedBall p r) (closedBall (-q) s) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := hp' x hx
    have h2 := hq' (-x) (by rwa [mem_closedBall, dist_eq_norm, neg_sub_left, norm_neg,
      add_comm, ← sub_neg_eq_add, ← dist_eq_norm, ← mem_closedBall])
    simp at h2
    linarith
  have hiso : (L.reindex σ).IsotopicB (unlink (a + b)) := by
    refine Link.isotopicB_of_groups_in_disjoint_balls (L₁ := unlink a) (L₂ := unlink b) hdisj
      ?_ ?_ ?_ ?_ (disjoint_closedBall_unlink a b)
      (Link.IsotopicB.of_eq (unlink_sublink_castAddEmb a b)) (unlink_castAdd_mem_closedBall a b)
      (unlink_sublink_natAddEmb_isotopic a b) (unlink_natAdd_mem_closedBall a b)
    · refine (Link.IsotopicB.of_eq (Link.ext fun i t => ?_)).trans
        (htf.trans (trivialLink_isotopic_unlink a))
      simp [σ]
    · intro i t
      rw [Link.reindex_apply]
      refine hp _ (hR _ t) (hhigh _ ?_ t)
      simp [σ, ← hf]
    · refine (Link.IsotopicB.of_eq (Link.ext fun i t => ?_)).trans
        (htg.trans (trivialLink_isotopic_unlink b))
      simp [σ]
    · intro i t
      rw [Link.reindex_apply, mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← norm_neg, neg_add,
        ← sub_eq_add_neg, ← dist_eq_norm]
      refine hq _ (by rw [norm_neg]; exact hR _ t) ?_
      have hk : g i ∈ Sᶜ := hg ▸ mem_range_self i
      have := hlow (g i) hk t
      simp [σ]
      linarith
  have h := hiso.reindex σ⁻¹
  rw [Link.reindex_reindex, mul_inv_cancel, Link.reindex_one] at h
  exact (h.trans (Link.isotopic_of_xyCircle _ (unlink (a + b)) (fun i => 3 * ((σ⁻¹ i : ℕ) : ℝ))
    (fun i => 3 * (i : ℝ)) (fun _ _ => rfl) fun _ _ => rfl)).trans (unlink_isotopic_trivialLink _)

end FloerLinks.Detection.Reduction
