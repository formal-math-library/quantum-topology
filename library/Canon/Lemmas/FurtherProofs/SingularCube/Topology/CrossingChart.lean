/-
Charts of space at the crossings of a projected link.
-/
import Canon.Lemmas.Diagram.SmoothingFrame
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ColumnChart
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SpanChart

/-!
# Charts of space at the crossings of a link

At a crossing of the vertical projection of a link there is a chart of space in which the link is
the standard picture of a crossing, continued by rays.

## Main definitions and results

* `FurtherProofs.SingularCube.IsCrossingChart`: a chart in which a link is the picture of a
  crossing.
* `FurtherProofs.SingularCube.exists_isCrossingChart`: there is one at every crossing, over any
  neighbourhood of it.
-/

open Set Filter Topology Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ}

/-- The map `φ` is a chart of space that carries the lines parallel to the first axis upwards onto
vertical lines, and in which the link `K` is the picture of a crossing, continued by rays. -/
structure IsCrossingChart
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop extends IsColumnChart φ where
  mem_iff : ∀ q, φ q ∈ K.carrier ↔ q ∈ longArcs

variable {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Near a crossing the signed area of the velocities of the two branches keeps its sign, and the
chart spanned by them stays near the crossing. -/
private theorem eventually_det (D : PlaneDiagram n) {x₀ x₁ : Fin n × ℝ}
    (hp : D x₀.1 x₀.2 = D x₁.1 x₁.2) (hne : ¬ SameParam x₀.1 x₁.1 x₀.2 x₁.2) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∃ r > (0 : ℝ), ∀ x y : ℝ, |x| < r → |y| < r →
      0 < σ * planeDet (deriv (D.branch x₀) x) (deriv (D.branch x₁) y) ∧
        dist (D.branch x₀ x + D.branch x₁ y - D x₀.1 x₀.2) (D x₀.1 x₀.2) < ρ := by
  have hc0 := D.contDiff_branch x₀
  have hc1 := D.contDiff_branch x₁
  have hdet0 : planeDet (deriv (D.branch x₀) 0) (deriv (D.branch x₁) 0) ≠ 0 := by
    rw [D.deriv_branch, D.deriv_branch, add_zero, add_zero]
    exact D.planeDet_deriv_ne_zero hp hne
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      0 < σ * planeDet (deriv (D.branch x₀) 0) (deriv (D.branch x₁) 0) := by
    rcases hdet0.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hcd : Continuous fun z : ℝ × ℝ =>
      σ * planeDet (deriv (D.branch x₀) z.1) (deriv (D.branch x₁) z.2) := by
    have h0 := (hc0.continuous_deriv (by simp)).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have h1 := (hc1.continuous_deriv (by simp)).comp (continuous_snd (X := ℝ) (Y := ℝ))
    simp only [planeDet]
    fun_prop
  have hcp : Continuous fun z : ℝ × ℝ =>
      D.branch x₀ z.1 + D.branch x₁ z.2 - D x₀.1 x₀.2 :=
    ((hc0.continuous.comp continuous_fst).add (hc1.continuous.comp continuous_snd)).sub
      continuous_const
  have h1 := (hcd.tendsto (0, 0)).eventually_const_lt hσ0
  have h2 := (hcp.tendsto' (0, 0) (D x₀.1 x₀.2) (by
    rw [D.branch_zero, D.branch_zero, ← hp, add_sub_cancel_right])).eventually
    (Metric.ball_mem_nhds _ hρ)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨σ, hσ, r, hr, fun x y hx hy => h (y := (x, y)) ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  exact max_lt hx hy

/-- The chart at a crossing, for the upper branch first. -/
private theorem exists_isCrossingChart_aux (hK : D.IsProjectionOf K) {x₀ x₁ : Fin n × ℝ}
    (hp : D x₀.1 x₀.2 = D x₁.1 x₁.2) (hne : ¬ SameParam x₀.1 x₁.1 x₀.2 x₁.2)
    (hover : K x₁.1 x₁.2 2 < K x₀.1 x₀.2 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ, IsCrossingChart K φ ∧ vertProj (φ 0) = D x₀.1 x₀.2 ∧
      ∀ q, dist (vertProj (φ q)) (D x₀.1 x₀.2) < ρ := by
  obtain ⟨ε₀, hε₀, hchart, -, hsep⟩ := D.exists_chart_sep hp hne
  obtain ⟨σ, hσ, r, hr, hdet⟩ := eventually_det D hp hne hρ
  obtain ⟨ε, hε, hεr, hε3, hsep⟩ := hsep (r / 2) (half_pos hr)
  have hσ1 : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg σ) one_pos.le, sq_abs, hσ, one_pow]
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hat : ∀ u, |ε * Real.arctan u| < 2 * ε := fun u => by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    refine mul_lt_mul_of_pos_right (abs_lt.2 ⟨?_, ?_⟩) hε
    · linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two u, Real.pi_le_four]
  have hat' : ∀ u, |σ * (ε * Real.arctan u)| < 2 * ε := fun u => by
    rw [abs_mul, hσ1, one_mul]
    exact hat u
  let F : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => K x₀.1 (x₀.2 + ε * Real.arctan u)
  let G : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => K x₁.1 (x₁.2 + σ * (ε * Real.arctan u))
  have hFp : ∀ u, vertProj (F u) = D.branch x₀ (ε * Real.arctan u) := fun u => (hK.1 _ _).symm
  have hGp : ∀ u, vertProj (G u) = D.branch x₁ (σ * (ε * Real.arctan u)) :=
    fun u => (hK.1 _ _).symm
  have hF : ContDiff ℝ ∞ F :=
    (K.contDiff x₀.1).comp (contDiff_const.add (contDiff_const.mul Real.contDiff_arctan))
  have hG : ContDiff ℝ ∞ G := (K.contDiff x₁.1).comp
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul Real.contDiff_arctan)))
  have hFd : ∀ u, vertProj (deriv F u) =
      (ε * (1 / (1 + u ^ 2))) • deriv (D.branch x₀) (ε * Real.arctan u) := fun u => by
    rw [← deriv_vertProj_comp (hF.differentiable (by simp) u), funext hFp]
    exact (((D.contDiff_branch x₀).differentiable (by simp) _).hasDerivAt.scomp u
      ((Real.hasDerivAt_arctan u).const_mul ε)).deriv
  have hGd : ∀ u, vertProj (deriv G u) =
      (σ * (ε * (1 / (1 + u ^ 2)))) • deriv (D.branch x₁) (σ * (ε * Real.arctan u)) := fun u => by
    rw [← deriv_vertProj_comp (hG.differentiable (by simp) u), funext hGp]
    exact (((D.contDiff_branch x₁).differentiable (by simp) _).hasDerivAt.scomp u
      (((Real.hasDerivAt_arctan u).const_mul ε).const_mul σ)).deriv
  have hdetFG : ∀ u w, 0 < planeDet (vertProj (deriv F u)) (vertProj (deriv G w)) := by
    intro u w
    have h := (hdet (ε * Real.arctan u) (σ * (ε * Real.arctan w)) ((hat u).trans_le (by linarith))
      ((hat' w).trans_le (by linarith))).1
    have h2 : 0 < (ε * (1 / (1 + u ^ 2))) * (ε * (1 / (1 + w ^ 2))) := by positivity
    rw [hFd, hGd]
    refine (mul_pos h2 h).trans_eq ?_
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  have hinj : ∀ u w u' w', vertProj (F u) + vertProj (G w) = vertProj (F u') + vertProj (G w') →
      u = u' ∧ w = w' := by
    intro u w u' w' h
    rw [hFp, hGp, hFp, hGp] at h
    obtain ⟨h1, h2⟩ := hchart _ _ _ _ ((hat u).le.trans (by linarith))
      ((hat' w).le.trans (by linarith)) ((hat u').le.trans (by linarith))
      ((hat' w').le.trans (by linarith)) h
    exact ⟨Real.arctan_injective (mul_left_cancel₀ hε.ne' h1),
      Real.arctan_injective (mul_left_cancel₀ hε.ne' (mul_left_cancel₀ hσ0 h2))⟩
  have hF0 : F 0 = K x₀.1 x₀.2 := by simp [F]
  have hG0 : G 0 = K x₁.1 x₁.2 := by simp [G]
  have hh := pictureHeight_pos 0
  obtain ⟨a, ha, hFG⟩ : ∃ a > (0 : ℝ), F 0 - G 0 =
      (2 * a * pictureHeight 0) • EuclideanSpace.single 2 1 := by
    refine ⟨(F 0 2 - G 0 2) / (2 * pictureHeight 0), div_pos (by rw [hF0, hG0]; linarith)
      (by linarith), eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩
    · rw [← vertProjL_apply, ← vertProjL_apply, map_sub, vertProjL_apply, vertProjL_apply, hF0, hG0,
        ← hK.1, ← hK.1, hp, sub_self]
      ext k
      fin_cases k <;> simp [vertProjL_apply, vertProj]
    · simp
      field_simp
  have hv : ∀ q : EuclideanSpace ℝ (Fin 3), vertProj (spanChart F G a q) =
      D.branch x₀ (ε * Real.arctan ((q 1 + q 2) / 2)) +
        D.branch x₁ (σ * (ε * Real.arctan ((q 2 - q 1) / 2))) - D x₀.1 x₀.2 := fun q => by
    rw [vertProj_spanChart, hFp, hGp, hF0, hG0, ← hK.1, ← hK.1, ← hp]
    module
  refine ⟨spanChart F G a, ⟨⟨isOrientedBall_spanChart hF hG ha hdetFG hinj,
    injective_spanChart ha.ne' hinj, a, ha, spanChart_add⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩,
    ?_, fun q => ?_⟩
  · obtain ⟨k, s, hks⟩ := mem_iUnion.1 hq
    have h1 : D k s = _ := (hK.1 k s).trans ((congrArg vertProj hks).trans (hv q))
    rcases hsep k s _ _ ((hat _).le.trans (by linarith)) ((hat' _).le.trans (by linarith)) h1 with
      ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : q 1 = q 2 := by
        have := Real.arctan_eq_zero_iff.1
          ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hσ0)).resolve_left hε.ne')
        linarith
      have h5 : K k s = F (q 2) := by
        rw [PlaneDiagram.link_apply_eq_of_sameParam K h3, h4, add_self_div_two]
      rw [hks, spanChart_upper hFG h4, add_eq_left, smul_eq_zero] at h5
      refine (mem_longArcs_iff q).2 (Or.inl ⟨h4, ?_⟩)
      have := (mul_eq_zero.1 (h5.resolve_right (by simp))).resolve_left ha.ne'
      linarith
    · have h4 : q 1 = -q 2 := by
        have := Real.arctan_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left hε.ne')
        linarith
      have h5 : K k s = G (q 2) := by
        rw [PlaneDiagram.link_apply_eq_of_sameParam K h3, h4, sub_neg_eq_add, add_self_div_two]
      rw [hks, spanChart_lower hFG h4, add_eq_left, smul_eq_zero] at h5
      refine (mem_longArcs_iff q).2 (Or.inr ⟨h4, ?_⟩)
      have := (mul_eq_zero.1 (h5.resolve_right (by simp))).resolve_left ha.ne'
      linarith
  · rcases (mem_longArcs_iff q).1 hq with ⟨h1, h0⟩ | ⟨h1, h0⟩
    · rw [spanChart_upper hFG h1, h0, sub_self, mul_zero, zero_smul, add_zero]
      exact mem_iUnion.2 ⟨_, mem_range_self _⟩
    · rw [spanChart_lower hFG h1, h0, neg_add_cancel, mul_zero, zero_smul, add_zero]
      exact mem_iUnion.2 ⟨_, mem_range_self _⟩
  · rw [hv]
    simp [D.branch_zero, hp]
  · rw [hv]
    exact (hdet _ _ ((hat _).trans_le (by linarith)) ((hat' _).trans_le (by linarith))).2

/-- **Charts at the crossings.**  At a crossing of the vertical projection of a link there is a
chart of space in which the link is the picture of a crossing, over any neighbourhood of the
crossing. -/
theorem exists_isCrossingChart (hK : D.IsProjectionOf K) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.crossings) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ, IsCrossingChart K φ ∧ vertProj (φ 0) = x ∧ ∀ q, dist (vertProj (φ q)) x < ρ := by
  obtain ⟨i, j, s, t, rfl, ht, hne⟩ := hx
  by_cases ho : D.IsOver i s
  · exact exists_isCrossingChart_aux hK (x₀ := (i, s)) (x₁ := (j, t)) ht.symm hne
      ((hK.2 i j s t ht.symm hne).1 ho) hρ
  · have hne' : ¬ SameParam j i t s := fun h => hne h.symm
    have ho' : D.IsOver j t := by
      by_contra h
      exact ho ((D.isOver_xor ht.symm hne).2 h)
    have h := exists_isCrossingChart_aux hK (x₀ := (j, t)) (x₁ := (i, s)) ht hne'
      ((hK.2 j i t s ht hne').1 ho') hρ
    dsimp only at h
    rwa [ht] at h

end FurtherProofs.SingularCube
