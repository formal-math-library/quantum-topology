/-
Parameters beside the corners of a member: where the Chern pairing reads the domain.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.LabelClassParity
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCrossing
import Canon.Lemmas.FloerAnalysis.SURG.TriangleWindows
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Parameters beside the corners of a member

In coordinates of positive Jacobian the crossing of two curves has the sign of the determinant of
their velocities.  In a pointed triple the crossings are isolated, so parameters close enough to
the corners of a member straddle them on clean arcs, the inner ones towards the other corner, and
the third family reaches its corner with the sign with which the first leaves its own.

## Main results

* `FloerTheory.NegativeDefinite.exists_im_velocity_mul_eq`: the sign in coordinates.
* `FloerTheory.NegativeDefinite.exists_straddles`: the parameters.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The sign of a crossing in coordinates**: a positive multiple of the determinant. -/
theorem exists_im_velocity_mul_eq {G : ℝ × ℝ → S} {p : ℝ × ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p)
    (hpos : 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ))))
    {e f : Circle → S} (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ))
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => f (Circle.exp θ)) {s t : ℝ}
    {q q' : ℝ → ℝ × ℝ} {v v' : ℝ × ℝ} (hq : HasDerivAt q v s) (hq' : HasDerivAt q' v' t)
    (hqs : q s = p) (hq't : q' t = p)
    (hes : (fun θ => e (Circle.exp θ)) =ᶠ[𝓝 s] G ∘ q)
    (hft : (fun θ => f (Circle.exp θ)) =ᶠ[𝓝 t] G ∘ q') :
    ∃ J > 0, (conj (velocity e (Circle.exp s)) * velocity f (Circle.exp t)).im =
      (v.1 * v'.2 - v.2 * v'.1) * J := by
  refine ⟨_, hpos, ?_⟩
  rw [Surgery.im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp he,
    ← RegionIndex.curveVelocity_comp_exp hf,
    Surgery.curveVelocity_comp (hqs ▸ hG) hq hes, Surgery.curveVelocity_comp (hq't ▸ hG) hq' hft,
    hqs, hq't]
  exact Isotopy.signedArea_map _ v v'

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Near a parameter with only finitely many bad points, small intervals about it are clean. -/
theorem eventually_uIcc_clean {e : Circle → S} {B : Set S} (hB : {u | e u ∈ B}.Finite)
    (α ν : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ uIcc (α - δ * ν) (α + δ * ν), t ≠ α →
      e (Circle.exp t) ∉ B := by
  obtain ⟨r, hr, hclean⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (Surgery.eventually_exp_notMem hB α))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (show (0 : ℝ) < r / (|ν| + 1) by positivity))] with δ (hδ : 0 < δ) (hδr : δ < r / (|ν| + 1))
    t ht htα
  refine hclean ?_ htα
  rw [lt_div_iff₀ (by positivity)] at hδr
  have h1 : |t - α| ≤ δ * |ν| := by
    rcases le_total 0 ν with hν | hν
    · rw [uIcc_of_le (by nlinarith)] at ht
      rw [abs_of_nonneg hν, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [uIcc_of_ge (by nlinarith)] at ht
      rw [abs_of_nonpos hν, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  rw [Real.dist_eq]
  linarith

variable {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

/-- **Parameters beside the corners.**  Close enough to the corners the parameters straddle them on
clean arcs, with the signs equal when they are for the other corners. -/
theorem exists_straddles (h : IsPointedTriple a b c z) (i : Fin d → Fin d)
    {α β φ φ' γ γ' : Fin d → ℝ}
    (hxb : ∀ k, a (i k) (Circle.exp (α k)) = b k (Circle.exp (φ k)))
    (hvb : ∀ k, a (i k) (Circle.exp (β k)) = c k (Circle.exp (γ k)))
    (hyb : ∀ k, c k (Circle.exp (γ' k)) = b k (Circle.exp (φ' k)))
    (hcb : ∀ k, ∀ t ∈ uIcc (γ k) (γ' k), t ≠ γ' k → c k (Circle.exp t) ∉ circleSet b)
    (hsign : ∀ k, 0 < (γ k - γ' k) * (conj (velocity (c k) (Circle.exp (γ' k))) *
        velocity (b k) (Circle.exp (φ' k))).im ↔
      0 < (β k - α k) * (conj (velocity (a (i k)) (Circle.exp (α k))) *
        velocity (b k) (Circle.exp (φ k))).im) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w u₀ u₁ w₀ w₁ : Fin d → ℝ,
      (∀ k, w k = γ' k + δ * (γ k - γ' k)) → (∀ k, u₀ k = α k - δ * (β k - α k)) →
      (∀ k, u₁ k = α k + δ * (β k - α k)) → (∀ k, w₀ k = β k - δ * (β k - α k)) →
      (∀ k, w₁ k = β k + δ * (β k - α k)) → ∀ k,
        (∀ t ∈ uIcc (γ k) (w k), c k (Circle.exp t) ∉ circleSet b) ∧
        (∀ t ∈ uIcc (w k) (γ' k), c k (Circle.exp t) ∉ circleSet a) ∧
        (∀ t ∈ uIcc (w k) (γ' k), t ≠ γ' k → c k (Circle.exp t) ∉ circleSet b) ∧
        (u₀ k - α k) * (u₁ k - α k) < 0 ∧ (w₀ k - β k) * (w₁ k - β k) < 0 ∧
        (∀ t ∈ uIcc (u₀ k) (u₁ k), t ≠ α k →
          a (i k) (Circle.exp t) ∉ circleSet b ∪ circleSet c) ∧
        (∀ t ∈ uIcc (w₀ k) (w₁ k), t ≠ β k →
          a (i k) (Circle.exp t) ∉ circleSet b ∪ circleSet c) ∧
        (0 < (w k - γ' k) * (conj (velocity (c k) (Circle.exp (γ' k))) *
            velocity (b k) (Circle.exp (φ' k))).im ↔
          0 < (u₁ k - α k) * (conj (velocity (a (i k)) (Circle.exp (α k))) *
            velocity (b k) (Circle.exp (φ k))).im) := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hcross : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun hg i j s t e h0 => hg i j s t e (by simp [crossingSign, h0])
  have hthree : ∀ p, p ∈ circleSet a → p ∈ circleSet b → p ∉ circleSet c := fun p h₁ h₂ h₃ =>
    (eq_empty_iff_forall_notMem.1 h.2.2.2.2.2.2.2) p ⟨⟨h₁, h₂⟩, h₃⟩
  have hmem : ∀ {e : Fin d → Circle → S} (k : Fin d) (t : Circle),
      e k t ∈ circleSet e := fun k t => mem_iUnion.2 ⟨k, mem_range_self t⟩
  have hfin : ∀ k, {u | a (i k) u ∈ circleSet b ∪ circleSet c}.Finite := fun k =>
    ((((finite_curves_inter ha hb (hcross h.2.2.2.2.1)).union
      (finite_curves_inter ha hc (hcross h.2.2.2.2.2.1))).subset (fun p hp =>
        (hp.2.imp (And.intro hp.1) (And.intro hp.1))) :
      (circleSet a ∩ (circleSet b ∪ circleSet c)).Finite).preimage
      (ha.injective (i k)).injOn).subset fun u hu => ⟨hmem _ _, hu⟩
  have hβα : ∀ k, β k - α k ≠ 0 := fun k e => by
    rw [sub_eq_zero] at e
    refine hthree (a (i k) (Circle.exp (α k))) (hmem _ _) ?_ ?_
    · rw [hxb k]
      exact hmem _ _
    · rw [← e, hvb k]
      exact hmem _ _
  have hγ : ∀ k, c k (Circle.exp (γ' k)) ∉ circleSet a := fun k hm =>
    hthree _ hm (by rw [hyb k]; exact hmem _ _) (hmem _ _)
  have hca : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ uIcc (γ' k + δ * (γ k - γ' k)) (γ' k),
      c k (Circle.exp t) ∉ circleSet a := fun k => by
    have hcl : IsClosed (circleSet a) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (((hc.continuous k).comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds (hγ k)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show (0 : ℝ) < r / (|γ k - γ' k| + 1) by positivity))] with δ (hδ : 0 < δ)
      (hδr : δ < r / (|γ k - γ' k| + 1)) t ht
    refine hball (Metric.mem_ball.2 ?_)
    rw [lt_div_iff₀ (by positivity)] at hδr
    have h1 := abs_sub_right_of_mem_uIcc ht
    rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hδ] at h1
    rw [Real.dist_eq, abs_sub_comm]
    linarith
  filter_upwards [eventually_all.2 fun k => eventually_uIcc_clean (hfin k) (α k) (β k - α k),
    eventually_all.2 fun k => eventually_uIcc_clean (hfin k) (β k) (β k - α k),
    eventually_all.2 hca, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with δ hα hβ hγa (hδ : 0 < δ) (hδ1 : δ < 1) w u₀ u₁ w₀ w₁ hw hu₀ hu₁ hw₀ hw₁ k
  have hwI : w k ∈ uIcc (γ k) (γ' k) := by
    rw [← segment_eq_uIcc, hw]
    exact ⟨δ, 1 - δ, hδ.le, by linarith, by ring, by simp only [smul_eq_mul]; ring⟩
  refine ⟨fun t ht hm => ?_, fun t ht => hγa k t (hw k ▸ ht),
    fun t ht htγ => hcb k t (uIcc_subset_uIcc hwI right_mem_uIcc ht) htγ, ?_, ?_,
    fun t ht htα => hα k t (by rwa [← hu₀, ← hu₁]) htα,
    fun t ht htβ => hβ k t (by rwa [← hw₀, ← hw₁]) htβ, ?_⟩
  · refine hcb k t (uIcc_subset_uIcc left_mem_uIcc hwI ht) (fun e => ?_) hm
    have hne : γ k ≠ γ' k := fun e' => hγ k (by rw [← e', ← hvb k]; exact hmem _ _)
    rw [hw] at ht
    subst e
    have h1 := abs_sub_left_of_mem_uIcc ht
    rw [show γ' k + δ * (γ k - γ' k) - γ k = (1 - δ) * (γ' k - γ k) by ring, abs_mul,
      abs_of_pos (sub_pos.2 hδ1)] at h1
    nlinarith [abs_pos.2 (sub_ne_zero.2 hne.symm)]
  · rw [hu₀, hu₁]
    nlinarith [mul_pos (mul_pos hδ hδ) (mul_self_pos.2 (hβα k))]
  · rw [hw₀, hw₁]
    nlinarith [mul_pos (mul_pos hδ hδ) (mul_self_pos.2 (hβα k))]
  · rw [hw, hu₁, add_sub_cancel_left, add_sub_cancel_left, mul_assoc, mul_assoc,
      mul_pos_iff_of_pos_left hδ, mul_pos_iff_of_pos_left hδ]
    exact hsign k

end FloerTheory.NegativeDefinite

end
