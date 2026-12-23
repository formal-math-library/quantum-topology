/-
A link and the balls at its crossings do not separate the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing

/-!
# A link and the balls at its crossings do not separate the 3-sphere

## Main result

* `FurtherProofs.SingularCube.IsChartSystem.isPreconnected_compl`: the complement of a link and
  of the balls in its crossing charts is connected.
-/

open Diagram Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- An unbounded set of space comes close to the pole of the 3-sphere. -/
private theorem spherePole_mem_closure {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ¬ Bornology.IsBounded S) : Knot.spherePole ∈ closure (Knot.stereoInv '' S) := by
  by_contra h
  refine hS ((Knot.isOpenEmbedding_stereoInv.isInducing.isCompact_preimage'
    (isClosed_closure (s := Knot.stereoInv '' S)).isCompact ?_).isBounded.subset fun x hx =>
      subset_closure (mem_image_of_mem _ hx))
  rw [Knot.range_stereoInv_eq_compl_pole]
  exact fun w hw hz => h (mem_singleton_iff.1 hz ▸ hw)

variable {n N : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {ψ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Close to each point of space there is a point whose vertical line does not meet a link. -/
private theorem exists_line (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (y : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ ball y r, ∀ t : ℝ, x + t • EuclideanSpace.single 2 1 ∉ L.carrier := by
  have hL (i : Fin n) : ContDiff ℝ ∞ fun t => vertProj (L i t) :=
    vertProjL.contDiff.comp (L.contDiff i)
  have hcl (i : Fin n) : IsClosed (range fun t => vertProj (L i t)) :=
    (Function.Periodic.compact_of_continuous (fun t => congrArg vertProj (L.periodic i t))
      Real.two_pi_pos.ne' (hL i).continuous).isClosed
  have hlift : Continuous fun o : EuclideanSpace ℝ (Fin 2) =>
      (!₂[o 0, o 1, y 2] : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have hy : (!₂[vertProj y 0, vertProj y 1, y 2] : EuclideanSpace ℝ (Fin 3)) = y := by
    ext k
    fin_cases k <;> rfl
  obtain ⟨o, hor, ho⟩ := (dense_iInter_of_isOpen (fun i => (hcl i).isOpen_compl) fun i =>
    ((hL i).of_le (by simp)).dense_compl_range_of_finrank_lt_finrank (by simp)).inter_open_nonempty
      _ (isOpen_ball.preimage hlift) ⟨vertProj y, by
        rw [mem_preimage, hy]
        exact mem_ball_self hr⟩
  refine ⟨_, hor, fun t ht => ?_⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 ht
  refine mem_iInter.1 ho i ⟨s, (congrArg vertProj hs).trans ?_⟩
  ext k
  fin_cases k <;> simp [vertProj]

/-- From a point outside the balls one of the two vertical half-lines misses them. -/
private theorem IsChartSystem.exists_halfLine (h : IsChartSystem L ψ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ ⋃ i, ψ i '' closedBall 0 2) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ t, 0 ≤ t →
      y + (σ * t) • EuclideanSpace.single 2 1 ∉ ⋃ i, ψ i '' closedBall 0 2 := by
  by_contra! H
  obtain ⟨t, ht, h1⟩ := H 1 abs_one
  obtain ⟨s, hs, h2⟩ := H (-1) (by norm_num)
  obtain ⟨i, p, hp, hip⟩ := mem_iUnion.1 h1
  obtain ⟨j, q, hq, hjq⟩ := mem_iUnion.1 h2
  have hv (r : ℝ) : vertProj (y + r • EuclideanSpace.single 2 1) = vertProj y := by
    ext k
    fin_cases k <;> simp [vertProj]
  obtain rfl := h.eq_of_vertProj i j p q (by rw [hip, hjq, hv, hv])
  obtain ⟨a, ha, hsh⟩ := (h.isCrossingChart i).exists_shift
  have ht0 : 0 < t + s := by
    refine (add_nonneg ht hs).lt_of_ne fun h0 => hy ?_
    have : t = 0 := by linarith
    rw [this, mul_zero, zero_smul, add_zero] at h1
    exact h1
  have hpq : p = q + ((t + s) / a) • EuclideanSpace.single 0 1 := by
    refine (h.isCrossingChart i).injective ?_
    rw [hsh, hip, hjq, mul_div_cancel₀ _ ha.ne']
    module
  refine hy (mem_iUnion.2 ⟨i, q + (s / (t + s)) • (p - q),
    (convex_closedBall 0 2).add_smul_sub_mem hq hp ⟨by positivity, ?_⟩, ?_⟩)
  · rw [div_le_one ht0]
    linarith
  · have e : q + (s / (t + s)) • (p - q) = q + (s / a) • EuclideanSpace.single 0 1 := by
      rw [hpq, add_sub_cancel_left, smul_smul]
      congr 2
      field_simp
    rw [e, hsh, hjq, mul_div_cancel₀ _ ha.ne']
    module

/-- **A link and the balls in crossing charts do not separate the 3-sphere.** -/
theorem IsChartSystem.isPreconnected_compl (h : IsChartSystem L ψ) :
    IsPreconnected (Knot.stereoInv '' (L.carrier ∪ ⋃ i, ψ i '' closedBall 0 2))ᶜ := by
  set A := L.carrier ∪ ⋃ i, ψ i '' closedBall 0 2
  have hAc : IsClosed A := by
    refine L.isCompact_carrier.isClosed.union (isClosed_iUnion_of_finite fun i => ?_)
    exact ((isCompact_closedBall _ _).image
      (h.isCrossingChart i).isOrientedBall.1.continuous).isClosed
  have hpole : Knot.spherePole ∉ Knot.stereoInv '' A := by
    rintro ⟨x, -, hx⟩
    have := mem_range_self (f := Knot.stereoInv) x
    rw [hx, Knot.range_stereoInv_eq_compl_pole] at this
    exact this rfl
  refine isPreconnected_of_forall Knot.spherePole fun z hz => ?_
  by_cases hz' : z = Knot.spherePole
  · exact ⟨{Knot.spherePole}, singleton_subset_iff.2 hpole, rfl, hz', isPreconnected_singleton⟩
  obtain ⟨y, rfl⟩ : z ∈ range Knot.stereoInv := by
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact hz'
  have hyA : y ∉ A := fun h => hz (mem_image_of_mem _ h)
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hAc.isOpen_compl y hyA
  obtain ⟨x, hxr, hxL⟩ := exists_line L y hr
  obtain ⟨σ, hσ, hline⟩ := h.exists_halfLine fun hxA => hrA hxr (Or.inr hxA)
  set S := ball y r ∪ (fun t : ℝ => x + (σ * t) • EuclideanSpace.single 2 1) '' Ici 0
  have hSA : S ⊆ Aᶜ := by
    refine union_subset hrA ?_
    rintro _ ⟨t, ht, rfl⟩ (h1 | h1)
    exacts [hxL _ h1, hline t ht h1]
  have hSc : IsPreconnected S := by
    refine IsPreconnected.union x hxr ⟨0, mem_Ici.2 le_rfl, by simp⟩
      (convex_ball y r).isPreconnected ?_
    exact (convex_Ici 0).isPreconnected.image _ (by fun_prop)
  have hSb : ¬ Bornology.IsBounded S := fun hb => by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    have hC0 := (norm_nonneg _).trans (hC _ (Or.inl (mem_ball_self hr)))
    have ht : 0 ≤ C + ‖x‖ + 1 := by positivity
    have h1 := hC _ (Or.inr (mem_image_of_mem _ ht))
    have h2 := norm_sub_le_norm_add ((σ * (C + ‖x‖ + 1)) • EuclideanSpace.single 2 (1 : ℝ)) x
    rw [norm_smul, norm_mul, Real.norm_eq_abs, hσ, Real.norm_of_nonneg ht, add_comm _ x] at h2
    simp only [PiLp.norm_single, norm_one, one_mul, mul_one] at h2
    linarith
  refine ⟨insert Knot.spherePole (Knot.stereoInv '' S), ?_, mem_insert _ _,
    mem_insert_of_mem _ (mem_image_of_mem _ (Or.inl (mem_ball_self hr))),
    (hSc.image _ Knot.continuous_stereoInv.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset (spherePole_mem_closure hSb) subset_closure)⟩
  refine insert_subset hpole ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  exact hSA hw (Knot.stereoInv_injective he ▸ hw')

end FurtherProofs.SingularCube
