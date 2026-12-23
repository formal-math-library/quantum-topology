/-
A surface cut along a closed set and a circle that crosses it once.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# Cutting along a circle that crosses once

Let a surface cut along a closed set `A` be connected and let a circle meet `A` in one point.  If
a connected set off both meets both sides of the circle, the surface cut along `A` and the circle
is connected as well.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_of_sides`: the gluing of the sides.
* `FurtherProofs.ContactClass.isPreconnected_compl_union_core`: the circle that crosses once.
-/

open Set Filter Topology FloerAnalysis.Isotopy
open scoped Real

namespace FurtherProofs.ContactClass

/-- **An open part of a connected set is connected** if what is near the rest of the set is in a
connected part. -/
theorem isPreconnected_of_sides {X : Type*} [TopologicalSpace X] {Y Z C : Set X}
    (hZ : IsPreconnected Z) (hY : IsOpen Y) (hC : IsPreconnected C) (hYZ : Y ⊆ Z) (hCY : C ⊆ Y)
    (h : ∀ x ∈ Z \ Y, ∃ N ∈ 𝓝 x, N ∩ Y ⊆ C) : IsPreconnected Y := by
  rw [isPreconnected_iff_subset_of_disjoint]
  -- the part that holds the connected set is everything
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → Y ⊆ u ∪ v → Y ∩ (u ∩ v) = ∅ → C ⊆ u →
      Y ⊆ u ∨ Y ⊆ v := by
    intro u v hu hv huv hd hCu
    choose! N hN hNC using h
    set O : Set X := ⋃ x ∈ Z \ Y, interior (N x)
    have hO : O ∩ Y ⊆ C := by
      rintro p ⟨hp, hpY⟩
      obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
      exact hNC x hx ⟨interior_subset hp, hpY⟩
    have hcov : Z ⊆ (u ∩ Y ∪ O) ∪ v ∩ Y := fun p hp => by
      by_cases hpY : p ∈ Y
      · exact (huv hpY).imp (fun h => Or.inl ⟨h, hpY⟩) fun h => ⟨h, hpY⟩
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨p, ⟨hp, hpY⟩, mem_interior_iff_mem_nhds.2
          (hN p ⟨hp, hpY⟩)⟩))
    have hdis : Z ∩ ((u ∩ Y ∪ O) ∩ (v ∩ Y)) = ∅ := by
      refine eq_empty_of_forall_notMem fun p ⟨_, h1, h2⟩ => ?_
      have hpu : p ∈ u := h1.elim And.left fun h => hCu (hO ⟨h, h2.2⟩)
      exact hd.le ⟨h2.2, hpu, h2.1⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hZ _ _
      ((hu.inter hY).union (isOpen_biUnion fun _ _ => isOpen_interior)) (hv.inter hY) hcov hdis
      with h | h
    · exact Or.inl fun p hp => (h (hYZ hp)).elim And.left fun h => hCu (hO ⟨h, hp⟩)
    · exact Or.inr fun p hp => (h (hYZ hp)).1
  intro u v hu hv huv hd
  rcases isPreconnected_iff_subset_of_disjoint.1 hC u v hu hv (hCY.trans huv)
    (subset_eq_empty (inter_subset_inter_left _ hCY) hd) with h | h
  · exact key u v hu hv huv hd h
  · exact (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A : Set S} {C : ℝ × ℝ → S} {t₁ : ℝ}

/-- The points of a band over the angles of a turn that are joined to the core on the side `σ`,
off the set `A`. -/
private def side (A : Set S) (C : ℝ × ℝ → S) (t₁ σ : ℝ) : Set S :=
  {x | ∃ t ∈ Ioo t₁ (t₁ + 2 * π), ∃ y ∈ Ioo (0 : ℝ) 1, (∀ r ∈ Icc 0 y, C (t, σ * r) ∉ A) ∧
    C (t, σ * y) = x}

omit [ChartedSpace ℂ S] in
private theorem isPreconnected_side (hA : IsClosed A) (hC : Continuous C)
    (hcross : ∀ t ∈ Ioo t₁ (t₁ + 2 * π), C (t, 0) ∉ A) (σ : ℝ) :
    IsPreconnected (side A C t₁ σ) := by
  refine isPreconnected_of_forall_pair ?_
  rintro _ ⟨t, ht, y, hy, hf, rfl⟩ _ ⟨t', ht', y', hy', hf', rfl⟩
  have hJ : uIcc t t' ⊆ Ioo t₁ (t₁ + 2 * π) := ordConnected_Ioo.uIcc_subset ht ht'
  -- a strip along the core between the two angles is free
  have hc : Continuous fun p : ℝ × ℝ => C (p.1, σ * p.2) := hC.comp (by fun_prop)
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_uIcc (a := t) (b := t'))
    (isCompact_singleton (x := (0 : ℝ))) (hA.isOpen_compl.preimage hc)
    (fun ⟨s, r⟩ ⟨hs, (hr : r = 0)⟩ => by
      subst hr
      show C (s, σ * 0) ∉ A
      rw [mul_zero]
      exact hcross s (hJ hs))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  set δ := min ε (min y y') / 2 with hδ
  have hm : 0 < min ε (min y y') := lt_min hε (lt_min hy.1 hy'.1)
  have h1 : δ < ε := by linarith [min_le_left ε (min y y')]
  have h2 : δ < y := by linarith [(min_le_right ε (min y y')).trans (min_le_left y y')]
  have h3 : δ < y' := by linarith [(min_le_right ε (min y y')).trans (min_le_right y y')]
  have hδ0 : 0 < δ := half_pos hm
  have hvert : ∀ s ∈ Ioo t₁ (t₁ + 2 * π), ∀ w ∈ Ioo (0 : ℝ) 1,
      (∀ r ∈ Icc 0 w, C (s, σ * r) ∉ A) →
      (fun r => C (s, σ * r)) '' Icc δ w ⊆ side A C t₁ σ := by
    rintro s hs w hw hfree _ ⟨r, hr, rfl⟩
    exact ⟨s, hs, r, ⟨hδ0.trans_le hr.1, hr.2.trans_lt hw.2⟩,
      fun r' hr' => hfree r' ⟨hr'.1, hr'.2.trans hr.2⟩, rfl⟩
  have hhor : (fun s => C (s, σ * δ)) '' uIcc t t' ⊆ side A C t₁ σ := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨s, hJ hs, δ, ⟨hδ0, h2.trans hy.2⟩, fun r hr => ?_, rfl⟩
    have hr' : r ∈ v := hεv (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt h1)
    exact huv (mk_mem_prod (hu hs) hr')
  have hcv : ∀ s, Continuous fun r => C (s, σ * r) := fun s => hC.comp (by fun_prop)
  refine ⟨((fun r => C (t, σ * r)) '' Icc δ y ∪ (fun s => C (s, σ * δ)) '' uIcc t t') ∪
    (fun r => C (t', σ * r)) '' Icc δ y', union_subset (union_subset (hvert t ht y hy hf) hhor)
      (hvert t' ht' y' hy' hf'), Or.inl (Or.inl ⟨y, ⟨h2.le, le_rfl⟩, rfl⟩),
    Or.inr ⟨y', ⟨h3.le, le_rfl⟩, rfl⟩, ?_⟩
  refine IsPreconnected.union (C (t', σ * δ)) (Or.inr ⟨t', right_mem_uIcc, rfl⟩)
    ⟨δ, ⟨le_rfl, h3.le⟩, rfl⟩ ?_ (isPreconnected_Icc.image _ (hcv t').continuousOn)
  exact IsPreconnected.union (C (t, σ * δ)) ⟨δ, ⟨le_rfl, h2.le⟩, rfl⟩ ⟨t, left_mem_uIcc, rfl⟩
    (isPreconnected_Icc.image _ (hcv t).continuousOn)
    (isPreconnected_uIcc.image _ (hC.comp (by fun_prop)).continuousOn)

/-- **Cutting along a circle that crosses once.**  Let the surface cut along the closed set `A` be
connected and let the core of a band meet `A` in one point.  If a connected set off both is joined
to the core on both sides, the surface cut along `A` and the core is connected. -/
theorem isPreconnected_compl_union_core (hA : IsClosed A) (hAc : IsPreconnected Aᶜ)
    (hC : IsBand C) (hq : C (t₁, 0) ∈ A) (hcross : ∀ t ∈ Ioo t₁ (t₁ + 2 * π), C (t, 0) ∉ A)
    (hcl : IsClosed (range fun t => C (t, 0))) {P : Set S} (hP : IsPreconnected P)
    (hPA : P ⊆ (A ∪ range fun t => C (t, 0))ᶜ)
    (hjoin : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ t ∈ Ioo t₁ (t₁ + 2 * π), ∃ y ∈ Ioo (0 : ℝ) 1,
      (∀ r ∈ Icc 0 y, C (t, σ * r) ∉ A) ∧ C (t, σ * y) ∈ P) :
    IsPreconnected (A ∪ range fun t => C (t, 0))ᶜ := by
  have hCc := hC.contMDiff.continuous
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      side A C t₁ σ ⊆ (A ∪ range fun t => C (t, 0))ᶜ := by
    rintro σ hσ _ ⟨t, ht, y, hy, hf, rfl⟩ (h | ⟨s, hs⟩)
    · exact hf y ⟨hy.1.le, le_rfl⟩ h
    · have habs : |σ * y| = y := by
        rcases hσ with rfl | rfl <;> simp [abs_of_pos hy.1]
      have := (hC.injective (s, 0) (t, σ * y) (by simp) (habs.trans_lt hy.2) hs).1
      simp only at this
      rw [← this, abs_zero] at habs
      exact hy.1.ne habs
  have hmeet : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ x ∈ side A C t₁ σ, x ∈ P := fun σ hσ => by
    obtain ⟨t, ht, y, hy, hf, hm⟩ := hjoin σ hσ
    exact ⟨_, ⟨t, ht, y, hy, hf, rfl⟩, hm⟩
  obtain ⟨x, hx, hxP⟩ := hmeet 1 (Or.inl rfl)
  obtain ⟨x', hx', hxP'⟩ := hmeet (-1) (Or.inr rfl)
  refine isPreconnected_of_sides hAc (hA.union hcl).isOpen_compl
    (C := (side A C t₁ 1 ∪ P) ∪ side A C t₁ (-1)) ?_ (compl_subset_compl.2 subset_union_left)
    (union_subset (union_subset (hside 1 (Or.inl rfl)) hPA) (hside (-1) (Or.inr rfl))) ?_
  · exact IsPreconnected.union x' (Or.inr hxP') hx' (IsPreconnected.union x hx hxP
      (isPreconnected_side hA hCc hcross 1) hP) (isPreconnected_side hA hCc hcross (-1))
  rintro p ⟨hpA, hp⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo t₁ (t₁ + 2 * π), C (t, 0) = p := by
    obtain ⟨s, rfl⟩ := (not_not.1 hp).resolve_left hpA
    have hper : Function.Periodic (fun s => C (s, 0)) (2 * π) := fun s => hC.periodic s 0
    obtain ⟨t, ht, he⟩ := hper.exists_mem_Ico Real.two_pi_pos s t₁
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hpA ?_, ht.2⟩, he.symm⟩
    show C (s, 0) ∈ A
    rw [show C (s, 0) = C (t, 0) from he, ← h]
    exact hq
  -- a box about the point of the core
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 ((hA.isOpen_compl.preimage hCc).inter
    (isOpen_Ioo.preimage continuous_fst : IsOpen (Prod.fst ⁻¹' Ioo t₁ (t₁ + 2 * π))))
    (t, 0) ⟨hpA, ht⟩
  set R : Set (ℝ × ℝ) := Metric.ball (t, 0) (min ρ 1)
  have hR : ∀ q ∈ R, dist q.1 t < ρ ∧ |q.2| < ρ ∧ |q.2| < 1 := fun q hq => by
    have := (Metric.mem_ball.1 hq)
    rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, Real.dist_eq q.2, sub_zero] at this
    exact ⟨this.1.1, this.2⟩
  refine ⟨C '' R, (hC.isOpen_image Metric.isOpen_ball fun q hq => (hR q hq).2.2).mem_nhds
    ⟨(t, 0), Metric.mem_ball_self (lt_min hρ one_pos), rfl⟩, ?_⟩
  rintro _ ⟨⟨q, hq, rfl⟩, hqY⟩
  obtain ⟨h1, h2, h3⟩ := hR q hq
  have hne : q.2 ≠ 0 := fun h => hqY (Or.inr ⟨q.1, congrArg C (Prod.ext rfl h.symm)⟩)
  have hfree : ∀ r, |r| ≤ |q.2| → C (q.1, r) ∉ A ∧ q.1 ∈ Ioo t₁ (t₁ + 2 * π) := fun r hr => by
    refine hball (Metric.mem_ball.2 ?_)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq r, sub_zero]
    exact ⟨h1, hr.trans_lt h2⟩
  have hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 < σ * q.2 → C q ∈ side A C t₁ σ := fun σ hσ hpos => by
    have h1 : σ * (σ * q.2) = q.2 := by rcases hσ with rfl | rfl <;> ring
    have h2 : |q.2| = σ * q.2 := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at hpos ⊢
        exact abs_of_pos hpos
      · rw [neg_one_mul] at hpos ⊢
        exact abs_of_neg (by linarith)
    refine ⟨q.1, (hfree 0 (by simp)).2, σ * q.2, ⟨hpos, h2 ▸ h3⟩, fun r hr => (hfree _ ?_).1,
      congrArg C (Prod.ext rfl h1)⟩
    rw [h2]
    rcases hσ with rfl | rfl <;> simpa [abs_of_nonneg hr.1] using hr.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (hmem (-1) (Or.inr rfl) (by linarith))
  · exact Or.inl (Or.inl (hmem 1 (Or.inl rfl) (by linarith)))

end FurtherProofs.ContactClass
