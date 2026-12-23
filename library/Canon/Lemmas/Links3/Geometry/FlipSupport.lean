import Canon.Lemmas.Links2.VectorConfiguration.Points
import Canon.Lemmas.Links3.Geometry.RegularFlipCircuit

/-!
# Flips on circuits are supported on almost-triangulations

When a triangulation arises from another one by the flip on a circuit, the simplices that are
exchanged fill cells with one affine dependence.  Together with the other simplices these cells form
an almost-triangulation, and the flip is supported on it.
-/

open Set

namespace Published3.RegularFlip

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {P N : Set E}
  {T T' : Set (Set E)}

/-- The parts of a circuit consist of the points with positive and with negative coefficients in an
affine dependence. -/
theorem exists_isDependence_of_isCircuit (hc : PointConfiguration.IsCircuit (id : E → E) P N)
    (hP : P ⊆ A) (hN : N ⊆ A) :
    ∃ l : E → ℝ, IsDependence A (P ∪ N) l ∧ P = {y | 0 < l y} ∧ N = {y | l y < 0} := by
  classical
  obtain ⟨P, rfl⟩ := (A.finite_toSet.subset hP).exists_finset_coe
  obtain ⟨N, rfl⟩ := (A.finite_toSet.subset hN).exists_finset_coe
  obtain ⟨r, hr, hrP, hrN, hr0⟩ :=
    (Published2.VectorConfiguration.isCircuit_points_iff.2 hc).exists_relation
  have hA : r.support ⊆ A := fun y hy => by
    by_contra hyA
    refine Finsupp.mem_support_iff.1 hy (hr0 y fun h => ?_)
    exact hyA ((Finset.mem_union.1 h).elim (fun h => hP h) fun h => hN h)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hA _ (by simp)] at hr
  refine ⟨r, ⟨fun y hy => hr0 y (by simpa using hy),
    by simpa [Prod.fst_sum] using congrArg Prod.fst hr,
    by simpa [Prod.snd_sum] using congrArg Prod.snd hr⟩, ?_, ?_⟩
  · ext y
    refine ⟨hrP y, fun hy => by_contra fun hyP => ?_⟩
    by_cases hyN : y ∈ N
    · exact lt_asymm hy (hrN y hyN)
    · exact (ne_of_gt hy) (hr0 y (by simpa using ⟨hyP, hyN⟩))
  · ext y
    refine ⟨hrN y, fun hy => by_contra fun hyN => ?_⟩
    by_cases hyP : y ∈ P
    · exact lt_asymm hy (hrP y hyP)
    · exact (ne_of_lt hy) (hr0 y (by simpa using ⟨hyP, hyN⟩))

/-- **Support.**  Two triangulations that differ by the flip on a circuit are connected by a flip
supported on an almost-triangulation. -/
theorem exists_isFlipOn_of_isFlip (hT : IsTriangulation (A : Set E) T)
    (hT' : IsTriangulation (A : Set E) T')
    (h : PointConfiguration.IsFlip (id : E → E) P N T T') : ∃ S, IsFlipOn (A : Set E) S T T' := by
  classical
  obtain ⟨hc, L, ⟨τ₀, hτ₀⟩, hd, hstar, hT'T⟩ := h
  obtain ⟨x₀, hx₀⟩ : P.Nonempty :=
    (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono inter_subset_left)).of_image
  obtain ⟨y₀, hy₀⟩ : N.Nonempty :=
    (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono inter_subset_right)).of_image
  have hNx {x : E} (hx : x ∈ P) : N ⊆ (P ∪ N) \ {x} := fun j hj =>
    ⟨Or.inr hj, fun h => hc.disjoint.ne_of_mem hx hj h.symm⟩
  have hPy {y : E} (hy : y ∈ N) : P ⊆ (P ∪ N) \ {y} := fun j hj =>
    ⟨Or.inl hj, fun h => hc.disjoint.ne_of_mem hj hy h⟩
  have hold {x : E} (hx : x ∈ P) {τ : Set E} (hτ : τ ∈ L) : (P ∪ N) \ {x} ∪ τ ∈ T :=
    ((hstar x hx).superset ⟨τ, hτ, rfl⟩).1
  have hnew {y : E} (hy : y ∈ N) {τ : Set E} (hτ : τ ∈ L) : (P ∪ N) \ {y} ∪ τ ∈ T' :=
    hT'T.superset (Or.inr ⟨y, hy, τ, hτ, rfl⟩)
  have hid {U : Set (Set E)} (hU : IsTriangulation (A : Set E) U) :
      PointConfiguration.IsTriangulation (id : E → E) A U :=
    ⟨injOn_id _, fun C hC => (hU.1.1 C hC).1, by simpa [funext image_id] using hU⟩
  have hP {s : Set E} (hs : s ∈ T) : ¬P ⊆ s := fun h =>
    Published2.VectorConfiguration.not_subset_of_isCircuit A.finite_toSet (hid hT) hc hs
      (hold hx₀ hτ₀) h ((hNx hx₀).trans subset_union_left)
  have hN {s : Set E} (hs : s ∈ T') : ¬N ⊆ s :=
    Published2.VectorConfiguration.not_subset_of_isCircuit A.finite_toSet (hid hT') hc
      (hnew hy₀ hτ₀) hs ((hPy hy₀).trans subset_union_left)
  have hPA : P ⊆ A := ((hPy hy₀).trans subset_union_left).trans (hT'.1.1 _ (hnew hy₀ hτ₀)).1
  have hNA : N ⊆ A := ((hNx hx₀).trans subset_union_left).trans (hT.1.1 _ (hold hx₀ hτ₀)).1
  obtain ⟨l, hl, hlP, hlN⟩ := exists_isDependence_of_isCircuit hc hPA hNA
  obtain ⟨h1, h2, h3⟩ := isTriangulation_iff.1 hT
  -- the cells of the circuit
  have hdiff {x : E} (hx : x ∈ P ∪ N) {τ : Set E} (hτ : τ ∈ L) :
      (P ∪ N ∪ τ) \ {x} = (P ∪ N) \ {x} ∪ τ := by
    rw [union_sdiff_distrib, sdiff_singleton_eq_self fun h => (hd τ hτ).ne_of_mem h hx rfl]
  have hcell {τ : Set E} (hτ : τ ∈ L) : P ∪ N ∪ τ ⊆ A := union_subset (union_subset hPA hNA)
    (subset_union_right.trans (h1 _ (hold hx₀ hτ)).1)
  have hmono {τ : Set E} : IsDependence A (P ∪ N ∪ τ) l := hl.mono subset_union_left
  have hl0 {x : E} (hx : x ∈ P) : 0 < l x := hlP.subset hx
  set S : Set (Set E) := {σ ∈ T | ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ σ} ∪ {C | ∃ τ ∈ L, C = P ∪ N ∪ τ}
  have hfill {C : Set E} (hC : C ∈ S) {q : E} (hq : q ∈ convexHull ℝ C) :
      ∃ F ∈ T, F ⊆ C ∧ q ∈ convexHull ℝ F := by
    rcases hC with ⟨hC, -⟩ | ⟨τ, hτ, rfl⟩
    · exact ⟨C, hC, subset_rfl, hq⟩
    · obtain ⟨z, hz, hqz⟩ := hmono.exists_mem_convexHull_sdiff (hcell hτ) (hl0 hx₀) hq
      have hzP : z ∈ P := hlP.superset hz
      rw [hdiff (Or.inl hzP) hτ] at hqz
      exact ⟨_, hold hzP hτ, union_subset_union_left _ sdiff_subset, hqz⟩
  have hS : IsSubdivision (A : Set E) S := by
    refine ⟨?_, fun q hq => ?_, fun C hC D hD => ⟨?_, ?_⟩⟩
    · rintro C (⟨hC, -⟩ | ⟨τ, hτ, rfl⟩)
      · exact ⟨(h1 C hC).1, (h1 C hC).2.2⟩
      · refine ⟨hcell hτ, ?_⟩
        rw [← affineSpan_sdiff_singleton hmono (hl0 hx₀).ne' (hcell hτ), hdiff (Or.inl hx₀) hτ]
        exact (h1 _ (hold hx₀ hτ)).2.2
    · obtain ⟨F, hF, hqF⟩ := mem_iUnion₂.1 (h2 hq)
      by_cases h : ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ F
      · exact mem_iUnion₂.2 ⟨F, Or.inl ⟨hF, h⟩, hqF⟩
      · push Not at h
        obtain ⟨x, hx, hxF⟩ := h
        obtain ⟨τ, hτ, rfl⟩ := (hstar x hx).subset ⟨hF, hxF⟩
        exact mem_iUnion₂.2 ⟨_, Or.inr ⟨τ, hτ, rfl⟩,
          convexHull_mono (union_subset_union_left _ sdiff_subset) hqF⟩
    · rintro q ⟨hqC, hqD⟩
      obtain ⟨F, hF, hFC, hqF⟩ := hfill hC hqC
      obtain ⟨G, hG, hGD, hqG⟩ := hfill hD hqD
      exact convexHull_mono (inter_subset_inter hFC hGD) (h3 F hF G hG ⟨hqF, hqG⟩)
    · rcases hC with ⟨hC, -⟩ | ⟨τ, hτ, rfl⟩
      · obtain ⟨f, hf⟩ := exists_affineMap_eq (h1 C hC).2.1 fun z => if z ∈ D then 0 else -1
        refine ⟨f, fun z hz => ?_⟩
        rw [hf z hz]
        split_ifs with h <;> simp [h]
      have hsum (f : E →ᵃ[ℝ] ℝ) : ∑ w ∈ A, l w * f w = 0 := by
        rw [sum_mul_apply, hl.2.1, hl.2.2, map_zero, zero_mul, add_zero]
      rcases hD with ⟨hD, hDP⟩ | ⟨τ', hτ', rfl⟩
      · -- the cell misses points of both parts of the circuit
        obtain ⟨x, hx, hxD⟩ := not_subset.1 (hP hD)
        obtain ⟨y, hy, hyD⟩ := not_subset.1 (hN (hT'T.superset (Or.inl ⟨hD, hDP⟩)))
        have hly : l y < 0 := hlN.subset hy
        have hΛ : 0 ≤ ∑ w ∈ A, |l w| := Finset.sum_nonneg fun w _ => abs_nonneg _
        obtain ⟨f, hf⟩ := exists_affineMap_eq (h1 _ (hold hx hτ)).2.1 fun z =>
          if z ∈ D then 0 else if z = y then (∑ w ∈ A, |l w| + 1) / l y else -1
        have hfx : f x < 0 := by
          by_contra! h0
          have h4 (w : E) (hw : w ∈ A) : 0 ≤ l w * f w + |l w| := by
            by_cases hwx : w = x
            · rw [hwx]
              exact add_nonneg (mul_nonneg (hl0 hx).le h0) (abs_nonneg _)
            by_cases hwZ : w ∈ P ∪ N
            · rw [hf w (Or.inl ⟨hwZ, hwx⟩)]
              split_ifs with h5 h6
              · simp
              · rw [h6, mul_div_cancel₀ _ hly.ne]
                positivity
              · rw [mul_neg_one, neg_add_eq_sub, sub_nonneg]
                exact le_abs_self _
            · simp [hl.1 w hwZ]
          have h5 := Finset.single_le_sum h4 (hNA hy)
          rw [Finset.sum_add_distrib, hsum, zero_add,
            hf y (Or.inl (hNx hx hy)), if_neg hyD, if_pos rfl, mul_div_cancel₀ _ hly.ne] at h5
          linarith [abs_nonneg (l y)]
        refine ⟨f, fun z hz => ?_⟩
        by_cases hzx : z = x
        · rw [hzx]
          exact ⟨hfx.le, fun h => absurd h hfx.ne, fun h => absurd h hxD⟩
        · rw [hf z (hz.imp_left fun h => ⟨h, hzx⟩)]
          split_ifs with h5 h6
          · simp [h5]
          · have h7 : (∑ w ∈ A, |l w| + 1) / l y < 0 := div_neg_of_pos_of_neg (by positivity) hly
            exact ⟨h7.le, fun h => absurd h h7.ne, fun h => absurd h h5⟩
          · simp [h5]
      · obtain ⟨f, hf⟩ := exists_affineMap_eq (h1 _ (hold hx₀ hτ)).2.1 fun z =>
          if z ∈ P ∪ N ∪ τ' then 0 else -1
        have hfx : f x₀ = 0 := by
          have h4 := hsum f
          rw [Finset.sum_eq_single x₀ (fun w _ hw => ?_) fun h => absurd (hPA hx₀) h] at h4
          · exact (mul_eq_zero.1 h4).resolve_left (hl0 hx₀).ne'
          · by_cases hwZ : w ∈ P ∪ N
            · rw [hf w (Or.inl ⟨hwZ, hw⟩), if_pos (show w ∈ P ∪ N ∪ τ' from Or.inl hwZ),
                mul_zero]
            · rw [hl.1 w hwZ, zero_mul]
        refine ⟨f, fun z hz => ?_⟩
        by_cases hzx : z = x₀
        · rw [hzx]
          exact ⟨hfx.le, fun _ => Or.inl (Or.inl hx₀), fun _ => hfx⟩
        · rw [hf z (hz.imp_left fun h => ⟨h, hzx⟩)]
          split_ifs with h5 <;> simp [h5]
  -- almost-triangulation
  have hi {τ : Set E} (hτ : τ ∈ L) : ¬AffineIndependent ℝ ((↑) : ↥(P ∪ N ∪ τ) → E) := fun h =>
    (hl0 hx₀).ne' (congrFun ((affineIndependent_iff_dependence (hcell hτ)).1 h l hmono) x₀)
  have hfin {C : Set E} (hC : C ∈ S) : C.Finite := A.finite_toSet.subset (hS.1 C hC).1
  have hcorank {C : Set E} (hC : C ∈ T) : corank C = 0 :=
    (corank_eq_zero_iff (A.finite_toSet.subset (h1 C hC).1)).2 (h1 C hC).2.1
  have hH : IsAlmostTriangulation (A : Set E) S := by
    refine ⟨hS, fun h => hi hτ₀ (h.2 _ (Or.inr ⟨τ₀, hτ₀, rfl⟩)), ?_, P ∪ N,
      ⟨fun h => ?_, fun D hD hDZ z hz => by_contra fun hzD => hD ?_⟩, ?_⟩
    · rintro C (⟨hC, -⟩ | ⟨τ, hτ, rfl⟩)
      · rw [hcorank hC]
        exact zero_le_one
      · have h4 := hcorank (hold hx₀ hτ)
        have h5 := ncard_sdiff_singleton_add_one (show x₀ ∈ P ∪ N ∪ τ from Or.inl (Or.inl hx₀))
          (hfin (Or.inr ⟨τ, hτ, rfl⟩))
        rw [← hdiff (Or.inl hx₀) hτ, corank, ← direction_affineSpan,
          affineSpan_sdiff_singleton hmono (hl0 hx₀).ne' (hcell hτ), direction_affineSpan] at h4
        rw [corank]
        omega
    · exact (hl0 hx₀).ne' (congrFun ((affineIndependent_iff_dependence
        (union_subset hPA hNA)).1 h l hl) x₀)
    · exact (hc.affineIndependent z hz).mono (t := (P ∪ N) \ {z}) fun w hw =>
        ⟨hDZ hw, fun h => hzD (h ▸ hw)⟩
    · rintro C (⟨hC, -⟩ | ⟨τ, hτ, rfl⟩) h
      · exact absurd (hcorank hC) (by omega)
      · exact subset_union_left
  have hflip := hH.isFlipOn (Or.inr ⟨τ₀, hτ₀, rfl⟩) hmono fun h => (hl0 hx₀).ne' (congrFun h x₀)
  refine ⟨S, ?_⟩
  have hT₁ : refineAlong S P = T := by
    ext F
    constructor
    · rintro (⟨⟨hF, -⟩ | ⟨τ, hτ, rfl⟩, hFi⟩ | ⟨C, ⟨hC, -⟩ | ⟨τ, hτ, rfl⟩, hCi, x, hx, rfl⟩)
      · exact hF
      · exact absurd hFi (hi hτ)
      · exact absurd (h1 C hC).2.1 hCi
      · exact hdiff (Or.inl hx) hτ ▸ hold hx hτ
    · intro hF
      by_cases h : ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ F
      · exact Or.inl ⟨Or.inl ⟨hF, h⟩, (h1 F hF).2.1⟩
      · push Not at h
        obtain ⟨x, hx, hxF⟩ := h
        obtain ⟨τ, hτ, rfl⟩ := (hstar x hx).subset ⟨hF, hxF⟩
        exact Or.inr ⟨_, Or.inr ⟨τ, hτ, rfl⟩, hi hτ, x, hx, (hdiff (Or.inl hx) hτ).symm⟩
  have hT₂ : refineAlong S N = T' := by
    ext F
    constructor
    · rintro (⟨⟨hF, hF'⟩ | ⟨τ, hτ, rfl⟩, hFi⟩ | ⟨C, ⟨hC, -⟩ | ⟨τ, hτ, rfl⟩, hCi, y, hy, rfl⟩)
      · exact hT'T.superset (Or.inl ⟨hF, hF'⟩)
      · exact absurd hFi (hi hτ)
      · exact absurd (h1 C hC).2.1 hCi
      · exact hdiff (Or.inr hy) hτ ▸ hnew hy hτ
    · intro hF
      obtain ⟨hF', h⟩ | ⟨y, hy, τ, hτ, rfl⟩ := hT'T.subset hF
      · exact Or.inl ⟨Or.inl ⟨hF', h⟩, (h1 F hF').2.1⟩
      · exact Or.inr ⟨_, Or.inr ⟨τ, hτ, rfl⟩, hi hτ, y, hy, (hdiff (Or.inr hy) hτ).symm⟩
  rwa [← hlP, ← hlN, hT₁, hT₂] at hflip

end Published3.RegularFlip
