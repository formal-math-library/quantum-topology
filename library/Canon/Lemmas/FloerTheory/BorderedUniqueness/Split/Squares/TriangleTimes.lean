/-
The points at which converging triangles meet shrinking sets lie in small squares.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.ChainTimes
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.Disc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCompactness
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice

/-!
# Squares about the points of meeting

Let maps of the disc converge off the three vertices to a map that meets a closed set `Q` at
finitely many points, none a vertex, and break at the vertices into chains whose limits meet `Q`
at finitely many points only, and let sets `U n` shrink to `Q`.  Along a subsequence the points at
which the `n`th map is in `U n` lie in boundedly many squares, of sides tending to zero, of the
two strips that show the three ends.

## Main result

* `FloerTheory.BorderedUniqueness.exists_squares_of_triangle_chains`: the squares.
-/

open Complex Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.CornerBreaking
open scoped Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The coordinates of a point of the open disc in a turned chart are inside the strip. -/
theorem mem_Ioo_of_discChart_mem_ball {r : ℂ} (hr : ‖r‖ = 1) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc (0 : ℝ) 1) (h : discChart r (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1) :
    p.1 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_ball_zero_iff, discChart, norm_mul, hr, one_mul] at h
  have h1 := re_stripInv_pos h
  have h2 := re_stripInv_lt_one h
  rw [stripInv_stripMap (by rw [re_coord]; exact hp), re_coord] at h1 h2
  exact ⟨h1, h2⟩

variable {X : Type*} [MetricSpace X]
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {U₀ : C(closedBall (0 : ℂ) 1, X)}
  {Line₁ Line₂ Line₃ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {b : ℝ}
  {g₁ g₁' g₂ g₂' g₃ g₃' : C(Icc (0 : ℝ) 1, X)}

/-- **Squares about the points of meeting.**  Along a subsequence the points at which the maps are
in the shrinking sets lie in boundedly many squares of sides tending to zero. -/
theorem exists_squares_of_triangle_chains
    (hloc : ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(u n)) U₀ atTop K)
    (h₁ : Chain Line₁ (fun n => endSlice 1 (-1) (u n)) (fun _ => b) g₁ g₁')
    (h₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (u n)) (fun _ => b) g₂ g₂')
    (h₃ : Chain Line₃ (fun n => endSlice 1 1 (u n)) (fun _ => b) g₃ g₃')
    {Q : Set X} (hQ : IsClosed Q) (hg : ∀ s, g₁ s ∉ Q ∧ g₂ s ∉ Q ∧ g₃ s ∉ Q)
    (hline : ∀ v, Line₁ v ∨ Line₂ v ∨ Line₃ v →
      Continuous v ∧ {q : Icc (0 : ℝ) 1 × ℝ | v q.2 q.1 ∈ Q}.Finite ∧
        ∀ g, Tendsto v atTop (𝓝 g) → ∀ s, g s ∉ Q)
    (hmeet : {z | U₀ z ∈ Q}.Finite)
    (hvert : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) → U₀ z ∉ Q)
    {U : ℕ → Set X} (hU : ∀ V : Set X, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, U n ⊆ V) :
    ∃ (σ : ℕ → ℕ) (M : ℕ) (Z₁ Z₂ : ℕ → Fin M → ℝ × ℝ) (δ : ℕ → ℝ) (ε₀ : ℝ),
      StrictMono σ ∧ Tendsto δ atTop (𝓝 0) ∧ 0 < ε₀ ∧
      ∀ n, ∀ z ∈ ball (0 : ℂ) 1, diskExtension (u (σ n)) z ∈ U (σ n) →
        (∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart 1 (q.1 + q.2 * I) ∧
            ε₀ ≤ dist q 0 ∧ ∃ a, dist q (Z₁ n a) ≤ δ n) ∨
          ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart (-I) (q.1 + q.2 * I) ∧
            q.2 ≤ -ε₀ ∧ ∃ a, dist q (Z₂ n a) ≤ δ n := by
  classical
  obtain ⟨m₁, W₁, hW₁⟩ := exists_times_of_chain h₁ hQ (fun s => (hg s).1)
    (fun v hv => hline v (Or.inl hv)) hU
  obtain ⟨m₂, W₂, hW₂⟩ := exists_times_of_chain h₂ hQ (fun s => (hg s).2.1)
    (fun v hv => hline v (Or.inr (Or.inl hv))) hU
  obtain ⟨m₃, W₃, hW₃⟩ := exists_times_of_chain h₃ hQ (fun s => (hg s).2.2)
    (fun v hv => hline v (Or.inr (Or.inr hv))) hU
  -- the points of meeting of the limit, in the first chart
  set B := {z | U₀ z ∈ Q}
  set coord : ℂ → ℝ × ℝ := fun y => ((stripInv y).re, (stripInv y).im)
  have hcoord : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ -I → (z : ℂ) ≠ I →
      (coord z).1 ∈ Icc (0 : ℝ) 1 ∧ discChart 1 ((coord z).1 + (coord z).2 * I) = z :=
    fun z h h' => by
      have := discChart_coord (r := 1) norm_one (mem_closedBall_zero_iff.1 z.2)
        (by simpa using h) (by simpa using h')
      simpa [coord] using this
  have hBv : ∀ z ∈ B, (z : ℂ) ≠ -I ∧ (z : ℂ) ≠ -1 ∧ (z : ℂ) ≠ I := fun z hz => by
    have := fun h => hvert z h hz
    simpa only [mem_insert_iff, mem_singleton_iff, not_or, imp_false] using this
  have hB0 : ∀ z ∈ B, coord z ≠ 0 := fun z hz h => by
    have h' := (hcoord z (hBv z hz).1 (hBv z hz).2.2).2
    rw [h] at h'
    exact (hBv z hz).2.1 (by simpa [discChart, stripMap_zero_eq] using h'.symm)
  obtain ⟨ε₀, hε₀, hε₀B⟩ : ∃ ε₀ > 0, ∀ z ∈ B, 2 * ε₀ ≤ dist (coord z) 0 := by
    have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ z ∈ B, 2 * e ≤ dist (coord z) 0 :=
      hmeet.eventually_all.2 fun z hz => by
        filter_upwards [nhdsWithin_le_nhds
          (eventually_le_nhds (half_pos (dist_pos.2 (hB0 z hz))))] with e he
        linarith
    obtain ⟨e, he, he0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨e, he0, he⟩
  have := hmeet.to_subtype
  obtain ⟨M, ⟨f⟩⟩ := Finite.exists_equiv_fin (B ⊕ Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃)
  set Z₁ : ℕ → Fin M → ℝ × ℝ := fun n a => Sum.elim (fun z : B => coord z.1)
    (Sum.elim (fun i => ((W₁ n i).1, -(W₁ n i).2)) (Sum.elim (fun _ => 0) (W₃ n))) (f.symm a)
  set Z₂ : ℕ → Fin M → ℝ × ℝ := fun n a => Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun i => ((W₂ n i).1, -(W₂ n i).2)) fun _ => 0)) (f.symm a)
  set Good : ℕ → ℝ → ℂ → Prop := fun n ε z =>
    (∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart 1 (q.1 + q.2 * I) ∧
        ε₀ ≤ dist q 0 ∧ ∃ a, dist q (Z₁ n a) ≤ ε) ∨
      ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart (-I) (q.1 + q.2 * I) ∧
        q.2 ≤ -ε₀ ∧ ∃ a, dist q (Z₂ n a) ≤ ε
  -- one point of the disc at a time
  have hlocal : ∀ ε > 0, ∀ p : closedBall (0 : ℂ) 1, ∃ O ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ z ∈ O,
      (z : ℂ) ∈ ball (0 : ℂ) 1 → u n z ∈ U n → Good n ε z := by
    intro ε hε p
    by_cases hp : (p : ℂ) ∈ ({-I, -1, I} : Set ℂ)
    · -- near a vertex
      have hend : ∀ (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (m : ℕ)
          (W : ℕ → Fin m → ℝ × ℝ), p = endVertex r σ hσ →
          (∀ ε > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, b + L ≤ t → ∀ s : Icc (0 : ℝ) 1,
            endSlice r σ (u n) t s ∈ U n → ∃ i, dist ((s : ℝ), t) (W n i) ≤ ε) →
          (∀ n (q : ℝ × ℝ) (i : Fin m), q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ε₀ ≤ σ * q.2 →
            dist q ((W n i).1, σ * (W n i).2) ≤ ε →
            Good n ε (discChart r (q.1 + q.2 * I))) →
          ∃ O ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ z ∈ O, (z : ℂ) ∈ ball (0 : ℂ) 1 → u n z ∈ U n →
            Good n ε z := by
        rintro r σ hσ m W rfl hW hG
        obtain ⟨L, hL⟩ := hW ε hε
        obtain ⟨O, hO, hOe⟩ := exists_nhds_endPoint r hσ (max (b + L) ε₀)
        refine ⟨O, hO, hL.mono fun n hn z hz hzb hzU => ?_⟩
        rcases hOe z hz with h | ⟨s, t, ht, hst⟩
        · refine absurd hzb fun hb => ?_
          rw [h, mem_ball_zero_iff] at hb
          rcases hσ with hσ | hσ <;> simp [endVertex, hσ, Circle.norm_coe] at hb
        subst hst
        obtain ⟨i, hi⟩ := hn t ((le_max_left _ _).trans ht) s hzU
        have hσσ : σ * σ = 1 := by rcases hσ with hσ | hσ <;> simp [hσ]
        have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          mem_Ioo_of_discChart_mem_ball (p := ((s : ℝ), σ * t)) (Circle.norm_coe r) s.2 hzb
        refine hG n ((s : ℝ), σ * t) i ⟨hs, mem_univ _⟩
          (by rw [← mul_assoc, hσσ, one_mul]; exact (le_max_right _ _).trans ht) ?_
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hi ⊢
        have habs : |σ * t - σ * (W n i).2| = |t - (W n i).2| := by
          rw [← mul_sub, abs_mul]
          rcases hσ with hσ | hσ <;> simp [hσ]
        exact (le_of_eq (congrArg (max _) habs)).trans hi
      have hfar : ∀ {q : ℝ × ℝ}, ε₀ ≤ |q.2| → ε₀ ≤ dist q 0 := fun h => h.trans (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp)
      rcases hp with h | h | h
      · refine hend 1 (-1) (Or.inr rfl) m₁ W₁ (Subtype.ext (by simp [h, endVertex])) hW₁
          fun n q i hq hq2 hd => Or.inl ⟨q, hq, by simp,
            hfar (hq2.trans (by simpa using neg_le_abs q.2)), f (Sum.inr (Sum.inl i)), ?_⟩
        simpa [Z₁] using hd
      · refine hend circleNegI (-1) (Or.inr rfl) m₂ W₂
          (Subtype.ext (by simp [h, endVertex, circleNegI, I_mul_I])) hW₂
          fun n q i hq hq2 hd => Or.inr ⟨q, hq, by simp [circleNegI], by linarith,
            f (Sum.inr (Sum.inr (Sum.inl i))), ?_⟩
        simpa [Z₂] using hd
      · rw [mem_singleton_iff] at h
        refine hend 1 1 (Or.inl rfl) m₃ W₃ (Subtype.ext (by simp [h, endVertex])) hW₃
          fun n q i hq hq2 hd => Or.inl ⟨q, hq, by simp,
            hfar (hq2.trans (by simpa using le_abs_self q.2)),
            f (Sum.inr (Sum.inr (Sum.inr i))), ?_⟩
        simpa [Z₁] using hd
    by_cases hpB : p ∈ B
    · -- near a point of meeting of the limit
      have hc : ContinuousWithinAt coord (closedBall 0 1 \ {-I, I}) (p : ℂ) :=
        (continuous_re.prodMk continuous_im).continuousAt.comp_continuousWithinAt
          (continuousOn_stripInv _ ⟨p.2, by simp [(hBv p hpB).1, (hBv p hpB).2.2]⟩)
      obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (hc.preimage_mem_nhdsWithin (ball_mem_nhds _ (lt_min hε hε₀)))
      refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt hO,
        Eventually.of_forall fun n z hz hzb _ => ?_⟩
      have hne : (z : ℂ) ≠ -I ∧ (z : ℂ) ≠ I := by
        constructor <;> intro h <;> simp [h] at hzb
      obtain ⟨hre, heq⟩ := hcoord z hne.1 hne.2
      have hd : dist (coord z) (coord p) < min ε ε₀ :=
        hOs ⟨hz, z.2, by simp [hne.1, hne.2]⟩
      rw [lt_min_iff] at hd
      refine Or.inl ⟨coord z, ⟨mem_Ioo_of_discChart_mem_ball
        norm_one hre (by rw [heq]; exact hzb), trivial⟩,
        heq.symm, ?_, f (Sum.inl ⟨p, hpB⟩), by simpa [Z₁] using hd.1.le⟩
      linarith [hε₀B p hpB, dist_triangle_left (coord p) 0 (coord z)]
    · -- near any other point
      obtain ⟨η, hη, hoff⟩ := eventually_forall_notMem_of_dist_le hQ hU
        (isCompact_singleton (x := U₀ p)) (disjoint_singleton_left.2 hpB)
      have hfin : ({-I, -1, I} : Set ℂ).Finite := toFinite _
      obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (inter_mem (U₀.continuous.continuousAt (closedBall_mem_nhds _ (half_pos hη)))
          ((hfin.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hp))
      refine ⟨closedBall p r, closedBall_mem_nhds p hr, ?_⟩
      filter_upwards [hoff, Metric.tendstoUniformlyOn_iff.1
        (hloc _ (isClosed_closedBall.isCompact)
          (disjoint_left.2 fun z hz hzv => (hrs hz).2 hzv)) _ (half_pos hη)] with n hn hun
      intro z hz _ hzU
      refine absurd hzU (hn _ ⟨_, mem_singleton _, ?_⟩)
      have h1 : dist (U₀ z) (U₀ p) ≤ η / 2 := (hrs hz).1
      linarith [dist_triangle (u n z) (U₀ z) (U₀ p), dist_comm (U₀ z) (u n z), hun z hz]
  have hall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : closedBall (0 : ℂ) 1,
      (z : ℂ) ∈ ball (0 : ℂ) 1 → u n z ∈ U n → Good n ε z := fun ε hε => by
    choose O hO hev using hlocal ε hε
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover O fun p _ => hO p
    filter_upwards [(eventually_all_finset t).2 fun p _ => hev p] with n hn z
    obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact hn p hpt z hzp
  obtain ⟨σ, hσ, hσP⟩ := extraction_forall_of_eventually fun k : ℕ =>
    hall ((k : ℝ) + 1)⁻¹ (by positivity)
  refine ⟨σ, M, fun n => Z₁ (σ n), fun n => Z₂ (σ n), fun n => ((n : ℝ) + 1)⁻¹, ε₀, hσ,
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
    hε₀, fun n z hz hzU => hσP n ⟨z, ball_subset_closedBall hz⟩ hz ?_⟩
  rwa [diskExtension, dif_pos (ball_subset_closedBall hz)] at hzU

end FloerTheory.BorderedUniqueness

end
