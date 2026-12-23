import Canon.Lemmas.Diagram.PlaneArcCrossings
import Canon.Lemmas.Diagram.SaddleBridge
import Canon.Lemmas.Links.Proofs.Diagram.DiscArcs
import Canon.Published.LinkMovie.PlaneMovie

/-!
# The saddle of plane diagrams, in two forms

At a saddle `Published.LinkMovie.IsSaddleIn` a disc contains two arcs of each diagram, without
crossings and with the same four ends, joined in the two ways that the directions allow, and off the
disc the diagrams are the same picture. A saddle `Diagram.PlaneDiagram.IsSaddleIn` asks for more:
the four ends come in a given order on the circle, and the two arcs of the first diagram are joined
by a straight segment on their right, the core of the band. Both are there at every saddle, in one
of the two diagrams: disjoint arcs in a disc do not separate each other's ends, so only two orders
are possible, and in one of the diagrams the arcs face each other with their right sides.

## Main results

* `Published.Links.PlaneSaddle.isSaddleIn_iff`: the first form is the second, read in one of its two
  directions.
* `Published.Links.PlaneSaddle.isSaddleIn_iff_hasRightBridgeIn`: the direction is the one in which
  the first diagram has the segment on the right of its arcs.
-/

open Set Metric Diagram Diagram.PlaneDiagram

namespace Published.Links.PlaneSaddle

variable {n m : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram m} {x : EuclideanSpace ℝ (Fin 2)}
  {r : ℝ}

/-- Two branches are the same exactly if they pass through one point and their velocities there
lie on one ray. -/
theorem sameBranch_iff {i : Fin n} {s : ℝ} {j : Fin m} {t : ℝ} :
    SameBranch D D' i s j t ↔ D' j t = D i s ∧ SameRay ℝ (deriv (D' j) t) (deriv (D i) s) := by
  rw [SameBranch, SameRay.sameRay_comm,
    ← exists_pos_left_iff_sameRay (D.deriv_ne_zero i s) (D'.deriv_ne_zero j t)]
  simp only [eq_comm (a := deriv (D' j) t)]

/-- The two ways to say that diagrams are the same picture off a disc agree. -/
theorem agreeOutside_iff : LinkMovie.AgreeOutside x r D D' ↔
    (∀ i s, D i s ∉ ball x r → ∃ j t, SameBranch D D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s)) ∧
      ∀ j t, D' j t ∉ ball x r →
        ∃ i s, SameBranch D D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s) := by
  refine and_congr ?_ ?_
  · simp only [LinkMovie.RunsAlongOutside, sameBranch_iff, and_assoc]
  · simp only [LinkMovie.RunsAlongOutside, sameBranch_iff, and_assoc]
    refine forall_congr' fun j => forall_congr' fun t => imp_congr_right fun _ =>
      exists_congr fun i => exists_congr fun s => ?_
    rw [eq_comm, SameRay.sameRay_comm, iff_comm (a := D.IsOver i s)]

/-! ### The arcs in the disc -/

/-- A point of a closed arc in terms of its distance from the beginning. -/
theorem onArc_iff {i j : Fin n} {a b u : ℝ} :
    OnArc i a b j u ↔ ∃ θ ∈ Icc 0 (b - a), SameParam j i u (a + θ) := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    exact ⟨u + k * (2 * Real.pi) - a, ⟨by linarith [hk.1], by linarith [hk.2]⟩, rfl, -k, by
      push_cast; ring⟩
  · rintro ⟨θ, hθ, rfl, k, hk⟩
    exact ⟨rfl, -k, by push_cast; linarith [hθ.1], by push_cast; linarith [hθ.2]⟩

/-- A point of an open arc in terms of its distance from the beginning. -/
theorem inArc_iff {i j : Fin n} {a b u : ℝ} :
    InArc i a b j u ↔ ∃ θ ∈ Ioo 0 (b - a), SameParam j i u (a + θ) := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    exact ⟨u + k * (2 * Real.pi) - a, ⟨by linarith [hk.1], by linarith [hk.2]⟩, rfl, -k, by
      push_cast; ring⟩
  · rintro ⟨θ, hθ, rfl, k, hk⟩
    exact ⟨rfl, -k, by push_cast; linarith [hθ.1], by push_cast; linarith [hθ.2]⟩

/-- Two arcs without crossings in a disc, with four different ends on the boundary circle, are all
that the disc contains of the diagram. -/
theorem exists_meetsInTwoArcs {p q : Fin 2 → EuclideanSpace ℝ (Fin 2)} (h : D.HasArcsIn x r p q)
    (hp : ∀ k, p k ∈ sphere x r) (hq : ∀ k, q k ∈ sphere x r) (hpp : p 0 ≠ p 1)
    (hpq : ∀ k l, p k ≠ q l) :
    ∃ i₁ i₂ a₁ b₁ a₂ b₂, D.MeetsInTwoArcs x r i₁ i₂ a₁ b₁ a₂ b₂ ∧ D i₁ a₁ = p 0 ∧ D i₁ b₁ = q 0 ∧
      D i₂ a₂ = p 1 ∧ D i₂ b₂ = q 1 := by
  obtain ⟨-, i, s, l, hl, hends, hin, hcov⟩ := h
  have hsph : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ sphere x r → y ∉ ball x r := fun hy hy' =>
    (mem_ball.1 hy').ne (mem_sphere.1 hy)
  -- a point of an arc that lies on the circle is an end of the arc
  have hend : ∀ k, ∀ θ ∈ Icc 0 (l k), D (i k) (s k + θ) ∉ ball x r →
      D (i k) (s k + θ) = p k ∨ D (i k) (s k + θ) = q k := by
    intro k θ hθ hnot
    rcases eq_or_lt_of_le hθ.1 with rfl | h1
    · exact Or.inl (by rw [add_zero, (hends k).1])
    rcases eq_or_lt_of_le hθ.2 with rfl | h2
    · exact Or.inr (hends k).2
    exact absurd (hin k θ ⟨h1, h2⟩) hnot
  have hclosed : ∀ k, ∀ θ ∈ Icc 0 (l k), D (i k) (s k + θ) ∈ closedBall x r := by
    intro k θ hθ
    by_contra hnot
    rcases hend k θ hθ fun h => hnot (ball_subset_closedBall h) with h | h
    · exact hnot (h ▸ sphere_subset_closedBall (hp k))
    · exact hnot (h ▸ sphere_subset_closedBall (hq k))
  have hlt : ∀ k, l k < 2 * Real.pi := by
    intro k
    by_contra hge
    rw [not_lt] at hge
    have h1 : D (i k) (s k + 2 * Real.pi) = p k := by rw [D.periodic, (hends k).1]
    rcases eq_or_lt_of_le hge with h2 | h2
    · exact hpq k k (by rw [← h1, h2, (hends k).2])
    · exact hsph (hp k) (h1 ▸ hin k _ ⟨Real.two_pi_pos, h2⟩)
  -- the two arcs are disjoint
  have hdis : ∀ k k', k ≠ k' → ∀ θ ∈ Icc 0 (l k), ∀ θ' ∈ Icc 0 (l k'), θ ≤ θ' →
      ¬ SameParam (i k) (i k') (s k + θ) (s k' + θ') := by
    rintro k k' hkk θ hθ θ' hθ' hle ⟨hi, z, hz⟩
    have h1 : D (i k') (s k' + (θ' - θ)) = p k := by
      rw [← (hends k).1]
      exact (D.apply_eq_of_sameParam ⟨hi, z, by linarith⟩).symm
    have hmem : θ' - θ ∈ Icc 0 (l k') := ⟨by linarith, by linarith [hθ.1, hθ'.2]⟩
    have hpk : p k ≠ p k' := by
      fin_cases k <;> fin_cases k'
      exacts [absurd rfl hkk, hpp, hpp.symm, absurd rfl hkk]
    rcases hend k' _ hmem (by rw [h1]; exact hsph (hp k)) with h2 | h2
    · exact hpk (h1.symm.trans h2)
    · exact hpq k k' (h1.symm.trans h2)
  have hdis' : ∀ θ ∈ Icc 0 (l 0), ∀ θ' ∈ Icc 0 (l 1),
      ¬ SameParam (i 0) (i 1) (s 0 + θ) (s 1 + θ') := by
    intro θ hθ θ' hθ' hsame
    rcases le_total θ θ' with h | h
    · exact hdis 0 1 zero_ne_one θ hθ θ' hθ' h hsame
    · exact hdis 1 0 one_ne_zero θ' hθ' θ hθ h hsame.symm
  refine ⟨i 0, i 1, s 0, s 0 + l 0, s 1, s 1 + l 1, ⟨by linarith [hl 0], by linarith [hlt 0],
    by linarith [hl 1], by linarith [hlt 1], ?_, ?_, ?_⟩, (hends 0).1, (hends 0).2, (hends 1).1,
    (hends 1).2⟩
  · intro j u h1 h2
    rw [onArc_iff, add_sub_cancel_left] at h1 h2
    obtain ⟨θ, hθ, h1⟩ := h1
    obtain ⟨θ', hθ', h2⟩ := h2
    exact hdis' θ hθ θ' hθ' (h1.symm.trans h2)
  · intro j u
    simp only [onArc_iff, add_sub_cancel_left]
    constructor
    · intro h
      obtain ⟨k, θ, hθ, hsame⟩ := hcov j u h
      fin_cases k
      exacts [Or.inl ⟨θ, hθ, hsame⟩, Or.inr ⟨θ, hθ, hsame⟩]
    · rintro (⟨θ, hθ, hsame⟩ | ⟨θ, hθ, hsame⟩)
      exacts [D.apply_eq_of_sameParam hsame ▸ hclosed 0 θ hθ,
        D.apply_eq_of_sameParam hsame ▸ hclosed 1 θ hθ]
  · intro j u
    simp only [inArc_iff, add_sub_cancel_left]
    constructor
    · intro h
      obtain ⟨k, θ, hθ, hsame⟩ := hcov j u (ball_subset_closedBall h)
      have hθ' : θ ∈ Ioo 0 (l k) := by
        rw [D.apply_eq_of_sameParam hsame] at h
        refine ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩
        · rintro rfl
          rw [add_zero, (hends k).1] at h
          exact hsph (hp k) h
        · rintro rfl
          rw [(hends k).2] at h
          exact hsph (hq k) h
      fin_cases k
      exacts [Or.inl ⟨θ, hθ', hsame⟩, Or.inr ⟨θ, hθ', hsame⟩]
    · rintro (⟨θ, hθ, hsame⟩ | ⟨θ, hθ, hsame⟩)
      exacts [D.apply_eq_of_sameParam hsame ▸ hin 0 θ hθ,
        D.apply_eq_of_sameParam hsame ▸ hin 1 θ hθ]

section Arcs

variable {i i' : Fin n} {a b a' b' : ℝ}

/-- The two arcs may be exchanged. -/
theorem meetsInTwoArcs_swap (h : D.MeetsInTwoArcs x r i i' a b a' b') :
    D.MeetsInTwoArcs x r i' i a' b' a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h3, h4, h1, h2, fun l u hl hl' => h5 l u hl' hl, fun j u => (h6 j u).trans or_comm,
    fun j u => (h7 j u).trans or_comm⟩

/-- The ends of the arcs lie on the boundary circle. -/
theorem mem_sphere_left (h : D.MeetsInTwoArcs x r i i' a b a' b') : D i a ∈ sphere x r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hon : OnArc i a b i a := ⟨rfl, 0, by simp [h1.le]⟩
  refine le_antisymm ((h6 i a).2 (Or.inl hon)) (not_lt.1 fun hlt => ?_)
  rcases (h7 i a).1 hlt with ⟨-, k, hk⟩ | ⟨hi, k, hk⟩
  · have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith [hk.1]) Real.two_pi_pos.le
    have hk1 : (1 : ℝ) ≤ k := by
      have : 0 < k := by exact_mod_cast hk0
      exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [hk.2, Real.two_pi_pos]
  · exact h5 i a hon ⟨hi, k, Ioo_subset_Icc_self hk⟩

/-- The ends of the arcs lie on the boundary circle. -/
theorem mem_sphere_right (h : D.MeetsInTwoArcs x r i i' a b a' b') : D i b ∈ sphere x r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hon : OnArc i a b i b := ⟨rfl, 0, by simp [h1.le]⟩
  refine le_antisymm ((h6 i b).2 (Or.inl hon)) (not_lt.1 fun hlt => ?_)
  rcases (h7 i b).1 hlt with ⟨-, k, hk⟩ | ⟨hi, k, hk⟩
  · have hk0 : (k : ℝ) < 0 := neg_of_mul_neg_left (by linarith [hk.2]) Real.two_pi_pos.le
    have hk1 : (k : ℝ) ≤ -1 := by
      have : k < 0 := by exact_mod_cast hk0
      exact_mod_cast (by omega : k ≤ -1)
    nlinarith [hk.1, Real.two_pi_pos]
  · exact h5 i b hon ⟨hi, k, Ioo_subset_Icc_self hk⟩

/-- Inner points of the arcs lie in the open disc. -/
theorem mem_ball_of_mem_Ioo (h : D.MeetsInTwoArcs x r i i' a b a' b') {t : ℝ} (ht : t ∈ Ioo a b) :
    D i t ∈ ball x r :=
  (h.2.2.2.2.2.2 i t).2 (Or.inl ⟨rfl, 0, by simpa using ht⟩)

/-- The points of the arcs lie in the closed disc. -/
theorem mem_closedBall_of_mem_Icc (h : D.MeetsInTwoArcs x r i i' a b a' b') {t : ℝ}
    (ht : t ∈ Icc a b) : D i t ∈ closedBall x r :=
  (h.2.2.2.2.2.1 i t).2 (Or.inl ⟨rfl, 0, by simpa using ht⟩)

variable (hfree : ∀ z ∈ D.crossings, z ∉ closedBall x r)

include hfree

/-- Two parameters of one point of the closed disc are the same. -/
theorem sameParam_of_eq {j l : Fin n} {s t : ℝ} (hs : D j s ∈ closedBall x r) (h : D j s = D l t) :
    SameParam j l s t := by
  by_contra hne
  exact hfree _ (D.mem_crossings h hne) hs

/-- The two arcs have no point in common. -/
theorem apply_ne_apply (h : D.MeetsInTwoArcs x r i i' a b a' b') {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a' b') : D i s ≠ D i' t := by
  intro heq
  obtain ⟨hi, k, hk⟩ := sameParam_of_eq hfree (mem_closedBall_of_mem_Icc h hs) heq
  refine h.2.2.2.2.1 i s ⟨rfl, 0, by simpa using hs⟩ ⟨hi, -k, ?_⟩
  rwa [show s + ((-k : ℤ) : ℝ) * (2 * Real.pi) = t by push_cast; linarith]

/-- An arc has no double point. -/
theorem injOn_arc (h : D.MeetsInTwoArcs x r i i' a b a' b') : InjOn (D i) (Icc a b) := by
  intro s hs t ht heq
  obtain ⟨-, k, hk⟩ := sameParam_of_eq hfree (mem_closedBall_of_mem_Icc h hs) heq
  have h1 := h.2.1
  have hk0 : k = 0 := by
    have h2 : (k : ℝ) < 1 := by
      by_contra hge
      nlinarith [Real.two_pi_pos, hs.2, ht.1, not_lt.1 hge]
    have h3 : (-1 : ℝ) < k := by
      by_contra hge
      nlinarith [Real.two_pi_pos, hs.1, ht.2, not_lt.1 hge]
    have h4 : k < 1 := by exact_mod_cast h2
    have h5 : -1 < k := by exact_mod_cast h3
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

/-- An arc crosses the disc in the sense of the complex plane. -/
theorem isCrosscut (h : D.MeetsInTwoArcs x r i i' a b a' b') :
    DiscArcs.IsCrosscut (fun t => planeToComplex (D i t)) (fun t => planeToComplex (deriv (D i) t))
      a b (planeToComplex x) r where
  lt := h.1
  hasDerivAt t := planeToComplex.hasFDerivAt.comp_hasDerivAt t
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  continuous_deriv := planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp))
  injOn s hs t ht hst := injOn_arc hfree h hs ht (planeToComplex_injective hst)
  norm_left := by
    rw [← map_sub, norm_planeToComplex, ← dist_eq_norm]
    exact mem_sphere_left h
  norm_right := by
    rw [← map_sub, norm_planeToComplex, ← dist_eq_norm]
    exact mem_sphere_right h
  norm_lt t ht := by
    rw [← map_sub, norm_planeToComplex, ← dist_eq_norm]
    exact mem_ball_of_mem_Ioo h ht

/-- What a disc without crossings contains of the diagram, as two arcs with their ends. -/
theorem hasArcsIn (h : D.MeetsInTwoArcs x r i i' a b a' b') :
    D.HasArcsIn x r ![D i a, D i' a'] ![D i b, D i' b'] := by
  refine ⟨hfree, ![i, i'], ![a, a'], ![b - a, b' - a'], ?_, ?_, ?_, fun j t ht => ?_⟩
  · intro k
    fin_cases k
    exacts [sub_pos.2 h.1, sub_pos.2 h.2.2.1]
  · intro k
    fin_cases k
    exacts [⟨rfl, by simp⟩, ⟨rfl, by simp⟩]
  · intro k
    fin_cases k
    · intro θ hθ
      exact mem_ball_of_mem_Ioo h ⟨by simpa using hθ.1, by simpa using lt_sub_iff_add_lt'.1 hθ.2⟩
    · intro θ hθ
      exact mem_ball_of_mem_Ioo (meetsInTwoArcs_swap h)
        ⟨by simpa using hθ.1, by simpa using lt_sub_iff_add_lt'.1 hθ.2⟩
  · rcases (h.2.2.2.2.2.1 j t).1 ht with h1 | h1
    · obtain ⟨θ, hθ, h2⟩ := onArc_iff.1 h1
      exact ⟨0, θ, hθ, h2⟩
    · obtain ⟨θ, hθ, h2⟩ := onArc_iff.1 h1
      exact ⟨1, θ, hθ, h2⟩

end Arcs

/-! ### The order of the four ends -/

/-- A point of the plane in polar coordinates about `x`, read in the complex plane. -/
theorem planeToComplex_polar (α : ℝ) :
    planeToComplex (x + !₂[r * Real.cos α, r * Real.sin α]) =
      circleMap (planeToComplex x) r α := by
  rw [map_add, circleMap, add_right_inj]
  apply Complex.ext
  · rw [planeToComplex_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp
  · rw [planeToComplex_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp

/-- A point of the plane given in polar coordinates about `x`. -/
theorem eq_of_planeToComplex_eq {y : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (h : planeToComplex y = circleMap (planeToComplex x) r α) :
    y = x + !₂[r * Real.cos α, r * Real.sin α] :=
  planeToComplex_injective (h.trans (planeToComplex_polar α).symm)

/-- Every point of a circle is seen from the centre under an angle counted from a given one. -/
theorem exists_angle {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ sphere x r) (φ : ℝ) :
    ∃ ψ ∈ Ico 0 (2 * Real.pi), planeToComplex y = circleMap (planeToComplex x) r (φ + ψ) := by
  refine DiscArcs.exists_angle ?_ φ
  rw [mem_sphere, dist_eq_norm, ← map_sub, norm_planeToComplex, ← dist_eq_norm]
  exact hy

section Saddle

variable {i₁ i₂ : Fin n} {j₁ j₂ : Fin m} {a₁ b₁ a₂ b₂ s₁ t₁ s₂ t₂ : ℝ}

/-- The arcs of `D` from the first to the last and from the third to the second of four points in
counterclockwise order face each other, so `D` and `D'` differ by a saddle
`Diagram.PlaneDiagram.IsSaddleIn`. -/
theorem isSaddleIn_of_lt (hfree : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (hfree' : ∀ z ∈ D'.crossings, z ∉ closedBall x r)
    (hD : D.MeetsInTwoArcs x r i₁ i₂ a₁ b₁ a₂ b₂) (hD' : D'.MeetsInTwoArcs x r j₁ j₂ s₁ t₁ s₂ t₂)
    (h1 : D' j₁ s₁ = D i₁ a₁) (h2 : D' j₁ t₁ = D i₂ b₂) (h3 : D' j₂ s₂ = D i₂ a₂)
    (h4 : D' j₂ t₂ = D i₁ b₁) (hag : LinkMovie.AgreeOutside x r D D') {φ θ₁ θ₂ θ₃ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₁ < θ₂) (hθ₃ : θ₂ < θ₃) (hθ₄ : θ₃ < 2 * Real.pi)
    (hA : planeToComplex (D i₁ a₁) = circleMap (planeToComplex x) r φ)
    (hB : planeToComplex (D i₁ b₁) = circleMap (planeToComplex x) r (φ + θ₃))
    (hA' : planeToComplex (D i₂ a₂) = circleMap (planeToComplex x) r (φ + θ₂))
    (hB' : planeToComplex (D i₂ b₂) = circleMap (planeToComplex x) r (φ + θ₁)) :
    D.IsSaddleIn D' x r := by
  have hr : 0 < r := by
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hD.1
    exact pos_of_mem_ball (mem_ball_of_mem_Ioo hD ht)
  have hne : ∀ (i : Fin n) (t : ℝ), planeToComplex (deriv (D i) t) ≠ 0 := fun i t h0 =>
    D.deriv_ne_zero i t (planeToComplex_injective (h0.trans (map_zero planeToComplex).symm))
  obtain ⟨hag1, hag2⟩ := agreeOutside_iff.1 hag
  refine ⟨hr, hag1, hag2, ![D i₁ a₁, D i₂ b₂, D i₂ a₂, D i₁ b₁],
    ⟨![φ, φ + θ₁, φ + θ₂, φ + θ₃], ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro k
    fin_cases k
    · simpa using hθ₁
    · simpa using hθ₂
    · simpa using hθ₃
  · simpa using hθ₄
  · intro k
    fin_cases k
    exacts [eq_of_planeToComplex_eq hA, eq_of_planeToComplex_eq hB', eq_of_planeToComplex_eq hA',
      eq_of_planeToComplex_eq hB]
  · exact hasArcsIn hfree hD
  · have := hasArcsIn hfree' hD'
    rwa [h1, h2, h3, h4] at this
  · obtain ⟨s, hs, t, ht, hseg, hc, hc'⟩ := DiscArcs.exists_right_segment (isCrosscut hfree hD)
      (isCrosscut hfree (meetsInTwoArcs_swap hD)) (hne i₁) (hne i₂)
      (fun s hs t ht h => apply_ne_apply hfree hD hs ht (planeToComplex_injective h)) hθ₁ hθ₂ hθ₃
      hθ₄ hA hB hA' hB'
    have hpt : ∀ u : ℝ, planeToComplex (D i₁ s) + u • (planeToComplex (D i₂ t) -
        planeToComplex (D i₁ s)) = planeToComplex (D i₁ s + u • (D i₂ t - D i₁ s)) := fun u => by
      simp only [map_add, map_sub, map_smul]
    rw [← map_sub, cross_planeToComplex] at hc hc'
    refine ⟨i₁, i₂, a₁, a₂, s - a₁, t - a₂, rfl, rfl, sub_pos.2 hs.1, sub_pos.2 ht.1,
      fun θ hθ => ?_, fun θ hθ => ?_, fun u hu j τ hjτ => ?_, ?_, ?_⟩
    · exact mem_ball_of_mem_Ioo hD ⟨by linarith [hθ.1], by linarith [hθ.2, hs.2]⟩
    · exact mem_ball_of_mem_Ioo (meetsInTwoArcs_swap hD)
        ⟨by linarith [hθ.1], by linarith [hθ.2, ht.2]⟩
    · rw [add_sub_cancel, add_sub_cancel] at hjτ
      -- the point lies in the disc, so on one of the arcs
      have hmem : D j τ ∈ closedBall x r := by
        rw [hjτ]
        have h5 := (convex_closedBall x r) (mem_closedBall_of_mem_Icc hD (Ioo_subset_Icc_self hs))
          (mem_closedBall_of_mem_Icc (meetsInTwoArcs_swap hD) (Ioo_subset_Icc_self ht))
          (show 0 ≤ 1 - u by linarith [hu.2]) hu.1.le (by ring)
        convert h5 using 1
        module
      rcases (hD.2.2.2.2.2.1 j τ).1 hmem with h5 | h5
      · obtain ⟨θ, hθ, hsame⟩ := onArc_iff.1 h5
        refine (hseg u hu).1 (a₁ + θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ?_
        rw [hpt, ← hjτ, D.apply_eq_of_sameParam hsame]
      · obtain ⟨θ, hθ, hsame⟩ := onArc_iff.1 h5
        refine (hseg u hu).2 (a₂ + θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ?_
        rw [hpt, ← hjτ, D.apply_eq_of_sameParam hsame]
    · rwa [add_sub_cancel, add_sub_cancel]
    · rwa [add_sub_cancel, add_sub_cancel]

/-- The ends of the second arc lie on one side of the ends of the first. -/
theorem lt_iff_lt (hfree : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (hD : D.MeetsInTwoArcs x r i₁ i₂ a₁ b₁ a₂ b₂) {φ θ ψ ψ' : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (hψ : ψ ∈ Ico 0 (2 * Real.pi)) (hψ' : ψ' ∈ Ico 0 (2 * Real.pi))
    (hA : planeToComplex (D i₁ a₁) = circleMap (planeToComplex x) r φ)
    (hB : planeToComplex (D i₁ b₁) = circleMap (planeToComplex x) r (φ + θ))
    (hA' : planeToComplex (D i₂ a₂) = circleMap (planeToComplex x) r (φ + ψ))
    (hB' : planeToComplex (D i₂ b₂) = circleMap (planeToComplex x) r (φ + ψ')) :
    0 < θ ∧ ψ ≠ θ ∧ ψ' ≠ θ ∧ (ψ < θ ↔ ψ' < θ) := by
  have hDs := meetsInTwoArcs_swap hD
  have hc := isCrosscut hfree hD
  have hc' := isCrosscut hfree hDs
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun h => hD.1.ne (injOn_arc hfree hD
    (left_mem_Icc.2 hD.1.le) (right_mem_Icc.2 hD.1.le)
    (planeToComplex_injective (by rw [hA, hB, ← h, add_zero])))
  refine ⟨hθ0, ?_, ?_, hc.lt_iff_lt hA hB ⟨hθ0, hθ.2⟩
    (K := (fun t => planeToComplex (D i₂ t)) '' Icc a₂ b₂)
    (isPreconnected_Icc.image _ hc'.continuous.continuousOn) ?_ hψ hψ'
    ⟨a₂, left_mem_Icc.2 hDs.1.le, hA'⟩ ⟨b₂, right_mem_Icc.2 hDs.1.le, hB'⟩⟩
  · rintro rfl
    exact apply_ne_apply hfree hD (right_mem_Icc.2 hD.1.le) (left_mem_Icc.2 hDs.1.le)
      (planeToComplex_injective (hB.trans hA'.symm))
  · rintro rfl
    exact apply_ne_apply hfree hD (right_mem_Icc.2 hD.1.le) (right_mem_Icc.2 hDs.1.le)
      (planeToComplex_injective (hB.trans hB'.symm))
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hc'.norm_le ht, ?_⟩
    rintro ⟨s, hs, hst⟩
    exact apply_ne_apply hfree hD hs ht (planeToComplex_injective hst)

end Saddle

/-- The two diagrams of a saddle may be exchanged. -/
theorem isSaddleIn_symm (h : LinkMovie.IsSaddleIn x r D D') : LinkMovie.IsSaddleIn x r D' D := by
  obtain ⟨hdis, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, hD, hD', h1, h2, h3, h4⟩, hag⟩ := h
  exact ⟨union_comm D.crossings _ ▸ hdis, ⟨j₁, j₂, s₁, t₁, s₂, t₂, i₁, i₂, a₁, b₁, a₂, b₂, hD', hD,
    h1.symm, h4.symm, h3.symm, h2.symm⟩, hag.symm⟩

/-- A saddle `Diagram.PlaneDiagram.IsSaddleIn` is a saddle `Published.LinkMovie.IsSaddleIn`. -/
theorem isSaddleIn_of_isSaddleIn (h : D.IsSaddleIn D' x r) : LinkMovie.IsSaddleIn x r D D' := by
  obtain ⟨hr, h1, h2, a, ha, hD, hD', -⟩ := h
  have hinj := ha.injective hr
  have hsph := ha.mem_sphere hr.le
  obtain ⟨i₁, i₂, a₁, b₁, a₂, b₂, hM, e1, e2, e3, e4⟩ := exists_meetsInTwoArcs hD
    (fun k => by fin_cases k <;> exact hsph _) (fun k => by fin_cases k <;> exact hsph _)
    (hinj.ne (by decide)) (fun k l => by fin_cases k <;> fin_cases l <;> exact hinj.ne (by decide))
  obtain ⟨j₁, j₂, s₁, t₁, s₂, t₂, hM', f1, f2, f3, f4⟩ := exists_meetsInTwoArcs hD'
    (fun k => by fin_cases k <;> exact hsph _) (fun k => by fin_cases k <;> exact hsph _)
    (hinj.ne (by decide)) (fun k l => by fin_cases k <;> fin_cases l <;> exact hinj.ne (by decide))
  refine ⟨disjoint_left.2 ?_, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, hM, hM',
    f1.trans e1.symm, f2.trans e4.symm, f3.trans e3.symm, f4.trans e2.symm⟩,
    agreeOutside_iff.2 ⟨h1, h2⟩⟩
  rintro z (hz | hz)
  exacts [hD.1 z hz, hD'.1 z hz]

/-- **The saddles of plane diagrams.**  The saddle `Published.LinkMovie.IsSaddleIn`, in which the
arcs of a disc are joined again the other way, is the saddle `Diagram.PlaneDiagram.IsSaddleIn`, in
which moreover the two arcs of the first diagram are joined by a straight segment on their right,
read in one of its two directions.  So the order of the four ends on the circle and the segment are
there for all saddles, in one of the two diagrams. -/
theorem isSaddleIn_iff :
    LinkMovie.IsSaddleIn x r D D' ↔ D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r := by
  refine ⟨fun h => ?_, fun h => h.elim isSaddleIn_of_isSaddleIn
    fun h => isSaddleIn_symm (isSaddleIn_of_isSaddleIn h)⟩
  obtain ⟨hdis, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, hD, hD', h1, h2, h3, h4⟩, hag⟩ := h
  have hfree : ∀ z ∈ D.crossings, z ∉ closedBall x r := fun z hz =>
    disjoint_left.1 hdis (Or.inl hz)
  have hfree' : ∀ z ∈ D'.crossings, z ∉ closedBall x r := fun z hz =>
    disjoint_left.1 hdis (Or.inr hz)
  have hDs := meetsInTwoArcs_swap hD
  have hDs' := meetsInTwoArcs_swap hD'
  -- the angles of the four ends
  obtain ⟨φ, -, hA⟩ := exists_angle (mem_sphere_left hD) 0
  rw [zero_add] at hA
  obtain ⟨β, hβ, hB⟩ := exists_angle (mem_sphere_right hD) φ
  obtain ⟨α', hα', hA'⟩ := exists_angle (mem_sphere_left hDs) φ
  obtain ⟨β', hβ', hB'⟩ := exists_angle (mem_sphere_right hDs) φ
  obtain ⟨hβ0, hne1, hne2, hiff⟩ := lt_iff_lt hfree hD hβ hα' hβ' hA hB hA' hB'
  obtain ⟨hβ0', hne3, -, hiff'⟩ := lt_iff_lt hfree' hD' hβ' hα' hβ (by rw [h1, hA])
    (by rw [h2, hB']) (by rw [h3, hA']) (by rw [h4, hB])
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have h5 := hiff.1 hlt
    have h6 := lt_of_le_of_ne (not_lt.1 (mt hiff'.1 h5.not_gt)) hne3.symm
    exact Or.inl (isSaddleIn_of_lt hfree hfree' hD hD' h1 h2 h3 h4 hag hβ0' h6 hlt hβ.2 hA hB hA'
      hB')
  · have h5 := lt_of_le_of_ne (not_lt.1 (mt hiff.2 hgt.not_gt)) hne2.symm
    have h6 := hiff'.2 h5
    exact Or.inr (isSaddleIn_of_lt hfree' hfree hD' hD h1.symm h4.symm h3.symm h2.symm hag.symm hβ0
      hgt h6 hβ'.2 (by rw [h1, hA]) (by rw [h2, hB']) (by rw [h3, hA']) (by rw [h4, hB]))

/-! ### The side of the band -/

/-- A curve that enters the open disc from the circle does so at the beginning of one of the two
arcs. -/
theorem sameParam_of_forall_mem_ball {i₁ i₂ j : Fin n} {a₁ b₁ a₂ b₂ u ε : ℝ}
    (hD : D.MeetsInTwoArcs x r i₁ i₂ a₁ b₁ a₂ b₂) (hu : D j u ∈ sphere x r) (hε : 0 < ε)
    (hin : ∀ θ ∈ Ioc 0 ε, D j (u + θ) ∈ ball x r) :
    SameParam j i₁ u a₁ ∧ a₁ + ε < b₁ ∨ SameParam j i₂ u a₂ ∧ a₂ + ε < b₂ := by
  have hsph : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ sphere x r → y ∉ ball x r := fun hy hy' =>
    (mem_ball.1 hy').ne (mem_sphere.1 hy)
  have key : ∀ {i i' : Fin n} {a b a' b' : ℝ}, D.MeetsInTwoArcs x r i i' a b a' b' →
      InArc i a b j (u + ε) → SameParam j i u a ∧ a + ε < b := by
    rintro i i' a b a' b' h ⟨rfl, k, hk⟩
    have hper : ∀ t : ℝ, D j (t + k * (2 * Real.pi)) = D j t := (D.periodic j).int_mul k
    have hka : u + k * (2 * Real.pi) = a := by
      rcases lt_trichotomy (u + k * (2 * Real.pi)) a with h1 | h1 | h1
      · refine absurd (hin (a - (u + k * (2 * Real.pi))) ⟨by linarith, by linarith [hk.1]⟩) ?_
        rw [← hper, show u + (a - (u + k * (2 * Real.pi))) + k * (2 * Real.pi) = a by ring]
        exact hsph (mem_sphere_left h)
      · exact h1
      · refine absurd hu fun hu => hsph hu ?_
        rw [← hper]
        exact mem_ball_of_mem_Ioo h ⟨h1, by linarith [hk.2]⟩
    exact ⟨⟨rfl, -k, by push_cast; linarith⟩, by linarith [hk.2]⟩
  rcases (hD.2.2.2.2.2.2 j (u + ε)).1 (hin ε ⟨hε, le_rfl⟩) with h | h
  exacts [Or.inl (key hD h), Or.inr (key (meetsInTwoArcs_swap hD) h)]

/-- If the second arc lies on the left of the first, no segment joins them on the right of the
first. -/
theorem not_planeDet_neg {i₁ i₂ : Fin n} {a₁ b₁ a₂ b₂ s t : ℝ}
    (hfree : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (hD : D.MeetsInTwoArcs x r i₁ i₂ a₁ b₁ a₂ b₂) (hs : s ∈ Ioo a₁ b₁) (ht : t ∈ Ioo a₂ b₂)
    (hseg : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j τ, D j τ ≠ D i₁ s + u • (D i₂ t - D i₁ s)) {φ θ ψ : ℝ}
    (hθ : 0 < θ) (hθψ : θ ≤ ψ) (hψ : ψ < 2 * Real.pi)
    (hA : planeToComplex (D i₁ a₁) = circleMap (planeToComplex x) r φ)
    (hB : planeToComplex (D i₁ b₁) = circleMap (planeToComplex x) r (φ + θ))
    (hA' : planeToComplex (D i₂ a₂) = circleMap (planeToComplex x) r (φ + ψ)) :
    ¬ planeDet (deriv (D i₁) s) (D i₂ t - D i₁ s) < 0 := by
  intro hneg
  have hDs := meetsInTwoArcs_swap hD
  have hc := isCrosscut hfree hD
  have hc' := isCrosscut hfree hDs
  refine hθψ.not_gt ((hc.cross_neg_iff hA hB ⟨hθ, hθψ.trans_lt hψ⟩
    (K := (fun t => planeToComplex (D i₂ t)) '' Icc a₂ b₂)
    (isPreconnected_Icc.image _ hc'.continuous.continuousOn) ?_ ⟨hθ.le.trans hθψ, hψ⟩
    ⟨a₂, left_mem_Icc.2 hDs.1.le, hA'⟩ hs (w := planeToComplex (D i₂ t - D i₁ s)) ?_ ?_
    ⟨t, Ioo_subset_Icc_self ht, by rw [map_sub]; ring⟩).1 ?_)
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hc'.norm_le ht, ?_⟩
    rintro ⟨s, hs, hst⟩
    exact apply_ne_apply hfree hD hs ht (planeToComplex_injective hst)
  · rw [cross_planeToComplex]
    exact hneg.ne
  · rintro u hu ⟨v, hv, huv⟩
    have h1 : D i₁ v = D i₁ s + u • (D i₂ t - D i₁ s) := by
      refine planeToComplex_injective (huv.trans ?_)
      rw [map_add, map_smul, Complex.real_smul]
    rcases eq_or_lt_of_le hu.2 with rfl | h2
    · refine apply_ne_apply hfree hD hv (Ioo_subset_Icc_self ht) ?_
      rw [h1, one_smul, add_sub_cancel]
    · exact hseg u ⟨hu.1, h2⟩ i₁ v h1
  · rwa [cross_planeToComplex]

/-- **Which saddles have their band on the right.**  The saddle `Diagram.PlaneDiagram.IsSaddleIn`
from `D` to `D'` is the saddle `Published.LinkMovie.IsSaddleIn` with one more condition: the two
arcs of `D`, entered at two different points of the circle, are joined by a straight segment on
their right. -/
theorem isSaddleIn_iff_hasRightBridgeIn :
    D.IsSaddleIn D' x r ↔ LinkMovie.IsSaddleIn x r D D' ∧
      ∃ p₀ ∈ sphere x r, ∃ p₁ ∈ sphere x r, p₀ ≠ p₁ ∧ D.HasRightBridgeIn x r p₀ p₁ := by
  constructor
  · intro h
    refine ⟨isSaddleIn_of_isSaddleIn h, ?_⟩
    obtain ⟨hr, -, -, a, ha, -, -, hb⟩ := h
    exact ⟨a 0, ha.mem_sphere hr.le 0, a 2, ha.mem_sphere hr.le 2, (ha.injective hr).ne (by decide),
      hb⟩
  · rintro ⟨h, p₀, hp₀, p₁, hp₁, hne, i₀, i₁, s₀, s₁, θ₀, θ₁, e₀, e₁, hθ₀, hθ₁, hin₀, hin₁, hseg,
      hdet₀, hdet₁⟩
    refine (isSaddleIn_iff.1 h).resolve_right fun h' => ?_
    obtain ⟨hr, -, -, a, ha, -, hD, -⟩ := h'
    have hinj := ha.injective hr
    have hsph := ha.mem_sphere hr.le
    obtain ⟨j₁, j₂, a₁, b₁, a₂, b₂, hM, f1, f2, f3, f4⟩ := exists_meetsInTwoArcs hD
      (fun k => by fin_cases k <;> exact hsph _) (fun k => by fin_cases k <;> exact hsph _)
      (hinj.ne (by decide))
      (fun k l => by fin_cases k <;> fin_cases l <;> exact hinj.ne (by decide))
    obtain ⟨α, hα, hα3, hpol⟩ := ha
    have hang : ∀ k, planeToComplex (a k) = circleMap (planeToComplex x) r (α k) := fun k => by
      rw [hpol k, planeToComplex_polar]
    have h01 : α 0 < α 1 := hα (by decide)
    have h12 : α 1 < α 2 := hα (by decide)
    have h23 : α 2 < α 3 := hα (by decide)
    have hshift : ∀ {i j : Fin n} {s t : ℝ} (θ : ℝ), SameParam i j s t →
        SameParam i j (s + θ) (t + θ) := fun θ h => ⟨h.1, h.2.imp fun k hk => by linarith⟩
    -- the segment goes from the arc that begins at `a 0` to the other one
    have key : ∀ {i i' : Fin n} {s s' θ θ' : ℝ}, SameParam i j₁ s a₁ → a₁ + θ < b₁ → 0 < θ →
        SameParam i' j₂ s' a₂ → a₂ + θ' < b₂ → 0 < θ' →
        (∀ u ∈ Ioo (0 : ℝ) 1, ∀ j τ,
          D j τ ≠ D i (s + θ) + u • (D i' (s' + θ') - D i (s + θ))) →
        ¬ planeDet (deriv (D i) (s + θ)) (D i' (s' + θ') - D i (s + θ)) < 0 := by
      intro i i' s s' θ θ' h1 h2 h3 h4 h5 h6 hseg
      rw [D.apply_eq_of_sameParam (hshift θ h1), D.apply_eq_of_sameParam (hshift θ' h4)] at hseg ⊢
      rw [D.deriv_eq_of_sameParam (hshift θ h1)]
      refine not_planeDet_neg (φ := α 0) (θ := α 1 - α 0) (ψ := α 2 - α 0) hD.1 hM
        ⟨by linarith, h2⟩ ⟨by linarith, h5⟩ hseg (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
      · rw [f1]
        exact hang 0
      · rw [f2, add_sub_cancel]
        exact hang 1
      · rw [f3, add_sub_cancel]
        exact hang 2
    rcases sameParam_of_forall_mem_ball hM (e₀ ▸ hp₀) hθ₀ hin₀ with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rcases sameParam_of_forall_mem_ball hM (e₁ ▸ hp₁) hθ₁ hin₁ with ⟨g3, g4⟩ | ⟨g3, g4⟩
    · exact hne (by rw [← e₀, ← e₁, D.apply_eq_of_sameParam g1, D.apply_eq_of_sameParam g3])
    · exact key g1 g2 hθ₀ g3 g4 hθ₁ hseg hdet₀
    · refine key g3 g4 hθ₁ g1 g2 hθ₀ (fun u hu j τ hjτ => ?_) hdet₁
      refine hseg (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ j τ (hjτ.trans ?_)
      module
    · exact hne (by rw [← e₀, ← e₁, D.apply_eq_of_sameParam g1, D.apply_eq_of_sameParam g3])

end Published.Links.PlaneSaddle
