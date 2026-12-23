/-
Access to the end point of an arc of the plane from its complement.
-/
import Canon.Lemmas.Jordan.Access

/-!
# Access to the end point of an arc

The complement of an arc of the plane is uniformly locally connected at each end point of the
arc.  This follows from Janiszewski's theorem, applied to the arc and to the union of a circle
about the end point with a subarc that contains the part of the arc outside the circle.  Hence
an end point of an arc is the end point of a second arc that meets the first one in this point
only.  For an arc in the closed unit disc that starts at the centre and meets the unit circle at
most in its other end point, the second arc can be chosen to run from the centre through the open
disc to any other point of the circle.

## Main statements

* `Jordan.IsArc.mem_closure_compl`: the complement of an arc accumulates at its end point.
* `Jordan.IsArc.exists_forall_mem_connectedComponentIn_compl_inter_ball`: uniform local
  connectedness of the complement at the end point.
* `Jordan.IsArc.exists_isArc_compl`: the end point is accessible from the complement.
* `Jordan.IsArc.isPreconnected_ball_diff`: an arc that meets the unit circle in at most one point
  does not separate the open unit disc.
* `Jordan.IsArc.exists_isArc_ball`: a second arc from the centre to the circle.
-/

open Set Metric

namespace Jordan

/-- A connected set that does not meet a sphere and has a point in the open ball lies in the open
ball. -/
theorem subset_ball_of_isPreconnected {E : Type*} [PseudoMetricSpace E] {C : Set E}
    (hC : IsPreconnected C) {p : E} {ε : ℝ} (hS : Disjoint C (sphere p ε)) {x : E} (hxC : x ∈ C)
    (hx : x ∈ ball p ε) : C ⊆ ball p ε := by
  refine IsPreconnected.subset_left_of_subset_union (u := ball p ε) (v := (closedBall p ε)ᶜ)
    isOpen_ball isClosed_closedBall.isOpen_compl
    (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => ?_) ⟨x, hxC, hx⟩ hC
  rcases lt_trichotomy (dist z p) ε with h | h | h
  · exact Or.inl (mem_ball.2 h)
  · exact absurd (mem_sphere.2 h) fun h' => hS.le_bot ⟨hz, h'⟩
  · exact Or.inr fun hcl => absurd (mem_closedBall.1 hcl) (not_le.2 h)

/-- Around the first end point of an arc, the rest of the arc lies on a subarc that does not pass
through this end point. -/
theorem IsArc.exists_isArc_subset_of_notMem {X : Type*} [PseudoMetricSpace X] {a : Set X}
    {p q : X} (ha : IsArc a p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Set X) (x : X), IsArc A x q ∧ A ⊆ a ∧ p ∉ A ∧ a ⊆ A ∪ ball p ε := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := ha
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨w, hw, hwball⟩ := Metric.continuousOn_iff.1 hγ 0 h0 ε hε
  have hm : 0 < min w 1 := lt_min hw one_pos
  have ht1 : min w 1 / 2 < 1 := by linarith [min_le_right w 1]
  have htw : min w 1 / 2 < w := by linarith [min_le_left w 1]
  have hsub : Icc (min w 1 / 2) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨γ '' Icc (min w 1 / 2) 1, γ (min w 1 / 2),
    IsArc.of_Icc ht1 (hγ.mono hsub) (hinj.mono hsub), image_mono hsub, ?_, ?_⟩
  · rintro ⟨t, ht, hteq⟩
    have h := hinj (hsub ht) h0 hteq
    linarith [ht.1]
  · rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t (min w 1 / 2) with hlt | hge
    · right
      rw [mem_ball]
      refine hwball t ht ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith
    · exact Or.inl ⟨t, ⟨hge, ht.2⟩, rfl⟩

/-- The complement of an arc of the plane accumulates at the first end point of the arc. -/
theorem IsArc.mem_closure_compl {a : Set ℂ} {p q : ℂ} (ha : IsArc a p q) : p ∈ closure aᶜ := by
  by_contra hp
  rw [closure_compl, mem_compl_iff, not_not] at hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  obtain ⟨A, x, hA, hAa, hpA, haA⟩ := ha.exists_isArc_subset_of_notMem (half_pos hr)
  -- a circle about the end point lies on the subarc, which then separates the plane
  have hS : sphere p (r / 2) ⊆ A := by
    intro z hz
    have hza : z ∈ a := interior_subset (hball (by rw [mem_ball, mem_sphere.1 hz]; linarith))
    rcases haA hza with h | h
    · exact h
    · exact absurd (mem_sphere.1 hz) (mem_ball.1 h).ne
  have hsub : Aᶜ ⊆ ball p (r / 2) :=
    subset_ball_of_isPreconnected hA.isPreconnected_compl
      (disjoint_left.2 fun z hz hz' => hz (hS hz')) hpA (mem_ball_self (half_pos hr))
  obtain ⟨R, hR⟩ := hA.isCompact.isBounded.subset_closedBall p
  have hM : 0 ≤ max R r + 1 := by linarith [le_max_right R r]
  have hdist : dist (p + ((max R r + 1 : ℝ) : ℂ)) p = max R r + 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hM]
  have hfar : p + ((max R r + 1 : ℝ) : ℂ) ∉ A := fun h => by
    have h1 := mem_closedBall.1 (hR h)
    rw [hdist] at h1
    linarith [le_max_left R r]
  have h2 := mem_ball.1 (hsub hfar)
  rw [hdist] at h2
  linarith [le_max_right R r]

/-- **The complement of an arc is uniformly locally connected at an end point.**  Two points of
the complement that are close to the first end point of the arc lie in one component of the part
of the complement close to this end point. -/
theorem IsArc.exists_forall_mem_connectedComponentIn_compl_inter_ball {a : Set ℂ} {p q : ℂ}
    (ha : IsArc a p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ aᶜ ∩ ball p δ, ∀ y ∈ aᶜ ∩ ball p δ,
      y ∈ connectedComponentIn (aᶜ ∩ ball p ε) x := by
  obtain ⟨A, x₀, hA, hAa, hpA, haA⟩ := ha.exists_isArc_subset_of_notMem hε
  have hd : 0 < infDist p A := (hA.isClosed.notMem_iff_infDist_pos ⟨x₀, hA.left_mem⟩).1 hpA
  refine ⟨min ε (infDist p A), lt_min hε hd, fun x hx y hy => ?_⟩
  -- Janiszewski's theorem for the arc and the union of the subarc with a circle
  have hK₂ : IsCompact (A ∪ sphere p ε) := hA.isCompact.union (isCompact_sphere _ _)
  have hint : a ∩ (A ∪ sphere p ε) = A := by
    ext z
    constructor
    · rintro ⟨hza, hzA | hzS⟩
      · exact hzA
      · rcases haA hza with h | h
        · exact h
        · exact absurd (mem_sphere.1 hzS) (mem_ball.1 h).ne
    · exact fun hz => ⟨hAa hz, Or.inl hz⟩
  have hball : ball p (min ε (infDist p A)) ⊆ (A ∪ sphere p ε)ᶜ := by
    rintro z hz (h | h)
    · have h1 : infDist p A ≤ dist p z := infDist_le_dist_of_mem h
      have h2 : dist z p < infDist p A := (mem_ball.1 hz).trans_le (min_le_right _ _)
      rw [dist_comm] at h1
      linarith
    · have h2 : dist z p < ε := (mem_ball.1 hz).trans_le (min_le_left _ _)
      exact h2.ne (mem_sphere.1 h)
  have h1 : y ∈ connectedComponentIn aᶜ x :=
    ha.isPreconnected_compl.subset_connectedComponentIn hx.1 Subset.rfl hy.1
  have h2 : y ∈ connectedComponentIn (A ∪ sphere p ε)ᶜ x :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn hx.2 hball hy.2
  have h3 := mem_connectedComponentIn_union ha.isCompact hK₂
    (by rw [hint]; exact hA.isPreconnected) h1 h2
  -- the component of `x` in the complement of the union lies in the disc
  have hxC : x ∈ connectedComponentIn (a ∪ (A ∪ sphere p ε))ᶜ x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h3⟩)
  have hCsub : connectedComponentIn (a ∪ (A ∪ sphere p ε))ᶜ x ⊆ (a ∪ (A ∪ sphere p ε))ᶜ :=
    connectedComponentIn_subset _ _
  have hCball : connectedComponentIn (a ∪ (A ∪ sphere p ε))ᶜ x ⊆ ball p ε :=
    subset_ball_of_isPreconnected isPreconnected_connectedComponentIn
      (disjoint_left.2 fun z hz hz' => hCsub hz (Or.inr (Or.inr hz'))) hxC
      (ball_subset_ball (min_le_left _ _) hx.2)
  have hsub : connectedComponentIn (a ∪ (A ∪ sphere p ε))ᶜ x ⊆ aᶜ ∩ ball p ε := fun z hz =>
    ⟨fun h => hCsub hz (Or.inl h), hCball hz⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hsub h3

/-- **The end point of an arc is accessible from the complement of the arc.**  The first end
point of an arc of the plane is the end point of arbitrarily short arcs that otherwise do not
meet the arc. -/
theorem IsArc.exists_isArc_compl {a : Set ℂ} {p q : ℂ} (ha : IsArc a p q) {ε : ℝ}
    (hε : 0 < ε) : ∃ x ∈ aᶜ, ∃ A, IsArc A x p ∧ A ⊆ (aᶜ ∪ {p}) ∩ ball p ε :=
  exists_isArc_of_forall_mem_connectedComponentIn ha.isClosed.isOpen_compl
    (fun h => h ha.left_mem) ha.mem_closure_compl
    (fun _ hr => ha.exists_forall_mem_connectedComponentIn_compl_inter_ball hr) hε

/-- An arc of the plane that meets the unit circle in at most one point does not separate the
open unit disc. -/
theorem IsArc.isPreconnected_ball_diff {a : Set ℂ} {p q : ℂ} (ha : IsArc a p q)
    (h : (a ∩ sphere (0 : ℂ) 1).Subsingleton) : IsPreconnected (ball (0 : ℂ) 1 \ a) := by
  rcases (ball (0 : ℂ) 1 \ a).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]
    exact isPreconnected_empty
  have key : ball (0 : ℂ) 1 \ a ⊆ connectedComponentIn (ball (0 : ℂ) 1 \ a) x := by
    intro y hy
    have h1 : y ∈ connectedComponentIn aᶜ x :=
      ha.isPreconnected_compl.subset_connectedComponentIn hx.2 Subset.rfl hy.2
    have hballS : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) 1)ᶜ := fun z hz hz' =>
      (mem_ball.1 hz).ne (mem_sphere.1 hz')
    have h2 : y ∈ connectedComponentIn (sphere (0 : ℂ) 1)ᶜ x :=
      (convex_ball _ _).isPreconnected.subset_connectedComponentIn hx.1 hballS hy.1
    have h3 := mem_connectedComponentIn_union ha.isCompact (isCompact_sphere _ _)
      h.isPreconnected h1 h2
    have hxC : x ∈ connectedComponentIn (a ∪ sphere (0 : ℂ) 1)ᶜ x :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h3⟩)
    have hCsub : connectedComponentIn (a ∪ sphere (0 : ℂ) 1)ᶜ x ⊆ (a ∪ sphere (0 : ℂ) 1)ᶜ :=
      connectedComponentIn_subset _ _
    have hCball : connectedComponentIn (a ∪ sphere (0 : ℂ) 1)ᶜ x ⊆ ball 0 1 :=
      subset_ball_of_isPreconnected isPreconnected_connectedComponentIn
        (disjoint_left.2 fun z hz hz' => hCsub hz (Or.inr hz')) hxC hx.1
    have hsub : connectedComponentIn (a ∪ sphere (0 : ℂ) 1)ᶜ x ⊆ ball (0 : ℂ) 1 \ a :=
      fun z hz => ⟨hCball hz, fun h => hCsub hz (Or.inl h)⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hsub h3
  rw [Subset.antisymm key (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- **A second arc from the centre.**  Let `a` be an arc from the centre of the unit disc to a
point `q` which otherwise runs in the open disc.  Every point `q'` of the unit circle other than
`q` is the end point of an arc from the centre which otherwise runs in the open disc and meets
`a` in the centre only. -/
theorem IsArc.exists_isArc_ball {a : Set ℂ} {q q' : ℂ} (ha : IsArc a 0 q)
    (hball : a ⊆ ball 0 1 ∪ {q}) (hq' : ‖q'‖ = 1) (hne : q' ≠ q) :
    ∃ b, IsArc b 0 q' ∧ b ⊆ ball 0 1 ∪ {q'} ∧ a ∩ b = {0} := by
  have hW : IsOpen (ball (0 : ℂ) 1 \ a) := isOpen_ball.sdiff ha.isClosed
  have hmemS : ∀ z ∈ a ∩ sphere (0 : ℂ) 1, z = q := fun z hz =>
    (hball hz.1).resolve_left fun h => (mem_ball.1 h).ne (mem_sphere.1 hz.2)
  have hconn : IsPreconnected (ball (0 : ℂ) 1 \ a) :=
    ha.isPreconnected_ball_diff fun z hz w hw => (hmemS z hz).trans (hmemS w hw).symm
  have hq'a : q' ∉ a := fun h => hne (hmemS q' ⟨h, mem_sphere_zero_iff_norm.2 hq'⟩)
  have h0q' : (0 : ℂ) ≠ q' := fun h => by
    rw [← h, norm_zero] at hq'
    exact zero_ne_one hq'
  -- access to the centre
  obtain ⟨x, hx, A, hA, hAsub⟩ := ha.exists_isArc_compl one_pos
  have hxW : x ∈ ball (0 : ℂ) 1 \ a := ⟨(hAsub hA.left_mem).2, hx⟩
  have hAW : A ⊆ ball (0 : ℂ) 1 \ a ∪ {0} := fun z hz =>
    (hAsub hz).1.elim (fun h => Or.inl ⟨(hAsub hz).2, h⟩) Or.inr
  -- access to the point of the circle along a radius
  obtain ⟨η, hη, hηa⟩ := Metric.isOpen_iff.1 ha.isClosed.isOpen_compl q' hq'a
  have hm : 0 < min η 1 := lt_min hη one_pos
  have hc1 : 1 - min η 1 / 2 < 1 := by linarith
  have hc0 : 0 < 1 - min η 1 / 2 := by linarith [min_le_right η 1]
  have hcη : 1 - (1 - min η 1 / 2) < η := by linarith [min_le_left η 1]
  have hseg : ∀ z ∈ segment ℝ (((1 - min η 1 / 2 : ℝ) : ℂ) * q') q',
      ∃ t : ℝ, 1 - min η 1 / 2 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ) * q' := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨u * (1 - min η 1 / 2) + v, by nlinarith, by nlinarith, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * q'‖ = t := fun t ht => by
    rw [norm_mul, hq', mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have hx₀ : ((1 - min η 1 / 2 : ℝ) : ℂ) * q' ≠ q' := fun h => by
    have h1 := hnorm _ hc0.le
    rw [h, hq'] at h1
    linarith
  have hB := isArc_segment hx₀
  have hBW : segment ℝ (((1 - min η 1 / 2 : ℝ) : ℂ) * q') q' ⊆ ball (0 : ℂ) 1 \ a ∪ {q'} := by
    intro z hz
    obtain ⟨t, htc, ht1, rfl⟩ := hseg z hz
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · right
      simp
    · left
      refine ⟨?_, hηa ?_⟩
      · rw [mem_ball_zero_iff, hnorm t (by linarith)]
        exact hlt
      · have hsub : (t : ℂ) * q' - q' = -(((1 - t : ℝ) : ℂ) * q') := by
          push_cast
          ring
        rw [mem_ball, dist_eq_norm, hsub, norm_neg, hnorm _ (by linarith)]
        linarith
  have hx₀W : ((1 - min η 1 / 2 : ℝ) : ℂ) * q' ∈ ball (0 : ℂ) 1 \ a :=
    (hBW hB.left_mem).resolve_right hx₀
  obtain ⟨L, hL, hLsub⟩ := exists_isArc_subset_union_pair hW hconn h0q'
    (fun h => h.2 ha.left_mem) ⟨x, hxW, A, hA, hAW⟩ ⟨_, hx₀W, _, hB, hBW⟩
  refine ⟨L, hL, fun z hz => ?_, ?_⟩
  · rcases hLsub hz with h | h | h
    · exact Or.inl h.1
    · exact Or.inl (h ▸ mem_ball_self one_pos)
    · exact Or.inr h
  · ext z
    constructor
    · rintro ⟨hza, hzL⟩
      rcases hLsub hzL with h | h | h
      · exact absurd hza h.2
      · exact h
      · exact absurd (h ▸ hza) hq'a
    · rintro rfl
      exact ⟨ha.left_mem, hL.left_mem⟩

end Jordan
