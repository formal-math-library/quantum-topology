/-
Access to the points of a Jordan curve from its inside and from its outside.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CurveTheorem

/-!
# Accessible points and crosscuts of a Jordan curve

Let `J` be the range of a continuous injective map from the circle to the plane.  The complement
of `J` is uniformly locally connected at every point of `J`: two points of one component of the
complement that are close to a point `c` of `J` are joined inside that component close to `c`.
This follows from Janiszewski's theorem, applied to `J` and to the union of a circle about `c`
with an arc of `J` that contains the part of `J` outside the circle.  Hence every point of `J` is
the end point of an arc that otherwise runs in the inside of `J`, arbitrarily close to the point,
and any two points of `J` are the end points of a crosscut: an arc that otherwise runs in the
inside.  The same holds for the outside.

## Main statements

* `Jordan.exists_forall_mem_connectedComponentIn_compl_inter_ball`: uniform local connectedness
  of the complement, with `Jordan.exists_forall_mem_connectedComponentIn_inside_inter_ball` and
  `Jordan.exists_forall_mem_connectedComponentIn_outside_inter_ball` for the two components.
* `Jordan.exists_isArc_inside_of_mem_range`, `Jordan.exists_isArc_outside_of_mem_range`: every
  point of the curve is accessible.
* `Jordan.exists_isArc_crosscut_inside`, `Jordan.exists_isArc_crosscut_outside`: crosscuts with
  prescribed end points.
* `Jordan.exists_isArc_crosscut_inside_ball`: short crosscuts between nearby points.
-/

open Set Metric

namespace Jordan

section Crosscut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two points outside an open connected set `W`, each the end point of an arc that otherwise
runs in `W`, are the end points of an arc that otherwise runs in `W`. -/
theorem exists_isArc_subset_union_pair {W : Set E} (hW : IsOpen W) (hconn : IsPreconnected W)
    {p q : E} (hpq : p ≠ q) (hp : p ∉ W)
    (hpa : ∃ x ∈ W, ∃ A, IsArc A x p ∧ A ⊆ W ∪ {p})
    (hqa : ∃ x ∈ W, ∃ A, IsArc A x q ∧ A ⊆ W ∪ {q}) :
    ∃ L, IsArc L p q ∧ L ⊆ W ∪ {p, q} := by
  obtain ⟨x, hx, A, hA, hAW⟩ := hpa
  obtain ⟨y, hy, B, hB, hBW⟩ := hqa
  have hpy : p ≠ y := fun h => hp (h ▸ hy)
  obtain ⟨N, hNW, hN⟩ : ∃ N ⊆ W ∪ {p}, IsArc N p y := by
    by_cases hxy : x = y
    · exact ⟨A, hAW, hxy ▸ hA.symm⟩
    · obtain ⟨M, hMW, hM⟩ := exists_isArc_subset_of_isOpen hW hconn hx hy hxy
      obtain ⟨N, hNsub, hN⟩ := hA.symm.exists_subset_union hM hpy
      exact ⟨N, hNsub.trans (union_subset hAW (hMW.trans subset_union_left)), hN⟩
  obtain ⟨L, hLsub, hL⟩ := hN.exists_subset_union hB hpq
  have hsubp : W ∪ {p} ⊆ W ∪ {p, q} :=
    union_subset_union_right _ (singleton_subset_iff.2 (mem_insert _ _))
  have hsubq : W ∪ {q} ⊆ W ∪ {p, q} :=
    union_subset_union_right _ (singleton_subset_iff.2 (mem_insert_of_mem _ rfl))
  exact ⟨L, hL, hLsub.trans (union_subset (hNW.trans hsubp) (hBW.trans hsubq))⟩

/-- Let the points `p` and `q` outside an open set `W` be accessible from `W` by arbitrarily
short arcs, and let any two points of `W` closer to `p` than `δ` lie in one component of the part
of `W` closer to `p` than `ε`.  If `q` is closer to `p` than `δ`, then `p` and `q` are the end
points of an arc that otherwise runs in the part of `W` closer to `p` than `ε`. -/
theorem exists_isArc_subset_union_pair_inter_ball {W : Set E} (hW : IsOpen W) {p q : E}
    (hpq : p ≠ q) (hp : p ∉ W) {δ ε : ℝ} (hδε : δ ≤ ε) (hqδ : q ∈ ball p δ)
    (hloc : ∀ x ∈ W ∩ ball p δ, ∀ y ∈ W ∩ ball p δ, y ∈ connectedComponentIn (W ∩ ball p ε) x)
    (hpa : ∀ r > 0, ∃ x ∈ W, ∃ A, IsArc A x p ∧ A ⊆ (W ∪ {p}) ∩ ball p r)
    (hqa : ∀ r > 0, ∃ x ∈ W, ∃ A, IsArc A x q ∧ A ⊆ (W ∪ {q}) ∩ ball q r) :
    ∃ L, IsArc L p q ∧ L ⊆ (W ∪ {p, q}) ∩ ball p ε := by
  have hδ : 0 < δ := (dist_nonneg (x := q) (y := p)).trans_lt (mem_ball.1 hqδ)
  have hr : 0 < δ - dist q p := sub_pos.2 (mem_ball.1 hqδ)
  obtain ⟨x, hx, A, hA, hAW⟩ := hpa δ hδ
  obtain ⟨y, hy, B, hB, hBW⟩ := hqa (δ - dist q p) hr
  have hBδ : B ⊆ ball p δ := fun z hz => by
    have h1 : dist z q < δ - dist q p := mem_ball.1 (hBW hz).2
    have h2 := dist_triangle z q p
    exact mem_ball.2 (by linarith)
  have hball : ball p δ ⊆ ball p ε := ball_subset_ball hδε
  have hpy : p ≠ y := fun h => hp (h ▸ hy)
  have hxδ : x ∈ W ∩ ball p δ := ⟨hx, (hAW hA.left_mem).2⟩
  have hyδ : y ∈ W ∩ ball p δ := ⟨hy, hBδ hB.left_mem⟩
  obtain ⟨N, hNW, hN⟩ : ∃ N ⊆ (W ∪ {p}) ∩ ball p ε, IsArc N p y := by
    by_cases hxy : x = y
    · exact ⟨A, fun z hz => ⟨(hAW hz).1, hball (hAW hz).2⟩, hxy ▸ hA.symm⟩
    · have hmem := hloc x hxδ y hyδ
      have hxF : x ∈ W ∩ ball p ε := connectedComponentIn_nonempty_iff.1 ⟨y, hmem⟩
      obtain ⟨M, hMW, hM⟩ := exists_isArc_subset_of_isOpen
        (hW.inter isOpen_ball).connectedComponentIn isPreconnected_connectedComponentIn
        (mem_connectedComponentIn hxF) hmem hxy
      obtain ⟨N, hNsub, hN⟩ := hA.symm.exists_subset_union hM hpy
      refine ⟨N, hNsub.trans (union_subset (fun z hz => ⟨(hAW hz).1, hball (hAW hz).2⟩) ?_), hN⟩
      intro z hz
      have := connectedComponentIn_subset _ _ (hMW hz)
      exact ⟨Or.inl this.1, this.2⟩
  obtain ⟨L, hLsub, hL⟩ := hN.exists_subset_union hB hpq
  have hsubp : W ∪ {p} ⊆ W ∪ {p, q} :=
    union_subset_union_right _ (singleton_subset_iff.2 (mem_insert _ _))
  have hsubq : W ∪ {q} ⊆ W ∪ {p, q} :=
    union_subset_union_right _ (singleton_subset_iff.2 (mem_insert_of_mem _ rfl))
  refine ⟨L, hL, hLsub.trans (union_subset (fun z hz => ?_) fun z hz => ?_)⟩
  · exact ⟨hsubp (hNW hz).1, (hNW hz).2⟩
  · exact ⟨hsubq (hBW hz).1, hball (hBδ hz)⟩

end Crosscut

section Curve

variable {γ : Circle → ℂ}

/-- Around each point of a Jordan curve, the rest of the curve lies on an arc of the curve that
does not pass through the point. -/
theorem exists_isArc_subset_range_of_notMem (hγ : Continuous γ) (hinj : Function.Injective γ)
    (ζ : Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Set ℂ) (a b : ℂ), IsArc A a b ∧ A ⊆ range γ ∧ γ ζ ∉ A ∧
      range γ ⊆ A ∪ ball (γ ζ) ε := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  have hcont : Continuous fun t : ℝ => γ (Circle.exp t) := hγ.comp Circle.exp.continuous
  obtain ⟨w, hw, hwball⟩ := Metric.continuous_iff.1 hcont θ ε hε
  have hw'pos : 0 < min w 1 := lt_min hw one_pos
  have hw'le : min w 1 ≤ 1 := min_le_right _ _
  have hw'w : min w 1 ≤ w := min_le_left _ _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hab : θ + min w 1 / 2 < θ + 2 * Real.pi - min w 1 / 2 := by linarith
  have hinjOn : InjOn (fun t : ℝ => γ (Circle.exp t))
      (Icc (θ + min w 1 / 2) (θ + 2 * Real.pi - min w 1 / 2)) :=
    hinj.comp_injOn (Circle.exp_injOn_Icc (by linarith))
  refine ⟨_, _, _, IsArc.of_Icc hab hcont.continuousOn hinjOn, ?_, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact mem_range_self _
  · rintro ⟨t, ht, hteq⟩
    have h1 : Circle.exp t = Circle.exp θ := hinj hteq
    have h2 := Circle.exp_injOn_Icc (a := θ) (b := θ + 2 * Real.pi - min w 1 / 2) (by linarith)
      ⟨by linarith [ht.1], ht.2⟩ ⟨le_rfl, by linarith⟩ h1
    linarith [ht.1]
  · rintro _ ⟨ζ, rfl⟩
    have hζ : ζ ∈ Circle.exp '' Icc (θ - min w 1 / 2) (θ - min w 1 / 2 + 2 * Real.pi) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective ζ
    obtain ⟨t, ht, rfl⟩ := hζ
    rcases lt_or_ge t (θ + min w 1 / 2) with hlt | hge
    · right
      rw [mem_ball]
      refine hwball t ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1]
    · left
      exact ⟨t, ⟨hge, by linarith [ht.2]⟩, rfl⟩

/-- **The complement of a Jordan curve is uniformly locally connected.** Two points of one
component of the complement that are close to a point `c` of the curve lie in one component of
the part of the complement close to `c`. -/
theorem exists_forall_mem_connectedComponentIn_compl_inter_ball (hγ : Continuous γ)
    (hinj : Function.Injective γ) {c : ℂ} (hc : c ∈ range γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball c δ, ∀ y ∈ ball c δ, y ∈ connectedComponentIn (range γ)ᶜ x →
      y ∈ connectedComponentIn ((range γ)ᶜ ∩ ball c ε) x := by
  obtain ⟨ζ, rfl⟩ := hc
  obtain ⟨A, a, b, hA, hAJ, hcA, hJA⟩ := exists_isArc_subset_range_of_notMem hγ hinj ζ hε
  have hd : 0 < infDist (γ ζ) A := (hA.isClosed.notMem_iff_infDist_pos ⟨a, hA.left_mem⟩).1 hcA
  refine ⟨min ε (infDist (γ ζ) A), lt_min hε hd, fun x hx y hy hxy => ?_⟩
  -- Janiszewski's theorem for the curve and the union of the arc with a circle
  have hK₂ : IsCompact (A ∪ sphere (γ ζ) ε) := hA.isCompact.union (isCompact_sphere _ _)
  have hint : range γ ∩ (A ∪ sphere (γ ζ) ε) = A := by
    ext z
    constructor
    · rintro ⟨hzJ, hzA | hzS⟩
      · exact hzA
      · rcases hJA hzJ with h | h
        · exact h
        · exact absurd (mem_sphere.1 hzS) (mem_ball.1 h).ne
    · exact fun hz => ⟨hAJ hz, Or.inl hz⟩
  have hball : ball (γ ζ) (min ε (infDist (γ ζ) A)) ⊆ (A ∪ sphere (γ ζ) ε)ᶜ := by
    rintro z hz (h | h)
    · have h1 : infDist (γ ζ) A ≤ dist (γ ζ) z := infDist_le_dist_of_mem h
      have h2 : dist z (γ ζ) < infDist (γ ζ) A := (mem_ball.1 hz).trans_le (min_le_right _ _)
      rw [dist_comm] at h1
      linarith
    · have h2 : dist z (γ ζ) < ε := (mem_ball.1 hz).trans_le (min_le_left _ _)
      exact h2.ne (mem_sphere.1 h)
  have h2 : y ∈ connectedComponentIn (A ∪ sphere (γ ζ) ε)ᶜ x :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn hx hball hy
  have h3 := mem_connectedComponentIn_union (isCompact_range hγ) hK₂
    (by rw [hint]; exact hA.isPreconnected) hxy h2
  -- the component of `x` in the complement of the union lies in the disc
  have hxC : x ∈ connectedComponentIn (range γ ∪ (A ∪ sphere (γ ζ) ε))ᶜ x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h3⟩)
  have hCsub : connectedComponentIn (range γ ∪ (A ∪ sphere (γ ζ) ε))ᶜ x ⊆
      (range γ ∪ (A ∪ sphere (γ ζ) ε))ᶜ := connectedComponentIn_subset _ _
  have hCball : connectedComponentIn (range γ ∪ (A ∪ sphere (γ ζ) ε))ᶜ x ⊆ ball (γ ζ) ε := by
    refine IsPreconnected.subset_left_of_subset_union (u := ball (γ ζ) ε)
      (v := (closedBall (γ ζ) ε)ᶜ) isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => ?_)
      ⟨x, hxC, ball_subset_ball (min_le_left _ _) hx⟩ isPreconnected_connectedComponentIn
    have hzS : z ∉ sphere (γ ζ) ε := fun h => hCsub hz (Or.inr (Or.inr h))
    rcases lt_trichotomy (dist z (γ ζ)) ε with h | h | h
    · exact Or.inl (mem_ball.2 h)
    · exact absurd (mem_sphere.2 h) hzS
    · exact Or.inr fun hcl => absurd (mem_closedBall.1 hcl) (not_le.2 h)
  have hsub : connectedComponentIn (range γ ∪ (A ∪ sphere (γ ζ) ε))ᶜ x ⊆
      (range γ)ᶜ ∩ ball (γ ζ) ε := fun z hz => ⟨fun h => hCsub hz (Or.inl h), hCball hz⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hsub h3

/-- A connected union of components of the complement of a Jordan curve is uniformly locally
connected at every point of the curve. -/
theorem exists_forall_mem_connectedComponentIn_inter_ball (hγ : Continuous γ)
    (hinj : Function.Injective γ) {V : Set ℂ} (hV : IsPreconnected V) (hVJ : V ⊆ (range γ)ᶜ)
    (hVc : ∀ x ∈ V, connectedComponentIn (range γ)ᶜ x ⊆ V) {c : ℂ} (hc : c ∈ range γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ V ∩ ball c δ, ∀ y ∈ V ∩ ball c δ,
      y ∈ connectedComponentIn (V ∩ ball c ε) x := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_connectedComponentIn_compl_inter_ball hγ hinj hc hε
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have hxy : y ∈ connectedComponentIn (range γ)ᶜ x := hV.subset_connectedComponentIn hx.1 hVJ hy.1
  have h1 := h x hx.2 y hy.2 hxy
  have hxF : x ∈ (range γ)ᶜ ∩ ball c ε := connectedComponentIn_nonempty_iff.1 ⟨y, h1⟩
  have hsub : connectedComponentIn ((range γ)ᶜ ∩ ball c ε) x ⊆ V ∩ ball c ε := fun z hz =>
    ⟨hVc x hx.1 (connectedComponentIn_mono x inter_subset_left hz),
      (connectedComponentIn_subset _ _ hz).2⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxF) hsub h1

/-- The inside of a Jordan curve is uniformly locally connected at every point of the curve. -/
theorem exists_forall_mem_connectedComponentIn_inside_inter_ball (hγ : Continuous γ)
    (hinj : Function.Injective γ) {c : ℂ} (hc : c ∈ range γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ inside (range γ) ∩ ball c δ, ∀ y ∈ inside (range γ) ∩ ball c δ,
      y ∈ connectedComponentIn (inside (range γ) ∩ ball c ε) x :=
  exists_forall_mem_connectedComponentIn_inter_ball hγ hinj
    (isConnected_inside_range hγ hinj).isPreconnected inside_subset_compl
    (fun _ hx => connectedComponentIn_subset_inside hx) hc hε

/-- The outside of a Jordan curve is uniformly locally connected at every point of the curve. -/
theorem exists_forall_mem_connectedComponentIn_outside_inter_ball (hγ : Continuous γ)
    (hinj : Function.Injective γ) {c : ℂ} (hc : c ∈ range γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ outside (range γ) ∩ ball c δ, ∀ y ∈ outside (range γ) ∩ ball c δ,
      y ∈ connectedComponentIn (outside (range γ) ∩ ball c ε) x :=
  exists_forall_mem_connectedComponentIn_inter_ball hγ hinj
    (isPreconnected_outside (isCompact_range hγ)) outside_subset_compl
    (fun _ hx => connectedComponentIn_subset_outside hx) hc hε

/-- **Every point of a Jordan curve is accessible from the inside.** It is the end point of an
arc that otherwise runs in the inside of the curve, as close to the point as we please. -/
theorem exists_isArc_inside_of_mem_range (hγ : Continuous γ) (hinj : Function.Injective γ)
    {p : ℂ} (hp : p ∈ range γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ inside (range γ), ∃ A, IsArc A x p ∧ A ⊆ (inside (range γ) ∪ {p}) ∩ ball p ε :=
  exists_isArc_of_forall_mem_connectedComponentIn (isOpen_inside (isCompact_range hγ).isClosed)
    (fun h => h.1 hp)
    (frontier_subset_closure (by rw [frontier_inside_range hγ hinj]; exact hp))
    (fun _ hr => exists_forall_mem_connectedComponentIn_inside_inter_ball hγ hinj hp hr) hε

/-- **Every point of a Jordan curve is accessible from the outside.** -/
theorem exists_isArc_outside_of_mem_range (hγ : Continuous γ) (hinj : Function.Injective γ)
    {p : ℂ} (hp : p ∈ range γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ outside (range γ), ∃ A, IsArc A x p ∧ A ⊆ (outside (range γ) ∪ {p}) ∩ ball p ε :=
  exists_isArc_of_forall_mem_connectedComponentIn (isOpen_outside (isCompact_range hγ).isClosed)
    (fun h => h.1 hp)
    (frontier_subset_closure (by rw [frontier_outside_range hγ hinj]; exact hp))
    (fun _ hr => exists_forall_mem_connectedComponentIn_outside_inter_ball hγ hinj hp hr) hε

/-- **Crosscuts with prescribed end points.** Two distinct points of a Jordan curve are the end
points of an arc that otherwise runs in the inside of the curve. -/
theorem exists_isArc_crosscut_inside (hγ : Continuous γ) (hinj : Function.Injective γ) {p q : ℂ}
    (hp : p ∈ range γ) (hq : q ∈ range γ) (hpq : p ≠ q) :
    ∃ L, IsArc L p q ∧ L ⊆ inside (range γ) ∪ {p, q} := by
  obtain ⟨x, hx, A, hA, hAsub⟩ := exists_isArc_inside_of_mem_range hγ hinj hp one_pos
  obtain ⟨y, hy, B, hB, hBsub⟩ := exists_isArc_inside_of_mem_range hγ hinj hq one_pos
  exact exists_isArc_subset_union_pair (isOpen_inside (isCompact_range hγ).isClosed)
    (isConnected_inside_range hγ hinj).isPreconnected hpq (fun h => h.1 hp)
    ⟨x, hx, A, hA, hAsub.trans inter_subset_left⟩ ⟨y, hy, B, hB, hBsub.trans inter_subset_left⟩

/-- Two distinct points of a Jordan curve are the end points of an arc that otherwise runs in
the outside of the curve. -/
theorem exists_isArc_crosscut_outside (hγ : Continuous γ) (hinj : Function.Injective γ)
    {p q : ℂ} (hp : p ∈ range γ) (hq : q ∈ range γ) (hpq : p ≠ q) :
    ∃ L, IsArc L p q ∧ L ⊆ outside (range γ) ∪ {p, q} := by
  obtain ⟨x, hx, A, hA, hAsub⟩ := exists_isArc_outside_of_mem_range hγ hinj hp one_pos
  obtain ⟨y, hy, B, hB, hBsub⟩ := exists_isArc_outside_of_mem_range hγ hinj hq one_pos
  exact exists_isArc_subset_union_pair (isOpen_outside (isCompact_range hγ).isClosed)
    (isPreconnected_outside (isCompact_range hγ)) hpq (fun h => h.1 hp)
    ⟨x, hx, A, hA, hAsub.trans inter_subset_left⟩ ⟨y, hy, B, hB, hBsub.trans inter_subset_left⟩

/-- **Short crosscuts.** Points of a Jordan curve that are close to a point `p` of the curve are
joined to `p` by a crosscut of the inside that stays close to `p`. -/
theorem exists_isArc_crosscut_inside_ball (hγ : Continuous γ) (hinj : Function.Injective γ)
    {p : ℂ} (hp : p ∈ range γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ range γ ∩ ball p δ, p ≠ q →
      ∃ L, IsArc L p q ∧ L ⊆ (inside (range γ) ∪ {p, q}) ∩ ball p ε := by
  obtain ⟨δ, hδ, hloc⟩ := exists_forall_mem_connectedComponentIn_inside_inter_ball hγ hinj hp hε
  refine ⟨min δ ε, lt_min hδ hε, fun q hq hpq => ?_⟩
  refine exists_isArc_subset_union_pair_inter_ball (isOpen_inside (isCompact_range hγ).isClosed)
    hpq (fun h => h.1 hp) (min_le_right δ ε) hq.2 (fun x hx y hy => ?_)
    (fun r hr => exists_isArc_inside_of_mem_range hγ hinj hp hr)
    (fun r hr => exists_isArc_inside_of_mem_range hγ hinj hq.1 hr)
  exact hloc x ⟨hx.1, ball_subset_ball (min_le_left δ ε) hx.2⟩ y
    ⟨hy.1, ball_subset_ball (min_le_left δ ε) hy.2⟩

/-- An arc between two points of a closed set `J` that otherwise runs in the inside of `J` meets
`J` in its end points only. -/
theorem IsArc.inter_eq_pair_of_subset_inside {J L : Set ℂ} {p q : ℂ} (hL : IsArc L p q)
    (hsub : L ⊆ inside J ∪ {p, q}) (hp : p ∈ J) (hq : q ∈ J) : L ∩ J = {p, q} := by
  ext z
  constructor
  · rintro ⟨hzL, hzJ⟩
    rcases hsub hzL with h | h
    · exact absurd hzJ h.1
    · exact h
  · rintro (rfl | rfl)
    · exact ⟨hL.left_mem, hp⟩
    · exact ⟨hL.right_mem, hq⟩

end Curve

end Jordan
