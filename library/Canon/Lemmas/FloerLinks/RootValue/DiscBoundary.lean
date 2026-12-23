/-
A piece of discs that goes through leaves no circuit of the webs in the disc.
-/
import Canon.Lemmas.FloerLinks.RootValue.Flow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The boundary of a disc of a piece

An edge in a plane has one triangle at it, so a point on it goes to the circle by any homeomorphism
of the component onto the closed disc.  A circuit of segments in the disc would fill that circle,
as it cannot go one to one into a line, and would leave no room for an edge in the other plane.  So
if every disc of a piece goes from one plane to the other, every segment at either end is linked
to one outside.

## Main results

* `FloerLinks.RootValue.norm_eq_one_of_side`: edges with one side in the piece go to the circle.
* `FloerLinks.RootValue.not_injOn_of_branches`: a closed curve does not go into the line.
* `FloerLinks.RootValue.exists_linked_bottom_of_through`,
  `FloerLinks.RootValue.exists_linked_top_of_through`.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.Trace Set Filter Topology

namespace FloerLinks.RootValue

variable {Γ Γ' : PlaneWeb} {N : ℕ} {U : Set (ℝ × ℝ)} {P : LocalTerm N} {W : FoamBetween Γ Γ'}

/-- The segment of the web with parameter. -/
noncomputable def levelPoint (Δ : PlaneWeb) (h : ℝ) (e : Fin Δ.numEdges) (s : ℝ) : Trace.Space :=
  (AffineMap.lineMap (Δ.tail e) (Δ.head e) s, h)

/-- The side of every segment is the only side along its edge at that height. -/
def IsLevelSides (W : FoamBetween Γ Γ') (Δ : PlaneWeb) (h : ℝ)
    (side : Fin Δ.numEdges → Fin W.numTriangles × Fin 3) : Prop :=
  (∀ e, edge W.vertex (side e) = s((Δ.tail e, h), (Δ.head e, h))) ∧
    ∀ e s, edge W.vertex s = edge W.vertex (side e) → s = side e

/-- Segments with one pair of ends are equal. -/
theorem eq_of_edge_eq {Δ : PlaneWeb} {z : ℝ} {e e' : Fin Δ.numEdges}
    (h : s((Δ.tail e', z), (Δ.head e', z)) = s((Δ.tail e, z), (Δ.head e, z))) : e' = e := by
  by_contra hne
  have hm : AffineMap.lineMap (Δ.tail e') (Δ.head e') (1 / 2 : ℝ) ∈
      segment ℝ (Δ.tail e') (Δ.head e') := by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hm' : AffineMap.lineMap (Δ.tail e') (Δ.head e') (1 / 2 : ℝ) ∈
      segment ℝ (Δ.tail e) (Δ.head e) := by
    rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩ <;> obtain ⟨a', -⟩ := Prod.ext_iff.1 a <;>
      obtain ⟨b', -⟩ := Prod.ext_iff.1 b <;> simp only at a' b'
    · rwa [← a', ← b']
    · rw [segment_symm]
      rwa [← a', ← b']
  rcases (Δ.meet e' e hne ⟨hm, hm'⟩).1 with q | q
  · exact Δ.tail_ne_head e' (AffineMap.lineMap_eq_left_iff.1 q |>.resolve_right (by norm_num))
  · exact Δ.tail_ne_head e' (AffineMap.lineMap_eq_right_iff.1 q |>.resolve_right (by norm_num))

/-- The lower plane. -/
theorem isLevelSides_bottom : IsLevelSides W Γ 0 W.bottomSide := by
  have hedge : ∀ e, edge W.vertex (W.bottomSide e) = s((Γ.tail e, (0 : ℝ)), (Γ.head e, 0)) :=
    fun e => by
      show s(tail W.vertex (W.bottomSide e), head W.vertex (W.bottomSide e)) = _
      rw [(W.bottomSide_spec e).1, (W.bottomSide_spec e).2.1]
      exact Sym2.eq_swap
  refine ⟨hedge, fun e s h => ?_⟩
  rw [hedge e] at h
  obtain ⟨e', rfl⟩ := (FoamBetween.exists_bottomSide W).choose_spec.2.1 s
    (by rcases Sym2.eq_iff.1 h with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a])
    (by rcases Sym2.eq_iff.1 h with ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b])
  change edge W.vertex (W.bottomSide e') = _ at h
  rw [hedge e'] at h
  rw [eq_of_edge_eq h]
  rfl

/-- The upper plane. -/
theorem isLevelSides_top : IsLevelSides W Γ' 1 W.topSide := by
  have hedge : ∀ e, edge W.vertex (W.topSide e) = s((Γ'.tail e, (1 : ℝ)), (Γ'.head e, 1)) :=
    fun e => by
      show s(tail W.vertex (W.topSide e), head W.vertex (W.topSide e)) = _
      rw [(W.topSide_spec e).1, (W.topSide_spec e).2.1]
  refine ⟨hedge, fun e s h => ?_⟩
  rw [hedge e] at h
  obtain ⟨e', rfl⟩ := W.exists_topSide.choose_spec.2.1 s
    (by rcases Sym2.eq_iff.1 h with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a])
    (by rcases Sym2.eq_iff.1 h with ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b])
  change edge W.vertex (W.topSide e') = _ at h
  rw [hedge e'] at h
  rw [eq_of_edge_eq h]
  rfl

variable {Δ : PlaneWeb} {h : ℝ} {side : Fin Δ.numEdges → Fin W.numTriangles × Fin 3}

/-- The triangle at a segment in the disc is over the disc. -/
theorem side_mem (hU : StrictConvex ℝ U) (hW : P.IsRealizedBy U W)
    (hs : IsLevelSides W Δ h side) {e : Fin Δ.numEdges} (ht : Δ.tail e ∈ U) (hh : Δ.head e ∈ U)
    (i : Fin 3) : (W.vertex (side e).1 i).1 ∈ U := by
  by_contra hi
  have hsub := hW.2.1 _ ⟨i, hi⟩
  have hmid : ((1 / 2 : ℝ) • (Δ.tail e, h) + (1 / 2 : ℝ) • (Δ.head e, h) : Trace.Space) ∈
      convexHull ℝ (range (W.vertex (side e).1)) := by
    refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
      (by norm_num) (by norm_num) (by norm_num)
    all_goals
      rcases Sym2.eq_iff.1 (hs.1 e) with ⟨a, b⟩ | ⟨a, b⟩
      all_goals first
        | exact ⟨_, a⟩
        | exact ⟨_, b⟩
  exact (hsub hmid).1.2 (hU ht hh (Δ.tail_ne_head e) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))

/-- A point of the edge of a segment lies in the triangle at it. -/
theorem levelPoint_mem_hull (hs : IsLevelSides W Δ h side) (e : Fin Δ.numEdges) {s : ℝ}
    (hs01 : s ∈ Icc (0 : ℝ) 1) :
    levelPoint Δ h e s ∈ convexHull ℝ (range (W.vertex (side e).1)) := by
  have ht : ((Δ.tail e, h) : Trace.Space) ∈ convexHull ℝ (range (W.vertex (side e).1)) := by
    refine subset_convexHull ℝ _ ?_
    rcases Sym2.eq_iff.1 (hs.1 e) with ⟨a, b⟩ | ⟨a, b⟩
    exacts [⟨_, a⟩, ⟨_, b⟩]
  have hh : ((Δ.head e, h) : Trace.Space) ∈ convexHull ℝ (range (W.vertex (side e).1)) := by
    refine subset_convexHull ℝ _ ?_
    rcases Sym2.eq_iff.1 (hs.1 e) with ⟨a, b⟩ | ⟨a, b⟩
    exacts [⟨_, b⟩, ⟨_, a⟩]
  have e' : levelPoint Δ h e s = (1 - s) • ((Δ.tail e, h) : Trace.Space) + s • (Δ.head e, h) :=
    Prod.ext (by simp [levelPoint, AffineMap.lineMap_apply_module])
      (by simp [levelPoint]; ring)
  rw [e']
  exact (convex_convexHull ℝ _) ht hh (by linarith [hs01.2]) hs01.1 (by ring)

/-- **A point of an edge with one side in the piece goes to the circle.** -/
theorem norm_eq_one_of_side (hW : P.IsRealizedBy U W) {x₀ : Trace.Space}
    (φ : connectedComponentIn P.support x₀ ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
    {t : Fin W.numTriangles} {k : Fin 3}
    (honly : ∀ s ∈ sidesAlong W.vertex (t, k), (∀ i, (W.vertex s.1 i).1 ∈ U) → s.1 = t)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {x : Trace.Space}
    (hx : tail W.vertex (t, k) + θ • (head W.vertex (t, k) - tail W.vertex (t, k)) = x)
    (hxK : x ∈ connectedComponentIn P.support x₀) : ‖(φ ⟨x, hxK⟩ : ℝ × ℝ)‖ = 1 := by
  classical
  have hsp := IsSpatial.of_isEmbedded W.embedded
  set V := W.vertex
  by_contra hne
  set w : connectedComponentIn P.support x₀ := ⟨x, hxK⟩
  have hball : (φ w : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_ne (by simpa [dist_zero_right] using Metric.mem_closedBall.1 (φ w).2) hne
  -- near the point the piece is only the triangle
  let O : Set Trace.Space :=
    ⋂ t' ∈ {t' : Fin W.numTriangles | t' ≠ t ∧ ∀ i, (V t' i).1 ∈ U},
      (convexHull ℝ (range (V t')))ᶜ
  have hO : IsOpen O := (Set.toFinite _).isOpen_biInter fun t' _ =>
    (isClosed_hull (V := V) t').isOpen_compl
  have hxO : x ∈ O := mem_iInter₂.2 fun t' ht' hmem => by
    obtain ⟨s', hs', rfl⟩ := hsp.exists_side_of_mem hθ (hx.symm ▸ hmem)
    exact ht'.1 (honly s' hs' ht'.2)
  have only : ∀ y ∈ connectedComponentIn P.support x₀, y ∈ O →
      y ∈ convexHull ℝ (range (V t)) := by
    intro y hy hyO
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
    rw [hW.1] at hp
    obtain ⟨t', r, htU, hp₁, -⟩ := hp
    have hr : range p.1 = range (V t') := by
      rw [hp₁]
      exact (Equiv.addRight r).surjective.range_comp (V t')
    rw [hr] at hyp
    rcases eq_or_ne t' t with rfl | hne'
    · exact hyp
    · exact absurd hyp (mem_iInter₂.1 hyO t' ⟨hne', htU⟩)
  -- coordinates in the triangle
  let L : (ℝ × ℝ) →ₗ[ℝ] Trace.Space :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (V t (k + 1) - V t k) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (V t (k + 2) - V t k)
  have hLapply : ∀ p : ℝ × ℝ,
      L p = p.1 • (V t (k + 1) - V t k) + p.2 • (V t (k + 2) - V t k) := fun p => rfl
  have hcomb : ∀ u : Fin 3 → ℝ, ∑ j, u j = 1 →
      comb V t u - V t k = L (u (k + 1), u (k + 2)) := fun u hu => by
    rw [comb_eq_add t k hu, hLapply]
    abel
  have hLinj : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.2 fun p q hpq => by
    let u : ℝ × ℝ → Fin 3 → ℝ := fun p j =>
      if j = k then 1 - p.1 - p.2 else if j = k + 1 then p.1 else p.2
    have hk : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by fin_cases k <;> decide
    have hu : ∀ p, ∑ j, u p j = 1 := fun p => by
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp [u] <;> ring
    have hu₁ : ∀ p, u p (k + 1) = p.1 ∧ u p (k + 2) = p.2 := fun p => by
      simp [u, hk.1, hk.2.1, hk.2.2]
    have h₁ := hcomb (u p) (hu p)
    have h₂ := hcomb (u q) (hu q)
    rw [(hu₁ p).1, (hu₁ p).2] at h₁
    rw [(hu₁ q).1, (hu₁ q).2] at h₂
    have e := hsp.weights_unique t (hu p) (hu q)
      (sub_left_inj.1 (h₁.trans (hpq.trans h₂.symm)))
    exact Prod.ext (by rw [← (hu₁ p).1, e, (hu₁ q).1]) (by rw [← (hu₁ p).2, e, (hu₁ q).2])
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective L hLinj
  have coord : ∀ u : Fin 3 → ℝ, ∑ j, u j = 1 →
      M (comb V t u - V t k) = (u (k + 1), u (k + 2)) := fun u hu => by
    rw [hcomb u hu]
    exact LinearMap.congr_fun hM _
  -- the open disc near the point, in these coordinates
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p =>
    if hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) 1 then M ((φ.symm ⟨p, hp⟩ : Trace.Space) - V t k)
    else 0
  let S : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) 1 ∩
    {p | ∃ hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) 1, (φ.symm ⟨p, hp⟩ : Trace.Space) ∈ O}
  have hψc : ContinuousOn ψ (Metric.closedBall (0 : ℝ × ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (M.continuous_of_finiteDimensional.comp
      ((continuous_subtype_val.comp φ.symm.continuous).sub
        (continuous_const (y := V t k)))) using 1
    funext p
    show ψ p = _
    simp only [ψ, dif_pos p.2]
    rfl
  have hS : IsOpen S := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => if hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) 1 then
        (φ.symm ⟨p, hp⟩ : Trace.Space) else 0) (Metric.ball (0 : ℝ × ℝ) 1) := by
      refine ContinuousOn.mono ?_ Metric.ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtype_val.comp φ.symm.continuous using 1
      funext p
      simp only [domRestrict_apply, dif_pos p.2]
      rfl
    convert hc.isOpen_inter_preimage Metric.isOpen_ball hO using 1
    ext p
    refine and_congr_right fun hp => ?_
    have hp' := Metric.ball_subset_closedBall hp
    simp only [mem_preimage, mem_ofPred_eq, dif_pos hp']
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp', h⟩⟩
  have rep : ∀ p ∈ S, ∃ (hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) 1) (u : Fin 3 → ℝ),
      (∀ j, 0 ≤ u j) ∧ ∑ j, u j = 1 ∧ comb V t u = φ.symm ⟨p, hp⟩ ∧
        ψ p = (u (k + 1), u (k + 2)) := by
    rintro p ⟨-, hp, hpO⟩
    obtain ⟨u, hu0, hu1, hu⟩ := (mem_hull_iff t _).1 (only _ (φ.symm ⟨p, hp⟩).2 hpO)
    exact ⟨hp, u, hu0, hu1, hu, by simp only [ψ, dif_pos hp]; rw [← hu, coord u hu1]⟩
  have hψi : InjOn ψ S := by
    intro p hp q hq he
    obtain ⟨hp', u, -, hu1, hu, eu⟩ := rep p hp
    obtain ⟨hq', v, -, hv1, hv, ev⟩ := rep q hq
    rw [eu, ev] at he
    have : comb V t u = comb V t v := by
      have h₁ := hcomb u hu1
      have h₂ := hcomb v hv1
      rw [he] at h₁
      exact sub_left_inj.1 (h₁.trans h₂.symm)
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext (hu.symm.trans (this.trans hv))))
  have hwS : (φ w : ℝ × ℝ) ∈ S :=
    ⟨hball, (φ w).2, by rw [φ.symm_apply_apply]; exact hxO⟩
  have himg := (isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp) (by simp) hS
    (hψc.mono fun p hp => hp.2.1) hψi).mem_nhds ⟨_, hwS, rfl⟩
  -- the point has second coordinate zero and all others are not negative
  have hzero : (ψ (φ w)).2 = 0 := by
    let u₀ : Fin 3 → ℝ := Pi.single k (1 - θ) + Pi.single (k + 1) θ
    have hu : ∑ j, u₀ j = 1 := by simp [u₀, Finset.sum_add_distrib]
    have hk : k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 1 ≠ k := by fin_cases k <;> decide
    have hxu : comb V t u₀ = x := by
      rw [comb_eq_add t k hu, ← hx]
      simp [u₀, Triangulation.tail, Triangulation.head, hk.1, hk.2.1, hk.2.2]
    simp only [ψ, dif_pos (φ w).2]
    rw [φ.symm_apply_apply, show ((w : Trace.Space)) = comb V t u₀ from hxu.symm, coord u₀ hu]
    simp [u₀, hk.1, hk.2.1]
  obtain ⟨r, hr, hball'⟩ := Metric.mem_nhds_iff.1 himg
  obtain ⟨p, hp, hpe⟩ := hball' (show ((ψ (φ w)).1, -(r / 2)) ∈ Metric.ball (ψ (φ w)) r by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, hzero, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr))
  obtain ⟨-, u, hu0, -, -, eu⟩ := rep p hp
  rw [eu] at hpe
  have := congrArg Prod.snd hpe
  simp only at this
  linarith [hu0 (k + 2)]

/-- **A point of an edge in a plane goes to the circle.** -/
theorem norm_eq_one_of_level (hW : P.IsRealizedBy U W) (hs : IsLevelSides W Δ h side)
    {x₀ : Trace.Space} (φ : connectedComponentIn P.support x₀ ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
    {e : Fin Δ.numEdges} (hK : convexHull ℝ (range (W.vertex (side e).1)) ⊆
      connectedComponentIn P.support x₀) {s : ℝ} (hs01 : s ∈ Ioo (0 : ℝ) 1) :
    ‖(φ ⟨levelPoint Δ h e s, hK (levelPoint_mem_hull hs e (Ioo_subset_Icc_self hs01))⟩ : ℝ × ℝ)‖
      = 1 := by
  obtain ⟨⟨t, k⟩, hσ⟩ : ∃ p, side e = p := ⟨_, rfl⟩
  have he := hs.1 e
  rw [hσ] at he
  obtain ⟨θ, hθ, hx⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, tail W.vertex (t, k) +
      θ • (head W.vertex (t, k) - tail W.vertex (t, k)) = levelPoint Δ h e s := by
    rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨s, hs01, ?_⟩
      rw [a, b]
      refine Prod.ext ?_ (by simp [levelPoint])
      simp [levelPoint, AffineMap.lineMap_apply_module']
      abel
    · refine ⟨1 - s, ⟨by linarith [hs01.2], by linarith [hs01.1]⟩, ?_⟩
      rw [a, b]
      refine Prod.ext ?_ (by simp [levelPoint])
      simp [levelPoint, AffineMap.lineMap_apply_module']
      module
  exact norm_eq_one_of_side hW φ (fun s' hs' _ => by
    rw [hs.2 e s' (by rw [(Finset.mem_filter.1 hs').2, hσ]), hσ]) hθ hx _

/-- The circle without a point goes one to one into the line. -/
theorem exists_lineCoordinate {q : ℝ × ℝ} (hq : ‖q‖ = 1) :
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g {p | ‖p‖ = 1 ∧ p ≠ q} ∧ InjOn g {p | ‖p‖ = 1 ∧ p ≠ q} := by
  let z : ℝ × ℝ → ℂ := fun p => ⟨-(p.1 * q.1 + p.2 * q.2), p.1 * q.2 - p.2 * q.1⟩
  have hzc : Continuous z := by
    have : z = fun p => Complex.equivRealProdCLM.symm
        (-(p.1 * q.1 + p.2 * q.2), p.1 * q.2 - p.2 * q.1) := funext fun p => rfl
    rw [this]
    fun_prop
  have hq0 : 0 < q.1 * q.1 + q.2 * q.2 := by
    by_contra hle
    have h1 : q.1 = 0 := by nlinarith [mul_self_nonneg q.1, mul_self_nonneg q.2]
    have h2 : q.2 = 0 := by nlinarith [mul_self_nonneg q.1, mul_self_nonneg q.2]
    rw [show q = 0 from Prod.ext h1 h2, norm_zero] at hq
    exact zero_ne_one hq
  -- recover a point from its coordinate
  have back : ∀ p r : ℝ × ℝ, ∀ c : ℝ, 0 ≤ c → ‖p‖ = 1 → ‖r‖ = 1 →
      z p = (c : ℂ) * z r → p = r := by
    intro p r c hc hp hr e
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    simp [z] at er ei
    have h1 : p.1 = c * r.1 := mul_right_cancel₀ hq0.ne' (by linear_combination -q.1 * er + q.2 * ei)
    have h2 : p.2 = c * r.2 := mul_right_cancel₀ hq0.ne' (by linear_combination -q.2 * er - q.1 * ei)
    have hpr : p = c • r := Prod.ext h1 h2
    rw [hpr, norm_smul, hr, mul_one, Real.norm_eq_abs, abs_of_nonneg hc] at hp
    rw [hpr, hp, one_smul]
  have hslit : ∀ p, ‖p‖ = 1 → p ≠ q → z p ∈ Complex.slitPlane := by
    intro p hp hpq
    by_contra hn
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
    obtain ⟨hre, him⟩ := hn
    refine hpq (back p q (-(z p).re / (q.1 * q.1 + q.2 * q.2))
      (div_nonneg (by linarith) hq0.le) hp hq (Complex.ext ?_ ?_))
    · rw [Complex.re_ofReal_mul, show (z q).re = -(q.1 * q.1 + q.2 * q.2) from rfl, div_mul_eq_mul_div,
        eq_div_iff hq0.ne']
      ring
    · rw [Complex.im_ofReal_mul, show (z q).im = q.1 * q.2 - q.2 * q.1 from rfl, him]
      ring
  refine ⟨fun p => Complex.arg (z p), fun p hp => ?_, fun p hp r hr e => ?_⟩
  · exact ((Complex.continuousAt_arg (hslit p hp.1 hp.2)).comp hzc.continuousAt).continuousWithinAt
  · have hp0 := Complex.slitPlane_ne_zero (hslit p hp.1 hp.2)
    have hr0 := Complex.slitPlane_ne_zero (hslit r hr.1 hr.2)
    have h := (Complex.arg_eq_arg_iff hr0 hp0).1 e.symm
    exact back p r (‖z p‖ / ‖z r‖) (by positivity) hp.1 hr.1 (h.symm.trans (by rw [Complex.ofReal_div]))

/-- At every point of the set two segments in it begin that meet only there. -/
def HasBranches {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∀ p ∈ S, ∃ a b, a ≠ p ∧ b ≠ p ∧ segment ℝ p a ⊆ S ∧ segment ℝ p b ⊆ S ∧
    segment ℝ p a ∩ segment ℝ p b ⊆ {p}

/-- **No compact set with branches maps one to one into the line.** -/
theorem not_injOn_of_branches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) (hb : HasBranches S) {g : E → ℝ}
    (hc : ContinuousOn g S) (hi : InjOn g S) : False := by
  obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn hne hc
  -- two segments that leave the maximum meet again
  obtain ⟨a, b, hap, hbp, ha, hb', hab⟩ := hb p hp
  have hlt : ∀ c, segment ℝ p c ⊆ S → c ≠ p → g c < g p := fun c hcS hcp =>
    lt_of_le_of_ne (hmax (hcS (right_mem_segment ℝ _ _)))
      fun e => hcp (hi (hcS (right_mem_segment ℝ _ _)) hp e)
  obtain ⟨v, hv₁, hv₂⟩ := exists_between (max_lt (hlt a ha hap) (hlt b hb' hbp))
  have hit : ∀ c, segment ℝ p c ⊆ S → g c < v → ∃ x ∈ segment ℝ p c, g x = v := fun c hcS hcv =>
    (convex_segment p c).isPreconnected.intermediate_value (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (hc.mono hcS) ⟨hcv.le, hv₂.le⟩
  obtain ⟨x, hx, hxv⟩ := hit a ha (lt_of_le_of_lt (le_max_left _ _) hv₁)
  obtain ⟨y, hy, hyv⟩ := hit b hb' (lt_of_le_of_lt (le_max_right _ _) hv₁)
  have hxy := hi (ha hx) (hb' hy) (hxv.trans hyv.symm)
  rw [← hxy] at hy
  rw [hab ⟨hx, hy⟩] at hxv
  exact hv₂.ne hxv.symm

/-- An inner point cuts a segment into two that meet only there. -/
theorem halves_inter_subset {E : Type*} [AddCommGroup E] [Module ℝ E] {a b p : E}
    (hp : p ∈ segment ℝ a b) (ha : p ≠ a) : segment ℝ p a ∩ segment ℝ p b ⊆ {p} := by
  rintro y ⟨hy₁, hy₂⟩
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨c, hc01, rfl⟩ := hp
  rw [segment_eq_image_lineMap] at hy₁ hy₂
  obtain ⟨α, hα, rfl⟩ := hy₁
  obtain ⟨β, hβ, hy₂⟩ := hy₂
  have key : ((1 - β) * c + β - (1 - α) * c) • (b - a) = 0 := by
    simp only [AffineMap.lineMap_apply_module] at hy₂
    linear_combination (norm := module) hy₂
  have hne : b - a ≠ 0 := fun e => ha (by
    rw [sub_eq_zero.1 e, AffineMap.lineMap_same_apply])
  have hz := (smul_eq_zero.1 key).resolve_right hne
  have hα0 : α = 0 := by
    by_contra h0
    have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    have hc0 : c ≠ 0 := fun e' => ha (by rw [e', AffineMap.lineMap_apply_zero])
    nlinarith [mul_pos hpos (lt_of_le_of_ne hc01.1 (Ne.symm hc0)), mul_nonneg hβ.1
      (sub_nonneg.2 hc01.2)]
  rw [hα0, AffineMap.lineMap_apply_zero]
  exact mem_singleton _

/-- Two segments of a web with a common end meet only there. -/
theorem segments_inter_subset {Δ : PlaneWeb} {e e' : Fin Δ.numEdges} (hne : e' ≠ e) {p : ℝ × ℝ}
    (he : p = Δ.tail e ∨ p = Δ.head e) (he' : p = Δ.tail e' ∨ p = Δ.head e') :
    segment ℝ (Δ.tail e) (Δ.head e) ∩ segment ℝ (Δ.tail e') (Δ.head e') ⊆ {p} := by
  intro y hy
  obtain ⟨h₁, h₂⟩ := Δ.meet e e' hne.symm hy
  by_contra hyp
  simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂ hyp
  -- both segments would have the same ends
  refine hne (Δ.eq_of_ends ?_)
  rcases he with a | a <;> rcases h₁ with b | b <;> rcases he' with c | c <;> rcases h₂ with d | d
  all_goals first
    | exact absurd (b.trans a.symm) hyp
    | exact absurd (d.trans c.symm) hyp
    | (rw [← a, ← b, ← c, ← d]; done)
    | (rw [← a, ← b, ← c, ← d]; exact Sym2.eq_swap)

/-- **No circuit maps one to one into the line.** -/
theorem not_injOn_circuit (hΔ : ∀ e, Δ.thickness e = 1) (J : Set (Fin Δ.numEdges))
    (hne : J.Nonempty) (hJ : ∀ e ∈ J, ∀ e', Follows Δ e e' → e' ∈ J) {g : ℝ × ℝ → ℝ}
    (hc : ContinuousOn g (⋃ e ∈ J, segment ℝ (Δ.tail e) (Δ.head e)))
    (hi : InjOn g (⋃ e ∈ J, segment ℝ (Δ.tail e) (Δ.head e))) : False := by
  classical
  set S := ⋃ e ∈ J, segment ℝ (Δ.tail e) (Δ.head e)
  have hsub : ∀ e ∈ J, segment ℝ (Δ.tail e) (Δ.head e) ⊆ S := fun e he =>
    subset_biUnion_of_mem (u := fun e => segment ℝ (Δ.tail e) (Δ.head e)) he
  have hS : IsCompact S := J.toFinite.isCompact_biUnion fun e _ => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨e₀, he₀⟩ := hne
  refine not_injOn_of_branches hS ⟨_, hsub e₀ he₀ (left_mem_segment ℝ _ _)⟩ (fun p hp => ?_) hc hi
  obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
  by_cases hend : p = Δ.tail e ∨ p = Δ.head e
  · obtain ⟨e', hne', he'J, he'p⟩ : ∃ e', e' ≠ e ∧ e' ∈ J ∧ (p = Δ.tail e' ∨ p = Δ.head e') := by
      rcases hend with rfl | rfl
      · obtain ⟨e', he'⟩ := exists_head_eq_tail e
        exact ⟨e', fun q => Δ.tail_ne_head e (by rw [← he', q]), hJ e he e' (.inr he'), .inr he'.symm⟩
      · have : ∃ e', Δ.tail e' = Δ.head e := by
          by_contra hno
          push Not at hno
          have hf := Δ.flow (Δ.head e)
          rw [Finset.sum_eq_zero (s := Finset.univ.filter fun e' => Δ.tail e' = Δ.head e)
            fun e' he' => absurd (Finset.mem_filter.1 he').2 (hno e')] at hf
          have := Finset.single_le_sum (f := Δ.thickness) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩ :
              e ∈ Finset.univ.filter fun e' => Δ.head e' = Δ.head e)
          rw [hΔ e] at this
          omega
        obtain ⟨e', he'⟩ := this
        exact ⟨e', fun q => Δ.tail_ne_head e (by rw [← he', q]), hJ e he e' (.inl he'.symm),
          .inl he'.symm⟩
    have halves : ∀ f : Fin Δ.numEdges, p = Δ.tail f ∨ p = Δ.head f →
        ∃ a, a ≠ p ∧ segment ℝ p a = segment ℝ (Δ.tail f) (Δ.head f) := by
      rintro f (rfl | rfl)
      · exact ⟨_, (Δ.tail_ne_head f).symm, rfl⟩
      · exact ⟨_, Δ.tail_ne_head f, segment_symm ℝ _ _⟩
    obtain ⟨a, hap, ea⟩ := halves e hend
    obtain ⟨b, hbp, eb⟩ := halves e' he'p
    refine ⟨a, b, hap, hbp, ea ▸ hsub e he, eb ▸ hsub e' he'J, ?_⟩
    rw [ea, eb]
    exact segments_inter_subset hne' hend he'p
  · push Not at hend
    exact ⟨Δ.tail e, Δ.head e, hend.1.symm, hend.2.symm,
      ((convex_segment _ _).segment_subset hpe (left_mem_segment ℝ _ _)).trans (hsub e he),
      ((convex_segment _ _).segment_subset hpe (right_mem_segment ℝ _ _)).trans (hsub e he),
      halves_inter_subset hpe hend.1⟩

/-- **A disc that goes through leaves no circuit at a plane.** -/
theorem exists_linked_of_level (hU : StrictConvex ℝ U) (hW : P.IsRealizedBy U W)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hΔ : ∀ e, Δ.thickness e = 1) (hs : IsLevelSides W Δ h side)
    {Δ' : PlaneWeb} {h' : ℝ} {side' : Fin Δ'.numEdges → Fin W.numTriangles × Fin 3}
    (hs' : IsLevelSides W Δ' h' side') (hne : h' ≠ h)
    (hother : ∀ x ∈ P.support, ∃ e₁, convexHull ℝ (range (W.vertex (side' e₁).1)) ⊆
      connectedComponentIn P.support x)
    (e : Fin Δ.numEdges) :
    ∃ e', Relation.ReflTransGen (Follows Δ) e e' ∧ (Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) := by
  classical
  by_contra hno
  push Not at hno
  let J : Set (Fin Δ.numEdges) := {e' | Relation.ReflTransGen (Follows Δ) e e'}
  have hin : ∀ e' ∈ J, Δ.tail e' ∈ U ∧ Δ.head e' ∈ U := fun e' he' => hno e' he'
  have hJ : ∀ e' ∈ J, ∀ e'', Follows Δ e' e'' → e'' ∈ J := fun e' he' e'' h => he'.tail h
  have hsupp : ∀ e' ∈ J, convexHull ℝ (range (W.vertex (side e').1)) ⊆ P.support :=
    fun e' he' => hull_subset_support hW (side_mem hU hW hs (hin e' he').1 (hin e' he').2)
  have start : levelPoint Δ h e 0 ∈ P.support :=
    hsupp e .refl (levelPoint_mem_hull hs e ⟨le_rfl, zero_le_one⟩)
  set x₀ := levelPoint Δ h e 0
  set K := connectedComponentIn P.support x₀
  have hullK : ∀ e' ∈ J, ∀ s ∈ Icc (0 : ℝ) 1, levelPoint Δ h e' s ∈ K →
      convexHull ℝ (range (W.vertex (side e').1)) ⊆ K := fun e' he' s hs01 hmem => by
    rw [show K = connectedComponentIn P.support (levelPoint Δ h e' s) from
      connectedComponentIn_eq hmem]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
      (levelPoint_mem_hull hs e' hs01) (hsupp e' he')
  have hK : ∀ e' ∈ J, convexHull ℝ (range (W.vertex (side e').1)) ⊆ K := by
    intro e' he'
    induction he' with
    | refl => exact hullK e .refl 0 ⟨le_rfl, zero_le_one⟩ (mem_connectedComponentIn start)
    | @tail b c hb hbc ih =>
      rcases hbc with q | q
      · refine hullK c (hb.tail (.inl q)) 0 ⟨le_rfl, zero_le_one⟩ ?_
        rw [show levelPoint Δ h c 0 = levelPoint Δ h b 1 by simp [levelPoint, q]]
        exact ih (levelPoint_mem_hull hs b ⟨zero_le_one, le_rfl⟩)
      · refine hullK c (hb.tail (.inr q)) 1 ⟨zero_le_one, le_rfl⟩ ?_
        rw [show levelPoint Δ h c 1 = levelPoint Δ h b 0 by simp [levelPoint, q]]
        exact ih (levelPoint_mem_hull hs b ⟨le_rfl, zero_le_one⟩)
  obtain ⟨φ⟩ := hP x₀ start
  obtain ⟨e₁, he₁⟩ := hother x₀ start
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy : levelPoint Δ' h' e₁ (1 / 2) ∈ K :=
    he₁ (levelPoint_mem_hull hs' e₁ (Ioo_subset_Icc_self hhalf))
  have hq : ‖(φ ⟨_, hy⟩ : ℝ × ℝ)‖ = 1 := norm_eq_one_of_level hW hs' φ he₁ hhalf
  obtain ⟨g, hgc, hgi⟩ := exists_lineCoordinate hq
  let F : ℝ × ℝ → ℝ × ℝ := fun p =>
    if hp : ((p, h) : Trace.Space) ∈ K then (φ ⟨_, hp⟩ : ℝ × ℝ) else 0
  set S := ⋃ e' ∈ J, segment ℝ (Δ.tail e') (Δ.head e')
  have hSK : ∀ p ∈ S, ((p, h) : Trace.Space) ∈ K := fun p hp => by
    obtain ⟨e', he', hp'⟩ := mem_iUnion₂.1 hp
    rw [segment_eq_image_lineMap] at hp'
    obtain ⟨s, hs01, rfl⟩ := hp'
    exact hK e' he' (levelPoint_mem_hull hs e' hs01)
  have hFc : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (continuous_subtype_val.comp φ.continuous).comp
      (((continuous_subtype_val (p := (· ∈ S))).prodMk continuous_const).subtype_mk
        fun p => hSK _ p.2) using 1
    funext p
    simp [F, hSK _ p.2]
  have hFS : ∀ p ∈ S, ‖F p‖ = 1 ∧ F p ≠ φ ⟨_, hy⟩ := by
    intro p hp
    obtain ⟨e', he', hp'⟩ := mem_iUnion₂.1 hp
    refine ⟨?_, fun e₀ => ?_⟩
    · have hcl : segment ℝ (Δ.tail e') (Δ.head e') ⊆
          {p | p ∈ S ∧ ‖F p‖ = 1} := by
        have hsegS : segment ℝ (Δ.tail e') (Δ.head e') ⊆ S :=
          subset_biUnion_of_mem (u := fun e => segment ℝ (Δ.tail e) (Δ.head e)) he'
        have hc' : ContinuousOn (fun s : ℝ => ‖F (AffineMap.lineMap (Δ.tail e') (Δ.head e') s)‖)
            (Icc 0 1) := by
          refine (hFc.comp AffineMap.lineMap_continuous.continuousOn fun s hs01 => hsegS ?_).norm
          rw [segment_eq_image_lineMap]
          exact ⟨s, hs01, rfl⟩
        have hEq : EqOn (fun s : ℝ => ‖F (AffineMap.lineMap (Δ.tail e') (Δ.head e') s)‖)
            (fun _ => 1) (Ioo 0 1) := fun s hs01 => by
          have hm : levelPoint Δ h e' s ∈ K :=
            hK e' he' (levelPoint_mem_hull hs e' (Ioo_subset_Icc_self hs01))
          show ‖F _‖ = 1
          rw [show F (AffineMap.lineMap (Δ.tail e') (Δ.head e') s) =
            (φ ⟨levelPoint Δ h e' s, hm⟩ : ℝ × ℝ) from dif_pos hm]
          exact norm_eq_one_of_level hW hs φ (hK e' he') hs01
        intro z hz
        refine ⟨hsegS hz, ?_⟩
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨s, hs01, rfl⟩ := hz
        exact hEq.of_subset_closure hc' continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo zero_ne_one]) hs01
      exact (hcl hp').2
    · simp only [F, dif_pos (hSK p hp)] at e₀
      exact hne (congrArg Prod.snd (congrArg Subtype.val (φ.injective (Subtype.ext e₀)))).symm
  refine not_injOn_circuit hΔ J ⟨e, .refl⟩ hJ (g := fun p => g (F p))
    (hgc.comp hFc fun p hp => hFS p hp) fun p hp p' hp' he => ?_
  have := hgi (hFS p hp) (hFS p' hp') he
  simp only [F, dif_pos (hSK p hp), dif_pos (hSK p' hp')] at this
  exact congrArg Prod.fst (congrArg Subtype.val (φ.injective (Subtype.ext this)))

/-- A component of a piece that goes through has the triangle of an edge in a plane. -/
theorem exists_side_in_component (hU : StrictConvex ℝ U) (hW : P.IsRealizedBy U W) {h : ℝ}
    {Δ : PlaneWeb} {side : Fin Δ.numEdges → Fin W.numTriangles × Fin 3}
    (hs : IsLevelSides W Δ h side)
    (hfan : ∀ t k, (W.vertex t k).2 = h → ∃ e, (∃ i, (W.vertex t i).1 =
        (1 / 2 : ℝ) • (Δ.tail e + Δ.head e)) ∧
      ((W.vertex t k).1 = Δ.tail e ∨ (W.vertex t k).1 = Δ.head e))
    (hle : (∀ v ∈ points W.vertex, v.2 ≤ h) ∨ ∀ v ∈ points W.vertex, h ≤ v.2)
    (hP : ∀ x ∈ P.support, ∃ y ∈ connectedComponentIn P.support x, y.2 = h)
    {x : Trace.Space} (hx : x ∈ P.support) :
    ∃ e₁, convexHull ℝ (range (W.vertex (side e₁).1)) ⊆ connectedComponentIn P.support x := by
  classical
  obtain ⟨y, hy, hyh⟩ := hP x hx
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
  rw [hW.1] at hp
  obtain ⟨t, r, htU, hp₁, -⟩ := hp
  have hr : range p.1 = range (W.vertex t) := by
    rw [hp₁]
    exact (Equiv.addRight r).surjective.range_comp (W.vertex t)
  rw [hr] at hyp
  have htK : convexHull ℝ (range (W.vertex t)) ⊆ connectedComponentIn P.support x := by
    rw [connectedComponentIn_eq hy]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hyp
      (hull_subset_support hW htU)
  obtain ⟨k, hk⟩ : ∃ k, (W.vertex t k).2 = h := by
    obtain ⟨u, hu0, hu1, rfl⟩ := (mem_hull_iff t _).1 hyp
    have hvp : ∀ i, W.vertex t i ∈ points W.vertex := fun i =>
      Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩
    by_contra hno
    push Not at hno
    simp only [comb, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hyh
    obtain ⟨i, hi⟩ : ∃ i, 0 < u i := by
      by_contra hz
      push Not at hz
      have := Finset.sum_nonpos (s := Finset.univ) fun i _ => hz i
      linarith
    have hsum : ∑ j, u j * h = h := by rw [← Finset.sum_mul, hu1, one_mul]
    rcases hle with hle | hle
    · have : ∑ j, u j * (W.vertex t j).2 < ∑ j, u j * h :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle _ (hvp j)) (hu0 j))
          ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hle _ (hvp i)) (hno i)) hi⟩
      linarith
    · have : ∑ j, u j * h < ∑ j, u j * (W.vertex t j).2 :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle _ (hvp j)) (hu0 j))
          ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hle _ (hvp i)) (Ne.symm (hno i))) hi⟩
      linarith
  obtain ⟨e, ⟨i, hi⟩, hke⟩ := hfan t k hk
  -- both ends of the segment are in the disc
  have hin : Δ.tail e ∈ U ∧ Δ.head e ∈ U := by
    by_contra hout
    obtain ⟨j, hj⟩ : ∃ j, (W.vertex (side e).1 j).1 ∉ U := by
      rw [not_and_or] at hout
      have e₀ : (W.vertex (side e).1 (side e).2).1 = (tail W.vertex (side e)).1 := rfl
      have e₁ : (W.vertex (side e).1 ((side e).2 + 1)).1 = (head W.vertex (side e)).1 := rfl
      rcases Sym2.eq_iff.1 (hs.1 e) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hout with q | q
      exacts [⟨_, by rwa [e₀, a]⟩, ⟨_, by rwa [e₁, b]⟩, ⟨_, by rwa [e₁, b]⟩, ⟨_, by rwa [e₀, a]⟩]
    have hsub := hW.2.1 _ ⟨j, hj⟩
    have hpts : ∀ s ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (Δ.tail e) (Δ.head e) s ∉ interior U := fun s hs01 =>
      (hsub (levelPoint_mem_hull hs e hs01)).1.2
    have hmid : (1 / 2 : ℝ) • (Δ.tail e + Δ.head e) ∈ U := hi ▸ htU i
    have hend := htU k
    rcases hke with q | q <;> rw [q] at hend
    · refine hpts (1 / 4) ⟨by norm_num, by norm_num⟩ ?_
      convert hU hend hmid (fun q' => Δ.tail_ne_head e ?_) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) using 1
      · rw [AffineMap.lineMap_apply_module]
        module
      · have := congrArg (fun z => (2 : ℝ) • z - Δ.tail e) q'
        simp only [smul_smul] at this
        calc Δ.tail e = (2 : ℝ) • Δ.tail e - Δ.tail e := by module
          _ = _ := this
          _ = Δ.head e := by module
    · refine hpts (3 / 4) ⟨by norm_num, by norm_num⟩ ?_
      convert hU hend hmid (fun q' => Δ.tail_ne_head e ?_) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) using 1
      · rw [AffineMap.lineMap_apply_module]
        module
      · have := congrArg (fun z => (2 : ℝ) • z - Δ.head e) q'
        simp only [smul_smul] at this
        calc Δ.tail e = (2 * (1 / 2) : ℝ) • (Δ.tail e + Δ.head e) - Δ.head e := by module
          _ = _ := this.symm
          _ = Δ.head e := by module
  refine ⟨e, ?_⟩
  obtain ⟨s, hs01, hsk⟩ : ∃ s ∈ Icc (0 : ℝ) 1, levelPoint Δ h e s = W.vertex t k := by
    rcases hke with q | q
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext (by simp [levelPoint, q]) hk.symm⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Prod.ext (by simp [levelPoint, q]) hk.symm⟩
  have hmem : W.vertex t k ∈ connectedComponentIn P.support x :=
    htK (subset_convexHull ℝ _ (mem_range_self k))
  rw [connectedComponentIn_eq hmem]
  exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
    (hsk ▸ levelPoint_mem_hull hs e hs01) (hull_subset_support hW (side_mem hU hW hs hin.1 hin.2))

/-- The middle of a fan and one end of its segment. -/
theorem collarFan_end {a b : ℝ × ℝ} {z z' : ℝ} (hzz : z ≠ z') (j : Fin 4) (l : Fin 3)
    (h : (collarFan a b z z' j l).2 = z) :
    (collarFan a b z z' j l).1 = a ∨ (collarFan a b z z' j l).1 = b := by
  have hm : (z + z') / 2 ≠ z := fun e => hzz (by linarith)
  fin_cases j <;> fin_cases l <;> simp [collarFan, hm, hzz.symm] at h ⊢

/-- **Bottom segments are linked to the outside.** -/
theorem exists_linked_bottom_of_through (hU : StrictConvex ℝ U) (hW : P.IsRealizedBy U W)
    (hP : P.IsDiscs True) (hΓ : ∀ e, Γ.thickness e = 1) (e : Fin Γ.numEdges) :
    ∃ e', Relation.ReflTransGen (Follows Γ) e e' ∧ (Γ.tail e' ∉ U ∨ Γ.head e' ∉ U) :=
  exists_linked_of_level hU hW (fun x hx => (hP.2.2 x hx).1) hΓ isLevelSides_bottom
    isLevelSides_top one_ne_zero
    (fun x hx => exists_side_in_component hU hW isLevelSides_top
      (fun t k hk => by
        obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.upper_collar
        obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k hk
        obtain ⟨-, r, hr⟩ := hfan e j
        obtain ⟨l, rfl⟩ : ∃ l, k = l + r := ⟨k - r, by omega⟩
        refine ⟨e, ⟨2 + r, by rw [hr 2]; fin_cases j <;> simp [collarFan]⟩, ?_⟩
        have hk' := hk
        rw [hr l] at hk' ⊢
        exact collarFan_end (by linarith [hε.1]) j l hk')
      (.inl fun v hv => (W.mem_slab v hv).2)
      (fun y hy => (hP.2.2 y hy).2 trivial 1 (.inr rfl)) hx) e

/-- **Top segments are linked to the outside.** -/
theorem exists_linked_top_of_through (hU : StrictConvex ℝ U) (hW : P.IsRealizedBy U W)
    (hP : P.IsDiscs True) (hΓ' : ∀ e, Γ'.thickness e = 1) (e : Fin Γ'.numEdges) :
    ∃ e', Relation.ReflTransGen (Follows Γ') e e' ∧ (Γ'.tail e' ∉ U ∨ Γ'.head e' ∉ U) :=
  exists_linked_of_level hU hW (fun x hx => (hP.2.2 x hx).1) hΓ' isLevelSides_top
    isLevelSides_bottom zero_ne_one
    (fun x hx => exists_side_in_component hU hW isLevelSides_bottom
      (fun t k hk => by
        obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.lower_collar
        obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k hk
        obtain ⟨-, r, hr⟩ := hfan e j
        obtain ⟨l, rfl⟩ : ∃ l, k = l + r := ⟨k - r, by omega⟩
        refine ⟨e, ⟨2 + r, by rw [hr 2]; fin_cases j <;> simp [collarFan, add_comm]⟩, ?_⟩
        have hk' := hk
        rw [hr l] at hk' ⊢
        exact (collarFan_end (by linarith [hε.1]) j l hk').symm)
      (.inr fun v hv => (W.mem_slab v hv).1)
      (fun y hy => (hP.2.2 y hy).2 trivial 0 (.inl rfl)) hx) e

end FloerLinks.RootValue
