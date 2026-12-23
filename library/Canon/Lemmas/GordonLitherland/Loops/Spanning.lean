/-
Finitely many loops span the linking numbers of a compact surface.
-/
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.Loops.Pieces
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Finite linking-spanning families

A compact surface with edge is covered by finitely many small pieces.  A circle-valued function on
it has a lift on each piece and on each union of two meeting pieces, so its increase round a loop
is a sum of constants attached to the pairs of meeting pieces that the loop runs through.  The
vectors counting the pairs for all loops span a space of finite dimension, so finitely many loops
span the linking numbers of all loops with curves off the surface, the surface connected or not.

## Main results

* `Knot.GordonLitherland.exists_isLinkingSpanning`
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3}

/-- A circle-valued function on a set covered by finitely many connected sets with lifts, two
meeting ones also with a common lift, increases round a closed curve by a sum of constants of the
pairs that the curve runs through; the numbers of times do not depend on the function. -/
theorem exists_counts_liftIncrease {E : Type*} [TopologicalSpace E] {X : Set E} {ι : Type*}
    [Fintype ι] {W : ι → Set E} {U : ι → Set E} (hUo : ∀ i, IsOpen (U i))
    (hcov : X ⊆ ⋃ i, U i) (hUW : ∀ i, U i ∩ X ⊆ W i) (pt : ι → E) (hpt : ∀ i, pt i ∈ W i)
    (hW : ∀ i, IsPreconnected (W i)) (p : ℝ) {x : ℝ → E} (hx : Continuous x)
    (hxp : Function.Periodic x (2 * Real.pi)) (hxX : ∀ t, x t ∈ X) :
    ∃ N : ι × ι → ℕ, ∀ (Φ : E → AddCircle p), ContinuousOn Φ X →
      ∀ (θ : ι → E → ℝ) (θ₂ : ι × ι → E → ℝ),
        (∀ i, ContinuousOn (θ i) (W i) ∧ ∀ q ∈ W i, (θ i q : AddCircle p) = Φ q) →
        (∀ e : ι × ι, (W e.1 ∩ W e.2).Nonempty → ContinuousOn (θ₂ e) (W e.1 ∪ W e.2) ∧
          ∀ q ∈ W e.1 ∪ W e.2, (θ₂ e q : AddCircle p) = Φ q) →
        AddCircle.liftIncrease (fun t => Φ (x t)) 0 (2 * Real.pi) =
          ∑ e, (N e : ℝ) * (θ₂ e (pt e.2) - θ₂ e (pt e.1)) := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (c := fun i => x ⁻¹' U i)
    (fun i => (hUo i).preimage hx) fun t _ => by simpa using mem_iUnion.1 (hcov (hxX t))
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hcov (hxX 0))
  have : Nonempty ι := ⟨i₀⟩
  choose! c hc using hleb
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (div_pos hδ Real.two_pi_pos)
  set M := M₀ + 1 with hMdef
  set tm : ℕ → ℝ := fun k => 2 * Real.pi * k / M with htm
  have hM : (0 : ℝ) < M := by simp [M]; positivity
  have htle : ∀ k, tm k ≤ tm (k + 1) := fun k => by
    simp only [htm]; gcongr; linarith
  have htmem : ∀ k ≤ M, tm k ∈ Icc 0 (2 * Real.pi) := fun k hk => by
    refine ⟨by simp only [htm]; positivity, ?_⟩
    simp only [htm, div_le_iff₀ hM]
    gcongr
  let ix : ℕ → ι := fun k => c (tm (k % M))
  have hix : ∀ k < M, ∀ t ∈ Icc (tm k) (tm (k + 1)), x t ∈ W (ix k) := fun k hk t ht => by
    refine hUW _ ⟨?_, hxX t⟩
    have hkM : k % M = k := Nat.mod_eq_of_lt hk
    simp only [ix, hkM]
    refine hc _ (htmem k hk.le) (show t ∈ Metric.ball (tm k) δ from ?_)
    have h1 : tm (k + 1) - tm k < δ := by
      simp only [htm]
      push_cast at hM₀ ⊢
      rw [lt_div_iff₀ Real.two_pi_pos] at hM₀
      calc 2 * Real.pi * ((k : ℝ) + 1) / M - 2 * Real.pi * k / M
          = 1 / ((M₀ : ℝ) + 1) * (2 * Real.pi) := by simp [hMdef]; field_simp; ring
        _ < δ := hM₀
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hstart : ∀ k ≤ M, x (tm k) ∈ W (ix k) := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · have e : x (tm M) = x (tm 0) := by
        simp only [htm, Nat.cast_zero, mul_zero, zero_div, mul_div_assoc, div_self hM.ne', mul_one]
        simpa using hxp 0
      have : ix M = ix 0 := by simp [ix]
      rw [e, this]
      exact hix 0 (by omega) _ ⟨le_rfl, htle 0⟩
    · exact hix k hk _ ⟨le_rfl, htle k⟩
  refine ⟨fun e => ((Finset.range M).filter fun k => (ix k, ix (k + 1)) = e).card,
    fun Φ hΦ θ θ₂ hθ hθ₂ => ?_⟩
  have hcont : Continuous fun t => Φ (x t) := hΦ.comp_continuous hx hxX
  let φ : ℕ → ℝ := fun k => θ (ix k) (x (tm k)) - θ (ix k) (pt (ix k))
  let D : ι × ι → ℝ := fun e => θ₂ e (pt e.2) - θ₂ e (pt e.1)
  -- the increase over one step
  have hstep : ∀ k < M, AddCircle.liftIncrease (fun t => Φ (x t)) (tm k) (tm (k + 1)) =
      φ (k + 1) - φ k + D (ix k, ix (k + 1)) := by
    intro k hk
    have hend : x (tm (k + 1)) ∈ W (ix k) := hix k hk _ ⟨htle k, le_rfl⟩
    have hend' : x (tm (k + 1)) ∈ W (ix (k + 1)) := hstart (k + 1) hk
    obtain ⟨hc2, hl2⟩ := hθ₂ (ix k, ix (k + 1)) ⟨_, hend, hend'⟩
    have h1 : θ₂ (ix k, ix (k + 1)) (x (tm (k + 1))) - θ (ix k) (x (tm (k + 1))) =
        θ₂ (ix k, ix (k + 1)) (pt (ix k)) - θ (ix k) (pt (ix k)) :=
      AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) (hW _)
        (hc2.mono subset_union_left) (hθ _).1
        (fun q hq => by rw [hl2 q (Or.inl hq), (hθ _).2 q hq, sub_self]) hend (hpt _)
    have h2 : θ₂ (ix k, ix (k + 1)) (x (tm (k + 1))) - θ (ix (k + 1)) (x (tm (k + 1))) =
        θ₂ (ix k, ix (k + 1)) (pt (ix (k + 1))) - θ (ix (k + 1)) (pt (ix (k + 1))) :=
      AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) (hW _)
        (hc2.mono subset_union_right) (hθ _).1
        (fun q hq => by rw [hl2 q (Or.inr hq), (hθ _).2 q hq, sub_self]) hend' (hpt _)
    rw [AddCircle.liftIncrease_comp_eq (Ω := Φ) (c := 0) (hθ (ix k)).1
      (fun q hq => by rw [(hθ _).2 q hq, add_zero]) hx.continuousOn
      fun t ht => hix k hk t (uIcc_of_le (htle k) ▸ ht)]
    simp only [φ, D]
    linarith
  have hsum : ∀ K ≤ M, AddCircle.liftIncrease (fun t => Φ (x t)) (tm 0) (tm K) =
      φ K - φ 0 + ∑ k ∈ Finset.range K, D (ix k, ix (k + 1)) := by
    intro K hK
    induction K with
    | zero => simp [AddCircle.liftIncrease_self]
    | succ K ih =>
      rw [← AddCircle.liftIncrease_add_adjacent (b := tm K)
          (by simp only [htm, Nat.cast_zero, mul_zero, zero_div]; positivity) (htle K)
          hcont.continuousOn,
        ih (by omega), hstep K (by omega), Finset.sum_range_succ]
      ring
  have hφ : φ M = φ 0 := by
    have e : x (tm M) = x (tm 0) := by
      simp only [htm, Nat.cast_zero, mul_zero, zero_div, mul_div_assoc, div_self hM.ne', mul_one]
      simpa using hxp 0
    simp only [φ, e, show ix M = ix 0 by simp [ix]]
  have htotal := hsum M le_rfl
  rw [hφ, sub_self, zero_add, show tm 0 = 0 by simp [htm],
    show tm M = 2 * Real.pi by simp only [htm, mul_div_assoc, div_self hM.ne', mul_one]] at htotal
  rw [htotal, ← Finset.sum_fiberwise_of_maps_to (g := fun k => (ix k, ix (k + 1)))
    (fun k _ => Finset.mem_univ _) fun k => D (ix k, ix (k + 1))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2], Finset.sum_const,
    nsmul_eq_mul]

/-- A piece of a compact convex part of the plane carries a lift of a circle-valued function. -/
theorem SurfacePiece.exists_lift (P : SurfacePiece F C) {K : Set (ℝ × ℝ)} (hK : K ⊆ P.K)
    (hKc : IsCompact K) (hKv : Convex ℝ K) {p : ℝ} {Φ : E3 → AddCircle p} (hΦ : ContinuousOn Φ F) :
    ∃ g : E3 → ℝ, ContinuousOn g (P.param '' K) ∧
      ∀ q ∈ P.param '' K, (g q : AddCircle p) = Φ q := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, continuousOn_const, by simp⟩
  exact AddCircle.exists_continuousOn_lift_image hKc hKv hne (P.continuousOn_param.mono hK)
    (fun a ha b hb e => by rw [← P.coord_param a (hK ha), e, P.coord_param b (hK hb)])
    (hΦ.mono (image_subset_iff.2 fun y hy => (P.param_mem y (hK hy)).2))

/-- Every compact surface with edge has a finite family of loops that spans the linking numbers of
its loops with closed curves off it. -/
theorem exists_isLinkingSpanning (hC : IsClosed C) (hFc : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ (r : ℕ) (a : Fin r → ℝ → E3), IsLinkingSpanning F a := by
  classical
  choose P hP using fun q : F => exists_surfacePiece hC hint hedge q.2
  -- large compact pieces
  choose K hKsub hKc hKv hKq hKmaps hKnhds using fun q : F =>
    (P q).exists_compact_convex (U := univ) ⟨hP q, q.2⟩ univ_mem
  choose V hVo hVq hVsub using fun q : F => mem_nhdsWithin.1 (hKnhds q)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hFc (c := V) hVo
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hVq ⟨q, hq⟩⟩
  -- small ones
  choose k hksub hkc hkv hkq hkmaps hknhds using fun q : F =>
    (P q).exists_compact_convex (U := Metric.ball (q : E3) (δ / 3)) ⟨hP q, q.2⟩
      (Metric.ball_mem_nhds _ (by positivity))
  choose u huo huq husub using fun q : F => mem_nhdsWithin.1 (hknhds q)
  obtain ⟨s, hs⟩ := hFc.elim_finite_subcover u huo fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, huq ⟨q, hq⟩⟩
  let W : s → Set E3 := fun i => (P i).param '' k i
  have hpt : ∀ i : s, ((i : F) : E3) ∈ W i := fun i =>
    ⟨_, hkq i, (P i).param_coord _ ⟨hP i, (i : F).2⟩⟩
  have hWpre : ∀ i : s, IsPreconnected (W i) := fun i =>
    (hkv i).isPreconnected.image _ ((P i).continuousOn_param.mono (hksub i))
  -- two meeting small pieces lie in a large one
  have hbig : ∀ i j : s, (W i ∩ W j).Nonempty → ∃ q : F, W i ∪ W j ⊆ (P q).param '' K q := by
    rintro i j ⟨z, hzi, hzj⟩
    obtain ⟨q, hq⟩ := hleb (i : F) (i : F).2
    have hball : ∀ (l : s), ∀ w ∈ W l, dist w ((l : F) : E3) < δ / 3 := fun l w hw => by
      obtain ⟨y, hy, rfl⟩ := hw
      exact Metric.mem_ball.1 (hkmaps l hy)
    have hF : ∀ (l : s), W l ⊆ F := fun l => image_subset_iff.2 fun y hy =>
      ((P l).param_mem y (hksub l hy)).2
    refine ⟨q, fun w hw => hVsub q ⟨hq (Metric.mem_ball.2 ?_), hw.elim (fun h => hF i h)
      fun h => hF j h⟩⟩
    rcases hw with hw | hw
    · linarith [hball i w hw]
    · linarith [hball j w hw, hball i z hzi, hball j z hzj, dist_triangle_right ((i : F) : E3)
        ((j : F) : E3) z, dist_triangle w ((j : F) : E3) ((i : F) : E3),
        dist_comm ((i : F) : E3) ((j : F) : E3), dist_comm z ((i : F) : E3),
        dist_comm z ((j : F) : E3)]
  have hcnt : ∀ x : {x : ℝ → E3 // IsLoopIn F x}, _ := fun x =>
    exists_counts_liftIncrease (W := W) (U := fun i : s => u i) (fun i => huo i)
      (fun q hq => by
        obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hqi⟩)
      (fun i => husub i) (fun i => ((i : F) : E3)) hpt hWpre (4 * Real.pi)
      x.2.contDiff.continuous x.2.periodic x.2.mem
  choose N hN using hcnt
  -- loops that span the vectors of counts
  let v : {x : ℝ → E3 // IsLoopIn F x} → s × s → ℚ := fun x e => N x e
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (range v)
  have : Fintype b := hli.setFinite.fintype
  choose w hw using fun y : b => hb y.2
  refine ⟨Fintype.card b, fun i => (w ((Fintype.equivFin b).symm i)).1, fun i =>
    (w _).2, fun x hx => ?_⟩
  have hmem : v ⟨x, hx⟩ ∈ Submodule.span ℚ b := by
    rw [hspan]; exact Submodule.subset_span (mem_range_self _)
  rw [← Subtype.range_coe (s := b), Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine ⟨fun i => q ((Fintype.equivFin b).symm i), fun z hz => ?_⟩
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  have hΦ : ContinuousOn (fun y => solidAngleAt z y) F :=
    (continuousOn_solidAngleAt (hz.contDiff.of_le (by simp)) hz.periodic).mono
      fun y hy ⟨t, ht⟩ => hz.mem t (ht ▸ hy)
  choose θ hθ using fun i : s => (P i).exists_lift (hksub i) (hkc i) (hkv i) hΦ
  have hθ₂' : ∀ e : s × s, ∃ g : E3 → ℝ, (W e.1 ∩ W e.2).Nonempty →
      ContinuousOn g (W e.1 ∪ W e.2) ∧
        ∀ y ∈ W e.1 ∪ W e.2, (g y : AddCircle (4 * Real.pi)) = solidAngleAt z y := by
    intro e
    by_cases hne : (W e.1 ∩ W e.2).Nonempty
    · obtain ⟨o, ho⟩ := hbig _ _ hne
      obtain ⟨g, hg, hg'⟩ := (P o).exists_lift (hKsub o) (hKc o) (hKv o) hΦ
      exact ⟨g, fun _ => ⟨hg.mono ho, fun y hy => hg' y (ho hy)⟩⟩
    · exact ⟨0, fun h => absurd h hne⟩
  choose θ₂ hθ₂ using hθ₂'
  let D : s × s → ℝ := fun e => θ₂ e ((e.2 : F) : E3) - θ₂ e ((e.1 : F) : E3)
  have hlk : ∀ y : {x : ℝ → E3 // IsLoopIn F x},
      4 * Real.pi * (curveLinkingNumber y.1 z : ℝ) = ∑ e, (v y e : ℝ) * D e := fun y => by
    rw [mul_curveLinkingNumber_eq_liftIncrease (hz.contDiff.of_le (by simp)) hz.periodic hz.mem
      (y.2.contDiff.of_le (by simp)) y.2.periodic y.2.mem, hN y _ hΦ θ θ₂ hθ hθ₂]
    exact Finset.sum_congr rfl fun e _ => by simp [v, D]
  have key : 4 * Real.pi * (curveLinkingNumber x z : ℝ) =
      4 * Real.pi * ∑ y : b, (q y : ℝ) * (curveLinkingNumber (w y).1 z : ℝ) := by
    rw [hlk ⟨x, hx⟩, ← hq, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_left_comm, hlk (w y), Finset.mul_sum, hw y]
    exact Finset.sum_congr rfl fun e _ => mul_assoc ..
  rw [Equiv.sum_comp (Fintype.equivFin b).symm
    fun y => q y * (curveLinkingNumber (w y).1 z : ℚ)]
  have key' := mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) key
  exact Rat.cast_injective (α := ℝ) (by push_cast; exact key')

end Knot.GordonLitherland
