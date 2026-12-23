/-
Functions of the manifold that grow from the ends of a relative framed link.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.LeftInverse
import Canon.Lemmas.FurtherNotions.TransverseEnds.Push
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.EndNormal.Junction
import Canon.Lemmas.Skein.Relative.Reedge
import Canon.Lemmas.Skein.Wall.Reparam
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Functions that grow from the ends of a relative framed link

For a relative framed link there is a smooth function of the manifold, with support near the framed
points, which vanishes on the framed points, has values in `[0, 1]` on the link, and grows with
positive speed along the rectangles of the link at their ends.  The growth does not depend on the
parametrisation, and it is the same for all links that agree near the framed points.

## Main definitions

* `FurtherNotions.TransverseEnds.GrowsAt I U b a S r`: the function `r` grows from the ends of a link.

## Main results

* `FurtherNotions.TransverseEnds.exists_growsAt`: every link has such a function.
* `FurtherNotions.TransverseEnds.GrowsAt.of_inter_eq`: the growth depends on the link near the framed
  points only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- A smooth function is differentiable along the lines of a rectangle read from its end. -/
theorem differentiableWithinAt_comp_endGerm (h : IsRelLinkParam I N ξ b a) {r : W → ℝ}
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (j : Fin m) (e : Bool) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (fun s => r (endGerm (a j) e (s, t))) (Icc 0 1) s := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => r (endGerm (a j) e (s, t))) (Icc 0 1) :=
    hr.comp_contMDiffOn ((h.contMDiffOn_endGerm j e).comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun s hs => ⟨hs, ht⟩)
  exact (contMDiffOn_iff_contDiffOn.1 h1 s hs).differentiableWithinAt (by simp)

/-- The two ends of the rectangles, read as paths, are different points of the link. -/
theorem endGerm_zero_injective (h : IsRelLinkParam I N ξ b a) {j j' : Fin m} {e e' : Bool} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ bandRect) (hq1 : q.1 < 1)
    (heq : endGerm (a j) e (0, t) = endGerm (a j') e' q) : j = j' ∧ e = e' ∧ q = (0, t) := by
  have h0 : ((0 : ℝ), t) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have hb : endGerm (a j') e' q ∈ regionBoundary I N := by
    rw [← heq]
    exact (h.endGerm_mem_regionBoundary_iff j e h0).2 (Or.inl rfl)
  have hq0 : q.1 = 0 := ((h.endGerm_mem_regionBoundary_iff j' e' hq).1 hb).resolve_right hq1.ne
  obtain ⟨s, t'⟩ := q
  obtain rfl : s = 0 := hq0
  rw [endGerm_apply, endGerm_apply] at heq
  obtain ⟨rfl, hflip⟩ := h.2.2.2.2.1 j j' _ (endFlip_mem h0) _ (endFlip_mem hq) heq
  cases e <;> cases e' <;> simp [endFlip] at hflip ⊢ <;> linarith

/-- The function `r` of the manifold *grows from the ends* of the link `(b, a)`, at the end points in
`S`: it is smooth with support in `U` and values in `[0, 1]` on the link, vanishes at all end points
of the rectangles, and grows along the rectangles with positive speed at the end points in `S`. -/
structure GrowsAt (I : ModelWithCorners ℝ E H) (U : Set W) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (S : Set W) (r : W → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ r
  /-- The function has support in `U`. -/
  tsupport_subset : tsupport r ⊆ U
  /-- The function has values in `[0, 1]` on the link. -/
  mem_Icc : ∀ x ∈ bandSet b ∪ arcSet a, r x ∈ Icc (0 : ℝ) 1
  /-- The function vanishes at the ends. -/
  zero : ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, r (endGerm (a j) e (0, t)) = 0
  /-- The function grows from the ends in `S`. -/
  pos : ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) ∈ S →
    0 < derivWithin (fun s => r (endGerm (a j) e (s, t))) (Icc 0 1) 0

variable {U S S' : Set W} {r r' : W → ℝ}

omit [T2Space W] [IsManifold I ∞ W] in
/-- A function that grows from the ends has a nonnegative derivative along all rectangles at all
ends. -/
theorem GrowsAt.derivWithin_nonneg (hr : GrowsAt I U b a S r) (j : Fin m) (e : Bool) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ derivWithin (fun s => r (endGerm (a j) e (s, t))) (Icc 0 1) 0 := by
  refine derivWithin_nonneg_of_eventually (hr.zero j e t ht) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (hr.mem_Icc _ (Or.inr ?_)).1
  rw [endGerm_apply]
  exact mem_arcSet_of_mem_rect a j (endFlip_mem ⟨hs, ht⟩)

omit [T2Space W] [IsManifold I ∞ W] in
/-- The zero function grows nowhere. -/
theorem growsAt_zero : GrowsAt I U b a ∅ fun _ => 0 := by
  refine ⟨contMDiff_const, ?_, fun _ _ => left_mem_Icc.2 zero_le_one, fun _ _ _ _ => rfl,
    fun _ _ _ _ hx => absurd hx (notMem_empty _)⟩
  rw [show (fun _ : W => (0 : ℝ)) = 0 from rfl, tsupport_zero]
  exact empty_subset U

/-- The mean of two functions that grow from the ends. -/
theorem GrowsAt.midpoint (h : IsRelLinkParam I N ξ b a) (hr : GrowsAt I U b a S r)
    (hr' : GrowsAt I U b a S' r') : GrowsAt I U b a (S ∪ S') fun x => 2⁻¹ * (r x + r' x) := by
  refine ⟨contMDiff_const.mul (hr.contMDiff.add hr'.contMDiff), ?_, fun x hx => ?_,
    fun j e t ht => ?_, fun j e t ht hS => ?_⟩
  · exact (closure_mono (Function.support_mul_subset_right _ _)).trans
      ((tsupport_add r r').trans (union_subset hr.tsupport_subset hr'.tsupport_subset))
  · have h1 := hr.mem_Icc x hx
    have h2 := hr'.mem_Icc x hx
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rw [hr.zero j e t ht, hr'.zero j e t ht, add_zero, mul_zero]
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [derivWithin_const_mul_field,
      derivWithin_fun_add (differentiableWithinAt_comp_endGerm h hr.contMDiff j e ht h0)
      (differentiableWithinAt_comp_endGerm h hr'.contMDiff j e ht h0)]
    refine mul_pos (by norm_num) ?_
    rcases hS with hS | hS
    · exact add_pos_of_pos_of_nonneg (hr.pos j e t ht hS) (hr'.derivWithin_nonneg j e ht)
    · exact add_pos_of_nonneg_of_pos (hr.derivWithin_nonneg j e ht) (hr'.pos j e t ht hS)

/-- **Growth at one end point.**  Near an end point of a relative framed link there is a function
that grows from the ends. -/
theorem exists_growsAt_nhds [FiniteDimensional ℝ E] (h : IsRelLinkParam I N ξ b a) (j : Fin m)
    (e : Bool) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hU : U ∈ 𝓝 (endGerm (a j) e (0, t))) :
    ∃ V ∈ 𝓝 (endGerm (a j) e (0, t)), ∃ r : W → ℝ, GrowsAt I U b a V r := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → W, G = endGerm (a j) e := ⟨_, rfl⟩
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G bandRect := hG ▸ h.contMDiffOn_endGerm j e
  have hGi : InjOn G bandRect := hG ▸ h.injOn_endGerm j e
  have hGimg : G '' bandRect = a j '' bandRect := hG ▸ image_endGerm (a j) e
  have h0 : ((0 : ℝ), t) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, ht⟩
  rw [← hG] at hU ⊢
  -- the left inverse near the end point
  obtain ⟨g, O, hO, hpO, hg, hgG⟩ := exists_contMDiffOn_leftInverse hGs h0
    (hG ▸ h.injective_mfderivWithin_endGerm j e h0)
  obtain ⟨δ, hδ, hδG⟩ := Metric.mem_nhdsWithin_iff.1 hgG
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  set B : Set (ℝ × ℝ) := Metric.ball ((0 : ℝ), t) (min δ 1) with hB
  have hB1 : ∀ q ∈ B, q.1 < 1 := fun q hq => by
    have h1 : dist q.1 0 < min δ 1 := (le_max_left _ _).trans_lt hq
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt (h1.trans_le (min_le_right _ _))
  -- a neighbourhood in which the link is the end of the rectangle
  obtain ⟨R, hR, hRd, hRL⟩ := h.exists_isClosed_rest j
  have hC : IsClosed (G '' (bandRect \ B)) :=
    ((isCompact_bandRect.diff Metric.isOpen_ball).image_of_continuousOn
      (hGs.continuousOn.mono sdiff_subset)).isClosed
  set V₀ : Set W := O ∩ interior U ∩ (R ∪ G '' (bandRect \ B))ᶜ with hV₀
  have hV₀o : IsOpen V₀ := (hO.inter isOpen_interior).inter (hR.union hC).isOpen_compl
  have hpV₀ : G (0, t) ∈ V₀ := by
    refine ⟨⟨hpO, mem_interior_iff_mem_nhds.2 hU⟩, ?_⟩
    rintro (h1 | ⟨q, hq, hqe⟩)
    · exact disjoint_left.1 hRd (hGimg ▸ mem_image_of_mem G h0) h1
    · rw [hGi hq.1 h0 hqe] at hq
      exact hq.2 (Metric.mem_ball_self hδ')
  have hLV₀ : ∀ x ∈ bandSet b ∪ arcSet a, x ∈ V₀ → ∃ q ∈ bandRect ∩ B, G q = x := by
    intro x hx hxV
    rcases hRL hx with h1 | h1
    · obtain ⟨q, hq, rfl⟩ := hGimg.symm ▸ h1
      exact ⟨q, ⟨hq, by_contra fun hqB => hxV.2 (Or.inr ⟨q, ⟨hq, hqB⟩, rfl⟩)⟩, rfl⟩
    · exact absurd (Or.inl h1) hxV.2
  have hgG' : ∀ q ∈ bandRect ∩ B, g (G q) = q := fun q hq =>
    hδG ⟨Metric.ball_subset_ball (min_le_left _ _) hq.2, hq.1⟩
  -- the function: the depth times a bump function
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (G (0, t))).mem_iff.1
    (hV₀o.mem_nhds hpV₀)
  have hsupp : tsupport (fun x => χ x * (g x).1) ⊆ tsupport χ :=
    closure_mono (Function.support_mul_subset_left _ _)
  have hend : ∀ j' e', ∀ t' ∈ Icc (-1 : ℝ) 1, endGerm (a j') e' (0, t') ∈ V₀ →
      endGerm (a j') e' = G ∧ ((0 : ℝ), t') ∈ bandRect ∩ B := by
    intro j' e' t' ht' hV
    obtain ⟨q, hq, hqe⟩ := hLV₀ _ (Or.inr (by
      rw [endGerm_apply]
      exact mem_arcSet_of_mem_rect a j' (endFlip_mem ⟨left_mem_Icc.2 zero_le_one, ht'⟩))) hV
    rw [hG] at hqe
    obtain ⟨rfl, rfl, rfl⟩ := endGerm_zero_injective h ht' hq.1 (hB1 q hq.2) hqe.symm
    exact ⟨hG.symm, hq⟩
  refine ⟨Function.support χ, χ.support_mem_nhds, fun x => χ x * (g x).1,
    ⟨?_, ?_, fun x hx => ?_, fun j' e' t' ht' => ?_, fun j' e' t' ht' hS => ?_⟩⟩
  · refine contMDiff_of_tsupport fun x hx => ?_
    have hxV := hχ (hsupp hx)
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ g x := hg.contMDiffAt (hO.mem_nhds hxV.1.1)
    exact χ.contMDiff.contMDiffAt.mul (contDiff_fst.contMDiff.contMDiffAt.comp x h1)
  · exact hsupp.trans (hχ.trans fun x hx => interior_subset hx.1.2)
  · by_cases hxχ : x ∈ tsupport χ
    · obtain ⟨q, hq, rfl⟩ := hLV₀ x hx (hχ hxχ)
      rw [hgG' q hq]
      exact ⟨mul_nonneg χ.nonneg hq.1.1.1, mul_le_one₀ χ.le_one hq.1.1.1 hq.1.1.2⟩
    · rw [image_eq_zero_of_notMem_tsupport hxχ, zero_mul]
      exact left_mem_Icc.2 zero_le_one
  · by_cases hxχ : endGerm (a j') e' (0, t') ∈ tsupport χ
    · obtain ⟨he, hq⟩ := hend j' e' t' ht' (hχ hxχ)
      rw [he, hgG' _ hq, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hxχ, zero_mul]
  · obtain ⟨he, hq⟩ := hend j' e' t' ht' (hχ (subset_tsupport _ hS))
    rw [he] at hS ⊢
    have hχp : 0 < χ (G (0, t')) := lt_of_le_of_ne χ.nonneg (Ne.symm hS)
    have hχd : HasDerivWithinAt (fun s => χ (G (s, t')))
        (derivWithin (fun s => χ (G (s, t'))) (Icc 0 1) 0) (Icc 0 1) 0 := by
      have := differentiableWithinAt_comp_endGerm h χ.contMDiff j' e' ht' (left_mem_Icc.2 zero_le_one)
      rw [he] at this
      exact this.hasDerivWithinAt
    have hd := hχd.fun_mul (hasDerivWithinAt_id (0 : ℝ) (Icc 0 1))
    have hev : (fun s => χ (G (s, t')) * (g (G (s, t'))).1) =ᶠ[𝓝[Icc 0 1] 0]
        fun s => χ (G (s, t')) * id s := by
      have hBn : (fun s : ℝ => ((s, t') : ℝ × ℝ)) ⁻¹' B ∈ 𝓝 (0 : ℝ) :=
        (Continuous.prodMk_left t').continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hBn] with s hs hsB
      rw [hgG' (s, t') ⟨⟨hs, ht'⟩, hsB⟩, id]
    rw [(hd.congr_of_eventuallyEq hev (by rw [hgG' _ hq, id])).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
    simpa using hχp

/-- **A function that grows from all ends.**  For a relative framed link and a neighbourhood `U` of
its framed points there is a function with support in `U` that grows from all ends. -/
theorem exists_growsAt [FiniteDimensional ℝ E] (h : IsRelLinkParam I N ξ b a)
    (hU : ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, U ∈ 𝓝 (endGerm (a j) e (0, t))) :
    ∃ r : W → ℝ, GrowsAt I U b a univ r := by
  set K : Set W := ⋃ x : Fin m × Bool, (fun t : ℝ => endGerm (a x.1) x.2 (0, t)) '' Icc (-1) 1
    with hKdef
  have hK : IsCompact K := isCompact_iUnion fun x => isCompact_Icc.image_of_continuousOn
    ((h.contMDiffOn_endGerm x.1 x.2).continuousOn.comp (Continuous.prodMk_right 0).continuousOn
      fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩)
  obtain ⟨r, hr⟩ : ∃ r : W → ℝ, GrowsAt I U b a K r := by
    refine hK.induction_on (p := fun S => ∃ r : W → ℝ, GrowsAt I U b a S r) ?_ ?_ ?_ ?_
    · exact ⟨_, growsAt_zero⟩
    · exact fun S S' hSS' ⟨r, hr⟩ =>
        ⟨r, { hr with pos := fun j e t ht hx => hr.pos j e t ht (hSS' hx) }⟩
    · exact fun S S' ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨_, hr.midpoint h hr'⟩
    · intro x hx
      obtain ⟨⟨j, e⟩, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨V, hV, r, hr⟩ := exists_growsAt_nhds h j e ht (hU j e t ht)
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, r, hr⟩
  exact ⟨r, { hr with pos := fun j e t ht _ => hr.pos j e t ht (mem_iUnion.2 ⟨(j, e), t, ht, rfl⟩) }⟩

/-- **The growth does not depend on the parametrisation,** and it depends on the link near the framed
points only: a function that grows from the ends of a relative framed link grows from the ends of
every relative framed link with the same framed points that agrees with it in an open set `U`
which contains the framed points and the support of the function. -/
theorem GrowsAt.of_inter_eq (hξ : IsFramedPoints I N ξ) (h : IsRelLinkParam I N ξ b a)
    (hr : GrowsAt I U b a univ r) (hU : IsOpen U) (hUξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U)
    {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h' : IsRelLinkParam I N ξ b' a')
    (hL : (bandSet b ∪ arcSet a) ∩ U = (bandSet b' ∪ arcSet a') ∩ U) :
    GrowsAt I U b' a' univ r := by
  have hend : ∀ j' e', ∃ j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a j) e (0, t) ∈ U ∧ endGerm (a j) e (0, t) = endGerm (a' j') e' (0, t) := by
    intro j' e'
    obtain ⟨i, hi⟩ := h'.exists_endGerm_zero_eq j' e'
    obtain ⟨j, e, hj⟩ := h.exists_endGerm_eq hξ i
    exact ⟨j, e, fun t ht => ⟨hj t ht ▸ hUξ i t ht, (hj t ht).trans (hi t ht).symm⟩⟩
  refine ⟨hr.contMDiff, hr.tsupport_subset, fun p hp => ?_, fun j' e' t ht => ?_,
    fun j' e' t ht _ => ?_⟩
  · by_cases hpU : p ∈ U
    · exact hr.mem_Icc p (hL.symm.subset ⟨hp, hpU⟩).1
    · rw [image_eq_zero_of_notMem_tsupport fun h => hpU (hr.tsupport_subset h)]
      exact left_mem_Icc.2 zero_le_one
  · obtain ⟨j, e, hj⟩ := hend j' e'
    rw [← (hj t ht).2]
    exact hr.zero j e t ht
  obtain ⟨j, e, hj⟩ := hend j' e'
  obtain ⟨η, Θ, hη, hΘ, hΘ0, -, -, hΘi, hΘG⟩ :=
    exists_endGerm_transition h h' hU hL (fun t ht => (hj t ht).1) fun t ht => (hj t ht).2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc zero_lt_one 0 h0
  have h0t : ((0 : ℝ), t) ∈ bandRect := ⟨h0, ht⟩
  -- the function along the first rectangle
  set f : ℝ × ℝ → ℝ := fun q => r (endGerm (a j) e q) with hf
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f bandRect (0, t)) bandRect (0, t) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ f bandRect :=
      hr.contMDiff.comp_contMDiffOn (h.contMDiffOn_endGerm j e)
    exact ((contMDiffOn_iff_contDiffOn.1 h1 _ h0t).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  set D := fderivWithin ℝ f bandRect (0, t) with hD
  have hD1 : 0 < D (1, 0) := by
    have h1 := hfd.comp_hasDerivWithinAt (f := fun s : ℝ => (s, t)) (t := bandRect) 0
      ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).prodMk (hasDerivWithinAt_const _ _ t))
      fun s hs => ⟨hs, ht⟩
    rw [← h1.derivWithin hu]
    exact hr.pos j e t ht (mem_univ _)
  have hD2 : D (0, 1) = 0 := by
    have h1 := hfd.comp_hasDerivWithinAt (f := fun τ : ℝ => ((0 : ℝ), τ)) (t := bandRect) t
      ((hasDerivWithinAt_const t (Icc (-1 : ℝ) 1) (0 : ℝ)).prodMk
        (hasDerivWithinAt_id t (Icc (-1 : ℝ) 1))) fun τ hτ => ⟨h0, hτ⟩
    have hu' : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num) t ht
    exact hu'.eq_deriv _ h1 ((hasDerivWithinAt_const t (Icc (-1 : ℝ) 1) (0 : ℝ)).congr
      (fun τ hτ => hr.zero j e τ hτ) (hr.zero j e t ht))
  -- the speed of the change of parameters
  set v : ℝ × ℝ := fderiv ℝ Θ (0, t) (1, 0) with hv
  have hΘd : HasFDerivAt Θ (fderiv ℝ Θ (0, t)) (0, t) :=
    (hΘ.differentiable (by simp) _).hasFDerivAt
  have hΘs : HasDerivAt (fun s : ℝ => Θ (s, t)) v 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, t)) hΘd
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ t))
  have hΘt : fderiv ℝ Θ (0, t) (0, 1) = (0, 1) := by
    have h1 : HasDerivAt (fun τ : ℝ => Θ (0, τ)) (fderiv ℝ Θ (0, t) (0, 1)) t :=
      HasFDerivAt.comp_hasDerivAt t (f := fun τ : ℝ => ((0 : ℝ), τ)) hΘd
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    have hu' : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num) t ht
    have h2 : HasDerivWithinAt (fun τ : ℝ => Θ (0, τ)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) t :=
      (((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt).congr
        (fun τ hτ => hΘ0 τ hτ) (hΘ0 t ht)
    exact hu'.eq_deriv _ h1.hasDerivWithinAt h2
  have hnear : Icc (0 : ℝ) η ∈ 𝓝[Icc 0 1] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)] with s hs hs'
      using ⟨hs.1, hs'.le⟩
  have hv1 : 0 < v.1 := by
    have h1 : 0 ≤ v.1 := by
      have h2 : HasDerivWithinAt (fun s : ℝ => (Θ (s, t)).1) v.1 (Icc 0 1) 0 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΘs).hasDerivWithinAt
      rw [← h2.derivWithin hu]
      refine derivWithin_nonneg_of_eventually (by rw [hΘ0 t ht]) ?_
      filter_upwards [hnear] with s hs using (hΘG s hs t ht).1.1.1
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 : fderiv ℝ Θ (0, t) (1, 0) = fderiv ℝ Θ (0, t) (0, v.2) := by
      rw [show ((0 : ℝ), v.2) = v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hΘt, ← hv]
      exact Prod.ext (by simp [← h2]) (by simp)
    exact one_ne_zero (Prod.mk.inj (hΘi t ht h3)).1
  -- the function along the second rectangle
  have hcomp : HasDerivWithinAt (fun s => f (Θ (s, t))) (D v) (Icc 0 η) 0 := by
    have h1 : HasFDerivWithinAt f D bandRect (Θ (0, t)) := by rwa [hΘ0 t ht]
    exact h1.comp_hasDerivWithinAt (0 : ℝ) hΘs.hasDerivWithinAt fun s hs => (hΘG s hs t ht).1
  have hcomp' : HasDerivWithinAt (fun s => r (endGerm (a' j') e' (s, t))) (D v) (Icc 0 1) 0 := by
    refine HasDerivWithinAt.mono_of_mem_nhdsWithin (hcomp.congr (fun s hs => ?_) ?_) hnear
    · exact congrArg r (hΘG s hs t ht).2.symm
    · exact congrArg r (hΘG 0 (left_mem_Icc.2 hη.le) t ht).2.symm
  rw [hcomp'.derivWithin hu, show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, hD2, smul_zero, add_zero]
  exact mul_pos hv1 hD1

end FurtherNotions.TransverseEnds
