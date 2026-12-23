/-
The regions of a drawing and their shading.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Official
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PlaneColouring
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The regions of a drawing and their shading

The regions of a drawing are shaded by the number of strings on the left. At most two of them meet
at a point which is not a vertex, and they have different shadings.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.eventually_isShadedAt`: the shading is locally constant.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_isShadedAt_ne`: it changes across the strings.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_region`: the regions in an open set.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_connectedComponentIn`: the regions near a point.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_contDiff`: an equation of the drawing near a point.
* `FurtherNotions.PlanarIsotopy.IsDrawing.isShadedAt_apply_iff`: a homeomorphism between drawings
  respects their shadings if it does so at one point.
-/

open Set Metric Filter Topology ShadedPlanar
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The shading of a drawing

The regions of a drawing of a picture are shaded by the number of strings on the left of their
points. The shading does not change inside a region, and it changes across every string. -/

section Shading

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {w : List (Slice ι)}
  {S : Set ℂ} {σ : Bool} {q : ℂ}

/-- The shading of the gaps of a list of slices is a colouring. -/
theorem isGapColouring_shade (hσ : IsShaded X σ w) :
    IsGapColouring X w (fun i m => shade (X i).1 m) fun _ t => shade σ t := by
  intro k hk
  have hi := hσ _ (List.getElem_mem hk)
  generalize w[k] = g at *
  refine ⟨fun _ _ => rfl, fun t _ => ?_, ?_⟩
  · have hout : (g.out X).bodd = false := by cases g <;> simp [Slice.out]
    have hinp : g.inp.bodd = false := by cases g <;> simp [Slice.inp]
    simp [shade, Nat.bodd_add, hout, hinp]
  · cases g with
    | min p => trivial
    | max p => trivial
    | disc p i =>
      have h1 : shade σ p = (X i).1 := hi i rfl
      refine ⟨?_, fun m _ => ?_⟩
      · show shade (X i).1 0 = shade σ p
        rw [h1, shade]
        simp
      · show shade (X i).1 m = shade σ (p + m)
        rw [shade_add, h1]

/-- Near a point off the drawing all points at other heights have the same shading. -/
theorem IsDrawing.exists_eventually_shade (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    (hq : q ∉ S) : ∃ κ, ∀ᶠ q' in 𝓝 q, q'.im ≠ q.im → shade σ (leftCount S q') = κ := by
  classical
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  have hS := hD.isClosed
  have hv : ∀ i ∈ {i | i ∈ discs w}, v i ≠ q := by
    rintro i hi rfl
    obtain ⟨k, hk, h1, -⟩ := hz.exists_vertex hi
    exact hq (h1 ▸ (hz.event k hk).1)
  obtain ⟨κ, hκ⟩ := exists_eventually_rowColour (F := fun _ t p => if p then false else shade σ t)
    (e := fun _ _ => false) hz hS hD.abs_re_lt hD.finite_level
    (by simpa using isGapColouring_shade hσ) (fun k hk => ⟨by simp, by simp, by
      generalize w[k] = g
      cases g <;> simp⟩) hv
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, hS.isOpen_compl.mem_nhds hq] with q' h1 h2 h3
  rw [← h1 h3 (iff_of_false h2 hq), rowColour, if_neg h2]

/-- The shading of a point off the drawing is the one of the points right above it. -/
theorem IsDrawing.exists_isShadedAt_iff (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    (hq : q ∉ S) : ∃ κ, ∀ᶠ q' in 𝓝 q, (IsShadedAt σ S q' ↔ κ = true) ∧
      ∀ᶠ y in 𝓝[>] q'.im, shade σ (leftCount S ⟨q'.re, y⟩) = κ := by
  obtain ⟨κ, hκ⟩ := hD.exists_eventually_shade hσ hq
  refine ⟨κ, ?_⟩
  filter_upwards [eventually_eventually_nhds.2 hκ] with q' h1
  have ht : Tendsto (fun y => (⟨q'.re, y⟩ : ℂ)) (𝓝[>] q'.im) (𝓝 q') :=
    (tendsto_mk q' nhdsWithin_le_nhds).comp (tendsto_const_nhds.prodMk tendsto_id)
  have h2 : ∀ᶠ y in 𝓝[>] q'.im, y ≠ q.im := by
    by_cases h : q.im = q'.im
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [h]
      exact ne_of_gt hy
    · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm h))
  have h3 : ∀ᶠ y in 𝓝[>] q'.im, shade σ (leftCount S ⟨q'.re, y⟩) = κ := by
    filter_upwards [ht.eventually h1, h2] with y h3 h4 using h3 h4
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, h3⟩
  · obtain ⟨y, h4, h5⟩ := (h3.and h).exists
    rw [← h4, h5]
  · exact h3.mono fun y hy => hy.trans h

/-- **The shading is locally constant off the drawing.** -/
theorem IsDrawing.eventually_isShadedAt (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    (hq : q ∉ S) : ∀ᶠ q' in 𝓝 q, (IsShadedAt σ S q' ↔ IsShadedAt σ S q) := by
  obtain ⟨κ, hκ⟩ := hD.exists_isShadedAt_iff hσ hq
  exact hκ.mono fun q' h => h.1.trans hκ.self_of_nhds.1.symm

/-- The shading changes across the drawing at a regular point. -/
theorem IsRegularAt.exists_isShadedAt_ne (h : IsRegularAt S q) (hq : q ∈ S)
    (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w) {U : Set ℂ} (hU : U ∈ 𝓝 q) :
    ∃ a ∈ U \ S, ∃ b ∈ U \ S, ¬(IsShadedAt σ S a ↔ IsShadedAt σ S b) := by
  obtain ⟨g, hg, h1⟩ := h
  have hgq : g q.im = q.re := (h1.self_of_nhds.1 hq).symm
  have h2 : ∀ᶠ p in 𝓝 q.re ×ˢ 𝓝 q.im, (⟨p.1, p.2⟩ : ℂ) ∈ U ∧
      ((⟨p.1, p.2⟩ : ℂ) ∈ S ↔ p.1 = g p.2) :=
    (tendsto_mk q le_rfl).eventually ((eventually_mem_set.2 hU).and h1)
  obtain ⟨p₁, hp₁, p₂, hp₂, h3⟩ := eventually_prod_iff.1 h2
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 hp₁
  have h5 : ∀ x, |x - q.re| < ε → p₁ x := fun x hx => h4 (by rwa [Real.dist_eq])
  have h6 := hp₂.self_of_nhds
  have hne : ∀ d, 0 < |d| → |d| < ε → (⟨q.re + d, q.im⟩ : ℂ) ∈ U \ S := by
    intro d hd hd'
    obtain ⟨h7, h8⟩ := h3 (h5 (q.re + d) (by rwa [add_sub_cancel_left])) h6
    refine ⟨h7, fun h9 => ?_⟩
    have h10 := h8.1 h9
    simp only [hgq, add_eq_left] at h10
    rw [h10, abs_zero] at hd
    exact lt_irrefl _ hd
  have ha := hne (-(ε / 2)) (by rw [abs_neg]; positivity)
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have hb := hne (ε / 2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  refine ⟨_, ha, _, hb, fun hab => ?_⟩
  obtain ⟨κ, hκ⟩ := hD.exists_isShadedAt_iff hσ ha.2
  obtain ⟨κ', hκ'⟩ := hD.exists_isShadedAt_iff hσ hb.2
  have h7 : κ = κ' := by
    rw [Bool.eq_iff_iff, ← hκ.self_of_nhds.1, ← hκ'.self_of_nhds.1, hab]
  have h8 : ∀ᶠ y in 𝓝 q.im, |g y - q.re| < ε / 2 := by
    have : Tendsto (fun y => |g y - q.re|) (𝓝 q.im) (𝓝 |g q.im - q.re|) :=
      ((hg.continuous.tendsto _).sub_const _).abs
    rw [hgq, sub_self, abs_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨y, h9, h10, h11, h12⟩ := (hκ.self_of_nhds.2.and (hκ'.self_of_nhds.2.and
    ((hp₂.and h8).filter_mono nhdsWithin_le_nhds))).exists
  have h13 := abs_lt.1 h12
  have h14 : row S y ∩ Iio (q.re + ε / 2) = insert (g y) (row S y ∩ Iio (q.re + -(ε / 2))) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      rw [mem_Iio] at hx'
      rcases lt_or_ge x (q.re + -(ε / 2)) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ((h3 (h5 x (by rw [abs_lt]; constructor <;> linarith)) h11).2.1 hx)
    · rintro (rfl | ⟨hx, hx'⟩)
      · exact ⟨(h3 (h5 (g y) (by linarith)) h11).2.2 rfl, by rw [mem_Iio]; linarith⟩
      · exact ⟨hx, by rw [mem_Iio] at *; linarith⟩
  have h15 : g y ∉ row S y ∩ Iio (q.re + -(ε / 2)) := fun h => by
    have := h.2
    rw [mem_Iio] at this
    linarith
  have h16 : leftCount S ⟨q.re + ε / 2, y⟩ = leftCount S ⟨q.re + -(ε / 2), y⟩ + 1 := by
    rw [leftCount_eq, leftCount_eq]
    show (row S y ∩ Iio (q.re + ε / 2)).ncard = (row S y ∩ Iio (q.re + -(ε / 2))).ncard + 1
    rw [h14, ncard_insert_of_notMem h15 ((hD.finite_level y).subset inter_subset_left)]
  rw [h16, shade_add, h9, h7] at h10
  simp [shade] at h10

/-- **The shading changes across the strings of the drawing.** -/
theorem IsDrawing.exists_isShadedAt_ne (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    (hq : q ∈ S) (hv : ∀ i ∈ discs w, v i ≠ q) {U : Set ℂ} (hU : U ∈ 𝓝 q) :
    ∃ a ∈ U \ S, ∃ b ∈ U \ S, ¬(IsShadedAt σ S a ↔ IsShadedAt σ S b) := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  have h1 : ∀ᶠ q' in 𝓝 q, ∀ k ∈ {k | k < w.length}, q' = z k → q = z k := by
    rw [eventually_all_finite (finite_lt_nat _)]
    intro k _
    by_cases h : q = z k
    · exact .of_forall fun _ _ => h
    · filter_upwards [isOpen_compl_singleton.mem_nhds h] with q' h1 h2 using absurd h2 h1
  obtain ⟨q', ⟨h2, -, h3⟩, h4, h5⟩ := ((frequently_same hz hD.isClosed hv 0).and_eventually
    ((eventually_eventually_nhds.2 (eventually_mem_set.2 hU)).and h1)).exists
  have h6 : q' ∈ S := h3.2 hq
  exact (hz.regular q' h6 fun k hk h => h2 (by rw [h5 k hk h, ← h])).exists_isShadedAt_ne h6 hD hσ
    (eventually_mem_set.1 h4)

end Shading

/-! ### The regions of a drawing near a point

At most two regions of a drawing meet at a point which is not a vertex, and they have different
shadings. This holds for the regions in an open set `H`, also at the points of the boundary of `H`
where the drawing crosses it. -/

section Regions

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {w : List (Slice ι)}
  {S : Set ℂ} {σ : Bool} {q : ℂ} {H G : Set ℂ} {E L : ℂ → ℂ}

/-- The map `L` is a chart near the point `q`, with the inverse `E`, in which the set `H` is the
convex set `G`. -/
structure IsConvexAt (H : Set ℂ) (q : ℂ) (E L : ℂ → ℂ) (G : Set ℂ) : Prop where
  continuous : Continuous E
  continuousAt : ContinuousAt L q
  apply_apply : ∀ᶠ w in 𝓝 q, E (L w) = w
  convex : Convex ℝ G
  mem_iff : ∀ᶠ ζ in 𝓝 (L q), (E ζ ∈ H ↔ ζ ∈ G)

namespace IsConvexAt

variable (hL : IsConvexAt H q E L G)
include hL

/-- Near the point the chart identifies the two sets. -/
theorem eventually_mem_iff : ∀ᶠ a in 𝓝 q, (a ∈ H ↔ L a ∈ G) := by
  filter_upwards [hL.continuousAt.eventually hL.mem_iff, hL.apply_apply] with a h1 h2
  rw [← h1, h2]

/-- The points of a convex part of the chart lie in one region. -/
theorem exists_joined {O G' : Set ℂ} (hG : Convex ℝ G')
    (hO : ∀ᶠ ζ in 𝓝 (L q), ζ ∈ G' → E ζ ∈ O) :
    ∃ W ∈ 𝓝 q, ∀ a ∈ W, ∀ b ∈ W, L a ∈ G' → L b ∈ G' → b ∈ connectedComponentIn O a := by
  obtain ⟨ε, hε, h1⟩ := eventually_nhds_iff_ball.1 hO
  refine ⟨{w | E (L w) = w ∧ L w ∈ ball (L q) ε}, hL.apply_apply.and
    (hL.continuousAt (ball_mem_nhds _ hε)), ?_⟩
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ haG hbG
  have h2 : E '' (G' ∩ ball (L q) ε) ⊆ O := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact h1 ζ hζ.2 hζ.1
  have h3 : IsPreconnected (E '' (G' ∩ ball (L q) ε)) :=
    (hG.inter (convex_ball _ _)).isPreconnected.image _ hL.continuous.continuousOn
  exact h3.subset_connectedComponentIn ⟨L a, ⟨haG, ha'⟩, ha⟩ h2 ⟨L b, ⟨hbG, hb'⟩, hb⟩

/-- Near a point off a closed set `S` there is at most one region. -/
theorem exists_region (hS : IsClosed S) (hq : q ∉ S) :
    ∃ W ∈ 𝓝 q, ∀ a ∈ W, ∀ b ∈ W, a ∈ H → b ∈ H → b ∈ connectedComponentIn (H \ S) a := by
  have h1 : E (L q) = q := hL.apply_apply.self_of_nhds
  obtain ⟨W, hW, h2⟩ := hL.exists_joined (O := H \ S) hL.convex (by
    filter_upwards [hL.mem_iff, (hL.continuous.tendsto _).eventually
      (hS.isOpen_compl.mem_nhds (by rwa [h1]))] with ζ h3 h4 h5 using ⟨h3.2 h5, h4⟩)
  obtain ⟨W', hW', h3⟩ := eventually_iff_exists_mem.1 hL.eventually_mem_iff
  exact ⟨W ∩ W', inter_mem hW hW', fun a ha b hb ha' hb' =>
    h2 a ha.1 b hb.1 ((h3 a ha.2).1 ha') ((h3 b hb.2).1 hb')⟩

end IsConvexAt

/-- The shading is constant on every region. -/
theorem IsDrawing.isShadedAt_iff (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    {O : Set ℂ} (hO : Disjoint O S) {a b : ℂ} (h : b ∈ connectedComponentIn O a) :
    IsShadedAt σ S a ↔ IsShadedAt σ S b := by
  have ha : a ∈ O := connectedComponentIn_nonempty_iff.1 ⟨b, h⟩
  refine isPreconnected_connectedComponentIn.induction₂
    (fun x y => IsShadedAt σ S x ↔ IsShadedAt σ S y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (mem_connectedComponentIn ha) h
  exact nhdsWithin_le_nhds ((hD.eventually_isShadedAt hσ
    (disjoint_left.1 hO (connectedComponentIn_subset _ _ hx))).mono fun _ h => h.symm)

/-- **Near a point of the drawing which is not a vertex there is at most one region of each
shading.** The regions are those in an open set `H`, which contains points of the drawing near this
point. -/
theorem IsDrawing.exists_region (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    (hv : ∀ i ∈ discs w, v i ≠ q) (hH : IsOpen H) (hc : q ∈ closure (S ∩ H))
    (hL : IsConvexAt H q E L G) (hS : ∀ᶠ ζ in 𝓝 (L q), (E ζ ∈ S ↔ ζ.im = 0)) :
    ∃ W ∈ 𝓝 q, ∀ a ∈ W, ∀ b ∈ W, a ∈ H \ S → b ∈ H \ S →
      (IsShadedAt σ S a ↔ IsShadedAt σ S b) → b ∈ connectedComponentIn (H \ S) a := by
  obtain ⟨W₁, hW₁, h1⟩ := hL.exists_joined (O := H \ S) (G' := G ∩ {ζ | 0 < ζ.im})
    (hL.convex.inter (convex_halfSpace_im_gt 0)) (by
      filter_upwards [hL.mem_iff, hS] with ζ h1 h2 h3
      exact ⟨h1.2 h3.1, fun h4 => h3.2.ne' (h2.1 h4)⟩)
  obtain ⟨W₂, hW₂, h2⟩ := hL.exists_joined (O := H \ S) (G' := G ∩ {ζ | ζ.im < 0})
    (hL.convex.inter (convex_halfSpace_im_lt 0)) (by
      filter_upwards [hL.mem_iff, hS] with ζ h1 h2 h3
      exact ⟨h1.2 h3.1, fun h4 => h3.2.ne (h2.1 h4)⟩)
  have h3 : ∀ᶠ a in 𝓝 q, a ∈ H \ S → L a ∈ G ∧ (L a).im ≠ 0 := by
    filter_upwards [hL.eventually_mem_iff, hL.continuousAt.eventually hS, hL.apply_apply]
      with a h1 h2 h3 h4
    rw [h3] at h2
    exact ⟨h1.1 h4.1, fun h5 => h4.2 (h2.2 h5)⟩
  have h4 : ∀ᶠ a in 𝓝 q, ∀ i ∈ {i | i ∈ discs w}, v i ≠ a := by
    rw [eventually_all_finite (List.finite_toSet _)]
    exact fun i hi => (eventually_ne_nhds (hv i hi).symm).mono fun _ h => h.symm
  obtain ⟨W, hW, hWo, hqW⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hW₁ hW₂) (h3.and h4))
  have key : ∀ a ∈ W, ∀ b ∈ W, a ∈ H \ S → b ∈ H \ S → (0 < (L a).im ↔ 0 < (L b).im) →
      b ∈ connectedComponentIn (H \ S) a := by
    intro a ha b hb haO hbO hab
    have ha' := (hW ha).2.1 haO
    have hb' := (hW hb).2.1 hbO
    rcases lt_or_gt_of_ne ha'.2 with h | h
    · exact h2 a (hW ha).1.2 b (hW hb).1.2 ⟨ha'.1, h⟩ ⟨hb'.1, lt_of_le_of_ne
        (not_lt.1 fun h' => h.not_gt (hab.2 h')) hb'.2⟩
    · exact h1 a (hW ha).1.1 b (hW hb).1.1 ⟨ha'.1, h⟩ ⟨hb'.1, hab.1 h⟩
  obtain ⟨q', hq', hq'S, hq'H⟩ := mem_closure_iff_nhds.1 hc W (hWo.mem_nhds hqW)
  obtain ⟨a₀, ha₀, b₀, hb₀, h5⟩ := hD.exists_isShadedAt_ne hσ hq'S (hW hq').2.2
    ((hWo.inter hH).mem_nhds ⟨hq', hq'H⟩)
  have hO : Disjoint (H \ S) S := disjoint_sdiff_left
  refine ⟨W, hWo.mem_nhds hqW, fun a ha b hb haO hbO hab => key a ha b hb haO hbO ?_⟩
  by_contra hne
  have h6 : ∀ c ∈ W, c ∈ H \ S → (IsShadedAt σ S a ↔ IsShadedAt σ S c) := by
    intro c hc hcO
    by_cases h : 0 < (L a).im ↔ 0 < (L c).im
    · exact hD.isShadedAt_iff hσ hO (key a ha c hc haO hcO h)
    · exact hab.trans (hD.isShadedAt_iff hσ hO (key b hb c hc hbO hcO (by
        rw [not_iff] at hne h
        rw [← hne, h])))
  exact h5 ((h6 a₀ ha₀.1.1 ⟨ha₀.1.2, ha₀.2⟩).symm.trans (h6 b₀ hb₀.1.1 ⟨hb₀.1.2, hb₀.2⟩))

/-- The graph of a function of the height becomes the real line in a chart of the plane. -/
theorem exists_homeomorph_graph {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ a, φ a = ⟨a.im, a.re - g a.im⟩) ∧ ∀ ζ, φ.symm ζ = ⟨ζ.im + g ζ.re, ζ.re⟩ :=
  ⟨{ toFun := fun a => ⟨a.im, a.re - g a.im⟩
     invFun := fun ζ => ⟨ζ.im + g ζ.re, ζ.re⟩
     left_inv := fun a => by simp
     right_inv := fun ζ => by simp
     continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_im.prodMk
       (Complex.continuous_re.sub (hg.comp Complex.continuous_im)))
     continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
       ((Complex.continuous_im.add (hg.comp Complex.continuous_re)).prodMk Complex.continuous_re) },
    fun _ => rfl, fun _ => rfl⟩

/-- Near a point which is not a vertex a drawing is the real line in a chart of the plane, whose
imaginary part is smooth and grows in the direction `u`. -/
theorem IsDrawing.exists_homeomorph (hD : IsDrawing X v s t r A w B S) (hv : ∀ i ∈ discs w, v i ≠ q)
    (hq : q ∈ S) : ∃ (φ : ℂ ≃ₜ ℂ) (u : ℂ), ContDiff ℝ ∞ (fun a => (φ a).im) ∧
      (∀ (a : ℂ) (c : ℝ), (φ (a + c * u)).im = (φ a).im + c) ∧
      ∀ᶠ a in 𝓝 q, (a ∈ S ↔ (φ a).im = 0) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  have hgraph : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ᶠ a in 𝓝 q, (a ∈ S ↔ a.im = g a.re)) →
      ∃ (φ : ℂ ≃ₜ ℂ) (u : ℂ), ContDiff ℝ ∞ (fun a => (φ a).im) ∧
        (∀ (a : ℂ) (c : ℝ), (φ (a + c * u)).im = (φ a).im + c) ∧
        ∀ᶠ a in 𝓝 q, (a ∈ S ↔ (φ a).im = 0) := by
    intro g hg h
    obtain ⟨φ, hφ, -⟩ := exists_homeomorph_graph hg.continuous
    obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_graph continuous_zero
    have h1 : ∀ a, ((ψ.trans φ) a).im = a.im - g a.re := fun a => by
      rw [Homeomorph.trans_apply, hφ, hψ]
      simp
    refine ⟨ψ.trans φ, Complex.I, ?_, fun a c => ?_, h.mono fun a ha => ?_⟩
    · simp_rw [h1]
      exact him.sub (hg.comp hre)
    · rw [h1, h1]
      simp
      ring
    · rw [ha, h1, sub_eq_zero]
  by_cases hreg : ∀ k < w.length, q ≠ z k
  · obtain ⟨g, hg, h⟩ := hz.regular q hq hreg
    obtain ⟨φ, hφ, -⟩ := exists_homeomorph_graph hg.continuous
    refine ⟨φ, 1, ?_, fun a c => ?_, h.mono fun a ha => ?_⟩
    · simp_rw [hφ]
      exact hre.sub (hg.comp him)
    · simp [hφ]
      ring
    · rw [ha, hφ, sub_eq_zero]
  · push Not at hreg
    obtain ⟨k, hk, rfl⟩ := hreg
    have hev := hz.event k hk
    have hmem : ∀ p i, w[k] = Slice.disc p i → i ∈ discs w := fun p i h1 =>
      List.mem_filterMap.2 ⟨w[k], List.getElem_mem hk, by rw [h1]; rfl⟩
    generalize w[k] = g at *
    cases g with
    | min p =>
      obtain ⟨-, -, g, hg, -, -, h⟩ := hev
      exact hgraph g hg h
    | max p =>
      obtain ⟨-, -, g, hg, -, -, h⟩ := hev
      exact hgraph g hg h
    | disc p i => exact absurd hev.2.2.1 (hv i (hmem p i rfl))

/-- A set which a homeomorphism of the plane carries to a convex set near a point. -/
theorem isConvexAt_homeomorph (φ : ℂ ≃ₜ ℂ) (hG : Convex ℝ G)
    (hH : ∀ᶠ a in 𝓝 q, (a ∈ H ↔ φ a ∈ G)) : IsConvexAt H q φ.symm φ G where
  continuous := φ.symm.continuous
  continuousAt := φ.continuous.continuousAt
  apply_apply := .of_forall φ.symm_apply_apply
  convex := hG
  mem_iff := by
    rw [← φ.map_nhds_eq, eventually_map]
    exact hH.mono fun a ha => by rw [φ.symm_apply_apply, ha]

/-- **Near a point of the drawing which is not a vertex there is at most one region of each
shading.** -/
theorem IsDrawing.exists_connectedComponentIn (hD : IsDrawing X v s t r A w B S)
    (hσ : IsShaded X σ w) (hv : ∀ i ∈ discs w, v i ≠ q) (hq : q ∈ S) {U : Set ℂ} (hU : U ∈ 𝓝 q) :
    ∃ W ∈ 𝓝 q, ∀ a ∈ W \ S, ∀ b ∈ W \ S, (IsShadedAt σ S a ↔ IsShadedAt σ S b) →
      b ∈ connectedComponentIn (U \ S) a := by
  obtain ⟨φ, -, -, -, hφ⟩ := hD.exists_homeomorph hv hq
  have hU' := interior_mem_nhds.2 hU
  obtain ⟨W, hW, h1⟩ := hD.exists_region hσ hv isOpen_interior
    (subset_closure ⟨hq, mem_of_mem_nhds hU'⟩)
    (isConvexAt_homeomorph φ convex_univ (mem_of_superset hU' fun a ha =>
      iff_of_true ha (mem_univ _))) (by
      rw [← φ.map_nhds_eq, eventually_map]
      exact hφ.mono fun a ha => by rw [φ.symm_apply_apply, ha])
  exact ⟨W ∩ interior U, inter_mem hW hU', fun a ha b hb hab => connectedComponentIn_mono a
    (sdiff_subset_sdiff_left interior_subset)
    (h1 a ha.1.1 b hb.1.1 ⟨ha.1.2, ha.2⟩ ⟨hb.1.2, hb.2⟩ hab)⟩

/-- **Near a point which is not a vertex a drawing is the set of the zeros of a smooth function,
whose sign is the shading.** -/
theorem IsDrawing.exists_contDiff (hD : IsDrawing X v s t r A w B S) (hσ : IsShaded X σ w)
    (hv : ∀ i ∈ discs w, v i ≠ q) : ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (q ∈ S → fderiv ℝ f q ≠ 0) ∧
      ∀ᶠ a in 𝓝 q, (a ∈ S ↔ f a = 0) ∧ (a ∉ S → (IsShadedAt σ S a ↔ 0 < f a)) := by
  by_cases hq : q ∈ S
  · obtain ⟨φ, u, hs, hu, hφ⟩ := hD.exists_homeomorph hv hq
    obtain ⟨U, hU, hUS⟩ := eventually_iff_exists_mem.1 hφ
    obtain ⟨W, hW, h1⟩ := hD.exists_connectedComponentIn hσ hv hq hU
    have h2 : ∀ a ∈ W \ S, ∀ b ∈ W \ S, (IsShadedAt σ S a ↔ IsShadedAt σ S b) →
        0 < (φ a).im → 0 < (φ b).im := by
      intro a ha b hb hab h3
      have h4 := h1 a ha b hb hab
      by_contra! h5
      obtain ⟨c, hc, hc0⟩ := isPreconnected_connectedComponentIn.intermediate_value h4
        (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, h4⟩))
        hs.continuous.continuousOn ⟨h5, h3.le⟩
      have h6 := connectedComponentIn_subset _ _ hc
      exact h6.2 ((hUS c h6.1).2 hc0)
    have hq0 : (φ q).im = 0 := hφ.self_of_nhds.1 hq
    have hfd : fderiv ℝ (fun a => (φ a).im) q ≠ 0 := by
      intro h3
      have h4 : HasDerivAt (fun c : ℝ => q + c * u) u 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add q
      have h5 : HasFDerivAt (fun a => (φ a).im) (0 : ℂ →L[ℝ] ℝ) (q + (0 : ℝ) * u) := by
        rw [← h3]
        simpa using (hs.differentiable (by simp) q).hasFDerivAt
      have h6 : HasDerivAt (fun c : ℝ => (φ q).im + c) 0 0 := by
        simpa [Function.comp_def, hu] using h5.comp_hasDerivAt (0 : ℝ) h4
      exact zero_ne_one (h6.unique ((hasDerivAt_id' 0).const_add _))
    have hray : Tendsto (fun c : ℝ => q + c * u) (𝓝 0) (𝓝 q) := by
      have : Continuous fun c : ℝ => q + c * u := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (hray.eventually_mem (inter_mem hW hU))
    have h4 : ∀ c : ℝ, c ≠ 0 → |c| < ε → q + c * u ∈ W \ S := fun c hc hc' => by
      have h5 := h3 (y := c) (by simpa using hc')
      refine ⟨h5.1, fun h6 => hc ?_⟩
      have := (hUS _ h5.2).1 h6
      rwa [hu, hq0, zero_add] at this
    have ha := h4 (ε / 2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
    have hb := h4 (-(ε / 2)) (by simp [hε.ne']) (by
      rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have ha' : 0 < (φ (q + (ε / 2 : ℝ) * u)).im := by
      rw [hu, hq0]
      positivity
    have hb' : ¬0 < (φ (q + (-(ε / 2) : ℝ) * u)).im := by
      rw [hu, hq0]
      linarith
    by_cases hsh : IsShadedAt σ S (q + (ε / 2 : ℝ) * u)
    · refine ⟨_, hs, fun _ => hfd, ?_⟩
      filter_upwards [hW, hU] with a haW haU
      refine ⟨hUS a haU, fun haS => ⟨fun h5 => h2 _ ha a ⟨haW, haS⟩ (iff_of_true hsh h5) ha',
        fun h5 => ?_⟩⟩
      by_contra h6
      refine hb' (h2 a ⟨haW, haS⟩ _ hb (iff_of_false h6 fun h7 => ?_) h5)
      exact hb' (h2 _ ha _ hb (iff_of_true hsh h7) ha')
    · have hsb : IsShadedAt σ S (q + (-(ε / 2) : ℝ) * u) := by
        by_contra h5
        exact hb' (h2 _ ha _ hb (iff_of_false hsh h5) ha')
      refine ⟨fun a => -(φ a).im, hs.neg, fun _ => ?_, ?_⟩
      · rw [fderiv_fun_neg]
        exact neg_ne_zero.2 hfd
      filter_upwards [hW, hU] with a haW haU
      rw [neg_eq_zero, neg_pos]
      refine ⟨hUS a haU, fun haS => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
      · by_contra! h6
        exact hb' (h2 a ⟨haW, haS⟩ _ hb (iff_of_true h5 hsb)
          (lt_of_le_of_ne h6 fun h7 => haS ((hUS a haU).2 h7.symm)))
      · by_contra h6
        exact h5.not_gt (h2 _ ha a ⟨haW, haS⟩ (iff_of_false hsh h6) ha')
  · classical
    refine ⟨fun _ => if IsShadedAt σ S q then 1 else -1, contDiff_const, fun h => absurd h hq, ?_⟩
    filter_upwards [hD.eventually_isShadedAt hσ hq, hD.isClosed.isOpen_compl.mem_nhds hq]
      with a h1 h2
    have h2' : a ∉ S := h2
    split_ifs with h3
    · simp [h1, h2', h3]
    · simp [h1, h2', h3]

end Regions

/-! ### Shadings of carried drawings

The regions of a drawing are shaded so that the shading changes across the strings. So a
homeomorphism that carries one drawing onto another one respects their shadings, if it does so at
one point. -/

section ShadingMap

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {s t r s' t' r' : ℝ} {A B A' B' : Set ℝ}
  {w w' : List (Slice ι)} {S S' : Set ℂ} {σ : Bool}

/-- Most points do not belong to a drawing. -/
theorem IsDrawing.dense_compl (h : IsDrawing X v s t r A w B S) : Dense Sᶜ := by
  intro z
  have h1 : (z.re : ℝ) ∈ closure {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S}ᶜ :=
    (h.finite_level z.im).countable.dense_compl ℝ z.re
  have hc : Continuous fun x : ℝ => (⟨x, z.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  exact closure_mono (image_subset_iff.2 fun x hx => hx) (image_closure_subset_closure_image hc
    (mem_image_of_mem _ h1))

/-- **Shadings are kept by homeomorphisms.** A homeomorphism that carries one drawing with its
vertices onto another one respects the shadings at all points, if it does so at one point. -/
theorem IsDrawing.isShadedAt_apply_iff (h : IsDrawing X v s t r A w B S)
    (h' : IsDrawing X v' s' t' r' A' w' B' S') (hσ : IsShaded X σ w) (hσ' : IsShaded X σ w')
    {φ : ℂ ≃ₜ ℂ} (hφ : φ '' S = S') (hv : ∀ i ∈ discs w', i ∈ discs w ∧ φ (v i) = v' i) {a z : ℂ}
    (ha : a ∉ S) (haφ : IsShadedAt σ S a ↔ IsShadedAt σ S' (φ a)) (hz : z ∉ S) :
    IsShadedAt σ S z ↔ IsShadedAt σ S' (φ z) := by
  set F : Set ℂ := {p | ∃ i ∈ discs w, v i = p} with hF
  have hmem : ∀ z, φ z ∈ S' ↔ z ∈ S := fun z => by rw [← hφ, φ.injective.mem_set_image]
  have hFfin : F.Countable := ((discs w).finite_toSet.image v).countable.mono fun p hp => hp
  have hFc : IsPreconnected Fᶜ :=
    (hFfin.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).2
  have hFS : F ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨e, he⟩ := h.exists_hasEvents
    obtain ⟨k, hk, h1, -⟩ := he.exists_vertex hi
    exact h1 ▸ (he.event k hk).1
  set D : ℂ → Prop := fun z => IsShadedAt σ S z ↔ IsShadedAt σ S' (φ z) with hD
  have hcomp : ∀ a b : ℂ, a ∉ S → (b ∈ connectedComponentIn (univ \ S) a ↔
      φ b ∈ connectedComponentIn (univ \ S') (φ a)) := fun a b ha => by
    have h1 : φ '' (univ \ S) = univ \ S' := by
      rw [image_sdiff φ.injective, image_univ, φ.surjective.range_eq, hφ]
    have h2 : a ∈ univ \ S := ⟨mem_univ a, ha⟩
    rw [← h1, ← φ.image_connectedComponentIn h2, φ.injective.mem_set_image]
  have hloc : ∀ p ∈ Fᶜ, ∃ W ∈ 𝓝 p, ∀ a ∈ W, ∀ b ∈ W, a ∉ S → b ∉ S → D a → D b := by
    intro p hp
    by_cases hpS : p ∈ S
    · obtain ⟨W, hW, h1⟩ := h.exists_connectedComponentIn hσ (fun i hi he => hp ⟨i, hi, he⟩) hpS
        univ_mem
      obtain ⟨W', hW', h2⟩ := h'.exists_connectedComponentIn hσ' (q := φ p) (fun i hi he => hp
        ⟨i, (hv i hi).1, φ.injective ((hv i hi).2.trans he)⟩) ((hmem p).2 hpS) univ_mem
      refine ⟨W ∩ φ ⁻¹' W', inter_mem hW (φ.continuous.continuousAt hW'), ?_⟩
      rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ haS hbS hDa
      have h3 : (IsShadedAt σ S a ↔ IsShadedAt σ S b) →
          (IsShadedAt σ S' (φ a) ↔ IsShadedAt σ S' (φ b)) := fun h3 =>
        h'.isShadedAt_iff hσ' disjoint_sdiff_left
          ((hcomp a b haS).1 (h1 a ⟨ha, haS⟩ b ⟨hb, hbS⟩ h3))
      have h4 : (IsShadedAt σ S' (φ a) ↔ IsShadedAt σ S' (φ b)) →
          (IsShadedAt σ S a ↔ IsShadedAt σ S b) := fun h4 =>
        h.isShadedAt_iff hσ disjoint_sdiff_left ((hcomp a b haS).2 (h2 _ ⟨ha', mt (hmem a).1 haS⟩ _
          ⟨hb', mt (hmem b).1 hbS⟩ h4))
      simp only [hD] at hDa ⊢
      tauto
    · refine ⟨_, (h.eventually_isShadedAt hσ hpS).and (φ.continuous.continuousAt.eventually
        (h'.eventually_isShadedAt hσ' (mt (hmem p).1 hpS))), ?_⟩
      rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ - - hDa
      exact (hb.trans ha.symm).trans (hDa.trans (ha'.trans hb'.symm))
  have hE : ∀ p ∈ Fᶜ, ∃ W ∈ 𝓝 p, ∀ q, W ∈ 𝓝 q →
      ((∀ᶠ u in 𝓝 q, u ∉ S → D u) ↔ ∀ u ∈ W, u ∉ S → D u) := fun p hp => by
    obtain ⟨W, hW, h1⟩ := hloc p hp
    refine ⟨W, hW, fun q hq => ⟨fun h2 u hu huS => ?_, fun h2 => ?_⟩⟩
    · obtain ⟨a, haS, ha, ha'⟩ := h.dense_compl.inter_nhds_nonempty (inter_mem hq h2)
      exact h1 a ha u hu haS huS (ha' haS)
    · filter_upwards [hq] with u hu using h2 u hu
  have hconst := hFc.induction₂ (fun p q => (∀ᶠ u in 𝓝 p, u ∉ S → D u) ↔ ∀ᶠ u in 𝓝 q, u ∉ S → D u)
    (fun p hp => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (fun h => ha (hFS h)) fun h => hz (hFS h)
  · refine (hconst.1 ?_).self_of_nhds hz
    obtain ⟨W, hW, h1⟩ := hloc a fun h => ha (hFS h)
    filter_upwards [hW] with u hu huS using h1 a (mem_of_mem_nhds hW) u hu ha huS haφ
  · obtain ⟨W, hW, h1⟩ := hE p hp
    refine nhdsWithin_le_nhds ?_
    filter_upwards [eventually_mem_nhds_iff.2 hW] with q hq using (h1 p hW).trans (h1 q hq).symm

/-- The shading below a drawing without strings there. -/
theorem IsDrawing.isShadedAt_of_im_lt (h : IsDrawing X v s t r ∅ w B S) {z : ℂ} (hz : z.im < s) :
    IsShadedAt σ S z ↔ σ = true := by
  have h1 : ∀ᶠ y in 𝓝[>] z.im, leftCount S ⟨z.re, y⟩ = 0 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz)] with y hy
    rw [leftCount, eq_empty_of_forall_notMem (s := {p ∈ S | _}) ?_, ncard_empty]
    rintro p ⟨hp, hpy, -⟩
    exact (h.below p (hpy.trans_le hy.le)).1 hp
  rw [IsShadedAt, eventually_congr (h1.mono fun y hy => by rw [hy]), eventually_const]
  simp [shade]

end ShadingMap

end FurtherNotions.PlanarIsotopy
