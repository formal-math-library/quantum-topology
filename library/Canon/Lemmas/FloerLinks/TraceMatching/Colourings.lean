/-
The colourings of a trace foam are those of its bottom web.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Vertices
import Canon.Lemmas.FloerLinks.TraceSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# Colourings of traces

In a foam with the points of the trace of an isotopy every triangle lies over segments of one
colour of a given colouring of the bottom web, two triangles across a regular edge over the same
colour, and the three at a binding over the three colours at a vertex.  So every colouring of the
bottom web spreads over the foam, and a colouring of the foam is that of its bottom.

## Main definitions

* `FloerLinks.TraceMatching.traceColour`: the colour under a triangle.
* `FloerLinks.TraceMatching.spreadColouring`: the colouring of the foam.

## Main results

* `FloerLinks.TraceMatching.exists_colours_of_thick`: the colours at a binding.
* `FloerLinks.TraceMatching.pigments_eq`: a colouring is that of its bottom.
* `FloerLinks.TraceMatching.topPigments_eq`: the colour at the top.
-/

open GlFoam GlFoam.Triangulation FloerLinks.Trace Set Filter Topology

namespace FloerLinks.TraceMatching

variable {Γ Γ' : PlaneWeb} {ψ : FoamCat.PlaneIsotopy} {W : FoamBetween Γ Γ'}
  (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
  {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)

omit hW in
/-- The inside of a triangle is connected. -/
theorem isPreconnected_inner (t : Fin W.numTriangles) : IsPreconnected (inner W.vertex t) := by
  have hc : Convex ℝ (inner W.vertex t) := by
    rintro _ ⟨w, hw₀, hw, rfl⟩ _ ⟨v, hv₀, hv, rfl⟩ a b ha hb hab
    refine ⟨a • w + b • v, fun k => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hv,
      hab], by simp [comb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]
      exact hv₀ k
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hw₀ k)) (mul_nonneg hb (hv₀ k).le)
  exact hc.isPreconnected

include hW in
/-- A point of the foam lies over a segment. -/
theorem exists_mem_leg {y : Trace.Space} {t : Fin W.numTriangles}
    (hy : y ∈ convexHull ℝ (range (W.vertex t))) : ∃ e, y ∈ leg ψ Γ e := by
  obtain ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩ :
      y ∈ tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) :=
    hW ▸ (mem_iUnion.2 ⟨t, hy⟩ : y ∈ polyhedron W.vertex)
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  exact ⟨e, tracePoint_mem_leg_iff.2 ⟨he, hz⟩⟩

include hW hγ in
/-- **A triangle lies over one colour.** -/
theorem exists_colour (t : Fin W.numTriangles) : ∃ e,
    convexHull ℝ (range (W.vertex t)) ⊆ ⋃ e' ∈ {e' | γ e' = γ e}, leg ψ Γ e' := by
  obtain ⟨y₀, hy₀⟩ := (inner_infinite (IsSpatial.of_isEmbedded W.embedded) t).nonempty
  obtain ⟨e₀, he₀⟩ := exists_mem_leg hW (inner_subset_hull t hy₀)
  refine ⟨e₀, hull_subset_of_inner_subset (.of_isEmbedded W.embedded) t
    ((Set.toFinite _).isClosed_biUnion fun e _ => isClosed_leg ψ e) ∅ fun y hy _ => ?_⟩
  by_contra hne
  obtain ⟨e₁, he₁⟩ := exists_mem_leg hW (inner_subset_hull t hy)
  obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.1 (isPreconnected_inner t)
    (⋃ e' ∈ {e' | γ e' = γ e₀}, leg ψ Γ e') (⋃ e' ∈ {e' | γ e' ≠ γ e₀}, leg ψ Γ e')
    ((Set.toFinite _).isClosed_biUnion fun e _ => isClosed_leg ψ e)
    ((Set.toFinite _).isClosed_biUnion fun e _ => isClosed_leg ψ e)
    (fun x hx => by
      obtain ⟨e, he⟩ := exists_mem_leg hW (inner_subset_hull t hx)
      exact (em (γ e = γ e₀)).imp (fun h => mem_iUnion₂.2 ⟨e, h, he⟩)
        fun h => mem_iUnion₂.2 ⟨e, h, he⟩)
    ⟨y₀, hy₀, mem_iUnion₂.2 ⟨e₀, rfl, he₀⟩⟩
    ⟨y, hy, mem_iUnion₂.2 ⟨e₁, fun h => hne (mem_iUnion₂.2 ⟨e₁, h, he₁⟩), he₁⟩⟩
  obtain ⟨ea, hea, hma⟩ := mem_iUnion₂.1 hxA
  obtain ⟨eb, heb, hmb⟩ := mem_iUnion₂.1 hxB
  obtain ⟨⟨p, z⟩, hp, rfl⟩ := hma
  exact heb ((colour_eq_of_not_isVertex hγ (not_isVertex_of_mem_inner hW hx) hp.1
    (tracePoint_mem_leg_iff.1 hmb).1).symm.trans hea)

/-- The colour under a triangle. -/
noncomputable def traceColour (t : Fin W.numTriangles) : Finset (Fin N) :=
  γ (exists_colour hW hγ t).choose

include hW hγ in
/-- A point over no vertex shows the colour of its triangle. -/
theorem colour_eq_of_mem {t : Fin W.numTriangles} {p : ℝ × ℝ} {z : ℝ}
    (ht : tracePoint ψ (p, z) ∈ convexHull ℝ (range (W.vertex t))) (hv : ¬ Γ.IsVertex p)
    {e : Fin Γ.numEdges} (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    γ e = traceColour hW hγ t := by
  obtain ⟨e', he', hm⟩ := mem_iUnion₂.1 ((exists_colour hW hγ t).choose_spec ht)
  exact (colour_eq_of_not_isVertex hγ hv hp (tracePoint_mem_leg_iff.1 hm).1).trans he'

include hW hγ in
/-- Over every point of a segment some triangle there has its colour. -/
theorem exists_triangle_of_leg {e : Fin Γ.numEdges} {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ t, tracePoint ψ (p, z) ∈ convexHull ℝ (range (W.vertex t)) ∧
      traceColour hW hγ t = γ e := by
  have hmem : ∀ q ∈ segment ℝ (Γ.tail e) (Γ.head e),
      tracePoint ψ (q, z) ∈ polyhedron W.vertex := fun q hq => by
    rw [hW]
    exact ⟨(q, z), ⟨mem_iUnion.2 ⟨e, hq⟩, hz⟩, rfl⟩
  by_cases hv : Γ.IsVertex p
  swap
  · obtain ⟨t, ht⟩ := mem_iUnion.1 (hmem p hp)
    exact ⟨t, ht, (colour_eq_of_mem hW hγ ht hv hp).symm⟩
  have hend : Γ.tail e = p ∨ Γ.head e = p := by
    obtain ⟨e', he'⟩ := Finset.card_pos.1
      (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hv : _ = 3).symm)
    exact eq_tail_or_eq_head hp ((Finset.mem_filter.1 he').2.imp Eq.symm Eq.symm)
  obtain ⟨q, hq, hseg, hqe⟩ := exists_other_end hend
  have hlim : Tendsto (fun s : ℝ => tracePoint ψ (p + s • (q - p), z)) (𝓝[>] 0)
      (𝓝 (tracePoint ψ (p, z))) := by
    have hc : Continuous fun s : ℝ => tracePoint ψ (p + s • (q - p), z) :=
      (continuous_tracePoint ψ).comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨s, hs, hnear⟩ := (Eventually.and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
    (hlim.eventually (eventually_mem_hull (V := W.vertex) _))).exists
  have hon : p + s • (q - p) ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rw [hseg, segment_eq_image']
    exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  obtain ⟨t, ht⟩ := mem_iUnion.1 (hmem _ hon)
  refine ⟨t, hnear t ht, (colour_eq_of_mem hW hγ ht (fun hv' => ?_) hon).symm⟩
  obtain ⟨e', he'⟩ := Finset.card_pos.1
    (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hv' : _ = 3).symm)
  have hcases : p + s • (q - p) = p ∨ p + s • (q - p) = q := by
    rcases eq_tail_or_eq_head hon ((Finset.mem_filter.1 he').2.imp Eq.symm Eq.symm) with h | h <;>
      rcases hend with h₀ | h₀ <;> rcases hqe with h₁ | h₁ <;>
      first
        | exact Or.inl (h.symm.trans h₀)
        | exact Or.inr (h.symm.trans h₁.symm)
        | exact absurd (h₁.trans h₀) hq
  rcases hcases with h | h
  · rw [add_eq_left, smul_eq_zero, sub_eq_zero] at h
    exact h.elim hs.1.ne' hq
  · have : (1 - s) • (q - p) = 0 := by linear_combination (norm := module) -h
    rw [smul_eq_zero, sub_eq_zero, sub_eq_zero] at this
    exact this.elim hs.2.ne' hq

include hW hγ in
/-- A side whose middle lies over a vertex is a binding with three colours, two disjoint ones and
their union. -/
theorem exists_colours_of_side {s : Fin W.numTriangles × Fin 3} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {p : ℝ × ℝ} {z : ℝ} (hv : Γ.IsVertex p) (hz : z ∈ Icc (0 : ℝ) 1)
    (hx : tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) = tracePoint ψ (p, z)) :
    IsBinding W.vertex s ∧ ∃ e a b : Fin Γ.numEdges,
      (Γ.tail e = p ∨ Γ.head e = p) ∧ (Γ.tail a = p ∨ Γ.head a = p) ∧
      (Γ.tail b = p ∨ Γ.head b = p) ∧ Disjoint (γ a) (γ b) ∧ γ e = γ a ∪ γ b ∧ (γ a).Nonempty ∧
      (γ b).Nonempty ∧
      (sidesAlong W.vertex s).image (fun s' => traceColour hW hγ s'.1) = {γ e, γ a, γ b} := by
  classical
  obtain ⟨e, a, b, he, ha, hb, hd, hu, hna, hnb⟩ := exists_colours_of_isVertex hγ hv
  have hmem : ∀ c, (Γ.tail c = p ∨ Γ.head c = p) →
      γ c ∈ (sidesAlong W.vertex s).image (fun s' => traceColour hW hγ s'.1) := by
    intro c hc
    have hp : p ∈ segment ℝ (Γ.tail c) (Γ.head c) := by
      rcases hc with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    obtain ⟨t, ht, hcol⟩ := exists_triangle_of_leg hW hγ hp hz
    obtain ⟨s', hs', rfl⟩ := (IsSpatial.of_isEmbedded W.embedded).exists_side_of_mem hθ (t := t)
      (hx ▸ ht)
    exact Finset.mem_image.2 ⟨s', hs', hcol⟩
  have h₁ : γ e ≠ γ a := fun h => by
    obtain ⟨i, hi⟩ := hnb
    exact Finset.disjoint_left.1 hd (h ▸ hu ▸ Finset.mem_union_right _ hi) hi
  have h₂ : γ e ≠ γ b := fun h => by
    obtain ⟨i, hi⟩ := hna
    exact Finset.disjoint_left.1 hd hi (h ▸ hu ▸ Finset.mem_union_left _ hi)
  have h₃ : γ a ≠ γ b := fun h => by
    obtain ⟨i, hi⟩ := hna
    exact Finset.disjoint_left.1 hd hi (h ▸ hi)
  have hsub : ({γ e, γ a, γ b} : Finset _) ⊆
      (sidesAlong W.vertex s).image (fun s' => traceColour hW hγ s'.1) := by
    simp [Finset.insert_subset_iff, hmem e he, hmem a ha, hmem b hb]
  have h3 : ({γ e, γ a, γ b} : Finset _).card = 3 := Finset.card_eq_three.2
    ⟨_, _, _, h₁, h₂, h₃, rfl⟩
  have hle := W.sides_le s
  have hge := (Finset.card_le_card hsub).trans Finset.card_image_le
  refine ⟨show _ = 3 by omega, e, a, b, he, ha, hb, hd, hu, hna, hnb,
    (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [h3]
  exact Finset.card_image_le.trans hle

include hW in
/-- A side between two heights of the foam lies over points of the web. -/
theorem exists_param_point (s : Fin W.numTriangles × Fin 3) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ p z, p ∈ FoamCat.webSupport Γ ∧ z ∈ Icc (0 : ℝ) 1 ∧
      tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) = tracePoint ψ (p, z) := by
  obtain ⟨⟨p, z⟩, ⟨hp, hz⟩, e⟩ : tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) ∈
      tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) :=
    hW ▸ (mem_iUnion.2 ⟨s.1, IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self s) hθ⟩ :
      _ ∈ polyhedron W.vertex)
  exact ⟨p, z, hp, hz, e.symm⟩

include hW hγ in
/-- **Across a regular edge** the colour is kept. -/
theorem traceColour_eq_of_regular {t t' : Fin W.numTriangles}
    (h : RegularAdj W.vertex t t') : traceColour hW hγ t = traceColour hW hγ t' := by
  obtain ⟨-, k, k', he, hreg⟩ := h
  obtain ⟨p, z, hp, hz, hx⟩ := exists_param_point hW (t, k) (1 / 2) ⟨by norm_num, by norm_num⟩
  by_cases hv : Γ.IsVertex p
  · have hb := (exists_colours_of_side hW hγ (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ hv hz hx).1
    rw [Triangulation.IsBinding, show _ = 2 from hreg] at hb
    omega
  obtain ⟨e, hpe⟩ := mem_iUnion.1 hp
  have hin : ∀ s' ∈ sidesAlong W.vertex (t, k),
      γ e = traceColour hW hγ s'.1 := fun s' hs' => by
    refine colour_eq_of_mem hW hγ ?_ hv hpe (z := z)
    rw [← hx]
    exact IsSpatial.mem_hull_of_mem_sidesAlong hs' ⟨by norm_num, by norm_num⟩
  exact (hin (t, k) (mem_sidesAlong_self _)).symm.trans
    (hin (t', k') (Finset.mem_filter.2 ⟨Finset.mem_univ _, he.symm⟩))

include hW hγ in
/-- The colour is one on a facet. -/
theorem traceColour_eq_of_facet {t t' : Fin W.numTriangles}
    (h : W.toFoam.facet t = W.toFoam.facet t') : traceColour hW hγ t = traceColour hW hγ t' := by
  have key : ∀ {a b}, Relation.EqvGen (RegularAdj W.vertex) a b →
      traceColour hW hγ a = traceColour hW hγ b := fun {a b} hab => by
    induction hab with
    | rel a b h => exact traceColour_eq_of_regular hW hγ h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact key (Quot.eqvGen_exact h)

omit hW in
/-- The middle of a segment is no end of a segment. -/
theorem middle_not_mem_points (e : Fin Γ.numEdges) :
    Γ.segmentMiddle e ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ Γ.segmentMiddle e ∉ Γ.points ∧
      ¬ Γ.IsVertex (Γ.segmentMiddle e) := by
  classical
  have hon : Γ.segmentMiddle e ∈ segment ℝ (Γ.tail e) (Γ.head e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [PlaneWeb.segmentMiddle]; module⟩
  have hne : ¬ (Γ.tail e = Γ.segmentMiddle e ∨ Γ.head e = Γ.segmentMiddle e) := by
    have hth := sub_ne_zero.2 (Γ.tail_ne_head e)
    rintro (h | h) <;> simp only [PlaneWeb.segmentMiddle] at h <;>
    · refine hth (smul_right_injective (ℝ × ℝ) (show (1 / 2 : ℝ) ≠ 0 by norm_num) ?_)
      simp only [smul_zero]
      first
        | linear_combination (norm := module) h
        | linear_combination (norm := module) -h
  refine ⟨hon, fun hm => hne ?_, fun hv => hne ?_⟩
  · rw [PlaneWeb.points, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hm
    rcases hm with ⟨e', -, h⟩ | ⟨e', -, h⟩
    exacts [eq_tail_or_eq_head hon (Or.inl h.symm), eq_tail_or_eq_head hon (Or.inr h.symm)]
  · obtain ⟨e', he'⟩ := Finset.card_pos.1
      (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hv : _ = 3).symm)
    exact eq_tail_or_eq_head hon ((Finset.mem_filter.1 he').2.imp Eq.symm Eq.symm)

include hW hγ in
/-- **Every facet reaches the bottom with the colour there.** -/
theorem exists_bottom_colour (t : Fin W.numTriangles) : ∃ e,
    W.toFoam.facet t = W.toFoam.facet (W.bottomSide e).1 ∧ traceColour hW hγ t = γ e ∧
      W.thickness (W.toFoam.facet t) = Γ.thickness e := by
  have h := IsSpatial.of_isEmbedded W.embedded
  obtain ⟨ε, hε, fan, hfan, honly⟩ := W.lower_collar
  obtain ⟨e, he⟩ := exists_facet_eq_bottom ψ hW hε.1 (fun e j => (hfan e j).2) honly t
  obtain ⟨hth, r, hr⟩ := hfan e 0
  obtain ⟨hon, hpts, hnv⟩ := middle_not_mem_points (Γ := Γ) e
  set x : Trace.Space := (Γ.segmentMiddle e, 0) with hxdef
  have hx : x = tracePoint ψ (Γ.segmentMiddle e, 0) := Prod.ext (ψ.2.2 _).symm rfl
  have hside : x = tail W.vertex (W.bottomSide e) + (1 / 2 : ℝ) •
      (head W.vertex (W.bottomSide e) - tail W.vertex (W.bottomSide e)) := by
    rw [(W.bottomSide_spec e).1, (W.bottomSide_spec e).2.1, hxdef]
    refine Prod.ext ?_ (by simp)
    simp [PlaneWeb.segmentMiddle]
    module
  have hin₁ : x ∈ convexHull ℝ (range (W.vertex (W.bottomSide e).1)) :=
    by
    rw [hside]
    exact IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self _) ⟨by norm_num, by norm_num⟩
  have hin₂ : x ∈ convexHull ℝ (range (W.vertex (fan (e, 0)))) := by
    have h0 := hr 0
    have h1 := hr 1
    simp [collarFan] at h0 h1
    have m₀ : ((Γ.head e, 0) : Trace.Space) ∈ convexHull ℝ (range (W.vertex (fan (e, 0)))) :=
      subset_convexHull ℝ _ ⟨_, h0⟩
    have m₁ : ((Γ.tail e, 0) : Trace.Space) ∈ convexHull ℝ (range (W.vertex (fan (e, 0)))) :=
      subset_convexHull ℝ _ ⟨_, h1⟩
    refine (convex_convexHull ℝ _).segment_subset m₀ m₁
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hxdef]
    refine Prod.ext ?_ (by simp)
    simp [PlaneWeb.segmentMiddle]
    module
  have hb : ¬ IsBindingPoint W.vertex x := fun hb =>
    hpts (mem_points_of_isBindingPoint hW (mem_iUnion.2 ⟨e, hon⟩) (z := 0) (hx ▸ hb))
  have hv : x ∉ points W.vertex := by
    rw [hside]
    exact param_not_mem_points h _ ⟨by norm_num, by norm_num⟩
  have hfac := facet_eq_at h hv hb hin₂ hin₁
  refine ⟨e, he.trans hfac, ?_, by rw [he, hth]⟩
  rw [traceColour_eq_of_facet hW hγ he]
  exact (colour_eq_of_mem hW hγ (hx ▸ hin₂) hnv hon).symm

include hW hγ in
/-- **The colours at a binding.** -/
theorem exists_colours_of_thick {s : Fin W.numTriangles × Fin 3}
    (hs : IsThick W.vertex W.prev s) : ∃ (p : ℝ × ℝ) (z : ℝ) (e a b : Fin Γ.numEdges),
      Γ.IsVertex p ∧ z ∈ Icc (0 : ℝ) 1 ∧
      tail W.vertex s + (1 / 2 : ℝ) • (head W.vertex s - tail W.vertex s) =
        tracePoint ψ (p, z) ∧
      (Γ.tail e = p ∨ Γ.head e = p) ∧ (Γ.tail a = p ∨ Γ.head a = p) ∧
      (Γ.tail b = p ∨ Γ.head b = p) ∧ Disjoint (γ a) (γ b) ∧ γ e = γ a ∪ γ b ∧
      traceColour hW hγ s.1 = γ e ∧
      (traceColour hW hγ (W.prev s).1 = γ a ∧ traceColour hW hγ (W.prev (W.prev s)).1 = γ b ∨
        traceColour hW hγ (W.prev s).1 = γ b ∧
          traceColour hW hγ (W.prev (W.prev s)).1 = γ a) := by
  classical
  obtain ⟨he₁, hne₁, h3⟩ := W.prev_of_binding s hs.1
  have hs₁ : IsBinding W.vertex (W.prev s) := by
    rw [Triangulation.IsBinding, sidesAlong_eq_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_univ _, he₁⟩ : W.prev s ∈ sidesAlong W.vertex s)]
    exact hs.1
  obtain ⟨he₂, hne₂, -⟩ := W.prev_of_binding _ hs₁
  set s₁ := W.prev s
  set s₂ := W.prev s₁
  have hne₃ : s₂ ≠ s := fun h => hne₁ ((congrArg W.prev h).symm.trans h3)
  have hall : sidesAlong W.vertex s = {s, s₁, s₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [Finset.insert_subset_iff, Triangulation.sidesAlong, he₁, he₂.trans he₁]
    · rw [show (sidesAlong W.vertex s).card = 3 from hs.1]
      exact (Finset.card_eq_three.2 ⟨_, _, _, hne₁.symm, hne₃.symm, hne₂.symm, rfl⟩).ge
  obtain ⟨p, z, hp, hz, hx⟩ := exists_param_point hW s (1 / 2) ⟨by norm_num, by norm_num⟩
  have card : ∀ t, (traceColour hW hγ t).card = W.thickness (W.toFoam.facet t) := fun t => by
    obtain ⟨e, -, hcol, hth⟩ := exists_bottom_colour hW hγ t
    rw [hcol, hth, hγ.1]
  have hflow : (traceColour hW hγ s.1).card =
      (traceColour hW hγ s₁.1).card + (traceColour hW hγ s₂.1).card := by
    rw [card, card, card]
    exact W.flow s hs
  by_cases hv : Γ.IsVertex p
  swap
  · exfalso
    obtain ⟨e, hpe⟩ := mem_iUnion.1 hp
    have hin : ∀ s' ∈ sidesAlong W.vertex s, traceColour hW hγ s'.1 = γ e := fun s' hs' =>
      (colour_eq_of_mem hW hγ (hx ▸ IsSpatial.mem_hull_of_mem_sidesAlong hs'
        ⟨by norm_num, by norm_num⟩) hv hpe).symm
    rw [hin s (by simp [hall]), hin s₁ (by simp [hall]), hin s₂ (by simp [hall]), hγ.1] at hflow
    have := Γ.thickness_pos e
    omega
  obtain ⟨-, e, a, b, he, ha, hb, hd, hu, hna, hnb, himg⟩ :=
    exists_colours_of_side hW hγ (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ hv hz hx
  refine ⟨p, z, e, a, b, hv, hz, hx, he, ha, hb, hd, hu, ?_⟩
  rw [hall] at himg
  simp only [Finset.image_insert, Finset.image_singleton] at himg
  set X := traceColour hW hγ s.1
  set Y := traceColour hW hγ s₁.1
  set Z := traceColour hW hγ s₂.1
  have hU : (γ e).card = (γ a).card + (γ b).card := by rw [hu, Finset.card_union_of_disjoint hd]
  have pa : 0 < (γ a).card := hna.card_pos
  have pb : 0 < (γ b).card := hnb.card_pos
  have mem : ∀ c, c = γ e ∨ c = γ a ∨ c = γ b → c = X ∨ c = Y ∨ c = Z := fun c hc => by
    simpa using (himg ▸ (by simpa using hc) : c ∈ ({X, Y, Z} : Finset _))
  rcases mem _ (Or.inl rfl) with e₁ | e₁ | e₁ <;>
    rcases mem _ (Or.inr (Or.inl rfl)) with a₁ | a₁ | a₁ <;>
    rcases mem _ (Or.inr (Or.inr rfl)) with b₁ | b₁ | b₁
  all_goals first
    | exact ⟨e₁.symm, Or.inl ⟨a₁.symm, b₁.symm⟩⟩
    | exact ⟨e₁.symm, Or.inr ⟨b₁.symm, a₁.symm⟩⟩
    | (exfalso
       have k₁ := congrArg Finset.card (e₁.trans a₁.symm)
       omega)
    | (exfalso
       have k₁ := congrArg Finset.card (e₁.trans b₁.symm)
       omega)
    | (exfalso
       obtain ⟨i, hi⟩ := hna
       exact Finset.disjoint_left.1 hd hi (a₁.trans b₁.symm ▸ hi))
    | (exfalso
       rw [← e₁, ← a₁, ← b₁] at hflow
       omega)

/-- The colouring of the foam spread from the bottom. -/
noncomputable def spreadColouring : Colouring N W.toFoam :=
  ⟨Quot.lift (traceColour hW hγ) fun _ _ h => traceColour_eq_of_regular hW hγ h,
    fun f => Quot.inductionOn f fun t => by
      obtain ⟨e, -, hcol, hth⟩ := exists_bottom_colour hW hγ t
      exact ((congrArg Finset.card hcol).trans (hγ.1 e)).trans hth.symm,
    fun s hs => by
      obtain ⟨p, z, e, a, b, -, -, -, -, -, -, -, hu, hcs, hc⟩ :=
        exists_colours_of_thick hW hγ hs
      show traceColour hW hγ _ ∪ traceColour hW hγ _ = traceColour hW hγ _
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂, hcs, hu]
      · rw [h₁, h₂, hcs, hu, Finset.union_comm]⟩

include hW hγ in
/-- At the bottom the spread colouring is the given one. -/
theorem bottomPigments_spreadColouring :
    W.bottomPigments (spreadColouring hW hγ) = γ := by
  funext e
  obtain ⟨hon, -, hnv⟩ := middle_not_mem_points (Γ := Γ) e
  refine (colour_eq_of_mem hW hγ (z := 0) ?_ hnv hon).symm
  convert IsSpatial.mem_hull_of_mem_sidesAlong (V := W.vertex)
    (mem_sidesAlong_self (W.bottomSide e)) (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ using 1
  rw [(W.bottomSide_spec e).1, (W.bottomSide_spec e).2.1]
  refine Prod.ext ?_ (by simp [tracePoint])
  simp [tracePoint, PlaneWeb.segmentMiddle, show ψ.toFun 0 = ψ.1 0 from rfl, ψ.2.2]
  module

include hW in
/-- **A colouring is that of its bottom**, spread over the foam. -/
theorem pigments_eq (y : Colouring N W.toFoam) (t : Fin W.numTriangles) :
    y.pigments t = traceColour hW (W.isColouring_bottomPigments y) t := by
  obtain ⟨e, hfac, hcol, -⟩ := exists_bottom_colour hW (W.isColouring_bottomPigments y) t
  rw [hcol]
  exact congrArg y.1 hfac

include hW in
/-- A colouring is fixed by its bottom. -/
theorem eq_of_bottomPigments_eq {y y' : Colouring N W.toFoam}
    (h : W.bottomPigments y = W.bottomPigments y') : y = y' := by
  refine Subtype.ext (funext fun f => Quot.inductionOn f fun t => ?_)
  obtain ⟨e, hfac, -, -⟩ := exists_bottom_colour hW (W.isColouring_bottomPigments y) t
  calc y.1 (W.toFoam.facet t) = y.1 (W.toFoam.facet (W.bottomSide e).1) := congrArg y.1 hfac
    _ = y'.1 (W.toFoam.facet (W.bottomSide e).1) := congrFun h e
    _ = y'.1 (W.toFoam.facet t) := (congrArg y'.1 hfac).symm

include hW in
/-- **The colour at the top** is that of the segment carried there. -/
theorem topPigments_eq (y : Colouring N W.toFoam) {e' : Fin Γ'.numEdges} {p : ℝ × ℝ}
    (hq : ψ.toFun 1 p ∈ segment ℝ (Γ'.tail e') (Γ'.head e')) (hv : ¬ Γ.IsVertex p)
    {e : Fin Γ.numEdges} (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    W.topPigments y e' = W.bottomPigments y e := by
  refine (pigments_eq hW y _).trans (colour_eq_of_mem hW _ (z := 1) ?_ hv hp).symm
  obtain ⟨u, v, hu, hv', huv, he⟩ := hq
  convert IsSpatial.mem_hull_of_mem_sidesAlong (V := W.vertex)
    (mem_sidesAlong_self (W.topSide e')) (θ := v) ⟨hv', by linarith⟩ using 1
  rw [(W.topSide_spec e').1, (W.topSide_spec e').2.1]
  refine Prod.ext ?_ (by simp [tracePoint])
  simp [tracePoint, ← he]
  rw [show u = 1 - v by linarith]
  module

end FloerLinks.TraceMatching
