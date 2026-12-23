/-
Triangles of traces do not cross the columns over the vertices of a web.
-/
import Canon.Lemmas.FloerLinks.TraceSheets
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.LinkPoly.MOYEvaluation

/-!
# Columns over vertices

Over a vertex of a web three sheets of a trace meet.  At one height they are three arcs from one
point with nothing else in common, and three such arcs do not fit into a straight line.  So no
point inside a triangle of a foam with the points of a trace lies over a vertex.

## Main definitions

* `FloerLinks.TraceMatching.leg`: the trace of one segment.

## Main results

* `FloerLinks.TraceMatching.not_isVertex_of_mem_inner`: inner points avoid the columns.
* `FloerLinks.TraceMatching.colour_eq_of_not_isVertex`: away from vertices a colouring has one
  colour.
* `FloerLinks.TraceMatching.exists_colours_of_isVertex`: the colours at a vertex.
-/

open GlFoam GlFoam.Triangulation FloerLinks.Trace Set Filter Topology

namespace FloerLinks.TraceMatching

variable {Γ Γ' : PlaneWeb} (ψ : FoamCat.PlaneIsotopy)

/-- The trace of a segment. -/
def leg (Γ : PlaneWeb) (e : Fin Γ.numEdges) : Set Trace.Space :=
  tracePoint ψ '' (segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1)

/-- The trace of a segment is closed. -/
theorem isClosed_leg (e : Fin Γ.numEdges) : IsClosed (leg ψ Γ e) := by
  rw [leg, segment_eq_image']
  exact (((isCompact_Icc.image (by fun_prop)).prod isCompact_Icc).image
    (continuous_tracePoint ψ)).isClosed

variable {ψ}

/-- A point of the trace of a segment. -/
theorem tracePoint_mem_leg_iff {e : Fin Γ.numEdges} {p : ℝ × ℝ} {z : ℝ} :
    tracePoint ψ (p, z) ∈ leg ψ Γ e ↔
      p ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, fun h => ⟨(p, z), h, rfl⟩⟩
  rintro ⟨q, hq, he⟩
  obtain rfl := tracePoint_injective ψ he
  exact hq

/-- An end on a segment is one of its ends. -/
theorem eq_tail_or_eq_head {p : ℝ × ℝ} {e e' : Fin Γ.numEdges}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (he' : p = Γ.tail e' ∨ p = Γ.head e') :
    Γ.tail e = p ∨ Γ.head e = p := by
  rcases eq_or_ne e e' with rfl | hne
  · exact he'.imp Eq.symm Eq.symm
  have hp' : p ∈ segment ℝ (Γ.tail e') (Γ.head e') := by
    rcases he' with h | h <;> rw [h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  exact (Γ.meet e e' hne ⟨hp, hp'⟩).1.imp Eq.symm Eq.symm

/-- Two segments through a point that is no common end are one. -/
theorem eq_of_mem_segments {p : ℝ × ℝ} {e e' : Fin Γ.numEdges}
    (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hp' : p ∈ segment ℝ (Γ.tail e') (Γ.head e'))
    (hne : ¬ (Γ.tail e = p ∨ Γ.head e = p)) : e = e' := by
  by_contra h
  exact hne ((Γ.meet e e' h ⟨hp, hp'⟩).1.imp Eq.symm Eq.symm)

/-- The other end of a segment at a point. -/
theorem exists_other_end {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : Γ.tail e = p ∨ Γ.head e = p) :
    ∃ q, q ≠ p ∧ segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ p q ∧
      (q = Γ.tail e ∨ q = Γ.head e) := by
  rcases he with rfl | rfl
  · exact ⟨_, (Γ.tail_ne_head e).symm, rfl, Or.inr rfl⟩
  · exact ⟨_, Γ.tail_ne_head e, segment_symm ℝ _ _, Or.inl rfl⟩

/-- **Inner points avoid the columns over vertices.** -/
theorem not_isVertex_of_mem_inner {W : FoamBetween Γ Γ'}
    (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    {t : Fin W.numTriangles} {p : ℝ × ℝ} {z : ℝ}
    (hx : tracePoint ψ (p, z) ∈ inner W.vertex t) : ¬ Γ.IsVertex p := by
  classical
  intro hp
  have h := IsSpatial.of_isEmbedded W.embedded
  set x := tracePoint ψ (p, z) with hxdef
  obtain ⟨⟨p₀, z₀⟩, ⟨-, hz⟩, he₀⟩ : x ∈ tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) :=
    hW ▸ (mem_iUnion.2 ⟨t, inner_subset_hull t hx⟩ : x ∈ polyhedron W.vertex)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (tracePoint_injective ψ he₀).symm
  -- the three segments at the vertex
  let E := Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p
  let eq := (Finset.equivFinOfCardEq (hp : E.card = 3)).symm
  have hE : ∀ i, Γ.tail (eq i).1 = p ∨ Γ.head (eq i).1 = p := fun i =>
    (Finset.mem_filter.1 (eq i).2).2
  choose q hq hseg hqe using fun i => exists_other_end (hE i)
  let arc : Fin 3 → ℝ → Trace.Space := fun i s => tracePoint ψ (p + s • (q i - p), z)
  have harc : ∀ i, Continuous (arc i) := fun i => (continuous_tracePoint ψ).comp (by fun_prop)
  have hon : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, p + s • (q i - p) ∈
      segment ℝ (Γ.tail (eq i).1) (Γ.head (eq i).1) := fun i s hs => by
    rw [hseg, segment_eq_image']
    exact ⟨s, hs, rfl⟩
  have hP : ∀ v ∈ segment ℝ (Γ.tail (eq 0).1) (Γ.head (eq 0).1), v ∈ FoamCat.webSupport Γ :=
    fun v hv => mem_iUnion.2 ⟨_, hv⟩
  -- near the point the polyhedron is the triangle
  have hev : ∀ᶠ y in 𝓝 x, y ∈ polyhedron W.vertex → y ∈ convexHull ℝ (range (W.vertex t)) := by
    filter_upwards [eventually_mem_hull (V := W.vertex) x] with y hy hP
    obtain ⟨t', ht'⟩ := mem_iUnion.1 hP
    exact h.inner_inj hx (hy t' ht') ▸ ht'
  have harcmem : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), arc i s ∈ convexHull ℝ (range (W.vertex t)) := by
    intro i
    have hlim : Tendsto (arc i) (𝓝[>] 0) (𝓝 x) := by
      have := ((harc i).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [arc] using this
    filter_upwards [hlim.eventually hev, Ioo_mem_nhdsGT zero_lt_one] with s hs hs1
    refine hs ?_
    rw [hW]
    exact ⟨(_, z), ⟨mem_iUnion.2 ⟨_, hon i s ⟨hs1.1.le, hs1.2.le⟩⟩, hz⟩, rfl⟩
  obtain ⟨w, hw₀, hw, hwx⟩ := hx
  set u := W.vertex t 1 - W.vertex t 0 with hu
  set v := W.vertex t 2 - W.vertex t 0 with hv
  have hplane : ∀ y ∈ convexHull ℝ (range (W.vertex t)), ∃ a b : ℝ, y - x = a • u + b • v := by
    intro y hy
    obtain ⟨w', -, hw', rfl⟩ := (mem_hull_iff t y).1 hy
    refine ⟨w' 1 - w 1, w' 2 - w 2, ?_⟩
    rw [← hwx, comb_eq_add t 0 hw', comb_eq_add t 0 hw, hu, hv]
    simp only [zero_add]
    module
  -- the plane is not horizontal
  have hnh : ¬ (u.2 = 0 ∧ v.2 = 0) := by
    rintro ⟨hu2, hv2⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, z + δ ∈ Icc (0 : ℝ) 1 ∧ δ ≠ 0 ∧
        tracePoint ψ (p, z + δ) ∈ convexHull ℝ (range (W.vertex t)) := by
      obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), z + r * c ∈ Icc (0 : ℝ) 1 := by
        rcases lt_or_ge z 1 with h1 | h1
        · refine ⟨1, one_ne_zero, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with r hr
          exact ⟨by linarith [hz.1, hr.1], by linarith [hr.2]⟩
        · refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
          exact ⟨by linarith [hr.2], by linarith [hz.2, hr.1]⟩
      have hlim : Tendsto (fun r : ℝ => tracePoint ψ (p, z + r * c)) (𝓝[>] 0) (𝓝 x) := by
        have hcont : Continuous fun r : ℝ => tracePoint ψ (p, z + r * c) :=
          (continuous_tracePoint ψ).comp (by fun_prop)
        have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      obtain ⟨r, ⟨hr, hI⟩, hr0⟩ := (((hlim.eventually hev).and hc).and
        self_mem_nhdsWithin).exists
      refine ⟨r * c, hI, mul_ne_zero hr0.ne' hc0, hr ?_⟩
      rw [hW]
      exact ⟨(p, _), ⟨hP p (by rw [hseg]; exact left_mem_segment ℝ _ _), hI⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := hplane _ hδ.2.2
    have := congrArg Prod.snd hab
    simp [hxdef, tracePoint, hu2, hv2] at this
    exact hδ.2.1 this
  set d := v.2 • u - u.2 • v with hd
  have hd2 : d.2 = 0 := by simp [hd]; ring
  have hd0 : d.1.1 ^ 2 + d.1.2 ^ 2 ≠ 0 := by
    intro h0
    have hz0 : d = 0 := by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      exact Prod.ext (Prod.ext (sq_eq_zero_iff.1 h1) (sq_eq_zero_iff.1 h2)) hd2
    have hli := affineIndependent_iff.1 (h.indep t) Finset.univ ![-(v.2 - u.2), v.2, -u.2]
      (by simp [Fin.sum_univ_three]) (by
        rw [hd, hu, hv] at hz0
        simp [Fin.sum_univ_three]
        linear_combination (norm := module) hz0)
    have h1 := hli 1 (Finset.mem_univ _)
    have h2 := hli 2 (Finset.mem_univ _)
    simp at h1 h2
    exact hnh ⟨h2, h1⟩
  let g : Trace.Space → ℝ := fun y =>
    ((y - x).1.1 * d.1.1 + (y - x).1.2 * d.1.2) / (d.1.1 ^ 2 + d.1.2 ^ 2)
  have hg : Continuous g := by fun_prop
  have hline : ∀ y ∈ convexHull ℝ (range (W.vertex t)), y.2 = z → y - x = g y • d := by
    intro y hy hyz
    obtain ⟨a, b, hab⟩ := hplane y hy
    have hab2 : a * u.2 + b * v.2 = 0 := by
      have := congrArg Prod.snd hab
      simp [hxdef, tracePoint, hyz] at this
      linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, y - x = c • d := by
      rcases not_and_or.1 hnh with hu2 | hv2
      · exact ⟨-b / u.2, by
          rw [hab, show a = -b * v.2 / u.2 by field_simp; linarith, hd]
          match_scalars <;> field_simp <;> ring⟩
      · exact ⟨a / v.2, by
          rw [hab, show b = -a * u.2 / v.2 by field_simp; linarith, hd]
          match_scalars <;> field_simp <;> ring⟩
    have : g y = c := by
      simp only [g, hc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
    rw [this, hc]
  -- three arcs in a line
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_all.2 harcmem).and (Ioo_mem_nhdsGT zero_lt_one))
  set r : Fin 3 → ℝ := fun i => g (arc i (δ / 2)) with hr
  have hδ' : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hval : ∀ i s, s ∈ Ioc 0 (δ / 2) → arc i s = x + g (arc i s) • d := fun i s hs => by
    have hm := (hsub ⟨hs.1, hs.2.trans_lt hδ'.2⟩).1 i
    rw [← hline _ hm rfl, add_sub_cancel]
  have hlt : δ / 2 < 1 := (hsub hδ').2.2
  have hclash : ∀ i j, i ≠ j → ∀ s ∈ Ioc 0 (δ / 2), ∀ s' ∈ Ioc 0 (δ / 2),
      g (arc i s) ≠ g (arc j s') := by
    intro i j hij s hs s' hs' he
    have hpt : arc i s = arc j s' := by rw [hval i s hs, hval j s' hs', he]
    have hp' := (Prod.mk.inj (tracePoint_injective ψ hpt)).1
    have hmem := hon j s' ⟨hs'.1.le, hs'.2.trans hlt.le⟩
    rw [← hp'] at hmem
    have hne : (eq i).1 ≠ (eq j).1 := fun e => hij (eq.injective (Subtype.ext e))
    rcases (Γ.meet _ _ hne ⟨hon i s ⟨hs.1.le, hs.2.trans hlt.le⟩, hmem⟩).1 with e | e <;>
    · have e' : p + s • (q i - p) = p ∨ p + s • (q i - p) = q i := by
        rcases hE i with hp0 | hp0 <;> rcases hqe i with hq0 | hq0 <;>
          first
            | exact Or.inl (e.trans hp0)
            | exact Or.inr (e.trans hq0.symm)
            | exact absurd (hq0.trans hp0) (hq i)
      rcases e' with e' | e'
      · rw [add_eq_left, smul_eq_zero, sub_eq_zero] at e'
        exact e'.elim hs.1.ne' (hq i)
      · have : (1 - s) • (q i - p) = 0 := by linear_combination (norm := module) -e'
        rw [smul_eq_zero, sub_eq_zero, sub_eq_zero] at this
        exact this.elim (fun h1 => by linarith [hs.2, hlt]) (hq i)
  have hzero : ∀ i, g (arc i 0) = 0 := fun i => by simp [g, arc, hxdef]
  have hne0 : ∀ i, r i ≠ 0 := fun i h0 => by
    have := hval i _ ⟨hδ'.1, le_rfl⟩
    rw [show g (arc i (δ / 2)) = 0 from h0, zero_smul, add_zero] at this
    have hp' := (Prod.mk.inj (tracePoint_injective ψ this)).1
    rw [add_eq_left, smul_eq_zero, sub_eq_zero] at hp'
    exact hp'.elim hδ'.1.ne' (hq i)
  have hcont : ∀ i, ContinuousOn (fun s => g (arc i s)) (Icc 0 (δ / 2)) := fun i =>
    (hg.comp (harc i)).continuousOn
  have key : ∀ i j, i ≠ j → (0 < r i ∧ r i ≤ r j ∨ r i < 0 ∧ r j ≤ r i) → False := by
    rintro i j hij (⟨h0, hle⟩ | ⟨h0, hle⟩)
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc hδ'.1.le (hcont j)
        (show r i ∈ Icc (g (arc j 0)) (g (arc j (δ / 2))) from ⟨(hzero j).le.trans h0.le, hle⟩)
      refine hclash i j hij _ ⟨hδ'.1, le_rfl⟩ s ⟨lt_of_le_of_ne hs.1 fun e0 => ?_, hs.2⟩ e.symm
      simp only [← e0, hzero j] at e
      linarith
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' hδ'.1.le (hcont j)
        (show r i ∈ Icc (g (arc j (δ / 2))) (g (arc j 0)) from ⟨hle, h0.le.trans (hzero j).ge⟩)
      refine hclash i j hij _ ⟨hδ'.1, le_rfl⟩ s ⟨lt_of_le_of_ne hs.1 fun e0 => ?_, hs.2⟩ e.symm
      simp only [← e0, hzero j] at e
      linarith
  have key' : ∀ i j, i ≠ j → (0 < r i ∧ 0 < r j ∨ r i < 0 ∧ r j < 0) → False := by
    intro i j hij hs
    rcases le_total (r i) (r j) with hle | hle <;> rcases hs with ⟨a, b⟩ | ⟨a, b⟩
    exacts [key i j hij (Or.inl ⟨a, hle⟩), key j i hij.symm (Or.inr ⟨b, hle⟩),
      key j i hij.symm (Or.inl ⟨b, hle⟩), key i j hij (Or.inr ⟨a, hle⟩)]
  rcases (hne0 0).lt_or_gt with a | a <;> rcases (hne0 1).lt_or_gt with b | b <;>
    rcases (hne0 2).lt_or_gt with c | c
  all_goals first
    | exact key' 0 1 (by decide) (Or.inr ⟨a, b⟩) | exact key' 0 1 (by decide) (Or.inl ⟨a, b⟩)
    | exact key' 0 2 (by decide) (Or.inr ⟨a, c⟩) | exact key' 0 2 (by decide) (Or.inl ⟨a, c⟩)
    | exact key' 1 2 (by decide) (Or.inr ⟨b, c⟩) | exact key' 1 2 (by decide) (Or.inl ⟨b, c⟩)

variable {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- The segments that arrive at a point and those that leave it carry the same pigments. -/
theorem biUnion_colour_eq (hγ : Γ.IsColouring γ) (p : ℝ × ℝ) :
    (Finset.univ.filter fun e => Γ.head e = p).biUnion γ =
      (Finset.univ.filter fun e => Γ.tail e = p).biUnion γ := by
  ext i
  simpa using hγ.2.2.2 p i

/-- **Away from vertices** the segments at a point have one colour. -/
theorem colour_eq_of_not_isVertex (hγ : Γ.IsColouring γ) {p : ℝ × ℝ} (hv : ¬ Γ.IsVertex p)
    {e e' : Fin Γ.numEdges} (hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e))
    (hp' : p ∈ segment ℝ (Γ.tail e') (Γ.head e')) : γ e = γ e' := by
  classical
  by_cases he : Γ.tail e = p ∨ Γ.head e = p
  swap
  · rw [eq_of_mem_segments hp hp' he]
  have he' : Γ.tail e' = p ∨ Γ.head e' = p := eq_tail_or_eq_head hp' (he.imp Eq.symm Eq.symm)
  have hcard : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card = 2 := by
    have hd := Γ.degree p (he.elim (fun h => Or.inl ⟨e, h⟩) fun h => Or.inr ⟨e, h⟩)
    rcases Finset.mem_insert.1 hd with h2 | h3
    exacts [h2, absurd (Finset.mem_singleton.1 h3) hv]
  set H := Finset.univ.filter fun e => Γ.head e = p with hH
  set T := Finset.univ.filter fun e => Γ.tail e = p with hT
  have hdisj : Disjoint T H := Finset.disjoint_left.2 fun a ha hb => Γ.tail_ne_head a
    ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  rw [Finset.filter_or, ← hT, ← hH, Finset.card_union_of_disjoint hdisj] at hcard
  have hflow : ∑ a ∈ H, Γ.thickness a = ∑ a ∈ T, Γ.thickness a := Γ.flow p
  have hne : T.card ≠ 0 ∧ H.card ≠ 0 := by
    have pos : ∀ S : Finset (Fin Γ.numEdges), S.card ≠ 0 → 0 < ∑ a ∈ S, Γ.thickness a :=
      fun S hS => Finset.sum_pos (fun a _ => Γ.thickness_pos a)
        (Finset.card_pos.1 (Nat.pos_of_ne_zero hS))
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := pos H (by omega)
      rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hflow
      omega
    · have := pos T (by omega)
      rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hflow
      omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show T.card = 1 by omega)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show H.card = 1 by omega)
  have hab : γ b = γ a := by
    simpa [← hT, ← hH, ha, hb] using biUnion_colour_eq hγ p
  have hval : ∀ e, Γ.tail e = p ∨ Γ.head e = p → γ e = γ a := fun e he => by
    rcases he with h | h
    · have hm : e ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ e, h⟩
      rw [ha, Finset.mem_singleton] at hm
      rw [hm]
    · have hm : e ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ e, h⟩
      rw [hb, Finset.mem_singleton] at hm
      rw [hm, hab]
  rw [hval e he, hval e' he']

/-- **The colours at a vertex**: two disjoint ones and their union. -/
theorem exists_colours_of_isVertex (hγ : Γ.IsColouring γ) {p : ℝ × ℝ} (hv : Γ.IsVertex p) :
    ∃ e a b : Fin Γ.numEdges, (Γ.tail e = p ∨ Γ.head e = p) ∧ (Γ.tail a = p ∨ Γ.head a = p) ∧
      (Γ.tail b = p ∨ Γ.head b = p) ∧ Disjoint (γ a) (γ b) ∧ γ e = γ a ∪ γ b ∧
      (γ a).Nonempty ∧ (γ b).Nonempty := by
  classical
  set H := Finset.univ.filter fun e => Γ.head e = p with hH
  set T := Finset.univ.filter fun e => Γ.tail e = p with hT
  have hdisj : Disjoint T H := Finset.disjoint_left.2 fun a ha hb => Γ.tail_ne_head a
    ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  have hcard : T.card + H.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hT, hH, ← Finset.filter_or]
    exact hv
  have hflow : ∑ a ∈ H, Γ.thickness a = ∑ a ∈ T, Γ.thickness a := Γ.flow p
  have hne : ∀ e, (γ e).Nonempty := fun e =>
    Finset.card_pos.1 ((hγ.1 e).symm ▸ Γ.thickness_pos e)
  have key : ∀ A B : Finset (Fin Γ.numEdges), A.card = 1 → B.card = 2 →
      A.biUnion γ = B.biUnion γ → (∀ x ∈ A, Γ.tail x = p ∨ Γ.head x = p) →
      (∀ x ∈ B, Γ.tail x = p ∨ Γ.head x = p) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → Disjoint (γ x) (γ y)) →
      ∃ e a b : Fin Γ.numEdges, (Γ.tail e = p ∨ Γ.head e = p) ∧
        (Γ.tail a = p ∨ Γ.head a = p) ∧ (Γ.tail b = p ∨ Γ.head b = p) ∧ Disjoint (γ a) (γ b) ∧
        γ e = γ a ∪ γ b ∧ (γ a).Nonempty ∧ (γ b).Nonempty := by
    intro A B hA hB hu hA' hB' hd
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hA
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hB
    exact ⟨e, a, b, hA' e (by simp), hB' a (by simp), hB' b (by simp),
      hd a (by simp) b (by simp) hab, by simpa using hu, hne a, hne b⟩
  have hzero : T.card ≠ 0 ∧ H.card ≠ 0 := by
    have pos : ∀ S : Finset (Fin Γ.numEdges), S.card ≠ 0 → 0 < ∑ a ∈ S, Γ.thickness a :=
      fun S hS => Finset.sum_pos (fun a _ => Γ.thickness_pos a)
        (Finset.card_pos.1 (Nat.pos_of_ne_zero hS))
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := pos H (by omega)
      rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hflow
      omega
    · have := pos T (by omega)
      rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hflow
      omega
  rcases (show T.card = 1 ∧ H.card = 2 ∨ T.card = 2 ∧ H.card = 1 by omega) with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact key T H h1 h2 (biUnion_colour_eq hγ p).symm
      (fun x hx => Or.inl (Finset.mem_filter.1 hx).2)
      (fun x hx => Or.inr (Finset.mem_filter.1 hx).2) fun x hx y hy hxy =>
        hγ.2.1 x y hxy ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
  · exact key H T h1 h2 (biUnion_colour_eq hγ p)
      (fun x hx => Or.inr (Finset.mem_filter.1 hx).2)
      (fun x hx => Or.inl (Finset.mem_filter.1 hx).2) fun x hx y hy hxy =>
        hγ.2.2.1 x y hxy ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)

end FloerLinks.TraceMatching
