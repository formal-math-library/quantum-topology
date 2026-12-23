/-
The strands of a link at the rim of a disc.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveEnds
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Can

/-!
# The strands of a link at the rim of a disc

The strands of a link that cross the rim of a disc do so in finitely many points, each on a short
open arc of the link.  What the link has over the disc is a compact curve with these points as ends.

## Main definitions

* `FurtherNotions.partOver D L`, `FurtherNotions.rim D L`: the parts of a link over a disc and over its rim.

## Main results

* `FurtherNotions.CrossesRim.exists_arcs`: the arcs that cross the rim.
* `FurtherNotions.CrossesRim.isCurveWithEnds`: the part over the disc is a curve with ends.
-/

open Knot Set Filter Topology
open ComparisonTheorems.WehrliEmbedded
open scoped Manifold ContDiff NNReal

namespace FurtherNotions

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : Set (EuclideanSpace ℝ (Fin 2))}

/-- The part of a link over a region of the plane. -/
def partOver (D : Set (EuclideanSpace ℝ (Fin 2)))
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Set L.carrier :=
  {x | x.1 ∈ vertCylinder D}

/-- The part of a link over the rim of a region. -/
def rim (D : Set (EuclideanSpace ℝ (Fin 2)))
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Set L.carrier :=
  partOver (frontier D) L

/-- A short open arc of a strand about one of its points. -/
theorem exists_strandArc {i : Fin n} {s : ℝ} {x : L.carrier} (hx : L i s = x) {σ ε : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) {U : Set L.carrier} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ g : ℝ → L.carrier, IsOpenEmbedding g ∧ g 0 = x ∧ range g ⊆ U ∧
      (∀ u > 0, ∃ r ∈ Ioo 0 ε, (g u).1 = L i (s + σ * r)) ∧
      ∀ u < 0, ∃ r ∈ Ioo 0 ε, (g u).1 = L i (s - σ * r) := by
  let k : ℝ → L.carrier := fun r => ⟨L i (s + r), mem_iUnion.2 ⟨i, s + r, rfl⟩⟩
  have hk : Continuous k := ((L.contDiff i).continuous.comp (by fun_prop)).subtype_mk _
  have hk0 : k 0 = x := Subtype.ext (by simp [k, hx])
  obtain ⟨ε', hε', hb⟩ := Metric.isOpen_iff.1 (hU.preimage hk) 0 (by rwa [mem_preimage, hk0])
  have hπ := Real.pi_pos
  set δ := min (min ε ε') Real.pi
  have hδ : 0 < δ := lt_min (lt_min hε hε') hπ
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  set c := δ / (Real.pi / 2)
  have hc : 0 < c := by positivity
  have hσ0 : σ * c ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> simp) hc.ne'
  let f : ℝ → ℝ := fun u => σ * c * Real.arctan u
  have hf : IsOpenEmbedding f := (Homeomorph.mulLeft₀ _ hσ0).isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  have hlt : ∀ u, |c * Real.arctan u| < δ := fun u => by
    rw [show δ = c * (Real.pi / 2) by simp only [c]; field_simp, abs_mul, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan u,
      Real.arctan_lt_pi_div_two u⟩) hc
  have hf' : ∀ u, |f u| < δ := fun u => by
    have h : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    simpa only [f, mul_assoc, abs_mul σ, h, one_mul] using hlt u
  refine ⟨k ∘ f, .of_continuous_injective_isOpenMap (hk.comp hf.continuous)
    (fun u v h => hf.injective ?_) fun S hS => ?_, ?_, ?_,
    fun u hu => ⟨c * Real.arctan u, ⟨mul_pos hc (Real.arctan_pos.2 hu), ?_⟩, ?_⟩,
    fun u hu => ⟨-(c * Real.arctan u), ⟨?_, ?_⟩, ?_⟩⟩
  · have h1 := abs_lt.1 (hf' u)
    have h2 := abs_lt.1 (hf' v)
    have h3 := min_le_right (min ε ε') Real.pi
    exact add_left_cancel (L.eq_of_apply_eq_of_abs_sub_lt (congrArg Subtype.val h)
      (abs_lt.2 ⟨by linarith, by linarith⟩)).2
  · obtain ⟨W, hW, hWS⟩ := L.exists_isOpen_image_cylinderMap i s (min_le_right (min ε ε') Real.pi)
      (V' := ((s + ·) '' (f '' S)) ×ˢ univ)
      (((Homeomorph.addLeft s).isOpenMap _ (hf.isOpenMap S hS)).prod isOpen_univ)
      (prod_mono_left (by
        rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
        have h1 := abs_lt.1 (hf' u)
        exact ⟨by linarith, by linarith⟩))
    have h1 : (k ∘ f) '' S = (fun x : L.carrier => (x.1, (0 : ℝ))) ⁻¹' W := by
      ext y
      have h2 := Set.ext_iff.1 hWS (y.1, 0)
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (h2.1 ⟨(s + f u, 0), ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, trivial⟩, rfl⟩).2
      · intro hy
        obtain ⟨⟨_, t⟩, ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, -⟩, h3⟩ := h2.2 ⟨y.2, hy⟩
        exact ⟨u, hu, Subtype.ext (congrArg Prod.fst h3)⟩
    rw [h1]
    exact hW.preimage (by fun_prop)
  · simpa [f] using hk0
  · rintro _ ⟨u, rfl⟩
    exact hb (by simpa using (hf' u).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · exact ((le_abs_self _).trans_lt (hlt u)).trans_le hδε
  · simp only [k, f, Function.comp_apply, mul_assoc]
  · exact neg_pos.2 (mul_neg_of_pos_of_neg hc (Real.arctan_lt_zero.2 hu))
  · exact ((neg_le_abs _).trans_lt (hlt u)).trans_le hδε
  · simp only [k, f, Function.comp_apply, mul_assoc, mul_neg, sub_neg_eq_add]

/-- At the rim a strand comes from the inside and leaves the disc. -/
theorem CrossesRim.exists_arc (h : CrossesRim D L) {x : L.carrier} (hx : x ∈ rim D L)
    {U : Set L.carrier} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ g : ℝ → L.carrier, IsOpenEmbedding g ∧ g 0 = x ∧ range g ⊆ U ∧
      (∀ u > 0, (g u).1 ∈ vertCylinder (interior D)) ∧ ∀ u < 0, (g u).1 ∉ vertCylinder D := by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 x.2
  obtain ⟨σ, hσ, hr⟩ := h i s (hs ▸ hx)
  obtain ⟨ε, hε, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
  obtain ⟨g, hg, hg0, hgU, hp, hn⟩ := exists_strandArc hs hσ hε hU hxU
  refine ⟨g, hg, hg0, hgU, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨r, hr, h1⟩ := hp u hu
    exact h1 ▸ (hb hr).1
  · obtain ⟨r, hr, h1⟩ := hn u hu
    exact h1 ▸ (hb hr).2

/-- An arc that crosses the rim meets it in one point. -/
theorem eq_zero_of_mem_rim (hD : IsClosed D) {g : ℝ → L.carrier}
    (hp : ∀ u > 0, (g u).1 ∈ vertCylinder (interior D)) (hn : ∀ u < 0, (g u).1 ∉ vertCylinder D)
    {u : ℝ} (hu : g u ∈ rim D L) : u = 0 := by
  rcases lt_trichotomy u 0 with h | h | h
  · exact absurd (hD.frontier_subset hu) (hn u h)
  · exact h
  · exact absurd hu (disjoint_interior_frontier.notMem_of_mem_left (hp u h))

/-- The strands of a link meet the rim in finitely many points. -/
theorem CrossesRim.finite_rim (h : CrossesRim D L) (hD : IsClosed D) : (rim D L).Finite := by
  have := (Knot.LinkCobordism.exists_isHomologyFinite_carrier L).1
  have hU : ∀ x ∈ rim D L, ∃ U ∈ 𝓝 x, U ∩ rim D L ⊆ {x} := fun x hx => by
    obtain ⟨g, hg, hg0, -, hp, hn⟩ := h.exists_arc hx isOpen_univ trivial
    refine ⟨range g, hg.isOpen_range.mem_nhds ⟨0, hg0⟩, ?_⟩
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    rwa [eq_zero_of_mem_rim hD hp hn hu]
  choose! U hU hUR using hU
  have hc : IsClosed (rim D L) :=
    (isClosed_vertCylinder isClosed_frontier).preimage continuous_subtype_val
  obtain ⟨t, ht, hc⟩ := hc.isCompact.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hc hx)
  exact hUR y (ht y hy) ⟨hxy, hx⟩ ▸ hy

/-- **Crossings of the rim.**  About the points at the rim there are disjoint open arcs of the link
which come from the inside and leave the disc. -/
theorem CrossesRim.exists_arcs (h : CrossesRim D L) (hD : IsClosed D)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K) (hKD : K ⊆ interior D) :
    ∃ G : rim D L × ℝ → L.carrier, IsOpenEmbedding G ∧ (∀ x, G (x, 0) = x) ∧
      (∀ p, (G p).1 ∉ vertCylinder K) ∧ (∀ x, ∀ u > 0, (G (x, u)).1 ∈ vertCylinder (interior D)) ∧
        ∀ x, ∀ u < 0, (G (x, u)).1 ∉ vertCylinder D := by
  have := (h.finite_rim hD).to_subtype
  obtain ⟨U, hU, hd⟩ := (h.finite_rim hD).t2_separation
  have hKo : IsOpen {x : L.carrier | x.1 ∉ vertCylinder K} :=
    ((isClosed_vertCylinder hK).preimage continuous_subtype_val).isOpen_compl
  choose g hg hg0 hgU hp hn using fun x : rim D L => h.exists_arc x.2 ((hU x).2.inter hKo)
    ⟨(hU x).1, fun hx => disjoint_interior_frontier.notMem_of_mem_left (hKD hx) x.2⟩
  refine ⟨fun p => g p.1 p.2, .of_continuous_injective_isOpenMap ?_ ?_ fun S hS => ?_, hg0,
    fun p => (hgU p.1 ⟨p.2, rfl⟩).2, hp, hn⟩
  · exact continuous_prod_of_discrete_left.2 fun x => (hg x).continuous
  · rintro ⟨x, u⟩ ⟨y, v⟩ (hxy : g x u = g y v)
    obtain rfl : x = y := by
      by_contra hne
      exact (hd x.2 y.2 fun e => hne (Subtype.ext e)).le_bot
        ⟨(hgU x ⟨u, rfl⟩).1, hxy ▸ (hgU y ⟨v, rfl⟩).1⟩
    exact Prod.ext rfl ((hg x).injective hxy)
  · have h1 : (fun p : rim D L × ℝ => g p.1 p.2) '' S = ⋃ x, g x '' {u | (x, u) ∈ S} := by
      ext y
      simp only [mem_image, Prod.exists, mem_iUnion, mem_ofPred_eq]
    rw [h1]
    exact isOpen_iUnion fun x => (hg x).isOpenMap _ (hS.preimage (by fun_prop))

/-- What an open arc has in a subspace is an open arc or a half-open one. -/
theorem isOpenEmbedding_codRestrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set X} {g : ℝ → X} (hg : IsOpenEmbedding g) {f : Y → ℝ} (hf : IsEmbedding f)
    (hT : ∀ u, g u ∈ T ↔ u ∈ range f) :
    IsOpenEmbedding fun y => (⟨g (f y), (hT _).2 ⟨y, rfl⟩⟩ : T) := by
  refine ⟨(hg.isEmbedding.comp hf).codRestrict T _, ?_⟩
  have h : range (fun y => (⟨g (f y), (hT _).2 ⟨y, rfl⟩⟩ : T)) = Subtype.val ⁻¹' range g := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨f y, congrArg Subtype.val hy⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨y, rfl⟩ := (hT u).1 hx
      exact ⟨y, rfl⟩
  rw [h]
  exact hg.isOpen_range.preimage continuous_subtype_val

/-- **A tangle is a curve with ends**: the part of a link over a disc whose rim the strands
cross. -/
theorem CrossesRim.isCurveWithEnds (h : CrossesRim D L) (hD : IsClosed D) :
    IsCurveWithEnds (Subtype.val ⁻¹' rim D L : Set (partOver D L)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 x.1.2
    have hxD : x.1.1 ∈ vertCylinder (interior D) := by
      by_contra h'
      exact hx ⟨subset_closure x.2, h'⟩
    obtain ⟨g, hg, hg0, hgU, -⟩ := exists_strandArc hs (.inl rfl) one_pos
      ((isOpen_interior.preimage Diagram.contDiff_vertProj.continuous).preimage
        continuous_subtype_val) hxD
    have hT : ∀ u, g u ∈ partOver D L ↔ u ∈ range (id : ℝ → ℝ) := fun u =>
      ⟨fun _ => ⟨u, rfl⟩, fun _ => interior_subset (s := D) (hgU ⟨u, rfl⟩)⟩
    refine ⟨_, isOpenEmbedding_codRestrict hg .id hT, ⟨0, Subtype.ext hg0⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨u, rfl⟩ hu
    exact disjoint_interior_frontier.notMem_of_mem_left (hgU ⟨u, rfl⟩) hu
  · obtain ⟨g, hg, hg0, -, hp, hn⟩ := h.exists_arc hx isOpen_univ trivial
    have hT : ∀ u, g u ∈ partOver D L ↔ u ∈ range ((↑) : ℝ≥0 → ℝ) := fun u => by
      refine ⟨fun hu => ⟨⟨u, not_lt.1 fun h0 => hn u h0 hu⟩, rfl⟩, ?_⟩
      rintro ⟨t, rfl⟩
      rcases eq_or_ne t 0 with rfl | h0
      · rw [NNReal.coe_zero, hg0]
        exact x.2
      · exact interior_subset (s := D) (hp _ (NNReal.coe_pos.2 h0.pos))
    exact ⟨_, isOpenEmbedding_codRestrict hg NNReal.isEmbedding_coe hT, Subtype.ext hg0,
      fun t ht => NNReal.coe_eq_zero.1 (eq_zero_of_mem_rim hD hp hn ht)⟩

end FurtherNotions
