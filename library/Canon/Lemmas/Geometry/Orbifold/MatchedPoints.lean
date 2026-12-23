/-
Matched points of the charts of an orbifold.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.FreeChart

/-!
# Matched points of the charts of an orbifold

Two points of charts of an orbifold over one point of the space are matched by a map of the
structure groupoid between neighbourhoods of the two that lies over the identity.

## Main results

* `OrbifoldChart.nonempty_hom`: an open map of charts over the identity that carries the local group
  into the local group is a chart embedding.
* `OrbifoldAtlas.IsChart.isMatched`: points of charts over one point are matched.
* `OrbifoldAtlas.IsChart.proj_mem_singularLocus_iff`: every chart shows the singular points.
-/

open Set TopologicalSpace

universe u w

variable {H : Type w} [TopologicalSpace H] {P : StructureGroupoid H} {X : Type u}
  [TopologicalSpace X]

namespace OrbifoldChart

variable {c d : OrbifoldChart P X}

/-- Elements of the local group which agree on a nonempty open set are equal. -/
theorem eq_of_eqOn {g k : d.source ≃ₜ d.source} (hg : g ∈ d.group) (hk : k ∈ d.group)
    {V : Set d.source} (hV : IsOpen V) (hne : V.Nonempty) (h : ∀ x ∈ V, g x = k x) : g = k := by
  by_contra h1
  have h2 := d.interior_fixedPoints (k⁻¹ * g) (d.group.mul_mem (d.group.inv_mem hk) hg)
    fun h3 => h1 (inv_mul_eq_one.1 h3).symm
  obtain ⟨x, hx⟩ := hne
  refine (h2 ▸ notMem_empty x : x ∉ interior _) (interior_maximal (fun y hy => ?_) hV hx)
  rw [mem_ofPred_eq, Homeomorph.mul_apply, h y hy]
  exact k.symm_apply_apply y

/-- **Chart embeddings.**  A map between the charts over the identity, in the groupoid, is a chart
embedding when it carries each element of the first local group to one of the second. -/
theorem nonempty_hom (f : c.source → d.source)
    (hf : ∃ e ∈ P, e.source = c.source ∧ ∀ x : c.source, e x = f x)
    (hp : ∀ x, d.proj (f x) = c.proj x)
    (hg : ∀ g ∈ c.group, ∃ k ∈ d.group, ∀ x, f (g x) = k (f x)) : Nonempty (c.Hom id d) := by
  by_cases hne : IsEmpty c.source
  · exact ⟨⟨f, hf, 1, fun _ x => (hne.false x).elim, hp⟩⟩
  rw [not_isEmpty_iff] at hne
  have ho : IsOpen (range f) := by
    obtain ⟨e, -, he, h⟩ := hf
    have h1 : range f = Subtype.val ⁻¹' (e '' e.source) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, he ▸ x.2, h x⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨⟨x, he.subset hx⟩, Subtype.ext ((h ⟨x, he.subset hx⟩).symm.trans hxy)⟩
    rw [h1, e.image_source_eq_target]
    exact e.open_target.preimage continuous_subtype_val
  have hr : (range f).Nonempty := range_nonempty f
  choose k hk hfk using fun g : c.group => hg g g.2
  exact ⟨{
    toFun := f
    mem := hf
    hom := MonoidHom.mk' (fun g => ⟨k g, hk g⟩) fun g g' => Subtype.ext (by
      refine eq_of_eqOn (hk _) (d.group.mul_mem (hk g) (hk g')) ho hr ?_
      rintro _ ⟨x, rfl⟩
      exact (hfk (g * g') x).symm.trans ((hfk g _).trans (congrArg (k g) (hfk g' x))))
    map_apply := fun g x => hfk g x
    proj_apply := hp }⟩

/-- The points `x` and `y` of two charts are matched by a map of the groupoid between open subsets
of the charts that lies over the identity. -/
def IsMatched (c d : OrbifoldChart P X) (x : c.source) (y : d.source) : Prop :=
  ∃ φ ∈ P, (x : H) ∈ φ.source ∧ φ x = y ∧
    ∀ r ∈ φ.source, ∃ (h : r ∈ c.source) (h' : φ r ∈ d.source), d.proj ⟨φ r, h'⟩ = c.proj ⟨r, h⟩

theorem IsMatched.symm {x : c.source} {y : d.source} (h : c.IsMatched d x y) :
    d.IsMatched c y x := by
  obtain ⟨φ, hφ, hx, hxy, h⟩ := h
  refine ⟨φ.symm, P.symm hφ, ?_, ?_, fun r hr => ?_⟩
  · rw [← hxy]
    exact φ.map_source hx
  · rw [← hxy]
    exact φ.left_inv hx
  · obtain ⟨h1, h2, h3⟩ := h _ (φ.map_target hr)
    have h4 : φ (φ.symm r) = r := φ.right_inv hr
    simp only [h4] at h2 h3
    exact ⟨h2, h1, h3.symm⟩

theorem IsMatched.trans {e : OrbifoldChart P X} {x : c.source} {y : d.source} {z : e.source}
    (h : c.IsMatched d x y) (h' : d.IsMatched e y z) : c.IsMatched e x z := by
  obtain ⟨φ, hφ, hx, hxy, h⟩ := h
  obtain ⟨ψ, hψ, hy, hyz, h'⟩ := h'
  refine ⟨φ.trans ψ, P.trans hφ hψ, ?_, ?_, fun r hr => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, by rwa [mem_preimage, hxy]⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hxy, hyz]
  · rw [OpenPartialHomeomorph.trans_source] at hr
    obtain ⟨h1, h2, h3⟩ := h r hr.1
    obtain ⟨h4, h5, h6⟩ := h' _ hr.2
    exact ⟨h1, h5, h6.trans h3⟩

/-- Points of a chart over one point are matched by the local group. -/
theorem isMatched_of_proj_eq {x y : c.source} (h : c.proj x = c.proj y) : c.IsMatched c x y := by
  obtain ⟨g, hg, rfl⟩ := (c.proj_eq_proj_iff x y).1 h
  obtain ⟨e, he, hs, h1⟩ := c.group_mem g hg
  refine ⟨e, he, hs ▸ x.2, h1 x, fun r hr => ?_⟩
  have h2 : r ∈ c.source := hs.subset hr
  have h3 : e r = g ⟨r, h2⟩ := h1 ⟨r, h2⟩
  refine ⟨h2, h3 ▸ (g ⟨r, h2⟩).2, ?_⟩
  simp only [h3, Subtype.coe_eta]
  exact ((c.proj_eq_proj_iff _ _).2 ⟨g, hg, rfl⟩).symm

/-- A chart embedding matches a point with its image. -/
theorem Hom.isMatched (f : c.Hom id d) (x : c.source) : c.IsMatched d x (f.toFun x) := by
  obtain ⟨e, he, hs, h1⟩ := f.mem
  refine ⟨e, he, hs ▸ x.2, h1 x, fun r hr => ?_⟩
  have h2 : r ∈ c.source := hs.subset hr
  have h3 : e r = f.toFun ⟨r, h2⟩ := h1 ⟨r, h2⟩
  refine ⟨h2, h3 ▸ (f.toFun ⟨r, h2⟩).2, ?_⟩
  simp only [h3, Subtype.coe_eta]
  exact f.proj_apply _

/-- Points of compatible charts over one point are matched. -/
theorem Compatible.isMatched {S : Set (OrbifoldChart P X)} (h : c.Compatible S d) {x : c.source}
    {y : d.source} (hxy : c.proj x = d.proj y) : c.IsMatched d x y := by
  obtain ⟨e, -, ⟨z, hz⟩, ⟨f⟩, ⟨f'⟩⟩ := h _ ⟨⟨x, rfl⟩, y, hxy.symm⟩
  exact ((isMatched_of_proj_eq (hz.symm.trans (f.proj_apply z).symm)).trans
    (f.isMatched z).symm).trans ((f'.isMatched z).trans
      (isMatched_of_proj_eq ((f'.proj_apply z).trans (hz.trans hxy))))

end OrbifoldChart

/-- **Points of charts over one point are matched** by a map of the groupoid between neighbourhoods
of the two that lies over the identity. -/
theorem OrbifoldAtlas.IsChart.isMatched {O : OrbifoldAtlas P X} {c d : OrbifoldChart P X}
    (hc : O.IsChart c) (hd : O.IsChart d) {x : c.source} {y : d.source}
    (h : c.proj x = d.proj y) : c.IsMatched d x y := by
  obtain ⟨e, he, z, hz⟩ := O.covers (c.proj x)
  exact ((hc e he).isMatched hz.symm).trans ((hd e he).isMatched (h.symm.trans hz.symm)).symm

/-- The singular points of an orbifold are those with a nontrivial isotropy group in any chart. -/
theorem OrbifoldAtlas.IsChart.proj_mem_singularLocus_iff [T2Space H] {O : OrbifoldAtlas P X}
    {c : OrbifoldChart P X} (hc : O.IsChart c) (x : c.source) :
    c.proj x ∈ O.singularLocus ↔ c.isotropy x ≠ ⊥ := by
  have h := (O.covers (c.proj x)).choose_spec
  have h1 := hc _ h.1
  refine not_congr ⟨fun h2 => ?_, fun h2 =>
    ComplementaryLemmas.FreeChart.isotropy_eq_bot_of_compatible h1 h.2.choose_spec.symm h2⟩
  exact ComplementaryLemmas.FreeChart.isotropy_eq_bot_of_compatible (fun p hp =>
    let ⟨e, he, hpe, h3, h4⟩ := h1 p ⟨hp.2, hp.1⟩
    ⟨e, he, hpe, h4, h3⟩) h.2.choose_spec h2
