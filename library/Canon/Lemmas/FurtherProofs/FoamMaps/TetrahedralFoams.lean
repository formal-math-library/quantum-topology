/-
Foams whose tetrahedral points are cones on a tetrahedron.
-/
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData

/-!
# Foams with standard tetrahedral points

Isotopies keep the foams whose tetrahedral points are cones on a tetrahedron, and a composite is one
of them if and only if both its parts are.

## Main results

* `InstantonWeb.Foam.IsIsotopic.isTetrahedral_iff`
* `InstantonWeb.Foam.isTetrahedral_stack_iff`
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace InstantonWeb

/-- A local model is pulled back along a smooth chart. -/
private theorem HasLocalModel.of_chart {X Y S : Set SpaceTime} {p : SpaceTime}
    {e : OpenPartialHomeomorph SpaceTime SpaceTime} (h : HasLocalModel Y (e p) S)
    (hp : p ∈ e.source) (h1 : ContDiffOn ℝ ∞ e e.source) (h2 : ContDiffOn ℝ ∞ e.symm e.target)
    (hXY : ∀ᶠ q in 𝓝 p, q ∈ X ↔ e q ∈ Y) : HasLocalModel X p S := by
  obtain ⟨φ, i1, i2, i3, i4, i5⟩ := h
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hXY
  exact HasLocalModel.congr (X := e ⁻¹' Y) ⟨e.trans φ, ⟨hp, i1⟩, i2,
    i3.comp (h1.mono inter_subset_left) fun _ hq => hq.2,
    h2.comp (i4.mono inter_subset_left) fun _ hq => hq.2, fun q hq => i5 _ hq.2⟩ hVo hpV
      fun q hq => (hV q hq).symm

namespace Foam

variable {K₀ K₁ K₂ : Web}

/-- A foam is standard at its tetrahedral points if it is one near each point, in smooth charts. -/
private theorem IsTetrahedral.of_charts {F : Foam K₀ K₁}
    (h : ∀ p ∈ F.carrier, p.1 ∈ Ioo 0 1 → ∃ (L₀ L₁ : Web) (G : Foam L₀ L₁)
      (e : OpenPartialHomeomorph SpaceTime SpaceTime), G.IsTetrahedral ∧ p ∈ e.source ∧
        (e p).1 ∈ Ioo 0 1 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
          ∀ᶠ q in 𝓝 p, q ∈ F.carrier ↔ e q ∈ G.carrier) : F.IsTetrahedral := fun p hp hp1 => by
  obtain ⟨L₀, L₁, G, e, hG, h1, h2, h3, h4, h5⟩ := h p hp hp1
  obtain h | ⟨d, hd, hd', h⟩ | h := hG _ (h5.self_of_nhds.1 hp) h2
  · exact .inl (h.of_chart h1 h3 h4 h5)
  · exact .inr (.inl ⟨d, hd, hd', h.of_chart h1 h3 h4 h5⟩)
  · exact .inr (.inr (h.of_chart h1 h3 h4 h5))

/-! ### Isotopic foams -/

/-- The end of an isotopy keeps the inner points. -/
private theorem mapsTo_inner {f g : SpaceTime → SpaceTime} (hf : MapsTo f slab slab)
    (hg : ∀ q ∈ slab, q.1 = 0 ∨ q.1 = 1 → g q = q) (hfg : ∀ q ∈ slab, g (f q) = q) :
    MapsTo f (Ioo (0 : ℝ) 1 ×ˢ univ) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun q hq => by
  have hq' : q ∈ slab := ⟨Ioo_subset_Icc_self hq.1, trivial⟩
  have key : ¬ ((f q).1 = 0 ∨ (f q).1 = 1) := fun h => by
    have h' := hg _ (hf hq') h
    rw [hfg q hq'] at h'
    rw [← h'] at h
    exact h.elim hq.1.1.ne' hq.1.2.ne
  exact ⟨⟨lt_of_le_of_ne (hf hq').1.1 fun h => key (.inl h.symm),
    lt_of_le_of_ne (hf hq').1.2 fun h => key (.inr h)⟩, trivial⟩

/-- An isotopy ends in a chart of the inner points. -/
private theorem IsIsotopic.exists_chart {F F' : Foam K₀ K₁} (h : F.IsIsotopic F') :
    ∃ e : OpenPartialHomeomorph SpaceTime SpaceTime, e.source = Ioo 0 1 ×ˢ univ ∧
      e.target = Ioo 0 1 ×ˢ univ ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        ∀ q ∈ e.source, q ∈ F.carrier ↔ e q ∈ F'.carrier := by
  obtain ⟨f, g, hf, hg, hfg, -, hF⟩ := h
  obtain ⟨m1, m2, m3⟩ := hfg 1
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ slab := prod_mono Ioo_subset_Icc_self subset_rfl
  have h1 := mapsTo_inner m1 (g := fun q => g (1, q)) (fun q hq h => by
    have h' := (m3 q hq).1
    rwa [(m3 q hq).2.2 h] at h') fun q hq => (m3 q hq).1
  have h2 := mapsTo_inner m2 (g := fun q => f (1, q)) (fun q hq => (m3 q hq).2.2)
    fun q hq => (m3 q hq).2.1
  have h3 : ContDiffOn ℝ ∞ (fun q => f (1, q)) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨trivial, hsub hq⟩
  have h4 : ContDiffOn ℝ ∞ (fun q => g (1, q)) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨trivial, hsub hq⟩
  refine ⟨
    { toFun := fun q => f (1, q)
      invFun := fun q => g (1, q)
      source := Ioo 0 1 ×ˢ univ
      target := Ioo 0 1 ×ˢ univ
      map_source' := h1
      map_target' := h2
      left_inv' := fun q hq => (m3 q (hsub hq)).1
      right_inv' := fun q hq => (m3 q (hsub hq)).2.1
      open_source := isOpen_Ioo.prod isOpen_univ
      open_target := isOpen_Ioo.prod isOpen_univ
      continuousOn_toFun := h3.continuousOn
      continuousOn_invFun := h4.continuousOn }, rfl, rfl, h3, h4, fun q hq => ?_⟩
  rw [← hF]
  refine ⟨fun h => ⟨q, h, rfl⟩, fun ⟨r, hr, e⟩ => ?_⟩
  have e' : g (1, f (1, r)) = g (1, f (1, q)) := congrArg (fun z => g (1, z)) e
  rw [(m3 r (F.subset_slab hr)).1, (m3 q (hsub hq)).1] at e'
  rwa [← e']

/-- **Isotopic foams** are standard at their tetrahedral points together. -/
theorem IsIsotopic.isTetrahedral_iff {F F' : Foam K₀ K₁} (h : F.IsIsotopic F') :
    F.IsTetrahedral ↔ F'.IsTetrahedral := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := h.exists_chart
  have i1 {p : SpaceTime} (hp : p.1 ∈ Ioo 0 1) : p ∈ e.source := h1.symm ▸ ⟨hp, trivial⟩
  have i2 {p : SpaceTime} (hp : p.1 ∈ Ioo 0 1) : p ∈ e.target := h2.symm ▸ ⟨hp, trivial⟩
  refine ⟨fun hF => .of_charts fun p _ hp => ⟨_, _, F, e.symm, hF, i2 hp,
    (h1.subset (e.map_target (i2 hp))).1, h4, h3, ?_⟩, fun hF => .of_charts fun p _ hp =>
      ⟨_, _, F', e, hF, i1 hp, (h2.subset (e.map_source (i1 hp))).1, h3, h4, ?_⟩⟩
  · filter_upwards [e.open_target.mem_nhds (i2 hp)] with q hq
    rw [h5 _ (e.map_target hq), e.right_inv hq]
  · filter_upwards [e.open_source.mem_nhds (i1 hp)] with q hq using h5 q hq

/-! ### Composites -/

private theorem contDiff_rescale (c : ℝ) :
    ContDiff ℝ ∞ (rescale c) ∧ ContDiff ℝ ∞ (rescale c).symm := by
  refine ⟨?_, ?_⟩
  · rw [show ⇑(rescale c) = fun q => (2 * q.1 + -c, q.2) from funext (rescale_apply c)]
    exact ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk contDiff_snd
  · rw [show ⇑(rescale c).symm = fun q => (2⁻¹ * (q.1 + c), q.2) from
      funext (rescale_symm_apply c)]
    exact (contDiff_const.mul (contDiff_fst.add contDiff_const)).prodMk contDiff_snd

/-- **A composite** is standard at its tetrahedral points if and only if both its parts are. -/
theorem isTetrahedral_stack_iff {F : Foam K₀ K₁} {G : Foam K₁ K₂} :
    (stack G F).IsTetrahedral ↔ F.IsTetrahedral ∧ G.IsTetrahedral := by
  have hfst {s : Set ℝ} (hs : IsOpen s) {p : SpaceTime} (hp : p.1 ∈ s) : ∀ᶠ q in 𝓝 p, q.1 ∈ s :=
    (hs.preimage continuous_fst).mem_nhds hp
  refine ⟨fun h => ⟨.of_charts fun p _ hp => ?_, .of_charts fun p _ hp => ?_⟩,
    fun ⟨hF, hG⟩ => .of_charts fun p _ hp => ?_⟩
  · refine ⟨_, _, _, (rescale 0).symm.toOpenPartialHomeomorph, h, trivial, ?_,
      (contDiff_rescale 0).2.contDiffOn, (contDiff_rescale 0).1.contDiffOn, ?_⟩
    · change ((rescale 0).symm p).1 ∈ _
      rw [rescale_symm_apply]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · filter_upwards [hfst isOpen_Ioo hp] with q hq
      change _ ↔ (rescale 0) ((rescale 0).symm q) ∈ F.carrier ∨
        (rescale 1) ((rescale 0).symm q) ∈ G.carrier
      rw [Homeomorph.apply_symm_apply, or_iff_left]
      intro h'
      have := (G.subset_slab h').1.1
      rw [rescale_symm_apply, rescale_apply] at this
      linarith [hq.2]
  · refine ⟨_, _, _, (rescale 1).symm.toOpenPartialHomeomorph, h, trivial, ?_,
      (contDiff_rescale 1).2.contDiffOn, (contDiff_rescale 1).1.contDiffOn, ?_⟩
    · change ((rescale 1).symm p).1 ∈ _
      rw [rescale_symm_apply]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · filter_upwards [hfst isOpen_Ioo hp] with q hq
      change _ ↔ (rescale 0) ((rescale 1).symm q) ∈ F.carrier ∨
        (rescale 1) ((rescale 1).symm q) ∈ G.carrier
      rw [Homeomorph.apply_symm_apply, or_iff_right]
      intro h'
      have := (F.subset_slab h').1.2
      rw [rescale_symm_apply, rescale_apply] at this
      linarith [hq.1]
  · rcases lt_trichotomy p.1 (1 / 2) with h | h | h
    · refine ⟨_, _, _, (rescale 0).toOpenPartialHomeomorph, hF, trivial, ?_,
        (contDiff_rescale 0).1.contDiffOn, (contDiff_rescale 0).2.contDiffOn, ?_⟩
      · change (rescale 0 p).1 ∈ _
        rw [rescale_apply]
        exact ⟨by linarith [hp.1], by linarith⟩
      · filter_upwards [hfst isOpen_Iio h] with q hq
        refine or_iff_left fun h' => ?_
        have := (G.subset_slab h').1.1
        rw [rescale_apply] at this
        linarith [mem_Iio.1 hq]
    · obtain ⟨ε, hε, h1⟩ := F.exists_collar
      obtain ⟨δ, hδ, h2⟩ := G.exists_collar
      refine ⟨_, _, _, .refl SpaceTime, StatementNotions.ConicalBifold.isTetrahedral_cylinder K₁,
        trivial, hp, contDiffOn_id, contDiffOn_id, ?_⟩
      filter_upwards [hfst isOpen_Ioo (show p.1 ∈ Ioo (1 / 2 - min ε 1 / 2) (1 / 2 + min δ 1 / 2) by
        rw [h]
        constructor <;> linarith [lt_min hε one_pos, lt_min hδ one_pos])] with q hq
      have hq1 : q.1 ∈ Icc 0 1 := ⟨by linarith [hq.1, min_le_right ε 1],
        by linarith [hq.2, min_le_right δ 1]⟩
      have i1 (h : 1 / 2 ≤ q.1) := (h2 (2 * q.1 + -1) q.2).1 (by linarith)
        (by linarith [hq.2, min_le_left δ 1])
      have i2 (h : q.1 ≤ 1 / 2) := (h1 (2 * q.1 + -0) q.2).2 (by linarith [hq.1, min_le_left ε 1])
        (by linarith)
      refine ⟨fun h' => ⟨hq1, ?_⟩, fun h' => ?_⟩
      · obtain h' | h' := h'
        · have := (F.subset_slab h').1.2
          rw [rescale_apply] at this
          exact (i2 (by linarith)).1 h'
        · have := (G.subset_slab h').1.1
          rw [rescale_apply] at this
          exact (i1 (by linarith)).1 h'
      · rcases le_total q.1 (1 / 2) with h3 | h3
        · exact .inl ((i2 h3).2 h'.2)
        · exact .inr ((i1 h3).2 h'.2)
    · refine ⟨_, _, _, (rescale 1).toOpenPartialHomeomorph, hG, trivial, ?_,
        (contDiff_rescale 1).1.contDiffOn, (contDiff_rescale 1).2.contDiffOn, ?_⟩
      · change (rescale 1 p).1 ∈ _
        rw [rescale_apply]
        exact ⟨by linarith, by linarith [hp.2]⟩
      · filter_upwards [hfst isOpen_Ioi h] with q hq
        refine or_iff_right fun h' => ?_
        have := (F.subset_slab h').1.2
        rw [rescale_apply] at this
        linarith [mem_Ioi.1 hq]

end Foam

end InstantonWeb
