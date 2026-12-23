/-
Ribbon diagrams of a surface with boundary can be moved into its interior.
-/
import Canon.Lemmas.FurtherNotions.BorderedSurface.Inward
import Canon.Lemmas.FurtherNotions.BorderedSurface.Motion

/-!
# Moving ribbon diagrams into the interior

Let every boundary point of the surface `S` be the edge point of a half-plane. Then every diagram
of `S` between objects of the interior is isotopic to one over the interior, and every object is
isomorphic to an object of the interior: finitely many isotopies push the compact set of points
over the boundary inwards.

## Main statements

* `FurtherNotions.BorderedSurface.exists_isomorphic_inside`: diagrams.
* `FurtherNotions.BorderedSurface.exists_iso_inside`: objects.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.BorderedSurface

/-- A time that is `1` between the heights `δ` and `1 - δ` and `0` near the bottom and the top. -/
theorem exists_time {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ → ℝ, IsLevelChange c id 0 0 ∧
    (∀ h ∉ Ioo (0 : ℝ) 1, c h = 0) ∧ ∀ h ∈ Icc δ (1 - δ), c h = 1 := by
  have h0 : ∀ h ≤ δ / 2, Real.smoothTransition (2 * h / δ - 1) = 0 := fun h hh =>
    Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hδ]; linarith)
  have h1 : ∀ h, δ ≤ h → Real.smoothTransition (2 * h / δ - 1) = 1 := fun h hh =>
    Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)
  refine ⟨fun h => Real.smoothTransition (2 * h / δ - 1) *
    Real.smoothTransition (2 * (1 - h) / δ - 1), ?_, fun h hh => ?_, fun h hh => ?_⟩
  · exact
    { contDiff_time := (Real.smoothTransition.contDiff.comp
          (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp
          (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const δ).sub contDiff_const))
      contDiff_height := contDiff_id
      time_mem := fun h => ⟨mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
      deriv_height_pos := fun h => by simp
      height_zero := rfl
      height_one := rfl
      time_bottom := (eventually_lt_nhds (half_pos hδ)).mono fun h hh => by
        rw [h0 h hh.le, zero_mul]
      time_top := (eventually_gt_nhds (show 1 - δ / 2 < 1 by linarith)).mono fun h hh => by
        rw [h0 (1 - h) (by linarith), mul_zero] }
  · rcases not_and_or.1 hh with h' | h'
    · simp only [h0 h (by linarith), zero_mul]
    · simp only [h0 (1 - h) (by linarith), mul_zero]
  · simp only [h1 h hh.1, h1 (1 - h) (by linarith [hh.2]), mul_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}
  {X Y : BoundaryIn S C}

omit [T2Space M] in
/-- Near the bottom and the top the points of a diagram lie over those of its ends. -/
theorem exists_mem_of_ends (hX : ∀ a ∈ X.1.pts, a.1.proj ∈ interior S)
    (hY : ∀ a ∈ Y.1.pts, a.1.proj ∈ interior S) (T : DiagramIn X Y) :
    ∃ δ > 0, ∀ x ∈ T.1.support, x.2 ∉ Icc δ (1 - δ) → x.1 ∈ interior S := by
  obtain ⟨δ, hδ, -, h1, h2⟩ := T.1.exists_end_collar
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have hxI := T.1.snd_mem_Icc_of_mem_support hx
  obtain ⟨top, htop⟩ : ∃ top, |x.2 - level top| ≤ δ := by
    rcases not_and_or.1 hxδ with h | h
    · exact ⟨false, abs_le.2 (by norm_num [level]; constructor <;> linarith [hxI.1])⟩
    · exact ⟨true, abs_le.2 (by norm_num [level]; constructor <;> linarith [hxI.2])⟩
  rw [T.1.support_eq_figure] at hx
  rcases hx with ⟨z, hz, rfl⟩ | hx
  · obtain ⟨a, ha, t, -, u, -, w, -, r, rfl⟩ := (h1 top z htop).1 hz
    cases top
    · exact hX a ha
    · exact hY a ha
  · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
    exact absurd (Ioo_subset_Icc_self (h2 w hw q)) hxδ

/-- **Diagrams are moved into the interior.** -/
theorem exists_isomorphic_inside
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p)
    (hX : ∀ a ∈ X.1.pts, a.1.proj ∈ interior S) (hY : ∀ a ∈ Y.1.pts, a.1.proj ∈ interior S)
    (T : DiagramIn X Y) :
    ∃ T' : DiagramIn X Y, T.Isomorphic T' ∧ ∀ x ∈ T'.1.support, x.1 ∈ interior S := by
  obtain ⟨δ, hδ, hT⟩ := exists_mem_of_ends hX hY T
  obtain ⟨c, hc, hc0, hc1⟩ := exists_time hδ
  have hK : IsCompact (Prod.fst '' T.1.support ∩ (interior S)ᶜ) :=
    (T.1.isCompact_support.image continuous_fst).inter_right isOpen_interior.isClosed_compl
  let P : Set M → Prop := fun s => ∀ D : DiagramIn X Y,
    (∀ x ∈ D.1.support, x.2 ∉ Icc δ (1 - δ) → x.1 ∈ interior S) → ∃ D' : DiagramIn X Y,
      D.Isomorphic D' ∧ (∀ x ∈ D'.1.support, x.2 ∉ Icc δ (1 - δ) → x.1 ∈ interior S) ∧
        ∀ x ∈ D'.1.support, x.1 ∈ interior S ∨ x.1 ∉ s ∧ x.1 ∈ Prod.fst '' D.1.support
  have hP : P (Prod.fst '' T.1.support ∩ (interior S)ᶜ) := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact fun D hD => ⟨D, .refl _, hD, fun x hx =>
        Or.inr ⟨notMem_empty _, mem_image_of_mem _ hx⟩⟩
    · intro s t hst h D hD
      obtain ⟨D', h1, h2, h3⟩ := h D hD
      exact ⟨D', h1, h2, fun x hx => (h3 x hx).imp_right fun h => ⟨fun hs => h.1 (hst hs), h.2⟩⟩
    · intro s t h h' D hD
      obtain ⟨D', h1, h2, h3⟩ := h D hD
      obtain ⟨D'', h1', h2', h3'⟩ := h' D' h2
      refine ⟨D'', h1.trans _ _ _ h1', h2', fun x hx => (h3' x hx).elim Or.inl ?_⟩
      rintro ⟨hxt, y, hy, e⟩
      exact e ▸ (h3 y hy).imp_right fun h => ⟨fun hs => hs.elim h.1 fun ht => hxt (e ▸ ht), h.2⟩
    · intro p hp
      obtain ⟨χ, hχS, rfl⟩ := hχ p
        ⟨by obtain ⟨⟨x, hx, rfl⟩, -⟩ := hp; exact (T.2 hx).1, hp.2⟩
      obtain ⟨f, g, hf, -, -, hin, h1⟩ := hχS.exists_push
      refine ⟨f 1 ⁻¹' interior S, mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
        (hf.isotopy.contMDiff_apply 1).continuous).mem_nhds h1), fun D hD => ?_⟩
      obtain ⟨D', hDD', hfig⟩ := exists_isomorphic_across hf hc hc0 D fun s _ x hx =>
        (hin _ x.1 (D.2 hx).1).elim (fun e => e.symm ▸ (D.2 hx).1) fun h => interior_subset h
      rw [SurfaceFigure.across_eq_mapSpace] at hfig
      have hsupp := SurfaceDiagram.support_eq_image_of_figure_eq hfig
      have hend : ∀ x ∈ D.1.support, x.2 ∉ Icc δ (1 - δ) → f (c x.2) x.1 ∈ interior S :=
        fun x hx hxδ => (hin _ x.1 (D.2 hx).1).elim (fun e => e.symm ▸ hD x hx hxδ) id
      refine ⟨D', hDD', ?_, ?_⟩
      · rw [hsupp]
        rintro _ ⟨x, hx, rfl⟩ hxδ
        exact hend x hx hxδ
      · rw [hsupp]
        rintro _ ⟨x, hx, rfl⟩
        by_cases hxδ : x.2 ∈ Icc δ (1 - δ)
        · show f (c x.2) x.1 ∈ _ ∨ f (c x.2) x.1 ∉ _ ∧ f (c x.2) x.1 ∈ _
          rw [hc1 _ hxδ]
          refine or_iff_not_imp_left.2 fun h => ?_
          have e := (hin 1 x.1 (D.2 hx).1).resolve_right h
          rw [e] at h ⊢
          exact ⟨fun h' => h (e ▸ h'), mem_image_of_mem _ hx⟩
        · exact Or.inl (hend x hx hxδ)
  obtain ⟨T', h1, -, h2⟩ := hP T hT
  refine ⟨T', h1, fun x hx => (h2 x hx).elim id fun h => ?_⟩
  by_contra hxS
  exact h.1 ⟨h.2, hxS⟩

/-- **Objects are moved into the interior.** -/
theorem exists_iso_inside
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p)
    (X : BoundaryIn S C) : ∃ X' : BoundaryIn S C,
      Nonempty ((inSystem S C).obj X ≅ (inSystem S C).obj X') ∧
        ∀ a ∈ X'.1.pts, a.1.proj ∈ interior S := by
  let pos : BoundaryIn S C → Set M := fun Y => (fun a => a.1.proj) '' Y.1.pts
  have hK : IsCompact (pos X ∩ (interior S)ᶜ) :=
    ((X.1.finite.image _).isCompact).inter_right isOpen_interior.isClosed_compl
  let P : Set M → Prop := fun s => ∀ Y : BoundaryIn S C, ∃ Y' : BoundaryIn S C,
    Nonempty ((inSystem S C).obj Y ≅ (inSystem S C).obj Y') ∧
      ∀ p ∈ pos Y', p ∈ interior S ∨ p ∉ s ∧ p ∈ pos Y
  have hP : P (pos X ∩ (interior S)ᶜ) := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact fun Y => ⟨Y, ⟨Iso.refl _⟩, fun p hp => Or.inr ⟨notMem_empty _, hp⟩⟩
    · intro s t hst h Y
      obtain ⟨Y', h1, h2⟩ := h Y
      exact ⟨Y', h1, fun p hp => (h2 p hp).imp_right fun h => ⟨fun hs => h.1 (hst hs), h.2⟩⟩
    · intro s t h h' Y
      obtain ⟨Y', ⟨e⟩, h1⟩ := h Y
      obtain ⟨Y'', ⟨e'⟩, h2⟩ := h' Y'
      refine ⟨Y'', ⟨e ≪≫ e'⟩, fun p hp => (h2 p hp).elim Or.inl fun h => ?_⟩
      exact (h1 p h.2).imp_right fun h' => ⟨fun hs => hs.elim h'.1 h.1, h'.2⟩
    · intro p hp
      obtain ⟨χ, hχS, rfl⟩ := hχ p
        ⟨by obtain ⟨⟨a, ha, rfl⟩, -⟩ := hp; exact X.2 a ha, hp.2⟩
      obtain ⟨f, g, hf, hg, hfg, hin, h1⟩ := hχS.exists_push
      refine ⟨f 1 ⁻¹' interior S, mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
        (hf.isotopy.contMDiff_apply 1).continuous).mem_nhds h1), fun Y => ?_⟩
      refine ⟨_, nonempty_iso_moved hf hg hfg Y fun t _ a ha =>
        (hin t _ (Y.2 a ha)).elim (fun e => e.symm ▸ Y.2 a ha) fun h => interior_subset h, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      show f 1 a.1.proj ∈ _ ∨ f 1 a.1.proj ∉ _ ∧ f 1 a.1.proj ∈ _
      refine or_iff_not_imp_left.2 fun h => ?_
      have e := (hin 1 _ (Y.2 a ha)).resolve_right h
      rw [e] at h ⊢
      exact ⟨fun h' => h (e ▸ h'), mem_image_of_mem _ ha⟩
  obtain ⟨X', h1, h2⟩ := hP X
  refine ⟨X', h1, fun a ha => (h2 _ (mem_image_of_mem _ ha)).elim id fun h => ?_⟩
  by_contra hxS
  exact h.1 ⟨h.2, hxS⟩

end FurtherNotions.BorderedSurface

end
