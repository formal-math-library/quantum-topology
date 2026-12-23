/-
Pushing a surface with compact boundary into its interior, and what this says of ribbon diagrams.
-/
import Canon.Lemmas.Checks.SkeinCategory.Laws
import Canon.Lemmas.FurtherNotions.BorderedSurface.Extension
import Canon.Lemmas.FurtherNotions.BorderedSurface.Push
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings

/-!
# Pushing a surface into its interior

A surface with compact boundary is carried into its interior by an isotopy of a surface without
boundary that contains it; the isotopy moves the points of the surface inwards or not at all. So
diagrams over the interior that are isotopic over a small neighbourhood of the surface are isotopic
over the interior.

## Main statements

* `FurtherNotions.BorderedSurface.exists_isInward`: the isotopy.
* `FurtherNotions.BorderedSurface.isomorphic_of_inclusion`: isotopies over a neighbourhood.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.BorderedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {S : Set M}
  {F G : ℝ → M → M}

/-- The maps `F t` form an isotopy of the surface `M` from the identity that moves the points of
the set `S` into its interior or not at all. -/
structure IsInward (S : Set M) (F : ℝ → M → M) : Prop where
  isotopy : IsEmbeddingIsotopy F (⊤ : Opens M) (⊤ : Opens M)
  zero : ∀ p, F 0 p = p
  inward : ∀ t, ∀ p ∈ S, F t p = p ∨ F t p ∈ interior S

/-- The interior stays inside. -/
theorem IsInward.mem_interior (hF : IsInward S F) (t : ℝ) {p : M} (hp : p ∈ interior S) :
    F t p ∈ interior S :=
  (hF.inward t p (interior_subset hp)).elim (fun h => h.symm ▸ hp) id

/-- One isotopy after another. -/
theorem IsInward.comp (hF : IsInward S F) (hG : IsInward S G) :
    IsInward S fun t p => F t (G t p) := by
  refine ⟨⟨hF.isotopy.contMDiff.comp (contMDiff_fst.prodMk hG.isotopy.contMDiff),
    fun _ _ _ _ => trivial, fun t ht p _ q _ h =>
      hG.isotopy.injOn t ht trivial trivial (hF.isotopy.injOn t ht trivial trivial h),
    fun t ht p _ => ?_⟩, fun p => by rw [hG.zero, hF.zero], fun t p hp => ?_⟩
  · have h := det_mfderiv_comp (g := F t) (f := G t) (p := p)
      ((hF.isotopy.contMDiff_apply t).mdifferentiableAt (by simp))
      ((hG.isotopy.contMDiff_apply t).mdifferentiableAt (by simp))
    exact (mul_pos (hF.isotopy.det_pos t ht _ trivial)
      (hG.isotopy.det_pos t ht _ trivial)).trans_eq h.symm
  · rcases hG.inward t p hp with h | h
    · rw [h]
      exact hF.inward t p hp
    · exact Or.inr (hF.mem_interior t h)

/-- Standing still. -/
theorem isInward_id : IsInward S fun _ (p : M) => p := by
  refine ⟨⟨contMDiff_snd, fun _ _ _ _ => trivial, fun _ _ p _ q _ h => h, fun t _ p _ => ?_⟩,
    fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
  rw [show (fun p : M => p) = id from rfl, mfderiv_id]
  exact one_pos.trans_eq (LinearMap.det_id (M := ℝ × ℝ) (A := ℝ)).symm

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M]

/-- **A surface with compact boundary is pushed into its interior.** -/
theorem exists_isInward (hc : IsCompact (S \ interior S))
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    ∃ F : ℝ → M → M, IsInward S F ∧ ∀ p ∈ S, F 1 p ∈ interior S := by
  obtain ⟨F, hF, h⟩ : ∃ F : ℝ → M → M, IsInward S F ∧
      ∀ p ∈ S ∩ (S \ interior S), F 1 p ∈ interior S := by
    refine hc.induction_on (p := fun s => ∃ F : ℝ → M → M, IsInward S F ∧
      ∀ p ∈ S ∩ s, F 1 p ∈ interior S) ⟨_, isInward_id, fun p hp => hp.2.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨F, hF, h⟩
      exact ⟨F, hF, fun p hp => h p ⟨hp.1, hst hp.2⟩⟩
    · rintro s t ⟨F, hF, h⟩ ⟨G, hG, h'⟩
      refine ⟨_, hF.comp hG, fun p hp => ?_⟩
      rcases hG.inward 1 p hp.1 with e | e
      · rcases hp.2 with hs | ht
        · show F 1 (G 1 p) ∈ interior S
          rw [e]
          exact h p ⟨hp.1, hs⟩
        · exact hF.mem_interior 1 (h' p ⟨hp.1, ht⟩)
      · exact hF.mem_interior 1 e
    · intro p hp
      obtain ⟨χ, hχS, rfl⟩ := hχ p hp
      obtain ⟨f, g, hf, -, -, hin, h1⟩ := hχS.exists_push
      refine ⟨f 1 ⁻¹' interior S, mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
        (hf.isotopy.contMDiff_apply 1).continuous).mem_nhds h1), f, ⟨hf.isotopy, hf.zero, hin⟩,
        fun p hp => hp.2⟩
  refine ⟨F, hF, fun p hp => ?_⟩
  by_cases hi : p ∈ interior S
  · exact hF.mem_interior 1 hi
  · exact h p ⟨hp, hp, hi⟩

/-! ### Diagrams over the interior -/

variable [IsOrientedAtlas M] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {U V : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Diagrams with the figures of isomorphic diagrams over the same points are isomorphic. -/
theorem isomorphic_of_figures {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hA : A' = A) (hB : B' = B) {T T' : SurfaceDiagram U A' B'} (h : T.Isomorphic T')
    {D D' : SurfaceDiagram U A B} (e : D.figure = T.figure) (e' : D'.figure = T'.figure) :
    D.Isomorphic D' := by
  subst hA hB
  exact (Checks.SkeinCategory.isomorphic_of_figure_eq e.symm).trans _ _ _
    (h.trans _ _ _ (Checks.SkeinCategory.isomorphic_of_figure_eq e'))

/-- **Isotopies over a neighbourhood.** Let an isotopy push the open set `V` into the open set `U`
inside it, and `U` into itself. Diagrams over `U` that are isotopic over `V` are isotopic over
`U`. -/
theorem isomorphic_of_inclusion {F : ℝ → M → M}
    (hF : IsEmbeddingIsotopy F (⊤ : Opens M) (⊤ : Opens M)) (h0 : ∀ p, F 0 p = p)
    (hU : ∀ t, ∀ p ∈ U, F t p ∈ U) (hV : ∀ p ∈ V, F 1 p ∈ U) (hUV : U ≤ V)
    {T T' : SurfaceDiagram U A B} (h : (T.inclusion hUV).Isomorphic (T'.inclusion hUV)) :
    T.Isomorphic T' := by
  have hFU : IsEmbeddingIsotopy F U U := ⟨hF.contMDiff, fun t _ => hU t,
    fun t ht => (hF.injOn t ht).mono fun _ _ => trivial, fun t ht p _ => hF.det_pos t ht p trivial⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj : Injective (F 1) := fun p q hpq =>
    hF.injOn 1 h1 (show p ∈ ((⊤ : Opens M) : Set M) from trivial) trivial hpq
  have hm := h.map (F 1) U (hF.contMDiff_apply 1) hV hinj fun p => hF.det_pos 1 h1 p trivial
  have e1 : ∀ D : SurfaceDiagram U A B, (D.mapLevel hFU (isLevelChange_const h1)).figure =
      ((D.inclusion hUV).map (F 1) U (hF.contMDiff_apply 1) hV hinj.injOn
        fun p _ => hF.det_pos 1 h1 p trivial).figure := fun D => by
    rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.figure_map]
    exact (SurfaceFigure.map_eq_across _ fun p =>
      (hF.contMDiff_apply 1).mdifferentiableAt (by simp)).symm
  have e0 : ∀ D : SurfaceDiagram U A B, D.figure =
      (D.mapLevel hFU (isLevelChange_const (left_mem_Icc.2 zero_le_one))).figure := fun D => by
    rw [SurfaceDiagram.figure_mapLevel, SurfaceFigure.across_eq_mapSpace,
      show levelMap F (fun _ => 0) id = fun y : M × ℝ => y from
        funext fun y => Prod.ext (h0 y.1) rfl]
    exact (SurfaceFigure.mapSpace_id _).symm
  have hA0 : ∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
      hFU.image (left_mem_Icc.2 zero_le_one) X = X := fun X => SurfaceBoundary.ext_pts <| by
    rw [IsEmbeddingIsotopy.image]
    simp [SurfaceBoundary.map, show F 0 = id from funext h0]
  have k1 := SurfaceRibbonCat.toHom_eq_of_isomorphic ℤ
    (isomorphic_of_figures rfl rfl hm (e1 T) (e1 T'))
  have k0 := (SurfaceRibbonCat.toHom_mapLevel_comp_track ℤ hFU T).trans
    ((congrArg (CategoryStruct.comp _) k1).trans
      (SurfaceRibbonCat.toHom_mapLevel_comp_track ℤ hFU T').symm)
  exact isomorphic_of_figures (hA0 A) (hA0 B)
    (Checks.SkeinCategory.toHom_eq_toHom_iff ℤ |>.1 ((cancel_mono _).1 k0)) (e0 T) (e0 T')

end FurtherNotions.BorderedSurface

end
