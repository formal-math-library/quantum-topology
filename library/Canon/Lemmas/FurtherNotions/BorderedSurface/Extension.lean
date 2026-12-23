/-
Ribbon diagrams of a surface with boundary over a larger surface without boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.Fragmentation
import Canon.Lemmas.Checks.SkeinCategory.StackIsotopy
import Canon.Lemmas.RibbonGraph.Surface.Locality.Invariance

/-!
# Ribbon diagrams over a larger surface

A surface with boundary, a set `S` in a surface `M` without boundary, lies between the open sets
`U` inside `S` and the open sets `V` that contain `S`. Its ribbon diagrams are diagrams over `V`,
and isotopic ones are isotopic over `V`; the diagrams over `U` are diagrams of `S`. So there are
functors from the category of ribbon diagrams over `U` to that of `S`, and on to that over `V`.

## Main definitions

* `FurtherNotions.BorderedSurface.fromOpen`: from an open set inside the surface.
* `FurtherNotions.BorderedSurface.toOpen`: to an open set that contains the surface.

## Main statements

* `FurtherNotions.BorderedSurface.isomorphic_of_deformation`: isotopies that are not fixed outside a
  ball.
* `FurtherNotions.BorderedSurface.isomorphic_extend`: isotopies over the larger surface.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open RibbonGraphB
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.BorderedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}
  {X Y Z : BoundaryIn S C} {U V : Opens M}

/-! ### Deformations that are not fixed outside a ball -/

open SurfaceDiagram in
/-- **Padded deformations.** A deformation of a diagram through diagrams that moves only points at
heights in `(0, 1)`, squeezed into the middle third, is a family of stages of the padded diagram
that ends at the padded last diagram. For one that is fixed outside a ball this is
`RibbonGraphB.SurfaceDiagram.IsIsotopy.exists_stageFamily_padded`. -/
theorem exists_stageFamily_padded [T2Space M] {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {S S' P₀ : SurfaceDiagram V A B} {H : ℝ → M × ℝ → M × ℝ}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2)) (h0 : ∀ q, H 0 q = q)
    (hHfix : ∀ s (y : M × ℝ), y.2 ∉ Ioo (0 : ℝ) 1 → H s y = y)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) S.support ∧
      ∃ E : SurfaceDiagram V A B, E.figure = S.figure.mapSpace (H t))
    (hfin : S'.figure = S.figure.mapSpace (H 1)) (hP₀ : P₀.figure = S.figure.padded A B) :
    ∃ H', P₀.IsStageFamily H' ∧ S'.figure.padded A B = P₀.figure.mapSpace (H' 1) := by
  have hHt : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H s) :=
    fun s => hsm.comp (contMDiff_const.prodMk contMDiff_id)
  set H' : ℝ → M × ℝ → M × ℝ := fun s y => middleThird (H s (y.1, 3 * y.2 - 1)) with hH'
  have hH'sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H' z.1 z.2) :=
    contMDiff_middleThird.comp (hsm.comp (contMDiff_fst.prodMk ((contMDiff_fst.comp
      contMDiff_snd).prodMk (((contDiff_const.mul contDiff_id).sub
        contDiff_const).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))))
  have hconj : ∀ s (y : M × ℝ), H' s (middleThird y) = middleThird (H s y) := fun s y => by
    simp only [hH', middleThird, show 3 * (y.2 / 3 + 1 / 3) - 1 = y.2 by ring]
  have hfix : ∀ s (y : M × ℝ), y.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) → H' s y = y := fun s y hy => by
    have h1 : H s (y.1, 3 * y.2 - 1) = (y.1, 3 * y.2 - 1) := hHfix s _ fun h => hy
      ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [hH', h1]
    exact Prod.ext rfl (by simp only [middleThird]; ring)
  have hH't : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H' s) :=
    fun s => hH'sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hpad : ∀ s (E : SurfaceDiagram V A B), E.figure = S.figure.mapSpace (H s) →
      E.figure.padded A B = P₀.figure.mapSpace (H' s) := fun s E hE => by
    rw [hP₀, SurfaceFigure.padded_mapSpace _ _ _ (hHt s) (hH't s) (hconj s) (hfix s), hE]
  have hmid : ∀ x ∈ P₀.support, x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      ∃ y ∈ S.support, middleThird y = x := by
    intro x hx hxI
    rw [P₀.support_eq_figure, hP₀] at hx
    suffices h : x ∈ middleThird '' S.support from h
    rw [S.support_eq_figure, ← SurfaceFigure.points_mapSpace]
    rcases hx with ⟨z, hz | hz | hz, rfl⟩ | hx
    · exact Or.inl ⟨z, hz, rfl⟩
    · obtain ⟨a, -, t, ht, u, -, w, -, c, rfl⟩ := hz
      exact absurd hxI.1 (not_le.2 ht.2)
    · obtain ⟨a, -, t, ht, u, -, w, -, c, rfl⟩ := hz
      exact absurd hxI.2 (not_le.2 ht.1)
    · obtain ⟨w, hw | hw | hw, hxw⟩ := mem_iUnion₂.1 hx
      · exact Or.inr (mem_iUnion₂.2 ⟨w, hw, hxw⟩)
      · exact (notMem_empty w hw).elim
      · exact (notMem_empty w hw).elim
  refine ⟨H', ⟨hH'sm, fun x => ?_, fun top c _ => ?_, fun t ht => ⟨?_, ?_⟩⟩, hpad 1 S' hfin⟩
  · simp only [hH', h0, middleThird]
    exact Prod.ext rfl (by ring)
  · have hev : ∀ᶠ h in 𝓝 (level top), h ∉ Icc (1 / 3 : ℝ) (2 / 3) :=
      isClosed_Icc.isOpen_compl.mem_nhds fun h => by cases top <;> norm_num [level] at h
    filter_upwards [(continuousAt_snd (p := ((c.1.proj, level top) : M × ℝ))).eventually hev]
      with x hx s using hfix s x hx
  · obtain ⟨hinj, E, hE⟩ := hH t ht
    have hin : ∀ x ∈ P₀.support, x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
        (H' t x).2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
      intro x hx hxI
      obtain ⟨y, hy, rfl⟩ := hmid x hx hxI
      have hHy : H t y ∈ E.support := support_eq_image hE ▸ mem_image_of_mem _ hy
      have h2 := E.snd_mem_Icc_of_mem_support hHy
      rw [hconj]
      simp only [middleThird]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    intro x hx x' hx' e
    by_cases hxI : x.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) <;>
      by_cases hxI' : x'.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · obtain ⟨y, hy, rfl⟩ := hmid x hx hxI
      obtain ⟨y', hy', rfl⟩ := hmid x' hx' hxI'
      rw [hconj, hconj] at e
      have hm : H t y = H t y' := Prod.ext (congrArg Prod.fst e :) (by
        have h2 : (H t y).2 / 3 + 1 / 3 = (H t y').2 / 3 + 1 / 3 := (congrArg Prod.snd e :)
        linarith)
      rw [hinj hy hy' hm]
    · exact absurd (hfix t x' hxI' ▸ e ▸ hin x hx hxI) hxI'
    · exact absurd (hfix t x hxI ▸ e.symm ▸ hin x' hx' hxI') hxI
    · rwa [hfix t x hxI, hfix t x' hxI'] at e
  · obtain ⟨E, hE⟩ := (hH t ht).2
    obtain ⟨Q, -, hQ⟩ := E.exists_isomorphic_padded
    exact ⟨Q, hQ.trans (hpad t E hE)⟩

open SurfaceDiagram in
/-- **Isotopies need not be fixed outside a ball.** A smooth deformation of the space that moves
only points at heights in `(0, 1)` and carries a diagram injectively through diagrams ends at an
isomorphic diagram. -/
theorem isomorphic_of_deformation [T2Space M] {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {P P' : SurfaceDiagram V A B} {H : ℝ → M × ℝ → M × ℝ}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2)) (h0 : ∀ q, H 0 q = q)
    (hHfix : ∀ s (y : M × ℝ), y.2 ∉ Ioo (0 : ℝ) 1 → H s y = y)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) P.support ∧
      ∃ E : SurfaceDiagram V A B, E.figure = P.figure.mapSpace (H t))
    (hfin : P'.figure = P.figure.mapSpace (H 1)) : P.Isomorphic P' := by
  obtain ⟨P₀, hPP₀, hP₀⟩ := P.exists_isomorphic_padded
  obtain ⟨H', hH', he⟩ := exists_stageFamily_padded hsm h0 hHfix hH hfin hP₀
  obtain ⟨E, hE, hEf⟩ := P₀.exists_isomorphic_of_family isOpen_univ (subset_univ _)
    hH'.contMDiff.contMDiffOn (fun x _ => hH'.zero x) hH'.stage hH'.face
  obtain ⟨P₁, hP₁, hP₁f⟩ := P'.exists_isomorphic_padded
  exact hPP₀.isomorphic.trans _ _ _ (hE.isomorphic.trans _ _ _
    ((Checks.SkeinCategory.isomorphic_of_figure_eq (hP₁f.trans (he.trans hEf.symm))).trans _ _ _
      hP₁.isomorphic.symm))

/-! ### Over a larger surface -/

/-- An object of the surface `S` as a boundary over an open set `V` that contains `S`. -/
def extendBoundary (h : S ⊆ V) (X : BoundaryIn S C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C :=
  X.1.restrict V fun a ha => h (X.2 a ha)

/-- A diagram of the surface `S` as a diagram over an open set `V` that contains `S`. -/
def extend (h : S ⊆ V) (T : DiagramIn X Y) :
    SurfaceDiagram V (extendBoundary h X) (extendBoundary h Y) :=
  T.1.restrict V fun _ hp => h (T.2 hp).1

/-- A deformation of diagrams of the surface `S` is one over every open set that contains `S`. -/
theorem isDeformationStep_extend (h : S ⊆ V) {T T' : DiagramIn X Y}
    (hT : DiagramIn.IsDeformation T T') : IsDeformationStep (extend h T) (extend h T') := by
  obtain ⟨γ, ν, κ, hs, hE, h0, h1, -⟩ := hT
  refine ⟨γ, ν, κ, hs, fun t ht => ?_, h0, h1⟩
  obtain ⟨E, hE⟩ := hE t ht
  exact ⟨extend h E, hE⟩

/-- **Isotopic diagrams of `S` are isotopic over `V`.** -/
theorem isomorphic_extend [T2Space M] (h : S ⊆ V) {T T' : DiagramIn X Y} (hT : T.Isomorphic T') :
    (extend h T).Isomorphic (extend h T') := by
  induction hT with
  | rel T T' r =>
    obtain ⟨H, hsm, h0, ⟨W, ⟨-, hW, -⟩, hfix⟩, hH, hfin⟩ | r := r
    swap
    · exact .rel _ _ (.inr (isDeformationStep_extend h r))
    obtain ⟨-, E, hE⟩ := hH 1 ⟨zero_le_one, le_rfl⟩
    have hTE : (extend h T).Isomorphic (extend h E) := by
      refine isomorphic_of_deformation hsm h0 (fun s y hy => hfix s y fun hyW => hy (hW hyW).2)
        (fun t ht => ⟨(hH t ht).1, ?_⟩) hE
      obtain ⟨E, hE⟩ := (hH t ht).2
      exact ⟨extend h E, hE⟩
    exact hTE.trans _ _ _ (Checks.SkeinCategory.isomorphic_of_forgetParameters_eq
      ((congrArg _ hE).trans hfin.symm))
  | refl T => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The functor from the category of ribbon diagrams of `S` to that over an open set that contains
`S`, which sends a diagram to the same diagram. -/
def toOpen [T2Space M] (h : S ⊆ V) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (inSystem S C).Presented ⥤ (surfaceSystem V C).Presented :=
  StackSystem.lift (S := inSystem S C) (fun X => (surfaceSystem V C).obj (extendBoundary h X))
    (fun T => (surfaceSystem V C).homMk (extend h T))
    (fun r => StackSystem.homMk_eq_of_iso (S := surfaceSystem V C) (isomorphic_extend h r))
    (fun r => StackSystem.homMk_comp_homMk (S := surfaceSystem V C) r)
    fun r => StackSystem.homMk_eq_id (S := surfaceSystem V C) r

/-- The functor from the category of ribbon diagrams over an open set inside `S` to that of `S`,
which sends a diagram to the same diagram. -/
def fromOpen [T2Space M] (h : (U : Set M) ⊆ S) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (surfaceSystem U C).Presented ⥤ (inSystem S C).Presented :=
  StackSystem.lift (S := surfaceSystem U C) (fun A => (inSystem S C).obj (A.toIn h))
    (fun T => (inSystem S C).homMk (T.toIn h))
    (fun r => StackSystem.homMk_eq_of_iso (S := inSystem S C) (r.toIn h))
    (fun r => StackSystem.homMk_comp_homMk (S := inSystem S C) r)
    fun r => StackSystem.homMk_eq_id (S := inSystem S C) r

/-- The functor from an open set inside `S` sends the class of a diagram to the class of the same
diagram. -/
theorem fromOpen_map_homMk [T2Space M] (h : (U : Set M) ⊆ S) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U A B) :
    (fromOpen h C).map ((surfaceSystem U C).homMk T) = (inSystem S C).homMk (T.toIn h) :=
  rfl

end FurtherNotions.BorderedSurface

end
