/-
A decomposition keeps the orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.FurtherNotions.ClosedSutured
import Canon.Manifold.Orientation.ModelChange
import Canon.Sutured.DecomposingSurface

/-!
# A decomposition keeps the orientation

Cut along the empty surface, a closed 3-manifold is itself.  If it is not its mirror image, then the
mirror image is not the result of the decomposition: that is an oriented manifold.

## Main results

* `FurtherNotions.MirrorDecomposition.isDecomposition_of_isEmpty`: the empty surface.
* `FurtherNotions.MirrorDecomposition.not_isDecomposition_neg`: the mirror image.
* `FurtherNotions.MirrorDecomposition.not_preservesAt_neg`: charts of the half-space do not matter.
-/

open Manifold3 Set Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.MirrorDecomposition

section Empty

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {γ : SuturedManifold o}

/-- Cutting along the empty surface removes nothing. -/
theorem cut_of_isEmpty (S : DecomposingSurface γ) [hS : IsEmpty S.Surface] : S.cut = univ :=
  eq_univ_of_forall fun _ ⟨p, _, _⟩ => hS.elim p.1

/-- The empty surface has empty sides. -/
theorem side_of_isEmpty (S : DecomposingSurface γ) [hS : IsEmpty S.Surface] (σ : ℤˣ) :
    S.side σ = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨p, _, _⟩ => hS.elim p.1

/-- Cut along the empty surface, a closed 3-manifold is itself. -/
theorem isDecomposition_of_isEmpty (hX : (𝓡∂ 3).boundary X = ∅) (S : DecomposingSurface γ)
    [IsEmpty S.Surface] : S.IsDecomposition γ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ClosedSutured.eq_empty hX γ
  have : IsEmpty (↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1) :=
    ⟨fun z => by simpa [side_of_isEmpty] using z.1.2⟩
  refine ⟨id, Topology.IsEmbedding.id, by simp [cut_of_isEmpty], contMDiffOn_id,
    fun p _ v hv => by simpa [mfderiv_id] using hv, isEmptyElim,
    ⟨⟨Subsingleton.elim _ _⟩, fun z => isEmptyElim z⟩,
    fun z => isEmptyElim (z, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)), fun a => isEmptyElim a,
    ?_, ?_, ?_, ?_⟩ <;> simp [h₁, h₂, h₃, h₄, side_of_isEmpty, range_eq_empty]

/-- Cut along the empty surface, a closed 3-manifold is not its mirror image, if no homeomorphism
of it reverses the orientation at a point where it is differentiable. -/
theorem not_isDecomposition_neg [Nonempty X] (hX : (𝓡∂ 3).boundary X = ∅)
    (h : ∀ (e : X ≃ₜ X) (x : X), MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) e x → ¬ o.PreservesAt (-o) e x)
    (γ' : SuturedManifold (-o)) (S : DecomposingSurface γ) [IsEmpty S.Surface] :
    ¬ S.IsDecomposition γ' := by
  rintro ⟨f, he, hr, hs, ho, -⟩
  have hi : (𝓡∂ 3).interior X = univ := by
    rw [← ModelWithCorners.compl_boundary, hX, compl_empty]
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ (𝓡∂ 3).interior X := hi ▸ mem_univ x
  refine h (he.toHomeomorphOfSurjective (range_eq_univ.1 (hr.trans (cut_of_isEmpty S)))) x
    ((hs.contMDiffAt (hi ▸ Filter.univ_mem)).mdifferentiableAt (by simp)) ?_
  have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2
    (ClosedSutured.preservesAt_of_frames (ho x hx))
  rwa [Manifold.Orientation.neg_neg] at h'

variable (γ) in
/-- The empty surface in a sutured manifold. -/
def emptySurface : DecomposingSurface γ where
  Surface := Empty
  chartedSpace := ChartedSpace.empty _ Empty
  isManifold := @IsManifold.empty _ _ _ _ _ _ _ (𝓡∂ 2) ∞ Empty _ (ChartedSpace.empty _ Empty) _
  tube p := p.1.elim
  isDecomposingTube :=
    ⟨fun p => p.1.elim,
      ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => p.1.elim⟩, by simp [range_eq_empty]⟩,
      fun p => p.1.elim, fun p => p.1.elim, fun _ ⟨⟨p, _, _⟩, _⟩ => p.1.elim, fun x => x.elim,
      fun _ _ ⟨⟨p, _, _⟩, _⟩ => p.1.elim⟩

instance : IsEmpty (emptySurface γ).Surface := inferInstanceAs (IsEmpty Empty)

end Empty

/-- A closed manifold that is not its mirror image is not its mirror image either when it is charted
over the half-space. -/
theorem not_preservesAt_neg {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N}
    (h : ∀ (e : N ≃ₜ N) (x : N), MDifferentiableAt (𝓡 3) (𝓡 3) e x → ¬ o.PreservesAt (-o) e x)
    (e : Manifold.OverHalfSpace 3 N ≃ₜ Manifold.OverHalfSpace 3 N)
    (x : Manifold.OverHalfSpace 3 N) (hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) e x) :
    ¬ (Manifold.OverHalfSpace.orientation 3 o).PreservesAt
      (-Manifold.OverHalfSpace.orientation 3 o) e x := by
  intro h'
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  have h₁ : MDifferentiableAt (𝓡 3) (𝓡∂ 3) Φ (Φ.symm x) := Φ.mdifferentiable (by simp) _
  have h₂ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) e (Φ (Φ.symm x)) := by
    rwa [Φ.apply_symm_apply]
  have h₃ : MDifferentiableAt (𝓡∂ 3) (𝓡 3) Φ.symm (e (Φ (Φ.symm x))) :=
    Φ.symm.mdifferentiable (by simp) _
  have h₄ := h₃.comp (Φ.symm x) (h₂.comp (Φ.symm x) h₁)
  refine h (Φ.toHomeomorph.trans (e.trans Φ.symm.toHomeomorph)) (Φ.symm x) h₄ ?_
  refine Manifold.Orientation.PreservesAt.comp (o' := -Manifold.OverHalfSpace.orientation 3 o)
    (g := Φ.symm) (f := fun y => e (Φ y)) (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (Manifold.ModelChange.preserves_equiv_symm _ _ _ _)) ?_ h₃ (h₂.comp _ h₁)
  refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.OverHalfSpace.orientation 3 o)
    (g := e) (f := Φ) ?_ (Manifold.ModelChange.preserves_equiv _ _ _ _) h₂ h₁
  rwa [Φ.apply_symm_apply]

end FurtherNotions.MirrorDecomposition
