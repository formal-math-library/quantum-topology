import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.LocalAlongTransformation

/-!
# Invariance of colimits of points under invertible transformations

An invertible transformation between two maps into the base of a left fibration `W` is a family of
invertible edges, along whose ends `W` is local.  So the points over the edges restrict to both
ends by trivial fibrations, and `W` takes a cocone to a colimit along one of the maps if and only
if it does along the other.

## Main results

* `SSet.Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent`: the invariance.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SSet.Eventual

variable {S B K : SSet.{u}} [Quasicategory S] {W : Over S}

/-- **Colimits of points depend on the map to the base up to invertible transformations.** -/
theorem isWeakEquivalence_start_iff_of_areNaturallyEquivalent (hW : leftFibrations W.hom)
    {f₀ f₁ : B ⟶ S} (he : AreNaturallyEquivalent f₀ f₁) (h : K ⊗ Δ[1] ⟶ B) :
    HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd W.hom (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ f₀)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd W.hom (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ f₁)) ι₀) := by
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := he
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun e => stdSimplex.obj₀Equiv.symm e
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[1] := const (v 1)
  have : Mono i := mono_of_mono_fac
    (show i ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hi₀ : Mono (const (v 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := mono_of_mono_fac
    (show _ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _)
  let ψ : Δ[1] ⊗ B ⟶ S := (β_ _ _).hom ≫ Φ
  have hψ₀ : lift (const (v 0)) (𝟙 B) ≫ ψ = f₀ := by
    rw [← hΦ₀]
    simp only [ψ, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, braiding_hom_snd, lift_fst, ι₀_snd, v]
  have hψ₁ : lift (const (v 1)) (𝟙 B) ≫ ψ = f₁ := by
    rw [← hΦ₁]
    simp only [ψ, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, braiding_hom_snd, lift_fst, ι₁_snd, v]
  -- locality at the ends of the edges
  have hloc : ∀ b, Restricts (diagramAt ψ i b) W := fun b => by
    rw [restricts_iff_isLocalAlong hW]
    let H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ S := snd _ _ ≫ lift (𝟙 _) (const b) ≫ ψ
    have hH : IsInvertibleTransformation H := fun k => by
      have e : lift (const k) (𝟙 Δ[1]) ≫ H = lift (const b) (𝟙 Δ[1]) ≫ Φ := by
        simp only [H, ψ, ← Category.assoc]
        exact congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      exact e.symm ▸ hΦ b
    have hw : ι₁ ≫ H = i ≫ lift (𝟙 _) (const b) ≫ ψ := by
      rw [ι₁_snd_assoc]
    have : IsIso (snd (Δ[0] : SSet.{u}) Δ[1]) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _), CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
    let g : Over.mk H ⟶ Over.mk (lift (𝟙 (Δ[1] : SSet.{u})) (const b) ≫ ψ) :=
      Over.homMk (snd _ _) rfl
    have : IsIso ((Over.forget S).map g) := inferInstanceAs (IsIso (snd (Δ[0] : SSet.{u}) Δ[1]))
    have : IsIso g := isIso_of_reflects_iso g (Over.forget S)
    have e : diagramAt ψ i b = (Over.homMk ι₁ hw : _ ⟶ Over.mk H) ≫ g :=
      Over.OverMorphism.ext (ι₁_snd _).symm
    rw [e]
    exact (isLocalAlong_ι₁_of_isInvertibleTransformation hW H hH hw).comp
      (isLocalAlong_of_isIso hW g)
  have h₀ : leftAnodyne (const (v 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    InfinityCat.leftAnodyne_vertexZero 1
  have hpt : leftAnodyne (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :=
    InfinityCat.leftAnodyne_vertexZero 0
  refine ((isWeakEquivalence_start_congr h hψ₀).symm.trans
    (isWeakEquivalence_start_diagramPoints_iff hW h₀).symm).trans ?_
  refine (isWeakEquivalence_start_iff_of_rlp (leftFibrations_diagramPoints hW)
    (leftFibrations_diagramPoints hW) _ (Over.w (diagramPointsRestrict ψ W i))
    (rlp_diagramPointsRestrict_of_restricts hW hloc) _).trans ?_
  refine (isWeakEquivalence_start_diagramPoints_iff hW hpt).trans
    (isWeakEquivalence_start_congr h ?_)
  rw [lift_whiskerRight_assoc, const_comp]
  exact Eq.trans (congrArg (fun z => lift (const z) (𝟙 B) ≫ ψ) (const_app_vertex _ _)) hψ₁

end SSet.Eventual
