/-
Components of vectors along a cut.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Surfaces
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.TurnedCut

/-!
# Components along a cut

Vectors with one component only, and diffeomorphisms that are glued from the cut surface.

## Main results

* `FarTopology.ConformalBlocks.exists_eq_smul_of_cutComponent`: the vectors with one component are
  a line if that component is one.
* `FarTopology.ConformalBlocks.cutComponent_map_eq_zero`: a diffeomorphism glued from the cut surface
  respects the components.
* `LevelVacua.finrank_source_turnedCut`: the components of the torus with one point of the unit
  label are lines.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

namespace FarTopology.ConformalBlocks

variable {V : BordismB.ModularFunctor Λ}

/-- The vectors with one component are a line if that component is one. -/
theorem exists_eq_smul_of_cutComponent {X : MarkedSurface} {D : SurfaceCut X} {l : X.points → Λ}
    {μ : Λ} (h : Module.finrank ℂ
      (V.obj (Labeled.mk D.source (D.glueing.label (pushLabel D.diffeo l) μ))) = 1)
    {x y : V.obj (Labeled.mk X l)} (hx : ∀ ν, ν ≠ μ → cutComponent V D l ν x = 0)
    (hy : ∀ ν, ν ≠ μ → cutComponent V D l ν y = 0) (h0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  have hμ : cutComponent V D l μ x ≠ 0 := fun h1 => h0 <| cutComponent_ext (D := D) fun ν => by
    rw [map_zero]
    by_cases hν : ν = μ
    · rw [hν, h1]
    · exact hx ν hν
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hμ).1 h (cutComponent V D l μ y)
  refine ⟨c, cutComponent_ext (D := D) fun ν => ?_⟩
  rw [map_smul]
  by_cases hν : ν = μ
  · rw [hν, hc]
  · rw [hx ν hν, hy ν hν, smul_zero]

/-- A diffeomorphism glued from the cut surface respects the components. -/
theorem cutComponent_map_eq_zero {X : MarkedSurface} (D : SurfaceCut X)
    {h : Morphism.MarkedDiffeo X X} {lower : Morphism.MarkedDiffeo D.source D.source}
    {upper : Morphism.MarkedDiffeo D.target D.target}
    (hu : ∀ x, upper.1 (D.diffeo.1 x) = D.diffeo.1 (h.1 x))
    (hg : D.glueing.IsGluedMorphism D.glueing ⟨Quot.mk _ lower, 0⟩ ⟨Quot.mk _ upper, 0⟩)
    {l l' : X.points → Λ} (k : Labeled.mk X l ⟶ Labeled.mk X l')
    (hk : k.toMorphism.isotopyClass = Quot.mk _ h) {μ : Λ} {x : V.obj (Labeled.mk X l)}
    (hx : cutComponent V D l μ x = 0) : cutComponent V D l' μ (V.map k x) = 0 := by
  let u : ℤ → (Labeled.mk D.target (pushLabel D.diffeo l) ⟶
      Labeled.mk D.target (pushLabel D.diffeo l')) := fun s => ⟨⟨Quot.mk _ upper, s⟩,
    Morphism.preservesLabels_of_mk upper rfl fun (y : D.target.points) => by
      refine Eq.trans (congrArg l' (Subtype.ext ?_)) (k.preservesLabels h hk.symm
        ⟨D.diffeo.1.symm y, (D.diffeo.2.symm.apply_mem_points_iff y).2 y.2⟩)
      exact (congrArg D.diffeo.1.symm ((congrArg upper.1 (D.diffeo.1.apply_symm_apply _).symm).trans
        (hu _))).trans (D.diffeo.1.symm_apply_apply _)⟩
  obtain ⟨s, hs⟩ : ∃ s, k ≫ pushHom D.diffeo l' 0 = pushHom D.diffeo l 0 ≫ u s := by
    refine ⟨(k ≫ pushHom D.diffeo l' 0).toMorphism.weight -
      (pushHom D.diffeo l 0 ≫ u 0).toMorphism.weight, Labeled.Hom.ext (Morphism.ext ?_ ?_)⟩
    · change Morphism.compClass (Quot.mk _ D.diffeo) k.toMorphism.isotopyClass =
        Morphism.compClass (Quot.mk _ upper) (Quot.mk _ D.diffeo)
      rw [hk]
      exact congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => (hu x).symm))
    · change _ = (Morphism.comp _ _).weight
      rw [show (pushHom D.diffeo l 0 ≫ u 0).toMorphism.weight =
        (Morphism.comp (u 0).toMorphism (pushHom D.diffeo l 0).toMorphism).weight from rfl]
      simp only [Morphism.comp, u, Labeled.Hom.toMorphism]
      ring
  refine (congrArg (fun w => V.glueIso D.glueing _ w μ) ((map_comp_apply V k _ x).symm.trans
    ((congrArg (fun f => V.map f x) hs).trans (map_comp_apply V _ _ x)))).trans ?_
  refine (V.glueIso_map D.glueing D.glueing _ _ (u s) (fun ν => ⟨⟨Quot.mk _ lower, s⟩,
    preservesLabels_of_isGluedMorphism (isGluedMorphism_weight hg s) (u s).preservesLabels ν⟩)
    (fun _ => isGluedMorphism_weight hg s) _ μ).trans ?_
  exact (congrArg _ hx).trans (map_zero _)

end FarTopology.ConformalBlocks

namespace LevelVacua

variable (V : BordismB.ModularFunctor Λ)

/-- The components of the torus with one point of the unit label are lines. -/
theorem finrank_source_turnedCut (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h) (μ : Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk (turnedCut A {1 / 2} h).source
      ((turnedCut A {1 / 2} h).glueing.label
        (pushLabel (turnedCut A {1 / 2} h).diffeo fun _ => LabelSet.one) μ))) = 1 := by
  classical
  cases nonempty_fintype Λ
  set D := turnedCut A {1 / 2} h
  have hS : Surface.IsOfType D.source.surface.carrier 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  have hc : D.target.points.card = 1 :=
    (congrArg Finset.card (Finset.image_singleton
      (fun t : ℝ => FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[t, 1 / 2])) _)).trans
        (Finset.card_singleton _)
  obtain ⟨e, h0, h1, h2⟩ :=
    exists_numbering_of_glueing D.glueing (D.target.points.equivFinOfCardEq hc).symm
  have : PathConnectedSpace D.source.surface.carrier := hS.pathConnectedSpace
  rw [finrank_obj_of_isOfType V hS e, pow_zero, one_mul, ← sphereRank_eq_prod,
    sphereRank_three_unit V _ 2 (D.glueing.label_collapse _ μ _ _ (h2 0))]
  refine if_pos ?_
  show D.glueing.label _ μ (e 0) = LabelSet.dual (D.glueing.label _ μ (e 1))
  rw [h0, h1, D.glueing.label_left, D.glueing.label_right, LabelSet.dual_dual]

end LevelVacua
