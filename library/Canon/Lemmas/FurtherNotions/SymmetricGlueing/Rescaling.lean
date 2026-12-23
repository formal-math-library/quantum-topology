/-
The scalars of the exchange of the two points of a glueing for rescaled glueing isomorphisms.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Exchange
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.ExchangeScalars

/-!
# Exchange scalars and rescalings

Isomorphic modular functors exchange the points of glueings by the same scalars, and rescaling the
glueing isomorphisms by `a` multiplies the scalar of `μ` by `a μ / a μ̂`.  Every label has a non-zero
component on the torus glued from the sphere with two points, so that the exchange scalars are
unique.

## Main results

* `FurtherNotions.HasExchangeScalars.of_isomorphism`, `FurtherNotions.HasExchangeScalars.rescale`: the
  scalars of isomorphic and of rescaled modular functors.
* `FurtherNotions.HasExchangeScalars.unique`: the scalars are unique.
* `FurtherNotions.HasExchangeScalars.mul_dual`: those of dual labels are inverse to each other.
-/

open BordismB BordismB.MarkedSurface CategoryTheory FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold

noncomputable section

namespace FurtherNotions

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ} {r : Λ → ℂ}

/-- Isomorphic modular functors have the same exchange scalars. -/
theorem HasExchangeScalars.of_isomorphism (h : HasExchangeScalars W r)
    (e : BordismB.ModularFunctor.Isomorphism V W) : HasExchangeScalars V r := by
  intro S S' p q c c' G G' hG l μ ι hι x
  have hinj : Function.Injective
      (e.natIso.hom.app (Labeled.mk S (G'.label l (LabelSet.dual μ)))) := fun a b hab => by
    have := congrArg (e.natIso.inv.app (Labeled.mk S (G'.label l (LabelSet.dual μ)))) hab
    simpa using this
  apply hinj
  have h1 := h G G' hG l μ ι hι (e.natIso.hom.app _ x)
  rw [e.glueIso_app, e.glueIso_app] at h1
  refine ((ConcreteCategory.congr_hom (e.natIso.hom.naturality ι) _).trans h1).trans ?_
  exact ((e.natIso.hom.app _).hom.hom.map_smul _ _).symm

/-- The exchange scalars of a rescaled modular functor. -/
theorem HasExchangeScalars.rescale (h : HasExchangeScalars V r) (a : Λ → ℂˣ) :
    HasExchangeScalars (rescale a V) fun μ => a μ * r μ * ↑(a (LabelSet.dual μ))⁻¹ := by
  intro S S' p q c c' G G' hG l μ ι hι x
  have h1 := congrArg ((a μ : ℂ) • ·) (h G G' hG l μ ι hι x)
  refine ((V.map ι).hom.hom.map_smul _ _).trans (h1.trans ?_)
  show (a μ : ℂ) • r μ • V.glueIso G' l x (LabelSet.dual μ) =
    (a μ * r μ * ↑(a (LabelSet.dual μ))⁻¹ : ℂ) •
      (a (LabelSet.dual μ) : ℂ) • V.glueIso G' l x (LabelSet.dual μ)
  rw [smul_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one]

/-- Scalars whose quotients at dual labels are prescribed. -/
theorem exists_scalars (hr : ∀ μ, r μ * r (LabelSet.dual μ) = 1) :
    ∃ a : Λ → ℂˣ, ∀ μ, LabelSet.dual μ ≠ μ → a μ * r μ = a (LabelSet.dual μ) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Λ
  have h0 : ∀ μ, r (LabelSet.dual μ) ≠ 0 := fun μ => right_ne_zero_of_mul_eq_one (hr μ)
  refine ⟨fun μ => if e μ ≤ e (LabelSet.dual μ) then 1 else Units.mk0 _ (h0 μ), fun μ hμ => ?_⟩
  have hne : e (LabelSet.dual μ) ≠ e μ := e.injective.ne hμ
  simp only [LabelSet.dual_dual]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [if_neg (not_le.2 hlt), if_pos hlt.le, Units.val_mk0, mul_comm, hr, Units.val_one]
  · rw [if_pos hlt.le, if_neg (not_le.2 hlt), Units.val_one, one_mul, Units.val_mk0]

open SphereTorus in
/-- **Every label has a non-zero component** on the torus without marked points, glued from the
sphere with two points. -/
theorem exists_glueIso_apply_ne_zero (V : BordismB.ModularFunctor Λ) (μ : Λ)
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))}
    {S' : MarkedSurface}
    (G : (markedPoleSphere 0 ∅ r).Glueing (northPoint 0 ∅ r) (southPoint 0 ∅ r) poleGlueingMap S')
    (l : S'.points → Λ) : ∃ x, V.glueIso G l x μ ≠ 0 := by
  have h1 : Module.finrank ℂ (V.obj (Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l μ))) = 1 := by
    refine (V.finrank_sphere_two _ _ (G.label l μ) (northPoint 0 ∅ r) (southPoint 0 ∅ r)
      (fun h => north_ne_south (congrArg Subtype.val h)) fun z => ?_).1 ?_
    · rcases (mem_points_markedPoleSphere 0 ∅ r).1 z.2 with h | h
      · exact (mem_poles.1 h).imp Subtype.ext Subtype.ext
      · exact absurd h (Finset.notMem_empty _)
    · rw [G.label_left, G.label_right, LabelSet.dual_dual]
  have : Nontrivial (V.obj (Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l μ))) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (h1 ▸ one_pos)
  obtain ⟨y, hy⟩ := exists_ne
    (0 : V.obj (Labeled.mk (markedPoleSphere 0 ∅ r) (G.label l μ)))
  classical
  refine ⟨(V.glueIso G l).symm (DirectSum.lof ℂ Λ _ μ y), ?_⟩
  rw [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact hy

/-- **The exchange scalars of a modular functor are unique.** -/
theorem HasExchangeScalars.unique {r' : Λ → ℂ} (h : HasExchangeScalars V r)
    (h' : HasExchangeScalars V r') : r = r' := by
  funext μ
  obtain ⟨G⟩ := SphereTorus.isGlueing_markedPoleSphere_empty
    (fun _ => planeRay 0) (fun _ => planeRay 0)
  obtain ⟨c', G', hG⟩ := exists_isExchangedGlueing G
  have l : (SphereTorus.markedTorusWith ∅ fun _ => planeRay 0).points → Λ :=
    fun _ => μ
  obtain ⟨ι, _, hι⟩ : ∃ ι : Labeled.mk _ (G.label l μ) ⟶
      Labeled.mk _ (G'.label l (LabelSet.dual μ)), IsIso ι ∧ ι.toMorphism = Morphism.id _ := by
    rw [hG.label_eq]
    exact ⟨𝟙 _, inferInstance, rfl⟩
  obtain ⟨x, hx⟩ := exists_glueIso_apply_ne_zero V μ G l
  have h1 := h G G' hG l μ ι hι x
  have h2 := h1.symm.trans (h' G G' hG l μ ι hι x)
  refine smul_left_injective ℂ (fun h0 : V.glueIso G' l x (LabelSet.dual μ) = 0 => hx ?_) h2
  rw [h0, smul_zero] at h1
  have h3 := congrArg (V.map (inv ι)) h1
  simpa using h3

/-- **Two exchanges cancel**: the exchange scalars of dual labels are inverse to each other. -/
theorem HasExchangeScalars.mul_dual (h : HasExchangeScalars V r) (μ : Λ) :
    r μ * r (LabelSet.dual μ) = 1 := by
  obtain ⟨G⟩ := SphereTorus.isGlueing_markedPoleSphere_empty
    (fun _ => planeRay 0) (fun _ => planeRay 0)
  obtain ⟨c', G', hG⟩ := exists_isExchangedGlueing G
  have l : (SphereTorus.markedTorusWith ∅ fun _ => planeRay 0).points → Λ := fun _ => μ
  obtain ⟨ι, hι⟩ : ∃ ι : Labeled.mk _ (G.label l μ) ⟶ Labeled.mk _ (G'.label l (LabelSet.dual μ)),
      ι.toMorphism = Morphism.id _ := by
    rw [hG.label_eq]
    exact ⟨𝟙 _, rfl⟩
  obtain ⟨ι', hι'⟩ : ∃ ι' : Labeled.mk _ (G'.label l (LabelSet.dual μ)) ⟶
      Labeled.mk _ (G.label l (LabelSet.dual (LabelSet.dual μ))),
      ι'.toMorphism = Morphism.id _ := by
    rw [hG.symm.label_eq]
    exact ⟨𝟙 _, rfl⟩
  obtain ⟨x, hx⟩ := exists_glueIso_apply_ne_zero V (LabelSet.dual (LabelSet.dual μ)) G l
  have key : ∀ ν, ν = μ → ∀ κ : Labeled.mk _ (G.label l μ) ⟶ Labeled.mk _ (G.label l ν),
      κ.toMorphism = Morphism.id _ → V.map κ (V.glueIso G l x μ) = V.glueIso G l x ν := by
    rintro ν rfl κ hκ
    rw [show κ = 𝟙 _ from Labeled.Hom.ext hκ, CategoryTheory.Functor.map_id]
    rfl
  have h1 := key _ (LabelSet.dual_dual μ) (ι ≫ ι')
    ((congrArg₂ Morphism.comp hι' hι).trans (Morphism.comp_id _))
  have h2 : V.map (ι ≫ ι') (V.glueIso G l x μ) =
      (r μ * r (LabelSet.dual μ)) • V.glueIso G l x (LabelSet.dual (LabelSet.dual μ)) := by
    rw [Functor.map_comp]
    refine (congrArg (V.map ι') (h G G' hG l μ ι hι x)).trans
      (((V.map ι').hom.hom.map_smul _ _).trans ?_)
    rw [mul_smul]
    exact congrArg (r μ • ·) (h G' G hG.symm l _ ι' hι' x)
  refine smul_left_injective ℂ hx ?_
  show _ • _ = _ • _
  rw [one_smul, ← h2, h1]

end FurtherNotions

end
