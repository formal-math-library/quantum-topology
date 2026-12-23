/-
Tori with a structure over one point are tori as closed 1-morphisms.
-/
import Canon.Lemmas.Bordism.Torus.ProductBase
import Canon.FurtherTheorems.ToriDetect

/-!
# Tori with a structure over one point as closed 1-morphisms

* `FurtherTheorems.ToriDetect.isClosedOneMorphism_structuredTorus`: the 1-morphism given by a torus with a
  structure over one point is the torus as a closed manifold.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open HigherBord HigherBord.Torus
open Manifold (FlatTorus)
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ToriDetect

variable {m : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **The torus with a structure over one point is the torus as a closed 1-morphism.** -/
theorem isClosedOneMorphism_structuredTorus (x : X)
    (g : (Fin m → Circle) → (((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] E x))
    (hg : Continuous fun q : (Fin m → Circle) × ((Fin m → ℝ) × ℝ) => g q.1 q.2) :
    PBordStrGamma.IsClosedOneMorphism (structuredTorus F x g hg) (flatTorusManifold m) := by
  set p := structuredTorus F x g hg
  let Φ : (Fin m → Fin 2 → ℝ) → (Fin (m + m) → ℝ) × (Fin (1 + 1) → ℝ) := fun v =>
    (planeCoords v, 0)
  have hΦ : ContDiff ℝ ∞ Φ := planeCoords.contDiff.prodMk contDiff_const
  have hΦi : ∀ v, Injective (fderiv ℝ Φ v) := fun v => by
    have h : HasFDerivAt Φ (planeCoords.prod 0) v :=
      planeCoords.hasFDerivAt.prodMk (hasFDerivAt_const _ v)
    rw [h.fderiv]
    exact fun u w huw => planeCoords_injective (congrArg Prod.fst huw)
  let j' : FlatTorus m → (Fin (m + m) → ℝ) × (Fin (1 + 1) → ℝ) := fun q =>
    Φ (torusPoint (Equiv.refl _) q)
  have hj' : ContMDiff (𝓡 m) 𝓘(ℝ, (Fin (m + m) → ℝ) × (Fin (1 + 1) → ℝ)) ∞ j' :=
    FlatTorus.contMDiff_of_comp_proj (hΦ.comp (contDiff_torusPoint_proj _)).contMDiff
  let j : FlatTorus m → TotalInf (1 + 1) 0 := fun q =>
    Total.toInf ((j' q).1, (j' q).2, ExtSimplex.vertex 0)
  have hj : PBordGamma.IsEmbeddedClosedManifold
      ((((PBordStrGamma.forget (F := F) (E := E) (1 + m) (1 + 1)).app (1 : ℕ)).app _).app
        (op ⦋0⦌) p) (flatTorusManifold m) j := by
    refine ⟨_, j', hj', fun q q' h => injective_torusPoint (Equiv.refl _) ?_, fun q => ?_,
      fun q => rfl, ?_⟩
    · exact planeCoords_injective (congrArg Prod.fst h)
    · obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective (d := m) q
      have h := mfderiv_comp y (hj'.mdifferentiableAt (by simp) (x := FlatTorus.proj y))
        ((FlatTorus.contMDiff_proj (d := m) 1 y).mdifferentiableAt one_ne_zero)
      rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv,
        show j' ∘ FlatTorus.proj = Φ ∘ fun x => torusPoint (Equiv.refl _) (FlatTorus.proj x) from rfl,
        fderiv_comp y (hΦ.differentiable (by simp) _)
          ((contDiff_torusPoint_proj _).differentiable (by simp) y)] at h
      intro u w huw
      refine injective_fderiv_torusPoint_proj (Equiv.refl _) y
        (hΦi (torusPoint (Equiv.refl _) (FlatTorus.proj y)) ?_)
      exact ((DFunLike.congr_fun h u).trans huw).trans (DFunLike.congr_fun h w).symm
    · ext y
      change _ ↔ y ∈ GraphInf.support F E (p.1.2 0) ∧ y.2.1 1 = ((-1 : ℝ) + 1) / 2
      constructor
      · rintro ⟨(q : FlatTorus m), rfl⟩
        refine ⟨⟨_, ⟨FlatTorus.piCircle q, ⟨0, by norm_num⟩, 0, 0, rfl⟩, ?_⟩, ?_⟩
        · exact Prod.ext rfl (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl)
        · change (0 : ℝ) = _
          norm_num
      · rintro ⟨⟨_, ⟨z, t, w, s, rfl⟩, rfl⟩, hc⟩
        have ht : (t : ℝ) = 0 := hc.trans (by norm_num)
        refine ⟨FlatTorus.piCircle.symm z, Prod.ext ?_ (Prod.ext ?_ rfl)⟩
        · change extendZero (m + m) (realCoords fun i =>
            (FlatTorus.piCircle (FlatTorus.piCircle.symm z) i : ℂ)) = _
          rw [Diffeomorph.apply_symm_apply]
        · exact funext (Fin.forall_fin_two.2 ⟨rfl, ht.symm⟩)
  exact ⟨⟨j, hj⟩, fun y hy => between_of_isEmbeddedClosedManifold p hj y hy⟩

end FurtherTheorems.ToriDetect
