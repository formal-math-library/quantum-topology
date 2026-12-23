/-
Complex lines over the product of a surface with the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Tubes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CurveLine

/-!
# Lines over the product of a surface with the circle

A curve in a three-manifold is the zero set of a bundle of lines in the plane.  If it is made of
lines in a collar of a surface, then the lines over the surface give lines over the product of the
surface with the circle, which belong to the circles over the points of the curve.

## Main result

* `FurtherProofs.InstantonKnot.IsLineOf.exists_product`
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S Y Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o : Manifold.Orientation (𝓡 2) S} {oZ : Manifold.Orientation (𝓡 3) Z}
  {u : S × ℝ → Y} {q : S × ℝ → Z} {F : Set S} {w : Set Y} {P : Y → Matrix (Fin 2) (Fin 2) ℂ}

/-- **Lines over the product of a surface with the circle.**  They are those over the surface. -/
theorem IsLineOf.exists_product (hP : IsLineOf (𝓡 3) w P)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (hF : u ⁻¹' w = F ×ˢ univ)
    (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) oZ q) :
    ∃ Q : Z → Matrix (Fin 2) (Fin 2) ℂ, IsLineOf (𝓡 3) (q '' (F ×ˢ univ)) Q ∧
      ∀ s t, Q (q (s, t)) = P (u (s, 0)) := by
  obtain ⟨e, he⟩ := Join.exists_homeomorph_prod_circle hq
  have h0 (p : S × ℝ) : (e (q p)).1 = p.1 := congrArg Prod.fst (he p.1 p.2)
  have hw (p : S × ℝ) : u p ∈ w ↔ p.1 ∈ F := by
    have h : p ∈ u ⁻¹' w ↔ p ∈ F ×ˢ (univ : Set ℝ) := by rw [hF]
    simpa using h
  have hι : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ fun p : S × ℝ => (p.1, (0 : ℝ)) :=
    contMDiff_fst.prodMk contMDiff_const
  have hsm (a b : Fin 2) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun z => P (u ((e z).1, 0)) a b := fun z => by
    obtain ⟨p, rfl⟩ := hq.surjective z
    have h1 := hq.isLocalDiffeomorph p
    refine (ContMDiffAt.comp (q p) (g := fun p => P (u (p.1, 0)) a b)
      (((hP.contMDiff a b).comp (hu.contMDiff.comp hι)) _)
        h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse_eventuallyEq_right] with z hz
    have h2 : q (h1.localInverse z) = z := hz
    rw [Function.comp_apply, ← h0, h2]
  refine ⟨fun z => P (u ((e z).1, 0)), ⟨⟨hsm, fun z => hP.exists_projectsOnto _⟩, fun z => ?_, ?_⟩,
    fun s t => congrArg (fun s => P (u (s, 0))) (h0 (s, t))⟩
  · obtain ⟨p, rfl⟩ := hq.surjective z
    rw [h0, hP.eq_zero_iff, hw]
    refine ⟨fun h => ⟨p, ⟨h, trivial⟩, rfl⟩, fun ⟨p', hp', h⟩ => ?_⟩
    rw [← h0 p, ← h, h0]
    exact hp'.1
  · rintro _ ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ fun p => P (u p) 0 1 :=
      (hP.contMDiff 0 1).comp hu.contMDiff
    have h1 := (hf (s, 0)).mdifferentiableAt (by simp)
    have h2 : Surjective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (fun p => P (u p) 0 1) (s, 0)) := by
      have h3 := mfderiv_comp (s, (0 : ℝ)) ((hP.contMDiff 0 1).mdifferentiableAt (by simp))
        (hu.contMDiff.mdifferentiableAt (x := (s, 0)) (by simp))
      exact Eq.subst (motive := fun L => Surjective (L : _ → _)) (congrArg _ h3.symm)
        ((hP.surjective_mfderiv _ ((hw (s, 0)).2 hs)).comp
          ((hu (s, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective)
    have h3 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (fun p : S × ℝ => (p.1, (0 : ℝ)))
        (s, t) ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod 0) :=
      (hasMFDerivAt_fst (s, t)).prodMk (hasMFDerivAt_const (0 : ℝ) (s, t))
    have h4 : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun r : ℝ => (s, r))
        0 ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (.id ℝ ℝ)) :=
      (hasMFDerivAt_const s (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    intro c
    obtain ⟨v, hv⟩ := h2 c
    have h5 := hasMFDerivAt_unique (h1.hasMFDerivAt.comp (0 : ℝ) h4)
      ((hasMFDerivAt_const (0 : ℂ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun r =>
        (hP.apply_eq ((hw (s, r)).2 hs)).1))
    have h6 := hasMFDerivAt_unique (HasMFDerivAt.comp (s, t) (g := fun p => P (u p) 0 1)
      h1.hasMFDerivAt h3) ((((hsm 0 1).mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t)
        (hq.mdifferentiableAt (s, t)).hasMFDerivAt).congr_of_eventuallyEq (.of_forall fun p =>
          congrArg (fun s => P (u (s, 0)) 0 1) (h0 p).symm))
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℂ :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (fun p => P (u p) 0 1) (s, 0)
    let v' : EuclideanSpace ℝ (Fin 2) × ℝ := v
    refine ⟨_, (DFunLike.congr_fun h6 v).symm.trans (Eq.trans ?_ hv)⟩
    have h7 : D (0, v'.2) = 0 := DFunLike.congr_fun h5 v'.2
    show D (v'.1, 0) = D v'
    rw [← add_zero (D (v'.1, 0)), ← h7, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl

end FurtherProofs.InstantonKnot
