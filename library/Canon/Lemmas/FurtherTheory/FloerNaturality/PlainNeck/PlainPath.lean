/-
The split path of a long neck as a path seen by the map to the split tuples.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaPath
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaSets

/-!
# The split path near the split tuples

With a point of the torus near the cross and the others away from the neck the split path of a long
neck is the product of the path with the complex structure of the torus, and with two points inside
a circle of the neck it is the complex structure.

## Main results

* `FurtherTheory.FloerNaturality.neckBasePath_gluePoint`: the product.
* `FurtherTheory.FloerNaturality.isThetaPath_neckBasePath`: both properties.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ} {c c₀ : BoundaryCoordinates X 1} {r l : ℝ} {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hc : IsShrunkCoordinate c c₀ l) (hχ : ∀ e ∈ crossNbhd 1, χ e = 1)
include hc hχ

/-- **The split path is a product** where one point is in the torus near the cross and the others
are away from the neck. -/
theorem neckBasePath_gluePoint {s : ℝ} {x : SymmetricProductSpace X d}
    (hJ : Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x)
    (hx : ∀ a ∈ points x, a ∈ (c₀.coord 0).source → 4 * l ≤ ‖c₀.coord 0 a‖) {e : AngleTorus}
    (he : e ∈ crossNbhd 1) (v : Fin d → ℂ) (b : ℂ) :
    neckBasePath c χ J s (gluePoint (oldMap c) (x, newMap c e))
        (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (fun p : SymmetricProductSpace X d × AngleTorus =>
            gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e) ((v, b) : (Fin d → ℂ) × ℂ)) =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (fun p : SymmetricProductSpace X d × AngleTorus =>
          gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e)
        ((J s x v, Complex.I * b) : (Fin d → ℂ) × ℂ) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  have hns : e ∉ (torusCoordinates.coord 0).source := fun hs =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) hs he
  have hes : e ∈ (newMap c).source := (mem_newMap_source_crossNbhd hc.target he).1
  have hxe : (x, newMap c e) ∈ (splitChart (d := d) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c)).source := (mem_splitChart_source _ _ _).2
    ⟨fun a ha => mem_oldPiece_source c hc.target fun hac =>
      have h := (hc.mem_source a).1 hac
      h.2.not_ge (hx a ha h.1),
      e, ⟨hes, notMem_disc torusCoordinates_target (by norm_num) hns⟩, rfl⟩
  have hnew : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) e (planeDeriv (newMap c) e) :=
    (((contMDiffOn_real (contMDiffOn_newMap c).1).mdifferentiableOn (by simp)).mdifferentiableAt
      ((newMap c).open_source.mem_nhds hes)).hasMFDerivAt
  have hP : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (fun p : SymmetricProductSpace X d × AngleTorus => (p.1, newMap c p.2)) (x, e)
      ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ).prod
        ((planeDeriv (newMap c) e).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ))) :=
    (hasMFDerivAt_fst (x, e)).prodMk (hnew.comp (x, e) (hasMFDerivAt_snd (x, e)))
  have hD := ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp (x, e)
    (((contMDiffOn_splitChart (d := d) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) hf hf').mdifferentiableOn (by simp)).mdifferentiableAt
        ((splitChart _ _ _).open_source.mem_nhds hxe)).hasMFDerivAt hP).mfderiv
  refine Eq.trans (congrArg _ (hD (v, b))) (Eq.trans ?_ (hD (J s x v, Complex.I * b)).symm)
  refine (splitPath_apply (χ := torusFunction c χ) (J := J) (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hf hf' s hxe v (planeDeriv (newMap c) e b)).trans ?_
  rw [torusFunction, if_pos ((newMap c).map_source hes), (newMap c).left_inv hes, hχ e he, hJ,
    ← show planeDeriv (newMap c) e (Complex.I * b) = Complex.I * planeDeriv (newMap c) e b from
      mfderiv_mul_I (newMap c) (contMDiffOn_newMap c).1 hes b]
  rfl

/-- **The split path seen by the map to the split tuples**, with no crossing tuple. -/
theorem isThetaPath_neckBasePath {β : ℂ → ℝ} (hlr : 2 * l ≤ r) (hl : 4 * l ≤ 1)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x)
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X d,
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin d → ℂ, J s x v = Complex.I • v) :
    IsThetaPath c c₀ r l β ∅ J (neckBasePath c χ J) where
  eq_I := hJI
  eq_prod s hs x hx _ he v b := neckBasePath_gluePoint hc hχ (hJ s hs x)
    (fun a ha ha₀ => by linarith [hx a ha ha₀]) he v b
  eq_I_of_two s hs _ h2 _ v := neckBasePath_eq_I_of_two hJI hc hs hl h2.ge v
  eq_zone _ _ _ _ _ _ h := h.elim

end FurtherTheory.FloerNaturality

end
