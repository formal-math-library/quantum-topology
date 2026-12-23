/-
Frames of the products of a closed surface with the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Split
import Canon.Lemmas.FurtherProofs.SurgeryFrame.OrientedFrame
import Canon.Lemmas.Surface.SpaceImmersion
import Canon.Lemmas.Tangle.Higher.DerivativeApply

/-!
# Frames of products

A closed oriented surface has an immersion in space with a transverse field.  The differentials of
the immersion and of the angle, as a multiple of the field, make the product of the surface with the
circle parallelisable.

## Main result

* `FurtherProofs.InstantonKnot.Marked.IsProductOf.nonempty_orientedFrame`: the frame.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Module HigherTangle

namespace FurtherProofs.InstantonKnot

/-- A twisted product is a product. -/
theorem Marked.IsTwistedProduct.isProductOf {A : Marked} {g : ℕ} (h : A.IsTwistedProduct g) :
    A.IsProductOf g :=
  ⟨h.1, h.2.imp fun _ h => h.1⟩

/-- **The product of a closed surface with the circle** has an oriented frame. -/
theorem Marked.IsProductOf.nonempty_orientedFrame {A : Marked} {g : ℕ} (hA : A.IsProductOf g) :
    Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation) := by
  obtain ⟨hS, act, hact⟩ := hA
  obtain ⟨S, _, _, _, _, _, _, o, F, ⟨e⟩, hF, -⟩ := hact.exists_diffeomorph
    (isConnected_iff_connectedSpace.2 hS.isOfType.connectedSpace)
  obtain ⟨j, N, hj, hN, hi, ht⟩ := (hS.isOfType.of_homeomorph e.symm).exists_immersion_transverse o
  -- the projections
  let π (y : A.Y) : S := (F.symm y).1
  let ζ (y : A.Y) : Circle := (F.symm y).2
  have hπ : ContMDiff (𝓡 3) (𝓡 2) ∞ π := contMDiff_fst.comp F.symm.contMDiff
  have hζ : ContMDiff (𝓡 3) (𝓡 1) ∞ ζ := contMDiff_snd.comp F.symm.contMDiff
  have hs : (fun y => (ζ y : ℂ)) = A.surface := funext fun y => by rw [← hF, F.apply_symm_apply]
  have := finrank_real_complex_fact'
  -- the coframe
  let κ (y : A.Y) : TangentSpace (𝓡 3) y →ₗ[ℝ] ℝ :=
    Complex.imLm ∘ₗ LinearMap.mulRight ℝ (conj (A.surface y)) ∘ₗ (mvfderiv (𝓡 3) A.surface y)
  let L (y : A.Y) : TangentSpace (𝓡 3) y →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mvfderiv (𝓡 3) (j ∘ π) y).toLinearMap + (κ y).smulRight (N (π y))
  have hL (y) : Injective (L y) := by
    refine (injective_iff_map_eq_zero (L y)).2 fun v hv => ?_
    have h1 : mvfderiv (𝓡 3) (j ∘ π) y v = mvfderiv (𝓡 2) j (π y) (mfderiv (𝓡 3) (𝓡 2) π y v) :=
      congrArg (· v) (mfderiv_comp y (hj.mdifferentiable (by simp) _)
        (hπ.mdifferentiable (by simp) _))
    have h2 : mvfderiv (𝓡 3) A.surface y v =
        mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) (ζ y) (mfderiv (𝓡 3) (𝓡 1) ζ y v) := by
      rw [← hs]
      exact congrArg (· v) (mfderiv_comp y
        ((contMDiff_coe_sphere (m := 1)).mdifferentiable (by simp) (ζ y))
        (hζ.mdifferentiable (by simp) _))
    replace hv : mvfderiv (𝓡 3) (j ∘ π) y v + κ y v • N (π y) = 0 := hv
    have h3 : κ y v = 0 := by
      by_contra h
      refine ht (π y) ⟨-(κ y v)⁻¹ • mfderiv (𝓡 3) (𝓡 2) π y v, ?_⟩
      change mvfderiv (𝓡 2) j (π y) _ = _
      rw [map_smul, ← h1, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul, neg_neg,
        inv_smul_smul₀ h]
    rw [h3, zero_smul, add_zero, h1] at hv
    have h4 : mvfderiv (𝓡 3) A.surface y v ∈ (Submodule.span ℝ {A.surface y})ᗮ := by
      rw [h2, ← congrFun hs y]
      exact (range_mvfderiv_subtypeVal (E := ℂ) (n := 1) (ζ y)).le ⟨_, rfl⟩
    have h5 : mvfderiv (𝓡 3) A.surface y v * conj (A.surface y) = 0 :=
      Complex.ext ((Complex.inner _ _).symm.trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h4)) h3
    have h6 : mfderiv (𝓡 3) (𝓡 1) ζ y v = 0 :=
      injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) (ζ y) <|
        (h2.symm.trans ((mul_eq_zero.1 h5).resolve_right ((map_ne_zero _).2
          (ne_zero_of_norm_ne_zero (by simp [A.norm_surface]))))).trans
            (map_zero (mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) (ζ y))).symm
    exact ((F.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).1 <|
      ((congrArg (· v) ((hπ.mdifferentiable (by simp) y).mfderiv_prod
        (hζ.mdifferentiable (by simp) y))).trans
          (congrArg₂ Prod.mk (hi _ (hv.trans (map_zero _).symm)) h6)).trans (map_zero _).symm
  have (y : A.Y) : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨f, hf⟩ := SurgeryFrame.exists_isLocalFrameOn L
    (fun y => ⟨hL y, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 (hL y)⟩)
    (((continuous_mvfderiv_apply (hj.comp hπ)).add <| (Complex.continuous_im.comp <|
      (continuous_mvfderiv_apply A.contMDiff_surface).mul (Complex.continuous_conj.comp
        (A.contMDiff_surface.continuous.comp (FiberBundle.continuous_proj _ _)))).smul
          (hN.comp (hπ.continuous.comp (FiberBundle.continuous_proj _ _)))) :)
  exact SurgeryFrame.nonempty_orientedFrame_of_isLocalFrameOn _ hf

end FurtherProofs.InstantonKnot
