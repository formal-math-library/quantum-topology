/-
Dual lines which agree along the collars of an excision.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CollarLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.LineSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Excision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DirectedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineHomotopy

/-!
# Common lines

Two manifolds are cut along copies of one surface and glued crosswise.  Their curves cross the
collars along the same lines and in the same directions.  So they have dual lines which are constant
along the collars and agree there, and give a dual line of the curve in the new manifold.

## Main results

* `FurtherProofs.InstantonKnot.HasDirection.exists_isLineOf`: a dual line that turns in the right
  direction.
* `FurtherProofs.InstantonKnot.Excision.exists_isLineOf`: the common lines.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Filter Topology

namespace FurtherProofs.InstantonKnot

section Collar

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] {u : S × ℝ → Y} {θ : Y → ℂ}

/-- The dual map does not decrease along the lines of the collar. -/
theorem IsDual.im_mfderiv_nonneg (hd : IsDual θ u) {s : S}
    (h : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (θ ∘ u) (s, 0)) :
    0 ≤ (show ℂ from mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (θ ∘ u) (s, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)).im := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => θ (u (s, t))) 0 :=
    h.comp (0 : ℝ) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
  have h3 := mfderiv_prod_eq_add_apply (v := ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) h
  have h0 : θ (u (s, 0)) = 1 := (hd.eq_one_iff _).2 ⟨s, rfl⟩
  have h4 : 0 ≤ (deriv (fun t : ℝ => θ (u (s, t))) 0).im := by
    refine ge_of_tendsto h2.tendsto_slope_zero_right ?_
    filter_upwards [hd.im_pos s, self_mem_nhdsWithin] with t ht (h0' : 0 < t)
    simp only [zero_add, comp_apply, Complex.imCLM_apply, h0, Complex.one_im, sub_zero, smul_eq_mul]
    positivity
  refine h4.trans_eq (congrArg Complex.im (Eq.trans ?_ h3.symm))
  refine Eq.trans ?_ (congrArg (· + _) (map_zero _)).symm
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact (zero_add _).symm

/-- A closed curve which is straight in a collar has a dual line which turns in the direction that
the orientation and the direction of the curve give. -/
theorem HasDirection.exists_isLineOf [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    {w : Set Y} {ε : Y → ℝ} {F : Set S} (h : HasDirection w θ ε)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hd : IsDual θ u)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hw : u ⁻¹' w = F ×ˢ univ) :
    ∃ L, IsLineOf (𝓡 3) w L ∧ ∀ s ∈ F, ∃ (A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a : ℝ),
      CarriesOrientation (E' := EuclideanSpace ℝ (Fin 3)) Manifold3.stdOrientationRealComplex
        (o.toFun (u (s, 0))) A ∧ A (1, 0) = mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) u (s, 0)
          ((0, a) : EuclideanSpace ℝ (Fin 2) × ℝ) ∧ 0 < ε (u (s, 0)) * a ∧
        ∀ p, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => L y 0 1) (u (s, 0)) (A p) = p.2 := by
  obtain ⟨n, c, hc, hdir⟩ := h
  obtain ⟨L, hL, hA⟩ := hc.exists_isLineOf o
  refine ⟨L, hL, fun s hs => ?_⟩
  have hmem (t : ℝ) : u (s, t) ∈ w := by
    rw [← mem_preimage, hw]
    exact ⟨hs, trivial⟩
  have h0 : θ (u (s, 0)) = 1 := (hd.eq_one_iff _).2 ⟨s, rfl⟩
  obtain ⟨k, z, hz⟩ : ∃ k z, c k z = u (s, 0) := by
    have h1 := hmem 0
    rw [hc.eq_iUnion] at h1
    exact mem_iUnion.1 h1
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨A, h1, h2, h3⟩ := hA k t
  have h4 : 0 < ε (c k (Circle.exp t)) * Manifold.angularForm (𝓡 3) θ (c k (Circle.exp t))
      fun _ => A (1, 0) := by
    rw [h2]
    exact hdir k t ((congrArg θ hz).trans h0)
  rw [hz] at h1 h3 h4
  obtain ⟨⟨v, a⟩, hv⟩ := ((hu (s, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective
    (A (1, 0))
  have hv' : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) u (s, 0)
      ((v, a) : EuclideanSpace ℝ (Fin 2) × ℝ) = A (1, 0) := hv
  have h5 : v = 0 := by
    let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun s => L (u (s, 0)) 0 1) s).toLinearMap
    have hD : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).2 ((hL.slice hu hw 0).surjective_mfderiv s hs)
    refine hD (Eq.trans ?_ D.map_zero.symm)
    exact (hL.mfderiv_apply_collar hu hmem 0 ((v, a) : EuclideanSpace ℝ (Fin 2) × ℝ)).symm.trans
      ((congrArg _ hv').trans (h3 (1, 0)))
  subst h5
  refine ⟨A, a, h1, hv'.symm, ?_, h3⟩
  have h6 := (hθ.comp hu.contMDiff).mdifferentiableAt (x := (s, 0)) (by simp)
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℂ :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (θ ∘ u) (s, 0)
  have h7 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (s, 0)) (A (1, 0)) = a • D (0, 1) := by
    rw [← map_smul, ← hv']
    refine (mfderiv_comp_apply (s, (0 : ℝ)) (hθ.mdifferentiableAt (by simp))
      (hu.contMDiff.mdifferentiableAt (by simp)) _).symm.trans (congrArg D ?_)
    simp
  have h8 : Manifold.angularForm (𝓡 3) θ (u (s, 0)) (fun _ => A (1, 0)) =
      (2 * Real.pi)⁻¹ * (a * (D (0, 1)).im) := by
    change (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (u (s, 0))) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (s, 0)) (A (1, 0)))).im = _
    rw [h0, map_one, one_mul]
    exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * z.im) h7 |>.trans (by simp)
  have h9 : 0 ≤ (D (0, 1)).im := hd.im_mfderiv_nonneg h6
  rw [h8] at h4
  have h10 : 0 < (D (0, 1)).im := h9.lt_of_ne fun h => by
    rw [← h] at h4
    simp at h4
  have h11 : 0 < (2 * Real.pi)⁻¹ * (D (0, 1)).im := by positivity
  refine pos_of_mul_pos_left (b := (2 * Real.pi)⁻¹ * (D (0, 1)).im) ?_ h11.le
  linarith

end Collar

namespace Excision

variable {A P B : Marked} (E : Excision A P B)

/-- The surface is a closed submanifold. -/
theorem isClosedEmbedding_left : IsClosedEmbedding fun s : E.S => E.left (s, 0) := by
  refine ⟨E.isCrossGluing.isOpenEmbedding_left.isEmbedding.comp
    (isEmbedding_prodMkLeft (0 : ℝ)), ?_⟩
  rw [show range (fun s : E.S => E.left (s, 0)) = {y | E.dualLeft y = 1} from
    ext fun y => (E.isDual_left.eq_one_iff y).symm]
  exact isClosed_eq E.isDual_left.continuous continuous_const

/-- **Common lines**: the two curves have dual lines which are constant along the collars and agree
there. -/
theorem exists_isLineOf (c : ℝ) :
    ∃ (L : A.Y → Matrix (Fin 2) (Fin 2) ℂ) (L' : P.Y → Matrix (Fin 2) (Fin 2) ℂ)
      (p : E.S → Matrix (Fin 2) (Fin 2) ℂ), IsLineOf (𝓡 3) A.curve L ∧ IsLineOf (𝓡 3) P.curve L' ∧
        ∀ s x, |x| ≤ c → L (E.left (s, x)) = p s ∧ L' (E.right (s, x)) = p s := by
  have := E.isClosedEmbedding_left.compactSpace
  have := E.isClosedEmbedding_left.isEmbedding.t2Space
  have hl := E.isCrossGluing.isLocalDiffeomorph_left
  have hr := E.isCrossGluing.isLocalDiffeomorph_right
  obtain ⟨F, hF, hF'⟩ := E.exists_preimage_eq_prod
  have hfin : F.Finite := by
    refine ((finite_of_ncard_ne_zero E.isOddSurface_left.odd_ncard.pos.ne').preimage
      E.isClosedEmbedding_left.injective.injOn).subset fun s hs => ⟨?_, ?_⟩
    · rw [← mem_preimage, hF]
      exact ⟨hs, trivial⟩
    · exact (E.isDual_left.eq_one_iff _).2 ⟨s, rfl⟩
  obtain ⟨ε, ε', hε, hε', he⟩ := E.exists_hasDirection
  obtain ⟨oS, hO⟩ := E.exists_isCrossing
  obtain ⟨L, hL, hA⟩ := hε.exists_isLineOf A.orientation E.isOddSurface_left.contMDiff
    E.isDual_left hl hF
  obtain ⟨L', hL', hA'⟩ := hε'.exists_isLineOf P.orientation E.isOddSurface_right.contMDiff
    E.isDual_right hr hF'
  obtain ⟨G, hG, h0, h1⟩ := Official.exists_isLineOf_prod hfin (hL.slice hl hF 0)
    (hL'.slice hr hF' 0) fun s hs => by
      obtain ⟨A₀, a₀, h1, h2, h3, h4⟩ := hA s hs
      obtain ⟨A₁, a₁, h5, h6, h7, h8⟩ := hA' s hs
      have h9 : 0 < a₀ * a₁ := by
        have h := mul_pos h3 h7
        rw [← he, mul_mul_mul_comm] at h
        exact pos_of_mul_pos_right h (mul_self_nonneg _)
      obtain ⟨v, v', hv⟩ := exists_im_mul_im_pos h1 h5
        ((Orientation.preservesAt_inl_comp_iff _ _ _ _ _).1 (hO.preserves_inl (s, 0)))
        ((Orientation.preservesAt_inr_comp_iff _ _ _ _ _).1 (hO.preserves_inr (s, 0)))
        h2 h6 h9 h4 h8
        (hL.mfderiv_apply_collar hl (fun t => by rw [← mem_preimage, hF]; exact ⟨hs, trivial⟩) 0)
        (hL'.mfderiv_apply_collar hr (fun t => by rw [← mem_preimage, hF']; exact ⟨hs, trivial⟩) 0)
      exact ⟨_, _, v, v',
        (((hL.slice hl hF 0).contMDiff 0 1).mdifferentiableAt (by simp)).hasMFDerivAt,
        (((hL'.slice hr hF' 0).contMDiff 0 1).mdifferentiableAt (by simp)).hasMFDerivAt, hv⟩
  obtain ⟨L₁, hL₁, h2, -⟩ :=
    hL.exists_constant_along hl E.isCrossGluing.isOpenEmbedding_left.injective hF
    (abs_nonneg c)
  have hi : Injective E.right := fun p q h => by
    have h1 := E.isCrossGluing.isReglued.isOpenEmbedding_source.injective
      (a₁ := (.inr p.1, p.2)) (a₂ := (.inr q.1, q.2)) (congrArg Sum.inr h)
    exact Prod.ext (Sum.inr_injective (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  obtain ⟨L₂, hL₂, h3, -⟩ := hL'.exists_homotopic_along hr hi hF'
    (abs_nonneg c) hG.contMDiff
    (hG.slice (u := id) (Diffeomorph.refl _ _ _).isLocalDiffeomorph rfl) h0 h1
  exact ⟨L₁, L₂, fun s => L (E.left (s, 0)), hL₁, hL₂, fun s x hx =>
    ⟨h2 s x (hx.trans (le_abs_self c)), h3 s x (hx.trans (le_abs_self c))⟩⟩

end Excision

end FurtherProofs.InstantonKnot
