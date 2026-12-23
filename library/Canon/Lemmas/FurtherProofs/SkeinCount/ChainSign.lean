/-
How complex lines through ℝ³ meet a four-chain.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.FurtherProofs.SkeinCount.LineSign

/-!
# The sign of a four-chain at its boundary

## Main result

* `SkeinCount.FourChain.intersectionSign_complexLine`: complex lines meet every four-chain of `ℝ³`
  with opposite signs at the two copies of `ℝ³` in its boundary.
-/

noncomputable section

open Module SkeinsOnBranes
open scoped Manifold ContDiff

namespace SkeinCount

/-- The sign at a point of the boundary where the chain leaves `ℝ³` in the direction `-iu`. -/
theorem FourChain.intersectionSign_of_side
    {v : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x}
    (C : FourChain Flat.complexStructure Flat.real (.euclidean 3) v)
    {s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hs : HasMFDerivAt (𝓡 3) (𝓡 3) s x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))
    (hi : ∀ y, Sum.elim id id (s y) = y)
    (ho : ((Manifold.Orientation.euclidean 3).sum (.euclidean 3)).toFun (s x) =
      (Manifold.Orientation.euclidean 3).toFun x)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (h : Sum.elim (-turnedField Flat.complexStructure Flat.real v)
      (turnedField Flat.complexStructure Flat.real v) (s x) = Complex.I • Flat.real u)
    (A : Fin 3 → ℂ) :
    Manifold.intersectionSign (.euclidean 2) C.orientation
      (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) C.toFun 0
        (C.edge (s x)) =
      -SignType.sign (Matrix.of ![fun k => (A k).re, fun k => (A k).im, u]).det := by
  obtain ⟨hj, -, -, -, hd, hb⟩ := C.isFourChain.isBoundary
  obtain ⟨ν, hν, hf⟩ := C.isFourChain.exists_ray (s x)
  have ht : ∀ b : EuclideanSpace ℝ (Fin 3), (show Fin 3 → ℂ from
      mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) C.toFun (C.edge (s x))
        (mfderiv (𝓡 3) (𝓡∂ 4) C.edge (s x) b)) = Flat.real b := fun b => by
    have h1 := ((C.isFourChain.contMDiff.mdifferentiable (by norm_num) _).hasMFDerivAt.comp x
      ((hj.mdifferentiable one_ne_zero _).hasMFDerivAt.comp x hs)).mfderiv
    have h2 : C.toFun ∘ C.edge ∘ s = Flat.real :=
      funext fun y => (C.isFourChain.apply_edge _).trans (congrArg Flat.real (hi y))
    rw [h2] at h1
    exact (DFunLike.congr_fun h1 b).symm.trans (mfderiv_real x b)
  set c : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) := fun k =>
    (Fin.cons ν fun i => mfderiv (𝓡 3) (𝓡∂ 4) C.edge (s x) (EuclideanSpace.single i 1) :
      Fin 4 → EuclideanSpace ℝ (Fin 4)) (k.cast finrank_euclideanSpace_fin) with hc
  have hc' : ∀ i : Fin 4, (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) C.toFun
      (C.edge (s x)) (c (i.cast finrank_euclideanSpace_fin.symm))) =
        (Fin.cons (Complex.I • Flat.real u) fun k => Flat.real (EuclideanSpace.single k 1) :
          Fin 4 → Fin 3 → ℂ) i := Fin.cases (hf.trans h) fun _ => ht _
  have hl' : LinearIndependent ℝ (Fin.cons (Complex.I • Flat.real u)
      fun k => Flat.real (EuclideanSpace.single k 1) : Fin 4 → Fin 3 → ℂ) := by
    have h1 : Flat.real.toLinearMap ∘ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis =
        fun k => Flat.real (EuclideanSpace.single k 1) := funext fun k => by simp
    have h2 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map'
      Flat.real.toLinearMap (LinearMap.ker_eq_bot.2 Flat.real_injective)
    refine linearIndependent_finCons.2 ⟨h1 ▸ h2, fun hm => hu ?_⟩
    obtain ⟨y, hy⟩ := (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ⟨_, rfl⟩) :
      Submodule.span ℝ (Set.range fun k : Fin 3 => Flat.real (EuclideanSpace.single k 1)) ≤
        LinearMap.range Flat.real.toLinearMap) hm
    ext k
    simpa [Flat.real_apply, eq_comm] using congrArg Complex.im (congrFun hy k)
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (Fin 3 → ℂ) :=
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) C.toFun (C.edge (s x))).toLinearMap
  have hl : LinearIndependent ℝ c := by
    have h1 : L ∘ c ∘ finCongr finrank_euclideanSpace_fin.symm = Fin.cons (Complex.I • Flat.real u)
        fun k => Flat.real (EuclideanSpace.single k 1) := funext hc'
    exact (linearIndependent_equiv (finCongr finrank_euclideanSpace_fin.symm)).1
      (LinearIndependent.of_comp L (h1 ▸ hl'))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :=
    ⟨(0 : Fin 4).cast finrank_euclideanSpace_fin.symm⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hl (Fintype.card_fin _)
  have hB : ∀ k, B k = c k := fun k => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
  refine intersectionSign_of_frame (c := B)
    ((C.isFourChain.apply_edge _).trans (congrArg Flat.real (hi x)))
    ((hb (s x) (stdBasis 3) B ?_ fun k => ?_).1 ?_) (fun i => ?_) A
  · exact (congrArg (Manifold.IsOutwardPointing (𝓡∂ 4) (C.edge (s x))) (hB _)).mpr hν
  · refine (hB _).trans ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, k = i.cast finrank_euclideanSpace_fin.symm :=
      ⟨k.cast finrank_euclideanSpace_fin, rfl⟩
    have h1 : stdBasis 3 (i.cast finrank_euclideanSpace_fin.symm) = EuclideanSpace.single i 1 := by
      simp
    exact congrArg (mfderiv (𝓡 3) (𝓡∂ 4) C.edge (s x)) h1.symm
  · exact (Manifold.orientation_basisFun_reindex 3 x).trans ho.symm
  · rw [hB]
    exact hc' i

/-- **A complex line through `ℝ³` meets a four-chain with opposite signs** at the two copies of
`ℝ³` in its boundary. -/
theorem FourChain.intersectionSign_complexLine
    {v : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x}
    (C : FourChain Flat.complexStructure Flat.real (.euclidean 3) v) {x : EuclideanSpace ℝ (Fin 3)}
    (hv : v x ≠ 0) (A : Fin 3 → ℂ) :
    Manifold.intersectionSign (.euclidean 2) C.orientation
      (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) C.toFun 0
        (C.edge (.inl x)) =
      SignType.sign (Matrix.of ![fun k => (A k).re, fun k => (A k).im,
        (show EuclideanSpace ℝ (Fin 3) from v x)]).det ∧
    Manifold.intersectionSign (.euclidean 2) C.orientation
      (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) C.toFun 0
        (C.edge (.inr x)) =
      -SignType.sign (Matrix.of ![fun k => (A k).re, fun k => (A k).im,
        (show EuclideanSpace ℝ (Fin 3) from v x)]).det := by
  have hf : turnedField Flat.complexStructure Flat.real v x = Complex.I • Flat.real (v x) :=
    congrArg Flat.mulI (mfderiv_real x (v x))
  refine ⟨?_, C.intersectionSign_of_side (hasMFDerivAt_inr (p := .inr x)) (fun _ => rfl) rfl hv hf
    A⟩
  refine (C.intersectionSign_of_side (hasMFDerivAt_inl (p := .inl x)) (fun _ => rfl) rfl
    (neg_ne_zero.2 hv) ((congrArg Neg.neg hf).trans ?_) A).trans ?_
  · exact (smul_neg _ _).symm.trans (congrArg (Complex.I • ·) (map_neg Flat.real _).symm)
  · have key : ∀ u : EuclideanSpace ℝ (Fin 3),
        -(Matrix.of ![fun k => (A k).re, fun k => (A k).im, -u]).det =
          (Matrix.of ![fun k => (A k).re, fun k => (A k).im, u]).det := fun u => by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp
      ring
    rw [← SignType.coe_neg, ← Left.sign_neg]
    exact congrArg (fun t => ((SignType.sign t : SignType) : ℤ)) (key (v x))

end SkeinCount

end
