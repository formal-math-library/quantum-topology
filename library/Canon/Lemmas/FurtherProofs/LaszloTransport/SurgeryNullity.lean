/-
The kernel of the linking matrix of a surgery depends on the result of the surgery only.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.SurgeryMapClosed
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# The nullity of the linking matrix

The real characters of the fundamental group of the result of a surgery on a framed link are the
vectors in the kernel of the linking matrix.  So the nullity of this matrix, and with it the
parity of the signature plus the number of components, depends on the result only.

## Main results

* `Manifold3.IsSurgeryMap.nonempty_linearEquiv_ker`: characters and the kernel.
* `Manifold3.IsSurgeryMap.even_signature_add`: the parity.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology FundamentalGroup

noncomputable section

universe u

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inertia of a symmetric matrix adds up to its rank. -/
theorem IsHermitian.posInertia_add_negInertia {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.posInertia + B.negInertia = B.rank := by
  classical
  rw [posInertia_eq_card_of_isHermitian hB, negInertia_eq_card_of_isHermitian hB,
    hB.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Fintype.card_subtype,
    Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  · exact Finset.disjoint_filter.2 fun i _ h h' => lt_asymm h h'

end Matrix

namespace Manifold3

section Euclidean

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **Characters and the kernel of the linking matrix.** -/
theorem IsSurgeryMap.nonempty_linearEquiv_ker
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) (x : M) :
    Nonempty ((Additive (FundamentalGroup M x) →+ ℝ) ≃ₗ[ℝ]
      LinearMap.ker ((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).mulVecLin) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.complement)
  have := hφ.1
  have hM : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨-, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hφ
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  choose ℓ hℓ hℓ' using fun i => T.exists_meridianCurve i
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let p : Path (f y₀) x := PathConnectedSpace.somePath _ _
  let g₀ : Fin n → FundamentalGroup M (f y₀) := fun i => FundamentalGroup.map f y₀
    (fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))))
  let g : Fin n → FundamentalGroup M x := fun i => fundamentalGroupMulEquivOfPath p (g₀ i)
  have hrep : ∀ i, RepresentsLoop (g i) (f.comp (ℓ i)) := fun i =>
    (representsLoop_mulEquivOfPath_iff p).2 (((representsLoop_mulEquivOfPath_iff (P i)).2
      (representsLoop_fromPath _ (ℓ i) (hℓ' i))).map f)
  have hmu : ∀ (i : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (T i (0, (z : ℂ)))) →
      μ = f.comp (ℓ i) := fun i μ hμ =>
    ContinuousMap.ext fun z => (hμ z).trans (congrArg φ (hℓ i z)).symm
  -- the values on the meridians
  let E : (Additive (FundamentalGroup M x) →+ ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun χ i => χ (Additive.ofMul (g i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective E := by
    refine (injective_iff_map_eq_zero E).2 fun χ hχ => ?_
    let ψ : FundamentalGroup M x →* Multiplicative ℝ := AddMonoidHom.toMultiplicativeRight χ
    suffices hψ : ψ = 1 from AddMonoidHom.ext fun a => DFunLike.congr_fun hψ a.toMul
    refine MonoidHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective a
    obtain ⟨y, rfl⟩ := SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue y₀ b
    exact T.eq_one_of_forall_torusLoop
      ((ψ.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom).comp (FundamentalGroup.map f y₀)) P
      (fun i => congrFun hχ i) y
  have hrange : LinearMap.range E = LinearMap.ker ((L.linkingMatrix fun i =>
      (T.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).mulVecLin := by
    ext β
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨χ, rfl⟩
      let c : singularCohomologyB ℤ M ℝ 1 := (singularCohomologyOneEquivHom ℤ M ℝ x).symm χ
      refine funext fun j => ?_
      refine Eq.trans ?_ (hφ.sum_linkingMatrix_zsmul_eq_zero c (E χ) (fun i μ hμ => ?_) j)
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          zsmul_eq_mul]
      · rw [hmu i μ hμ, evalLoop_circleLoop_eq_of_representsLoop c (hrep i)]
        exact congrArg (fun a => a (Additive.ofMul (g i)))
          ((singularCohomologyOneEquivHom ℤ M ℝ x).apply_symm_apply χ)
    · intro hβ
      obtain ⟨c, hc⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero β fun j => by
        refine Eq.trans ?_ (congrFun hβ j)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          zsmul_eq_mul]
      refine ⟨singularCohomologyOneEquivHom ℤ M ℝ x c, funext fun i => ?_⟩
      exact (evalLoop_circleLoop_eq_of_representsLoop c (hrep i)).symm.trans
        (hc i (f.comp (ℓ i)) fun z => congrArg φ (hℓ i z))
  exact ⟨(LinearEquiv.ofInjective E hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

end Euclidean

section HalfSpace

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The parity of the signature** of the linking matrix plus the number of components is that
of the first Betti number of the result, given by the real characters of its fundamental group. -/
theorem IsSurgeryMap.even_signature_add
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) (x : M) :
    Even (((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature + (n : ℤ) +
      (Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ) : ℤ)) := by
  have : BoundarylessManifold (𝓡∂ 3) M := ⟨fun y => hφ.isInteriorPoint y⟩
  let ψ := Manifold.OverEuclidean.diffeomorph 3 M ∞
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    o ψ
  obtain ⟨e⟩ := (hφ.comp_diffeomorph ψ ho').nonempty_linearEquiv_ker (ψ x)
  let m : FundamentalGroup M x ≃* FundamentalGroup (Manifold.OverEuclidean 3 M) (ψ x) :=
    MulEquiv.ofBijective _ (map_homeomorph_bijective ψ.toHomeomorph x)
  let c : (Additive (FundamentalGroup M x) →+ ℝ) ≃ₗ[ℝ]
      (Additive (FundamentalGroup (Manifold.OverEuclidean 3 M) (ψ x)) →+ ℝ) :=
    { toFun := fun f => f.comp (MulEquiv.toAdditive m.symm).toAddMonoidHom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => f.comp (MulEquiv.toAdditive m).toAddMonoidHom
      left_inv := fun f => AddMonoidHom.ext fun a => congrArg f (m.symm_apply_apply a.toMul)
      right_inv := fun f => AddMonoidHom.ext fun a => congrArg f (m.apply_symm_apply a.toMul) }
  set B := (L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [B, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.linkingMatrix_isSymm _).apply i j)
  have h1 := hB.posInertia_add_negInertia
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, ← (c.trans e).finrank_eq] at h2
  refine ⟨B.posInertia + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ), ?_⟩
  have h3 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := rfl
  simp only [Matrix.signature]
  omega

end HalfSpace

end Manifold3

end
