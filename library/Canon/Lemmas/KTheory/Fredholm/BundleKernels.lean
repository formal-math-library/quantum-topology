import Canon.Lemmas.KTheory.Fredholm.KernelBundles
import Canon.Lemmas.KTheory.Fredholm.KernelFields

/-!
# Bundles as kernels

Over a compact Hausdorff space with trivial involution every Real vector bundle is the bundle of the
kernels of a family of surjective Fredholm operators of `ℓ²`.

## Main results

* `KTheory.exists_std_embedding`: a Real bundle in coordinates with standard conjugation.
* `KTheory.exists_kernelFrame_isomorphic`: the family of operators.
-/

open Bundle FreeFermion Matrix Topology
open ContinuousLinearMap (IsFredholm)
open FurtherTheory.KPair

noncomputable section

namespace KTheory

variable {X : RealSpace} [CompactSpace X.carrier] [T2Space X.carrier]

/-- A Real bundle embeds into a trivial bundle with standard conjugation. -/
theorem exists_std_embedding (ξ : RealBundle X) : ∃ (N : ℕ)
    (e : Embedding ξ.bundle (Fin N ⊕ Fin N)), e.IsEquivariant (τ := RealPhases.act X)
      (stdRep (Fin N ⊕ Fin N)) (RealPhases.bundleAct ξ) := by
  obtain ⟨N, ⟨e₀⟩⟩ := exists_embedding ξ.bundle
  let e := RealPhases.realEmbedding ξ e₀
  refine ⟨N, ⟨fun x => (swapBasis (Fin N)).mulVecLin ∘ₗ e.map x, fun x v w h => e.inj x ?_,
    continuous_const.matrix_mulVec e.continuous⟩, fun i x v => ?_⟩
  · have h' := congrArg (swapBasisInv (Fin N) *ᵥ ·) h
    simpa [mulVec_mulVec, mul_eq_one_comm.1 (swapBasis_mul_inv (n := Fin N))] using h'
  · refine (congrArg (swapBasis (Fin N) *ᵥ ·)
      (RealPhases.isEquivariant_realEmbedding ξ e₀ i x v)).trans ?_
    show swapBasis (Fin N) *ᵥ (fromBlocks 0 1 1 0 *ᵥ cjVec true (e.map x v)) =
      (1 : Matrix _ _ ℂ) *ᵥ cjVec true (swapBasis (Fin N) *ᵥ e.map x v)
    rw [mulVec_mulVec, ← stdRep_swapBasis.1, ← mulVec_mulVec, cj_mulVec]

/-- **Every Real bundle is the bundle of the kernels of a family of surjective Fredholm
operators.** -/
theorem exists_kernelFrame_isomorphic (hX : ∀ x, X.conj x = x) (ξ : RealBundle X) :
    ∃ (B R : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)) (n : Type) (_ : Fintype n)
      (_ : DecidableEq n) (F : KernelFrame B n), B * R = 1 ∧ (∀ x, IsFredholm (B x)) ∧
        ξ.Isomorphic (F.bundle hX) := by
  obtain ⟨N, e, he⟩ := exists_std_embedding ξ
  have hP := Embedding.projField (RealPhases.bundleAct_surjective ξ) he
  -- the projections are real
  let p : C(X.carrier, Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
    ⟨fun x => (e.proj x).map Complex.re, hP.continuous.matrix_map Complex.continuous_re⟩
  have hp (x) : (p x).map Complex.ofReal = e.proj x := by
    have h : (1 : Matrix _ _ ℂ) * cj true (e.proj x) = e.proj (X.conj x) * 1 := hP.equiv () x
    rw [Matrix.one_mul, Matrix.mul_one, hX, cj_true] at h
    exact Matrix.ext fun i j => Complex.conj_eq_iff_re.1 congr($h i j)
  have hpp (x) : p x * p x = p x := by
    have h := hP.idem x
    rw [← hp] at h
    exact Matrix.map_injective Complex.ofReal_injective
      ((Matrix.map_mul (f := Complex.ofRealHom)).trans h)
  obtain ⟨B, R, a, b, hBR, hBa, hab, hba⟩ := exists_surjective_of_projection p hpp
  have hs (x v w) : b x (a x v) ⬝ᵥ w = v ⬝ᵥ b x (a x w) := by
    have h : (p x)ᵀ = p x := Matrix.ext fun i j =>
      congrArg (fun M : Matrix _ _ ℂ => (M i j).re) (hP.herm x)
    rw [hba, hba, dotProduct_mulVec, ← mulVec_transpose, h]
  let F : KernelFrame B (Fin N ⊕ Fin N) := ⟨a, b, hBa, fun x v hv => by
    rw [hab, hv, map_zero, sub_zero], hs⟩
  refine ⟨B, R, Fin N ⊕ Fin N, inferInstance, inferInstance, F, hBR, fun x => ?_, ?_⟩
  · refine .of_isQuasiInverse (v := R x) ⟨?_, ?_⟩
    · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
      have h : (R x).toLinearMap ∘ₗ (B x).toLinearMap - .id =
          -((a x).toLinearMap ∘ₗ (b x).toLinearMap) := LinearMap.ext fun v => by
        simp [hab]
      rw [h]
      exact (LinearMap.HasFiniteRange.of_finite_dom.comp_right _).neg
    · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
      have h : (B x).toLinearMap ∘ₗ (R x).toLinearMap = .id :=
        LinearMap.ext fun v => congr($hBR x v)
      rw [h, sub_self]
      exact .zero
  · have key {Q} (hQ : ProjField (stdRep (Fin N ⊕ Fin N)) (RealPhases.act X) Q) (h : e.proj = Q) :
        ξ.Isomorphic (RealPhases.fieldBundle hQ) := by
      subst h
      exact ⟨fun x => e.rangeEquiv x, e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2,
        fun {x y} h v => Subtype.ext (by subst h; exact he () x v)⟩
    refine key _ (funext fun x => ?_)
    rw [← hp]
    exact congrArg (Matrix.map · Complex.ofReal) (Matrix.ext fun i j => by
      simp [LinearMap.toMatrix'_apply, F, hba])

end KTheory
