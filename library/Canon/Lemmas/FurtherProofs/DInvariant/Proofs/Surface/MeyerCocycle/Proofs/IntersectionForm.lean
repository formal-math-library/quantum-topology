import Canon.Bridge.Proofs.Manifold.SurfaceCapSurjective
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.LinearAlgebra.IntSymplecticBasis
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.Surface.FirstHomology
import Canon.Surface.ClosedOriented
import Canon.Surface.SymplecticBasis

/-!
# The intersection form of a closed oriented surface

A closed oriented surface of genus `g` has an intersection form on first homology.  It is
alternating and unimodular, so it has a symplectic basis, and orientation-preserving
homeomorphisms keep it, so their matrices in a symplectic basis are symplectic.

Route: existence and uniqueness from cap duality; unimodularity since every functional on first
homology is the value of a cocycle; invariance since every mapping class holds a diffeomorphism.

## Main results

* `FurtherProofs.DInvariant.Surface.ClosedOriented.exists_isHomologyIntersectionForm`
* `FurtherProofs.DInvariant.Surface.ClosedOriented.exists_isSymplecticBasis`
* `FurtherProofs.DInvariant.Surface.ClosedOriented.toMatrix_homologyAction_mem_symplecticGroup`
-/

open scoped Manifold ContDiff Matrix

open AlgebraicTopology CategoryTheory Function Module

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The first homology of a closed surface of genus `g` is free of rank `2 g`. -/
theorem IsOfType.nonempty_basis_homology_one (hS : IsOfType S g 0 0) :
    Nonempty (Basis (Fin (2 * g)) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) := by
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ := hS.nonempty
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed x
  exact ⟨Basis.ofEquivFun
    ((Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x).symm.trans e).toIntLinearEquiv⟩

/-- A fundamental cycle is determined up to boundaries, in the form the intersection form
wants. -/
theorem exists_boundary_eq_sub_sub (o : Manifold.Orientation (𝓡 2) S) [T2Space S] [CompactSpace S]
    (μ μ' : singularChain S (1 + 1)) (hμ : Manifold.IsFundamentalCycle o μ)
    (hμ' : Manifold.IsFundamentalCycle o μ') :
    ∃ v ∈ singularChainsIn S ((𝓡 2).boundary S) (1 + 1),
      ∃ w : singularChain S (1 + 1 + 1),
        singularChainBoundary S (1 + 1 + 1) w = μ - μ' - v := by
  obtain ⟨w, hw⟩ := hμ'.exists_boundary_eq_sub hμ
  exact ⟨0, zero_mem _, w, by rw [hw, sub_zero]⟩

/-- **The intersection form of a closed oriented surface**: it exists, is alternating, and is
unimodular. -/
theorem ClosedOriented.exists_isHomologyIntersectionForm (Sg : ClosedOriented S g) :
    ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
      Manifold.IsHomologyIntersectionForm Sg.orientation (k := 1) Q ∧ (∀ x, Q x x = 0) ∧
        Bijective Q := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace Sg.orientation
    (n := 1 + 1) (finrank_euclideanSpace_fin)
  obtain ⟨Q, hQ, -⟩ := Manifold.existsUnique_isHomologyIntersectionForm
    (exists_boundary_eq_sub_sub Sg.orientation) hμ hμ.exists_isCapClass_surface
  refine ⟨Q, hQ, fun x => ?_, ?_⟩
  · have h := hQ.apply_comm x x
    norm_num at h
    omega
  · have hsurj : Surjective Q := fun ψ => by
      obtain ⟨φ, rfl⟩ := exists_singularCocycleEval_eq ψ
      have hφ := Manifold.mem_relativeCocycles_boundary_of_mem φ.2
      obtain ⟨x, hx⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass (p := 1) hφ hμ.2.1
      exact ⟨x, LinearMap.ext fun y => hQ.apply_eq_singularCocycleEval
        (exists_boundary_eq_sub_sub Sg.orientation) hμ (α := ⟨φ.1, hφ⟩) hx y⟩
    obtain ⟨b⟩ := Sg.isOfType.nonempty_basis_homology_one
    refine ⟨?_, hsurj⟩
    have := Module.Finite.of_basis b
    have h := OrzechProperty.injective_of_surjective_endomorphism
      (b.toDualEquiv.symm.toLinearMap ∘ₗ Q) (b.toDualEquiv.symm.surjective.comp hsurj)
    exact Injective.of_comp h

/-- A symplectic basis, for any structure of `ℤ`-module. -/
private theorem exists_pairsBasis {M : Type} [AddCommGroup M] [inst : Module ℤ M] {n : ℕ}
    (b : Basis (Fin n) ℤ M) (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (halt : ∀ v, B v v = 0)
    (hbij : Bijective B) :
    ∃ b : Basis (Fin n) ℤ M, ∀ i j, B (b i) (b j) = Matrix.pairsMatrix ℤ n i j := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact (LinearMap.exists_symplectic_basis_int n b B halt hbij).2

/-- The alternating index: `inl i ↦ 2 i` and `inr i ↦ 2 i + 1`. -/
private def pairIndex (g : ℕ) : Fin g ⊕ Fin g ≃ Fin (2 * g) :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨2 * i, by have := i.isLt; omega⟩)
      fun i => ⟨2 * i + 1, by have := i.isLt; omega⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
    rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h <;>
      first
        | omega
        | exact congrArg Sum.inl (Fin.ext (by omega))
        | exact congrArg Sum.inr (Fin.ext (by omega))

/-- **A closed oriented surface has a symplectic basis of first homology.** -/
theorem ClosedOriented.exists_isSymplecticBasis (Sg : ClosedOriented S g) :
    ∃ b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), IsSymplecticBasis Sg.orientation b := by
  obtain ⟨Q, hQ, halt, hbij⟩ := Sg.exists_isHomologyIntersectionForm
  obtain ⟨b₀⟩ := Sg.isOfType.nonempty_basis_homology_one
  obtain ⟨b, hb⟩ := exists_pairsBasis b₀ Q halt hbij
  refine ⟨b.reindex (pairIndex g).symm, Q, hQ, fun i j => ?_⟩
  rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, hb, Matrix.pairsMatrix_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [pairIndex, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
      Fin.ext_iff] <;>
    split_ifs <;> omega

/-- **Mapping classes keep the intersection form.** -/
theorem ClosedOriented.apply_homologyAction (Sg : ClosedOriented S g)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm Sg.orientation (k := 1) Q)
    (φ : HomeoMod Sg.orientation (∅ : Set S)) (x y) :
    Q (HomeoMod.homologyAction Sg.orientation φ x)
      (HomeoMod.homologyAction Sg.orientation φ y) = Q x y := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨d, hd, h⟩ := exists_mem_diffeoGroup_isotopicThrough Sg.orientation f.2
  rw [show (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) =
    QuotientGroup.mk ⟨d, diffeoGroup_le_homeoGroup ∅ hd⟩ from HomeoMod.mk_eq_mk_iff.2 h]
  exact hQ.apply_map_diffeomorph hQ
    ⟨d.toEquiv, contMDiff_of_mem_diffeoGroup hd, contMDiff_symm_of_mem_diffeoGroup hd⟩
    hd.1.1.2.2 x y

/-- **The matrices of mapping classes in a symplectic basis are symplectic.** -/
theorem ClosedOriented.toMatrix_homologyAction_mem_symplecticGroup (Sg : ClosedOriented S g)
    {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : IsSymplecticBasis Sg.orientation b) (φ : HomeoMod Sg.orientation (∅ : Set S)) :
    LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation φ) ∈
      Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨Q, hQ, hval⟩ := hb
  have hG : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hval, Matrix.neg_apply]
  have h : Q.comp (HomeoMod.homologyAction Sg.orientation φ)
      (HomeoMod.homologyAction Sg.orientation φ) = Q :=
    LinearMap.ext₂ fun x y => Sg.apply_homologyAction hQ φ x y
  have hm := LinearMap.BilinForm.toMatrix_comp b b Q (HomeoMod.homologyAction Sg.orientation φ)
    (HomeoMod.homologyAction Sg.orientation φ)
  rw [h, hG] at hm
  rw [SymplecticGroup.mem_iff']
  simpa [Matrix.mul_neg, Matrix.neg_mul] using hm.symm

end FurtherProofs.DInvariant.Surface
