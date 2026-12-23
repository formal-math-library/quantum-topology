/-
The Cartan type of a group of matrices and the roots of its complexified Lie algebra.
-/
import Canon.Gauge.CartanType
import Canon.Lemmas.Checks.CartanMatrix.LieBasisProduct
import Canon.Lemmas.Lie.CartanMatrixUnique
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.FurtherProofs.CompactFactors.Proofs.SerreFactor
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Dimension
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleEquiv

/-!
# The Cartan type of a matrix group and its roots

A complex Lie algebra has the presentation of Chevalley and Serre for a Cartan matrix of finite type
if and only if it is semisimple and the matrix is that of its roots.  It does not matter which
Cartan subalgebra and which base of the roots are taken.  Applied to the complexified Lie algebra of
a group of matrices this says that the type of `Gauge.HasCartanType` is the type of Cartan and
Killing.

## Main results

* `LieAlgebra.IsKilling.nonempty_toLieAlgebra_lieEquiv_tfae`: for complex Lie algebras.
* `LieAlgebra.isSimple_toLieAlgebra_iff_isIndecomposable`: the simple ones.
* `Gauge.hasCartanType_tfae`: for groups of matrices.
* `Gauge.HasCartanType.isSimple_iff_isIndecomposable`: the groups with a simple Lie algebra.
-/

open LieAlgebra IsKilling QuantumGroup FurtherProofs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι}

/-- **A complex Lie algebra with a given Cartan matrix.**  A finite-dimensional complex Lie algebra
is that of a Cartan matrix of finite type exactly when it is semisimple and the matrix is, up to the
numbering, that of the simple roots for some Cartan subalgebra and base, equally for all. -/
theorem LieAlgebra.IsKilling.nonempty_toLieAlgebra_lieEquiv_tfae (hC : C.IsFiniteType) {L : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    List.TFAE [Nonempty (Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ L),
      ∃ _ : IsKilling ℂ L, ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
        (b : (rootSystem H).Base), ∃ e : ι ≃ b.support,
          ∀ i j, C.cartan i j = b.cartanMatrix (e j) (e i),
      ∃ (_ : IsKilling ℂ L) (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
        (b : (rootSystem H).Base) (e : ι ≃ b.support),
          ∀ i j, C.cartan i j = b.cartanMatrix (e j) (e i)] := by
  obtain ⟨H₀, B₀, hB₀⟩ := CompactFactors.exists_basis_toLieAlgebra hC
  have := VerlindeVolume.isKilling_toLieAlgebra hC
  have := VerlindeVolume.finiteDimensional_toLieAlgebra hC
  tfae_have 1 → 2 := by
    rintro ⟨φ⟩
    have hL : IsKilling ℂ L := φ.isKilling
    refine ⟨hL, fun H _ b => ?_⟩
    obtain ⟨H₁, B₁, hB₁, -⟩ := B₀.exists_basis_of_lieEquiv φ.symm
    obtain ⟨e, he⟩ := B₁.exists_equiv_cartanMatrix_of_complex b
    exact ⟨e, fun i j => by rw [he, hB₁, hB₀]⟩
  tfae_have 2 → 3 := by
    rintro ⟨hL, h⟩
    obtain ⟨H, hH, b, -⟩ := exists_cartanSubalgebra_base_basis ℂ L
    exact ⟨hL, H, hH, b, h H b⟩
  tfae_have 3 → 1 := by
    rintro ⟨hL, H, hH, b, e, he⟩
    obtain ⟨B, hB⟩ := exists_basis_cartanMatrix b
    obtain ⟨φ, -⟩ := Basis.exists_lieEquiv B₀ (Checks.LieBasis.reindex e.symm B) C hB₀
      (fun i j => ((he j i).trans (congrFun₂ hB _ _).symm).symm) hC
    exact ⟨φ⟩
  tfae_finish

/-- The Lie algebra of a Cartan matrix of finite type is simple exactly when the matrix is
indecomposable. -/
theorem LieAlgebra.isSimple_toLieAlgebra_iff_isIndecomposable (hC : C.IsFiniteType) :
    IsSimple ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ↔ C.IsIndecomposable := by
  classical
  refine ⟨fun _ => ?_, LowDimensionalTopology.SerreSimple.isSimple_toLieAlgebra hC⟩
  have := VerlindeVolume.isKilling_toLieAlgebra hC
  have := VerlindeVolume.finiteDimensional_toLieAlgebra hC
  obtain ⟨H₀, B₀, hB₀⟩ := CompactFactors.exists_basis_toLieAlgebra hC
  obtain ⟨r, H, B, D, hB, -, hD, -⟩ :=
    IsSimple.exists_basis_cartanDatum ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
  have := B.isCartanSubalgebra
  obtain ⟨e, he⟩ := B₀.exists_equiv_cartanMatrix_of_complex B.base
  obtain ⟨e', he'⟩ := B.exists_equiv_cartanMatrix_of_complex B.base
  have h (i j : ι) : C.cartan i j = D.cartan (e'.symm (e i)) (e'.symm (e j)) := by
    rw [← hB₀, ← he, ← hB, ← he', e'.apply_symm_apply, e'.apply_symm_apply]
  let f : ι ≃ Fin r := e.trans e'.symm
  refine ⟨hD.1.map f.symm, fun S hS hSC => ?_⟩
  have hu := hD.2 (S.map f.toEmbedding) hS.map fun i hi j hj => by
    rw [← f.apply_symm_apply i, ← f.apply_symm_apply j]
    rw [Finset.mem_map_equiv] at hi hj
    exact (h _ _).symm.trans (hSC _ hi _ hj)
  rwa [← Finset.map_univ_equiv f, Finset.map_inj] at hu

namespace Gauge

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {L : LieSubalgebra ℂ (Matrix n n ℂ)}

/-- The type of a group of matrices with the complexified Lie algebra `L`. -/
theorem hasCartanType_iff_nonempty_lieEquiv_of_toSubmodule_eq {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) :
    HasCartanType G A ↔ Nonempty (Matrix.ToLieAlgebra ℂ A ≃ₗ⁅ℂ⁆ L) := by
  refine ⟨fun ⟨φ, hφ, hinj, hr⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · rw [← hL] at hr
    have hmem (x) : φ x ∈ L := hr.le ⟨x, rfl⟩
    let ψ : Matrix.ToLieAlgebra ℂ A →ₗ⁅ℂ⁆ L :=
      { φ.codRestrict L.toSubmodule hmem with map_lie' := fun {x y} => Subtype.ext (hφ x y) }
    exact ⟨LieEquiv.ofBijective ψ ⟨fun x y h => hinj (congrArg Subtype.val h), fun y =>
      (hr.ge y.2).imp fun x hx => Subtype.ext hx⟩⟩
  · refine ⟨L.toSubmodule.subtype ∘ₗ (e : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] L), fun x y =>
      congrArg Subtype.val (e.map_lie x y), Subtype.val_injective.comp e.injective, ?_⟩
    rw [← hL, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- **The Cartan type of a group of matrices is that of its roots.**  A group of complex matrices
has a Cartan matrix of finite type for its type exactly when its complexified Lie algebra is
semisimple and the matrix is, up to the numbering, that of the simple roots for some Cartan
subalgebra and base, equally for all. -/
theorem hasCartanType_tfae (hC : C.IsFiniteType)
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) :
    List.TFAE [HasCartanType G C.cartan,
      ∃ _ : IsKilling ℂ L, ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
        (b : (rootSystem H).Base), ∃ e : ι ≃ b.support,
          ∀ i j, C.cartan i j = b.cartanMatrix (e j) (e i),
      ∃ (_ : IsKilling ℂ L) (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
        (b : (rootSystem H).Base) (e : ι ≃ b.support),
          ∀ i j, C.cartan i j = b.cartanMatrix (e j) (e i)] := by
  rw [hasCartanType_iff_nonempty_lieEquiv_of_toSubmodule_eq hL]
  exact nonempty_toLieAlgebra_lieEquiv_tfae hC

/-- If a group of matrices has a Cartan matrix of finite type for its type, then its complexified
Lie algebra is simple exactly when the matrix is indecomposable. -/
theorem HasCartanType.isSimple_iff_isIndecomposable (hC : C.IsFiniteType)
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) (h : HasCartanType G C.cartan) :
    IsSimple ℂ L ↔ C.IsIndecomposable := by
  obtain ⟨φ⟩ := (hasCartanType_iff_nonempty_lieEquiv_of_toSubmodule_eq hL).1 h
  rw [← isSimple_toLieAlgebra_iff_isIndecomposable hC]
  exact ⟨isSimple_of_lieEquiv φ, isSimple_of_lieEquiv φ.symm⟩

end Gauge
