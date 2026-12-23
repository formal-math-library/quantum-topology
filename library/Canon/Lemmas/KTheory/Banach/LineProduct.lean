/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineIndex

/-!
# Naturality of the index on the projective line and its linearity over constants

The index commutes with equivariant maps of the two algebras.  When the entries of a matrix of
functions are the products of the values of a second matrix of functions with constants that
commute with them, its index is the product of the index of the second matrix with the class of
the constant idempotent.

## Main results

* `KTheory.eventually_quantizedClass_map`: naturality in one degree.
* `KTheory.lineIndex_map`: naturality of the index.
* `KTheory.eventually_quantizedClass_eq_k0Product`: linearity over constant idempotents.
-/

open Filter Matrix Topology
open scoped Matrix.Norms.Operator

namespace KTheory

variable {G : Type*} [Group G] {R R' B : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [NormedRing R'] [NormedAlgebra ℂ R'] [Ring B] [Algebra ℂ B]
  {S S' : Type*} [Ring S] [Algebra ℂ S] [Ring S'] [Algebra ℂ S'] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An algebra map applied to the entries of square matrices is continuous with it. -/
theorem continuous_mapMatrix {f : R' →ₐ[ℂ] R} (hf : Continuous f) :
    Continuous (f.mapMatrix : Matrix ι ι R' →ₐ[ℂ] Matrix ι ι R) :=
  continuous_matrix fun i j => hf.comp (continuous_id.matrix_elem i j)

/-- The matrices over the first algebra inside those over the target of two commuting maps, by
the tensor product with the identity. -/
noncomputable def tensorLeft (f : R' →ₐ[ℂ] R) (g : B →ₐ[ℂ] R) (hfg : ∀ a b, Commute (f a) (g b)) :
    Matrix ι ι R' →ₐ[ℂ] Matrix (ι × κ) (ι × κ) R where
  toFun a := tensorMatrix f g a (1 : Matrix κ κ B)
  map_one' := by
    ext p q
    simp [Matrix.one_apply, Prod.ext_iff, apply_ite f, apply_ite g, ← ite_and, and_comm]
  map_mul' a b := by rw [tensorMatrix_mul hfg, Matrix.mul_one]
  map_zero' := by ext p q; simp
  map_add' a b := by ext p q; simp [add_mul]
  commutes' c := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | hi <;> rcases eq_or_ne a b with rfl | hk <;>
      simp [Matrix.algebraMap_matrix_apply, *]

/-- The values of the inclusion by the tensor product with the identity. -/
theorem tensorLeft_apply (f : R' →ₐ[ℂ] R) (g : B →ₐ[ℂ] R) (hfg : ∀ a b, Commute (f a) (g b))
    (a : Matrix ι ι R') : tensorLeft (κ := κ) f g hfg a = tensorMatrix f g a 1 := rfl

/-- The inclusion by the tensor product with the identity is continuous. -/
theorem continuous_tensorLeft {f : R' →ₐ[ℂ] R} (hf : Continuous f) (g : B →ₐ[ℂ] R)
    (hfg : ∀ a b, Commute (f a) (g b)) :
    Continuous (tensorLeft (ι := ι) (κ := κ) f g hfg) :=
  continuous_matrix fun p q =>
    (hf.comp (continuous_id.matrix_elem p.1 q.1)).mul continuous_const

variable [CompleteSpace R] [CompleteSpace R'] {s : G →* (S →ₐ[ℂ] S)} {s' : G →* (S' →ₐ[ℂ] S')}
  {σ : G →* (R →ₐ[ℂ] R)} {σ' : G →* (R' →ₐ[ℂ] R')} {σB : G →* (B →ₐ[ℂ] B)} {χ : G →* Circle}
  {ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)} {ψ' : S' →ₐ[ℂ] C(Bergman.Sphere, R')}
  (D : LineData s σ χ ψ) (D' : LineData s' σ' χ ψ') [TopologicalSpace G]

include D D'

/-- The classes in large degree are natural in equivariant maps of the two algebras. -/
theorem eventually_quantizedClass_map (hχ : Continuous χ) (φ : S' →ₐ[ℂ] S)
    (hφ : ∀ g a, φ (s' g a) = s g (φ a)) (f : R' →ₐ[ℂ] R) (hf : Continuous f)
    (hfq : ∀ g r, f (σ' g r) = σ g (f r)) (hψ : ∀ a ξ, ψ (φ a) ξ = f (ψ' a ξ))
    {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι S'} (he : IsIdempotentElem e)
    (heq : Intertwines s' ρ ρ e) :
    ∀ᶠ M in atTop, quantizedClass D hχ (2 * M) hρ (e := e.map φ) (heq.map_algHom φ hφ) =
      equivariantK0.map f hfq (quantizedClass D' hχ (2 * M) hρ heq) := by
  filter_upwards [eventually_isAlmostIdempotent D' he] with M hq
  set N := 2 * M
  have : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R') := completeSpace_matrix
  have : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R) := completeSpace_matrix
  set F := f.mapMatrix (m := Fin (N + 1) × ι)
  have hF : Continuous F := continuous_mapMatrix hf
  have hmap : quantMatrix ψ N (e.map φ) = F (quantMatrix ψ' N e) := by
    ext p q
    change _ = f (Bergman.quantize N (ψ' (e p.2 q.2)) p.1 q.1)
    rw [← Matrix.map_apply (f := f), Bergman.map_quantize f hf]
    exact congrArg (fun u => Bergman.quantize N u p.1 q.1) (ContinuousMap.ext fun ξ => hψ _ ξ)
  have hq2 : IsAlmostIdempotent (quantMatrix ψ N (e.map φ)) := by
    rw [hmap]; exact hq.map F hF
  unfold quantizedClass
  rw [dif_pos hq, dif_pos hq2, map_idemClass]
  refine idemClass_of_eq _ _ _ _ _ ?_
  rw [hmap, ← map_spectralIdempotent hq F hF]
  rfl

/-- The index is natural in equivariant maps of the two algebras. -/
theorem lineIndex_map (hχ : Continuous χ) (φ : S' →ₐ[ℂ] S)
    (hφ : ∀ g a, φ (s' g a) = s g (φ a)) (f : R' →ₐ[ℂ] R) (hf : Continuous f)
    (hfq : ∀ g r, f (σ' g r) = σ g (f r)) (hψ : ∀ a ξ, ψ (φ a) ξ = f (ψ' a ξ))
    (x : equivariantK0 s') :
    lineIndex D hχ (equivariantK0.map φ hφ x) =
      (lineIndex D' hχ x).map (equivariantK0.map f hfq) := by
  let mapHom : Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ') →+
      Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
    { toFun := fun z => z.map (equivariantK0.map f hfq)
      map_zero' := Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => map_zero _)
      map_add' := fun a b => Filter.Germ.inductionOn₂ a b fun u v =>
        Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => map_add _ _ _) }
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (lineIndex D hχ).comp (equivariantK0.map φ hφ))
    (ψ := mapHom.comp (lineIndex D' hχ)) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, lineIndex, equivariantK0.map, equivariantK0.lift_of]
  exact Filter.Germ.coe_eq.2 (eventually_quantizedClass_map D D' hχ φ hφ f hf hfq hψ
    P.continuous_rep P.isIdempotentElem P.equivariant)

/-- A matrix of functions whose entries are products of those of a second matrix with constants
commuting with them has as index the product with the class of the constants. -/
theorem eventually_quantizedClass_eq_k0Product (hχ : Continuous χ) {f : R' →ₐ[ℂ] R}
    {g : B →ₐ[ℂ] R} (h : IsCommutingPair σ' σB σ f g) (hf : Continuous f)
    {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι S'} (he : IsIdempotentElem e)
    (heq : Intertwines s' ρ ρ e) {π : G →* Matrix κ κ ℂ} (hπ : Continuous π)
    {d : Matrix κ κ B} (hd : IsIdempotentElem d) (hdq : Intertwines σB π π d)
    {F : Matrix (ι × κ) (ι × κ) S} (hF : Intertwines s (tensorRep ρ π) (tensorRep ρ π) F)
    (hψ : ∀ p q ξ, ψ (F p q) ξ = f (ψ' (e p.1 q.1) ξ) * g (d p.2 q.2)) :
    ∀ᶠ M in atTop, quantizedClass D hχ (2 * M) (continuous_tensorRep hρ hπ) hF =
      k0Product h (quantizedClass D' hχ (2 * M) hρ heq) (idemClass σB π hπ d hd hdq) := by
  filter_upwards [eventually_isAlmostIdempotent D' he] with M hq
  set N := 2 * M
  set a : Fin (N + 1) × (ι × κ) ≃ (Fin (N + 1) × ι) × κ := (Equiv.prodAssoc _ _ _).symm
  have : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R') := completeSpace_matrix
  have : CompleteSpace (Matrix (Fin (N + 1) × (ι × κ)) (Fin (N + 1) × (ι × κ)) R) :=
    completeSpace_matrix
  set Φ : Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R' →ₐ[ℂ]
      Matrix (Fin (N + 1) × (ι × κ)) (Fin (N + 1) × (ι × κ)) R :=
    (Matrix.reindexAlgEquiv ℂ R a.symm).toAlgHom.comp (tensorLeft f g h.commute)
  have hΦ : Continuous Φ :=
    (continuous_tensorLeft hf g h.commute).matrix_submatrix a a
  set Y : Matrix (Fin (N + 1) × (ι × κ)) (Fin (N + 1) × (ι × κ)) R :=
    (tensorMatrix f g (1 : Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R') d).submatrix a a
  have hmul : ∀ x : Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R',
      Φ x * Y = (tensorMatrix f g x d).submatrix a a ∧ Commute (Φ x) Y := fun x => by
    have hx : Φ x = (tensorMatrix f g x (1 : Matrix κ κ B)).submatrix a a := rfl
    rw [Commute, SemiconjBy, hx, submatrix_mul_equiv, submatrix_mul_equiv,
      tensorMatrix_mul h.commute, tensorMatrix_mul h.commute]
    simp
  have hY : IsIdempotentElem Y := by
    change Y * Y = Y
    rw [submatrix_mul_equiv, tensorMatrix_mul h.commute, Matrix.one_mul, hd.eq]
  have hquant : quantMatrix ψ N F = Φ (quantMatrix ψ' N e) * Y := by
    rw [(hmul _).1]
    ext ⟨k, i, u⟩ ⟨l, j, v⟩
    simp only [quantMatrix_apply, submatrix_apply, tensorMatrix_apply, a,
      Equiv.prodAssoc_symm_apply]
    have hfun : ψ (F (i, u) (j, v)) =
        (⟨fun ξ => f (ψ' (e i j) ξ), hf.comp (ψ' (e i j)).continuous⟩ :
          C(Bergman.Sphere, R)) * ContinuousMap.const _ (g (d u v)) :=
      ContinuousMap.ext fun ξ => hψ _ _ ξ
    rw [hfun, Bergman.quantize_mul_const, Matrix.mul_diagonal,
      ← Bergman.map_quantize f hf, Matrix.map_apply]
  obtain ⟨hprod, hspec⟩ := spectralIdempotent_mul (hq.map Φ hΦ) hY (hmul _).2
  have hq2 : IsAlmostIdempotent (quantMatrix ψ N F) := by rw [hquant]; exact hprod
  have hsp : spectralIdempotent (quantMatrix ψ N F) =
      (tensorMatrix f g (spectralIdempotent (quantMatrix ψ' N e)) d).submatrix a a := by
    rw [hquant, hspec, ← map_spectralIdempotent hq Φ hΦ, (hmul _).1]
  unfold quantizedClass
  rw [dif_pos hq, dif_pos hq2, k0Product_idemClass h _ _ _ hπ hd hdq]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  have hrep : ∀ x, tensorRep (weightRep χ N) (tensorRep ρ π) x =
      (tensorRep (tensorRep (weightRep χ N) ρ) π x).submatrix a a := by
    intro x
    ext ⟨k, i, u⟩ ⟨l, j, v⟩
    simp [a, mul_assoc]
  rw [hsp, funext hrep]
  exact idemEquiv_submatrix a (isIdempotentElem_tensorMatrix h hq.isIdempotentElem hd)
    ((intertwines_spectralIdempotent_quantMatrix D' N heq hq).tensor h hdq)

end KTheory
