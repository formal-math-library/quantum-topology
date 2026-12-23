/-
A Seifert form that is not congruent to its transpose.
-/
import Canon.Lemmas.Alexander.Blanchfield.KnotModule
import Canon.Lemmas.Alexander.Blanchfield.OrientedPresentation
import Canon.Lemmas.Alexander.BlanchfieldRealisation
import Canon.Lemmas.Alexander.SeifertRealisation
import Canon.Lemmas.Export.Knot.SeifertCongruence
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.FurtherProofs.NonReversible.SeifertModule
import Canon.LinearAlgebra.Matrix.SeifertForm

/-!
# A Seifert form that is not congruent to its transpose

If the module of a Seifert matrix of a knot is isomorphic to that of the transposed matrix, then
the Alexander module of the knot has an additive automorphism that turns the action of `T` into
that of `T⁻¹`.  For the knot of the matrix with rows `5, 2` and `1, 9` there is none, so no matrix
of the Seifert form of a Seifert surface of this knot is congruent to the transpose of such a
matrix: the order of the two arguments of the linking number `lk (x, y⁺)` matters.

## Main results

* `FurtherProofs.NonReversible.exists_semilinear_of_linearEquiv`: the symmetry of the Alexander
  module.
* `FurtherProofs.NonReversible.exists_forall_onSurface_ne_congr_transpose`: the surface.
-/

open scoped Manifold Matrix
open LaurentPolynomial Metric

namespace FurtherProofs.NonReversible

open Knot

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}

/-- If the module of a Seifert matrix of a knot is isomorphic to that of the transposed matrix, then
the Alexander module of the knot has an additive automorphism that turns the action of `T` into
that of `T⁻¹`. -/
theorem exists_semilinear_of_linearEquiv (hS : IsSeifertMatrix k S)
    (e : S.seifertModule ≃ₗ[ℤ[T;T⁻¹]] Sᵀ.seifertModule) (x : ↥k.toSphere.complement)
    (φ : FundamentalGroup ↥k.toSphere.complement x →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) :
    ∃ g : Alexander.Module φ hφ ≃+ Alexander.Module φ hφ,
      ∀ m, g ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • g m := by
  have : PathConnectedSpace k.complement := pathConnectedSpace_compl_carrier_knot k
  obtain ⟨u⟩ := (inferInstance : Nonempty k.complement)
  have key := nonempty_mulEquiv_fundamentalGroup_complement_toSphere k
  rw [← carrier_eq_range_of_knot k] at key
  obtain ⟨f⟩ := key u x
  -- the group of the knot in `ℝ³`, with the inverse `l` of the linking number
  let ψ : FundamentalGroup k.complement u →* Multiplicative ℤ := φ.comp f.symm.toMonoidHom
  have hψ : Function.Surjective ψ := hφ.comp f.symm.surjective
  let e₁ : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module ψ hψ :=
    Alexander.Module.congr φ hφ ψ hψ f (MonoidHom.ext fun g =>
      congrArg φ (f.symm_apply_apply g))
  let l : FundamentalGroup k.complement u →* Multiplicative ℤ := (k.componentLinkingHom 0 u)⁻¹
  have hl : Function.Surjective l := by
    obtain ⟨μ, hμ, -⟩ := k.exists_forall_componentLinkingHom_eq u
    refine Alexander.surjective_inv fun z => ?_
    rcases hμ 0 with h1 | h1
    · exact ⟨μ 0 ^ z.toAdd, by rw [map_zpow, h1, ← ofAdd_zsmul]; simp⟩
    · exact ⟨μ 0 ^ (-z.toAdd), by rw [map_zpow, h1, ← ofAdd_zsmul]; simp⟩
  -- the modules of `l` and of its inverse are isomorphic, and conjugate
  let a : Alexander.Module l⁻¹ (Alexander.surjective_inv hl) ≃+ Alexander.Module l hl :=
    Alexander.Module.addEquivOfKerEq l hl _ (Alexander.ker_inv l)
  have ha (p : ℤ[T;T⁻¹]) (m) : a (p • m) = invert p • a m :=
    Alexander.Module.addEquivOfKerEq_inv_smul l hl _ p m
  obtain ⟨b⟩ : Nonempty (Alexander.Module l hl ≃ₗ[ℤ[T;T⁻¹]]
      Alexander.Module l⁻¹ (Alexander.surjective_inv hl)) := by
    have h1 := hS.isPresentationMatrix_of_eq_inv_componentLinkingHom u l hl fun _ => rfl
    have h2 := Alexander.isPresentationMatrix_transpose_of_invert_semilinear a.symm (fun p m => by
      rw [AddEquiv.symm_apply_eq, ha, AddEquiv.apply_symm_apply, involutive_invert]) h1
    obtain ⟨e'⟩ := h1.nonempty_linearEquiv
      ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
    obtain ⟨e''⟩ := h2.nonempty_linearEquiv
      ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
    exact ⟨(e'.trans e).trans e''.symm⟩
  suffices key : ∀ (ψ : FundamentalGroup k.complement u →* Multiplicative ℤ)
      (hψ : Function.Surjective ψ), ψ = l ∨ ψ = l⁻¹ →
      ∃ g : Alexander.Module ψ hψ ≃+ Alexander.Module ψ hψ,
        ∀ m, g ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • g m by
    have : IsCyclic (Abelianization (FundamentalGroup ↥k.complement u)) :=
      isCyclic_abelianization_complement_knot k u
    obtain ⟨g, hg⟩ := key ψ hψ (Alexander.eq_or_eq_inv_of_ker_eq hl hψ
      ((MonoidHom.ker_eq_commutator_of_isCyclic_abelianization l hl).trans
        (MonoidHom.ker_eq_commutator_of_isCyclic_abelianization ψ hψ).symm))
    exact ⟨(e₁.toAddEquiv.trans g).trans e₁.symm.toAddEquiv, fun m => by simp [hg]⟩
  rintro _ _ (rfl | rfl)
  · exact ⟨b.toAddEquiv.trans a, fun m => by simp [ha]⟩
  · exact ⟨a.trans b.toAddEquiv, fun m => by simp [ha]⟩

/-- **A Seifert form that is not congruent to its transpose.**  There are an oriented surface `F`
with boundary a knot and a matrix `S` of its Seifert form `(x, y) ↦ lk (x, y⁺)` that is not
congruent to the transpose of any matrix of this form: `S` is not a matrix of the form
`(x, y) ↦ lk (y, x⁺)`. -/
theorem exists_forall_onSurface_ne_congr_transpose :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℕ)
      (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix.IsOrientedSurface k F ν ∧
        IsSeifertMatrix.OnSurface F ν S ∧ ∀ S' P : Matrix (Fin r) (Fin r) ℤ,
          IsSeifertMatrix.OnSurface F ν S' → IsUnit P.det → S ≠ Pᵀ * S'ᵀ * P := by
  obtain ⟨k, -, hk⟩ := Alexander.exists_knot_presentation_of_seifertMatrix
    (!![5, 2; 1, 9] : Matrix (Fin 2) (Fin 2) ℤ) (by simp [Matrix.det_fin_two])
  obtain ⟨r, S, F, ν, hF, hS⟩ := exists_isSeifertMatrix k
  refine ⟨k, F, ν, _, S, hF, hS, fun S' P hS' hP h => ?_⟩
  obtain ⟨-, Q, R, hQR, -, rfl⟩ := Export.exists_congr_of_onSurface hF hS hS'
  have hQP : IsUnit (Q * P).det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_det_of_right_inverse hQR).mul hP
  have h' : (Q * P)ᵀ * Sᵀ * (Q * P) = S := by
    refine Eq.trans ?_ h.symm
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have key {M : Type} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (h0 : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] M
        ((T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C - Sᵀᵀ.map C)) :
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] M ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C) := by
    have hC : (⇑C : ℤ → ℤ[T;T⁻¹]) = Int.cast :=
      funext fun m => (map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) m).trans (by simp)
    rw [hC] at h0 ⊢
    have h1 := h0.seifert_congr (T 1) hQP
    rwa [h'] at h1
  have h1 : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] S.seifertModule
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C) :=
    ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
  obtain ⟨e⟩ := h1.nonempty_linearEquiv
    (key ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩)
  let x : ↥k.toSphere.complement := ⟨spherePole, (Link.mem_complement _ _).2 fun i t =>
    stereoInv_ne_spherePole (k i t)⟩
  obtain ⟨φ, hφ, hp⟩ := hk x
  obtain ⟨g, hg⟩ := exists_semilinear_of_linearEquiv ⟨F, ν, hF, hS⟩ e x φ hφ
  exact false_of_semilinear hp g hg

end FurtherProofs.NonReversible
