/-
Automorphisms of the representation ring of the orthogonal group that keep the simple classes.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.RingAutomorphism.Basic
import Canon.Lemmas.PolynomialRep.OrthogonalAxes
import Mathlib.LinearAlgebra.Determinant

/-!
# Automorphisms of the representation ring of `O(N, ℂ)`

For `3 ≤ N` an automorphism of the ring of polynomial representations of `O(N, ℂ)` that keeps the
simple classes sends the vector class `x` to `x` or to `x D`, with `D` the class of the
determinant, and fixes the two other marks (`TubaWenzl.map_marks_orthogonal`).
-/

open CategoryTheory MonoidalCategory TensorCat Matrix

namespace TubaWenzl

variable (N : ℕ)

/-- The determinant of the orthogonal group: the top exterior power of the vector
representation. -/
noncomputable abbrev orthogonalDet :
    (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory :=
  ⟨(FDRep.vector (orthogonalGroup (Fin N) ℂ).subtype).exteriorPower N,
    (FDRep.isPolynomial_vector (orthogonalGroup (Fin N) ℂ).subtype).exteriorPower N⟩

/-- The top exterior power of a linear map of coordinate vectors is multiplication with the
determinant. -/
theorem map_top_toLin' (A : Matrix (Fin N) (Fin N) ℂ) :
    exteriorPower.map N (Matrix.toLin' A) = A.det • LinearMap.id := by
  have h := exteriorPower.map_finrank_eq_det_smul (Matrix.toLin' A)
  rw [Module.finrank_fin_fun, LinearMap.det_toLin'] at h
  exact h

/-- The determinant acts by the determinant. -/
theorem orthogonalDet_ρ (g : orthogonalGroup (Fin N) ℂ) :
    (orthogonalDet N).obj.ρ g = g.1.det • LinearMap.id :=
  map_top_toLin' N g.1

/-- A coordinate on the top exterior power. -/
theorem nonempty_orthogonalDet_equiv : Nonempty ((orthogonalDet N).obj ≃ₗ[ℂ] ℂ) := by
  change Nonempty (⋀[ℂ]^N (Fin N → ℂ) ≃ₗ[ℂ] ℂ)
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_self, Module.finrank_self]

/-- The determinant is simple. -/
instance simple_orthogonalDet : Simple (orthogonalDet N) := by
  obtain ⟨e⟩ := nonempty_orthogonalDet_equiv N
  have h1 : Module.finrank ℂ (orthogonalDet N).obj = 1 := e.finrank_eq.trans (Module.finrank_self ℂ)
  refine simple_of_forall_submodule _ (by rw [h1]; exact one_ne_zero) fun S _ => ?_
  have hle := S.finrank_le
  rw [h1] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.1 h)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h.trans h1.symm))

/-- The class of the determinant has square one. -/
theorem mk_orthogonalDet_mul_self :
    (GrothendieckRing.mk (orthogonalDet N) * GrothendieckRing.mk (orthogonalDet N) :
      GrothendieckRing (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) =
      1 := by
  obtain ⟨e⟩ := nonempty_orthogonalDet_equiv N
  rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_unit]
  refine GrothendieckRing.mk_eq_of_iso
    (polyIso ((TensorProduct.congr e e).trans (TensorProduct.lid ℂ ℂ)) fun g v => ?_)
  change TensorProduct.lid ℂ ℂ (TensorProduct.congr e e
      (TensorProduct.map ((orthogonalDet N).obj.ρ g) ((orthogonalDet N).obj.ρ g) v)) =
    TensorProduct.lid ℂ ℂ (TensorProduct.congr e e v)
  rw [orthogonalDet_ρ, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul,
    OrthogonalGroup.det_mul_det, one_smul, TensorProduct.map_id, LinearMap.id_apply]

variable {N}

/-- The vector representation of the orthogonal group is simple. -/
theorem simple_polyVector_orthogonal (hN : N ≠ 0) :
    Simple (polyVector (orthogonalGroup (Fin N) ℂ).subtype) :=
  simple_of_forall_submodule _
    (by
      change Module.finrank ℂ (Fin N → ℂ) ≠ 0
      rwa [Module.finrank_fin_fun])
    fun S hS => exteriorPower.eq_bot_or_eq_top_of_orthogonalGroup_one two_ne_zero S
      fun A hA w hw => hS ⟨A, hA⟩ w hw

/-- The vector class times the determinant class, squared, is the square of the vector class. -/
theorem mk_mul_orthogonalDet_sq :
    (GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype) *
        GrothendieckRing.mk (orthogonalDet N)) *
      (GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype) *
        GrothendieckRing.mk (orthogonalDet N)) =
      GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype) *
        GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype) := by
  set x := GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype)
  set D := GrothendieckRing.mk (orthogonalDet N)
  have hcomm : D * x = x * D := by
    simp only [x, D, ← GrothendieckRing.mk_tensor]
    exact GrothendieckRing.mk_eq_of_iso (β_ _ _)
  rw [mul_assoc x D (x * D), ← mul_assoc D x D, hcomm, mul_assoc x D D,
    mk_orthogonalDet_mul_self, mul_one]

/-- An automorphism that keeps the simple classes sends the vector class of `O(N, ℂ)` to itself
or to its product with the determinant class. -/
theorem map_vector_orthogonal (hN : 3 ≤ N)
    (σ : GrothendieckRing (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory
      ≃+* GrothendieckRing
        (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory)
    (hσ : σ '' GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory =
      GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) :
    σ (GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype)) =
        GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype) ∨
      σ (GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype)) =
        GrothendieckRing.mk (polyVector (orthogonalGroup (Fin N) ℂ).subtype) *
          GrothendieckRing.mk (orthogonalDet N) := by
  have := simple_polyVector_orthogonal (N := N) (by omega)
  obtain ⟨V', -, hV, hdim, hinj⟩ := exists_map_polyVector σ hσ Subtype.val_injective
  rw [Fintype.card_fin] at hdim
  obtain ⟨f, hf | hf⟩ := OrthogonalGroup.exists_basis_eq_toLin V'.obj.ρ hN hdim hinj V'.property
  · left
    refine hV.trans (GrothendieckRing.mk_eq_of_iso (polyIso f.equivFun fun g v => ?_))
    rw [hf g]
    change f.equivFun (Matrix.toLin f f g.1 v) = g.1 *ᵥ f.equivFun v
    funext i
    rw [Matrix.toLin_apply, Module.Basis.equivFun_apply, f.repr_sum_self]
    rfl
  · right
    obtain ⟨e⟩ := nonempty_orthogonalDet_equiv N
    rw [hV, ← GrothendieckRing.mk_tensor]
    refine GrothendieckRing.mk_eq_of_iso (polyIso (f.equivFun.trans
      ((TensorProduct.rid ℂ (Fin N → ℂ)).symm.trans
        (TensorProduct.congr (LinearEquiv.refl ℂ (Fin N → ℂ)) e.symm))) fun g v => ?_)
    have hequiv : f.equivFun (Matrix.toLin f f g.1 v) = g.1 *ᵥ f.equivFun v := by
      funext i
      rw [Matrix.toLin_apply, Module.Basis.equivFun_apply, f.repr_sum_self]
      rfl
    rw [hf g]
    change TensorProduct.congr (LinearEquiv.refl ℂ _) e.symm ((TensorProduct.rid ℂ _).symm
        (f.equivFun (g.1.det • Matrix.toLin f f g.1 v))) =
      TensorProduct.map (Matrix.toLin' g.1) ((orthogonalDet N).obj.ρ g)
        (TensorProduct.congr (LinearEquiv.refl ℂ _) e.symm
          ((TensorProduct.rid ℂ _).symm (f.equivFun v)))
    rw [map_smul, hequiv, orthogonalDet_ρ]
    simp only [TensorProduct.rid_symm_apply, map_smul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.tmul_smul]
    rfl

/-- **Automorphisms of the classical ring of `O(N, ℂ)`.** For `3 ≤ N`, if an automorphism keeps
the simple classes and the two marks of two boxes are simple classes, it sends the vector class
to itself or to its product with the determinant class and fixes both marks. -/
theorem map_marks_orthogonal (hN : 3 ≤ N)
    (σ : GrothendieckRing (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory
      ≃+* GrothendieckRing
        (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory)
    (hσ : σ '' GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory =
      GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) :
    let ι := (orthogonalGroup (Fin N) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    let x := GrothendieckRing.mk V
    let s := x * x - GrothendieckRing.mk E - 1
    GrothendieckRing.mk E ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory →
    s ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory →
      (σ x = x ∨ σ x = x * GrothendieckRing.mk (orthogonalDet N)) ∧
        σ (GrothendieckRing.mk E) = GrothendieckRing.mk E ∧ σ s = s := by
  intro ι V E x s he hs
  have hx := map_vector_orthogonal hN σ hσ
  refine ⟨hx, map_marks_eq σ hσ x _ s he hs ?_ (by simp only [s]; abel) ?_⟩
  · rcases hx with h | h
    · rw [show σ x = x from h]
    · rw [show σ x = _ from h]
      exact mk_mul_orthogonalDet_sq
  · intro h
    simp only [s, x, map_sub, map_mul, map_one, FDRep.IsPolynomial.finrankHom_mk] at h
    have hV : Module.finrank ℂ V.obj = N := by
      change Module.finrank ℂ (Fin N → ℂ) = N
      exact Module.finrank_fin_fun ℂ
    have hE : Module.finrank ℂ E.obj = N.choose 2 := by
      change Module.finrank ℂ (⋀[ℂ]^2 (Fin N → ℂ)) = _
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
    rw [hV, hE] at h
    have h2 : N.choose 2 * 2 = N * (N - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m + 1) m]
      exact Nat.div_mul_cancel (Nat.two_dvd_mul_add_one m)
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    zify at h2
    push_cast at h
    nlinarith

end TubaWenzl
