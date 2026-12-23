/-
Automorphisms of the representation ring of the symplectic group that keep the simple classes.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.RingAutomorphism.Basic
import Canon.Lemmas.PolynomialRep.SymplecticMinimal

/-!
# Automorphisms of the representation ring of `Sp(2N, ℂ)`

For `2 ≤ N` an automorphism of the ring of polynomial representations of `Sp(2N, ℂ)` that keeps
the simple classes fixes the vector class and the two other marks
(`TubaWenzl.map_marks_symplectic`).
-/

open CategoryTheory MonoidalCategory TensorCat Matrix

namespace TubaWenzl

variable {N : ℕ}

/-- The vector representation of the symplectic group is simple. -/
theorem simple_polyVector_symplectic (hN : N ≠ 0) :
    Simple (polyVector (symplecticGroup (Fin N) ℂ).subtype) :=
  simple_of_forall_submodule _
    (by
      change Module.finrank ℂ (Fin N ⊕ Fin N → ℂ) ≠ 0
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      omega)
    fun S hS => Matrix.eq_bot_or_eq_top_of_symplecticGroup S fun A hA w hw => hS ⟨A, hA⟩ w hw

/-- An automorphism that keeps the simple classes fixes the vector class of `Sp(2N, ℂ)`. -/
theorem map_vector_symplectic (hN : 2 ≤ N)
    (σ : GrothendieckRing (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory
      ≃+* GrothendieckRing
        (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory)
    (hσ : σ '' GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory =
      GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory) :
    σ (GrothendieckRing.mk (polyVector (symplecticGroup (Fin N) ℂ).subtype)) =
      GrothendieckRing.mk (polyVector (symplecticGroup (Fin N) ℂ).subtype) := by
  have := simple_polyVector_symplectic (N := N) (by omega)
  obtain ⟨V', -, hV, hdim, hinj⟩ := exists_map_polyVector σ hσ Subtype.val_injective
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hdim
  obtain ⟨f, hf⟩ := SymplecticGroup.exists_basis_eq_toLin V'.obj.ρ hN hdim hinj V'.property
  refine hV.trans (GrothendieckRing.mk_eq_of_iso (polyIso f.equivFun fun g v => ?_))
  rw [hf g]
  change f.equivFun (Matrix.toLin f f g.1 v) = g.1 *ᵥ f.equivFun v
  funext i
  rw [Matrix.toLin_apply, Module.Basis.equivFun_apply, f.repr_sum_self]
  rfl

/-- **Automorphisms of the classical ring of `Sp(2N, ℂ)`.** For `2 ≤ N`, if an automorphism keeps
the simple classes and the two marks of two boxes are simple classes, it fixes the vector class
and both marks. -/
theorem map_marks_symplectic (hN : 2 ≤ N)
    (σ : GrothendieckRing (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory
      ≃+* GrothendieckRing
        (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory)
    (hσ : σ '' GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory =
      GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (symplecticGroup (Fin N) ℂ).subtype).FullSubcategory) :
    let ι := (symplecticGroup (Fin N) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    let x := GrothendieckRing.mk V
    let e := GrothendieckRing.mk E - 1
    let s := x * x - GrothendieckRing.mk E
    e ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory →
    s ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory →
      σ x = x ∧ σ e = e ∧ σ s = s := by
  intro ι V E x e s he hs
  have hx : σ x = x := map_vector_symplectic hN σ hσ
  refine ⟨hx, map_marks_eq σ hσ x e s he hs (by rw [hx]) (by simp only [e, s]; abel) ?_⟩
  intro h
  simp only [e, s, x, map_sub, map_mul, map_one, FDRep.IsPolynomial.finrankHom_mk] at h
  have hV : Module.finrank ℂ V.obj = 2 * N := by
    change Module.finrank ℂ (Fin N ⊕ Fin N → ℂ) = 2 * N
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hE : Module.finrank ℂ E.obj = (2 * N).choose 2 := by
    change Module.finrank ℂ (⋀[ℂ]^2 (Fin N ⊕ Fin N → ℂ)) = _
    rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin, two_mul]
  have h2 : (2 * N).choose 2 = N * (2 * N - 1) := by
    rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [hV, hE, h2, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h
  push_cast at h
  nlinarith

end TubaWenzl
