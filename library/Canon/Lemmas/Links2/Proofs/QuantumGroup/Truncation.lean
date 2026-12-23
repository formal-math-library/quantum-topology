import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Hopf

/-!
# The quantum group modulo a power of `ℏ`

The proofs compute in the quantum group modulo `ℏ ^ N`, with elements `K_i ^ ±1` of their own. This
algebra is the quotient of the official `h`-adic quantum group `U_h` by `h ^ N`, and these elements
are the classes of the official `K_i` and of its inverse.

## Main definitions

* `Published2.Links.FormalUh.reduction`: the projection of `U_h` to the quantum group modulo `ℏ ^
  N`.

## Main statements

* `Published2.Links.FormalUh.reduction_surjective`,
  `Published2.Links.FormalUh.reduction_eq_zero_iff`: it is the quotient by `h ^ N`.
* `Published2.Links.FormalUh.reduction_K`, `Published2.Links.FormalUh.reduction_K_inv`: the elements
  `K_i`.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i) (N : ℕ)

/-- The projection of the official `h`-adic quantum group `U_h` to the quantum group modulo `ℏ ^ N`
of the proofs, sending `E_i`, `F_i` and `H_i` to the classes of these symbols. -/
def reduction : UhB k C (halfParameter k) →+* Truncation C.toOther.a d N :=
  (truncProj C.toOther.a d N).toRingHom.comp (equiv hd).symm.toRingEquiv.toRingHom

theorem reduction_equiv_mk (u : PowerSeries (Free I k)) :
    reduction hd N (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)) =
      truncMk C.toOther.a d N u :=
  (congrArg (truncProj C.toOther.a d N) ((equiv hd).symm_apply_apply
    (Canon.FormalQuantumGroup.mk C.toOther.a d u))).trans (truncProj_mk u)

/-- Every element of the official quantum group is the class of a series over the symbols. -/
theorem exists_equiv_mk_eq (x : UhB k C (halfParameter k)) :
    ∃ u, equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u) = x := by
  obtain ⟨y, rfl⟩ := (equiv hd).surjective x
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) y
  exact ⟨u, rfl⟩

theorem reduction_surjective : Function.Surjective (reduction hd N) := fun x => by
  obtain ⟨u, rfl⟩ := truncMk_surjective x
  exact ⟨_, reduction_equiv_mk hd N u⟩

/-- The projection takes series of scalars modulo `ℏ ^ N`. -/
theorem reduction_smul (r : k⟦X⟧) (x : UhB k C (halfParameter k)) :
    reduction hd N (r • x) = (Ideal.Quotient.mk _ r : TruncScalar k N) • reduction hd N x := by
  obtain ⟨u, rfl⟩ := exists_equiv_mk_eq hd x
  rw [← map_smul, Algebra.smul_def, Algebra.smul_def, algebraMap_truncation]
  refine (reduction_equiv_mk hd N (scalarSeries r * u)).trans ?_
  rw [map_mul, reduction_equiv_mk]

/-- The projection kills exactly the multiples of `h ^ N`. -/
theorem reduction_eq_zero_iff (x : UhB k C (halfParameter k)) :
    reduction hd N x = 0 ↔ ∃ y, x = (X : k⟦X⟧) ^ N • y := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := exists_equiv_mk_eq hd x
    rw [reduction_equiv_mk, ← map_zero (truncMk C.toOther.a d N), truncMk_eq_iff, sub_zero] at h
    obtain ⟨y, hy⟩ := exists_smul_eq_of_mem_truncIdeal h
    exact ⟨equiv hd y, by rw [hy, map_smul]⟩
  · rintro ⟨y, rfl⟩
    rw [reduction_smul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact zero_smul (TruncScalar k N) (reduction hd N y)

/-- **The elements `K_i` agree.** The element `K_i` of the quantum group modulo `ℏ ^ N` in the
proofs is the class of the official `K_i`. -/
theorem reduction_K (i : I) :
    reduction hd N (UhB.K k C (halfParameter k) i) = truncK C.toOther.a d N i (freeH i) := by
  rw [← equiv_K hd, reduction_equiv_mk]
  rfl

/-- The element `K_i⁻¹` of the quantum group modulo `ℏ ^ N` in the proofs is the class of the
inverse of the official `K_i`. -/
theorem reduction_K_inv (i : I) :
    reduction hd N ((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) =
      truncK C.toOther.a d N i (-freeH i) := by
  rw [← equiv_K_inv hd, reduction_equiv_mk]
  rfl

end Published2.Links.FormalUh
