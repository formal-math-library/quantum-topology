/-
The torus of the adjoint group and the image of the dual group in it.
-/
import Canon.Lemmas.QuantumGroup.DualPoissonGroupSL2
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreAutomorphism
import Canon.QuantumGroup.DualPoissonGroup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Torus elements and the big cell of the adjoint group

A torus element is determined by its values at the simple roots, and for a Cartan datum all
values occur. The point `(u₊ t, u₋ t⁻¹)` of the dual group goes under `(g, h) ↦ g h⁻¹` to
`u₊ t ^ 2 u₋⁻¹`, so the image is the big cell `U₊ T U₋`.

* `FurtherTheory.DualPoissonTorus.isTorusElement_unique`, `exists_isTorusElement`.
* `FurtherTheory.DualPoissonTorus.image_eq_bigCell`: the image of the dual group.
-/

noncomputable section

open CartanMatrix

namespace FurtherTheory.DualPoissonTorus

variable {I : Type*} [DecidableEq I]

/-- A torus element is determined by its values. -/
theorem isTorusElement_unique {A : Matrix I I ℤ} {c : I → ℂˣ}
    {t t' : Module.End ℂ (Matrix.ToLieAlgebra ℂ A)} (ht : IsTorusElement A c t)
    (ht' : IsTorusElement A c t') : t = t' := by
  have hE : ∀ i, t (serreE A i) = t' (serreE A i) := fun i => by rw [(ht.2 i).1, (ht'.2 i).1]
  have hF : ∀ i, t (serreF A i) = t' (serreF A i) := fun i => by rw [(ht.2 i).2, (ht'.2 i).2]
  refine LinearMap.ext fun x => (serre_eq_top A (LinearMap.eqLocus t t') (fun i => ?_) hE hF
    fun a ha b hb => ?_).ge Submodule.mem_top (x := x)
  · change t _ = t' _
    rw [show serreH A i = ⁅serreE A i, serreF A i⁆ by rw [serre_lie_E_F, if_pos rfl], ht.1, ht'.1,
      hE, hF]
  · change t _ = t' _
    change t a = t' a at ha
    change t b = t' b at hb
    rw [ht.1, ht'.1, ha, hb]

/-- The identity is the torus element with trivial values. -/
theorem isTorusElement_one {A : Matrix I I ℤ} :
    IsTorusElement A 1 (1 : Module.End ℂ (Matrix.ToLieAlgebra ℂ A)) :=
  ⟨fun _ _ => rfl, fun i => by simp⟩

variable (C : QuantumGroup.CartanDatum I)

/-- Every family of values at the simple roots is the one of a torus element. -/
theorem exists_isTorusElement (c : I → ℂˣ) : ∃ t, IsTorusElement C.cartan c t := by
  obtain ⟨a, ha⟩ := C.exists_lieHom_scale (fun i => (c i : ℂ)) fun i => (c i).ne_zero
  refine ⟨(a : _ →ₗ[ℂ] _), fun x y => a.map_lie x y, fun i => ⟨(ha i).1, ?_⟩⟩
  rw [Units.val_inv_eq_inv_val]
  exact (ha i).2.1

/-- The negative of an element of a subalgebra exponentiates to the inverse. -/
theorem exists_unipotent_inverse {A : Matrix I I ℤ}
    {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ A)}
    {u : Module.End ℂ (Matrix.ToLieAlgebra ℂ A)} (hu : IsUnipotentElement A n u) :
    ∃ u', IsUnipotentElement A n u' ∧ u * u' = 1 ∧ u' * u = 1 := by
  let : Module ℚ (Module.End ℂ (Matrix.ToLieAlgebra ℂ A)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨x, hx, hn, rfl⟩ := hu
  refine ⟨_, ⟨-x, neg_mem hx, by rw [map_neg]; exact hn.neg, rfl⟩, ?_, ?_⟩
  · rw [map_neg]; exact IsNilpotent.exp_mul_exp_neg_self hn
  · rw [map_neg]; exact IsNilpotent.exp_neg_mul_exp_self hn

omit [DecidableEq I] in
/-- The values have square roots. -/
theorem exists_sq_eq (c : I → ℂˣ) : ∃ e : I → ℂˣ, e * e = c := by
  choose r hr using fun i => IsAlgClosed.exists_eq_mul_self (c i : ℂ)
  exact ⟨fun i => Units.mk0 (r i) fun h => (c i).ne_zero (by rw [hr i, h, mul_zero]),
    funext fun i => Units.ext (hr i).symm⟩

/-- **The image of the dual group is the big cell.** The elements `g = g₊ g₋⁻¹`, for `(g₊, g₋)`
in the dual group, are the products `u₊ t u₋` with `u_±` unipotent and `t` in the torus. -/
theorem image_eq_bigCell :
    {g | ∃ q ∈ dualGroup C.cartan, g * q.2 = q.1} =
      {g | ∃ u c t v, IsUnipotentElement C.cartan (posNilradical C.cartan) u ∧
        IsTorusElement C.cartan c t ∧
          IsUnipotentElement C.cartan (negNilradical C.cartan) v ∧ g = u * t * v} := by
  ext g
  constructor
  · rintro ⟨_, ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩, hg⟩
    obtain ⟨v', hv', hvv', -⟩ := exists_unipotent_inverse hv
    have h1 : t' * t = 1 := by
      refine isTorusElement_unique ?_ isTorusElement_one
      convert ht'.mul ht using 1
      funext i
      simp
    have h2 : IsTorusElement C.cartan (c * c) (t * t) := ht.mul ht
    refine ⟨u, c * c, t * t, v', hu, h2, hv', ?_⟩
    calc g = g * (v * (t' * t) * v') := by rw [h1, mul_one, hvv', mul_one]
      _ = g * (v * t') * t * v' := by simp only [mul_assoc]
      _ = u * (t * t) * v' := by rw [hg]; simp only [mul_assoc]
  · rintro ⟨u, c, T, v, hu, hT, hv, rfl⟩
    obtain ⟨v', hv', hvv', -⟩ := exists_unipotent_inverse hv
    obtain ⟨e, he⟩ := exists_sq_eq c
    obtain ⟨t, ht⟩ := exists_isTorusElement C e
    obtain ⟨t', ht'⟩ := exists_isTorusElement C fun i => (e i)⁻¹
    have h1 : T * t' = t := by
      refine isTorusElement_unique ?_ ht
      convert hT.mul ht' using 1
      funext i
      simp [← he]
    refine ⟨(u * t, v' * t'), ⟨e, u, t, v', t', hu, ht, hv', ht', rfl⟩, ?_⟩
    calc u * T * v * (v' * t') = u * T * (v * v') * t' := by simp only [mul_assoc]
      _ = u * t := by rw [hvv', mul_one, mul_assoc, h1]

end FurtherTheory.DualPoissonTorus

end
