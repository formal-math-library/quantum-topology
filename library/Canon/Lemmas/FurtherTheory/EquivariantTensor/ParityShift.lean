/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.TensorForms

/-!
# The exchange of the even and the odd part

Negating the sign of the grading changes neither the operators that fields define nor their
composites, so exchanging the even and the odd part is a functor on equivariant factorizations
that respects homotopies.

## Main results

* `FurtherTheory.EquivariantTensor.parityShift`: the functor.
* `FurtherTheory.EquivariantTensor.homotopic_parityShift`: it respects homotopies.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.EquivariantFactorization

namespace FurtherTheory.EquivariantTensor

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

section Neg

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup W''] [Module ℂ W''] {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {σ'' : W'' →ₗ[ℂ] W''}
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}
  {d : S.Field W W} {d' : S.Field W' W'} {m : Finset (Root n ℓ) → S.Point → W}

/-- Conjugation of linear maps by the signs does not change when both signs are negated. -/
theorem conjParity_neg : conjParity (-σ) (-σ') = conjParity σ σ' :=
  LinearMap.ext fun f => by ext w; simp

/-- The operator of a field does not change when both signs are negated. -/
theorem act_neg_sign (f : S.Field W W') : S.act (-σ) (-σ') f = S.act σ σ' f := by
  funext m
  rw [BorelSpace.act, BorelSpace.act, conjParity_neg]

/-- Composites of fields do not change when the signs are negated. -/
theorem compField_neg_sign (g : S.Field W' W'') (f : S.Field W W') :
    S.compField (-σ') (-σ'') g f = S.compField σ' σ'' g f := by
  rw [BorelSpace.compField, BorelSpace.compField, conjParity_neg]

/-- The total operator does not change when the sign is negated. -/
theorem totalOp_neg_sign : S.totalOp ρ (-σ) d = S.totalOp ρ σ d := by
  funext m
  rw [BorelSpace.totalOp, BorelSpace.totalOp, act_neg_sign]

/-- A homogeneous field is homogeneous of the same degree for the negated signs. -/
theorem isHomogeneous_neg_sign {p : ℤ} {f : S.Field W W'} (h : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S.IsHomogeneous ρ (-σ) ρ' (-σ') p f :=
  ⟨h.regular, fun T z w => by simp [h.parity T z w], h.equivariant⟩

/-- A field that commutes with total operators does so for the negated signs. -/
theorem comm_neg_sign {f : S.Field W W'}
    (h : S.act σ σ' f (S.totalOp ρ σ d m) = S.totalOp ρ' σ' d' (S.act σ σ' f m)) :
    S.act (-σ) (-σ') f (S.totalOp ρ (-σ) d m) =
      S.totalOp ρ' (-σ') d' (S.act (-σ) (-σ') f m) := by
  rwa [act_neg_sign, totalOp_neg_sign, totalOp_neg_sign]

/-- A homotopy is one for the negated signs. -/
theorem homotopy_neg_sign {f k : S.Field W W'} (h : S.act σ σ' f m =
      S.totalOp ρ' σ' d' (S.act σ σ' k m) + S.act σ σ' k (S.totalOp ρ σ d m)) :
    S.act (-σ) (-σ') f m = S.totalOp ρ' (-σ') d' (S.act (-σ) (-σ') k m) +
      S.act (-σ) (-σ') k (S.totalOp ρ (-σ) d m) := by
  rwa [act_neg_sign, act_neg_sign, totalOp_neg_sign, totalOp_neg_sign]

end Neg

/-- The functor that exchanges the even and the odd part. -/
def parityShift {E : S.Point → ℂ} :
    MixedFactorization S E ⥤ MixedFactorization S E where
  obj X := { X with
    sign := -X.sign
    sign_sign := fun w => by simp [X.sign_sign]
    sign_rep := fun h w => by simp [X.sign_rep]
    homogeneous := isHomogeneous_neg_sign X.homogeneous
    filtered := let ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := X.filtered
      ⟨N, Φ, h0, hN, ha, hr, fun k w hw => neg_mem (hs k w hw), hd⟩
    total_total := by rw [totalOp_neg_sign]; exact X.total_total }
  map f :=
    { field := f.field
      homogeneous := isHomogeneous_neg_sign f.homogeneous
      comm := fun m hm => comm_neg_sign (f.comm m hm) }
  map_id _ := rfl
  map_comp f g := Hom.ext (compField_neg_sign g.field f.field).symm

/-- Exchanging the parts keeps homotopies. -/
theorem homotopic_parityShift {E : S.Point → ℂ} {A B : MixedFactorization S E}
    {a b : A ⟶ B} (h : homotopic a b) : homotopic (parityShift.map a) (parityShift.map b) :=
  let ⟨k, hk, e⟩ := h
  ⟨k, isHomogeneous_neg_sign hk, fun m hm => homotopy_neg_sign (e m hm)⟩

end FurtherTheory.EquivariantTensor

end
