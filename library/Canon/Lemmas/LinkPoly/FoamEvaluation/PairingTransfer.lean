/-
Comparing two universal constructions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.UniversalConstruction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Comparison of two universal constructions

A pairing that is a sum over finitely many colourings vanishes on every Gram determinant with more
rows than colourings.  So dual families with as many members as there are colourings expand the
pairing, also after a specialisation (`LinkPoly.UniversalConstruction.pairing_eq_sum_of_dual`).

When the dual families come from the cobordisms of another universal construction, along maps that
keep the pairing, the quotients of the two agree
(`LinkPoly.UniversalConstruction.descendEquiv`).
-/

open Matrix

/-- A product of matrices through fewer indices has determinant zero. -/
theorem Matrix.det_mul_eq_zero_of_card_lt {K m n : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype n] (h : Fintype.card n < Fintype.card m) (A : Matrix m n K) (B : Matrix n m K) :
    (A * B).det = 0 := by
  by_contra hne
  have h₁ := rank_of_isUnit (A * B) ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  have h₂ := (rank_mul_le_left A B).trans (rank_le_card_width A)
  omega

namespace LinkPoly.UniversalConstruction

/-- **Dual families split a pairing of small rank.**  Let `B` be a sum over the colourings in `I`,
with values in the field `K`, and let `x`, `y` be dual to each other after the specialisation `π`.
If they have at least as many members as there are colourings, the specialised pairing expands in
them. -/
theorem pairing_eq_sum_of_dual {R R₀ K S T I J : Type*} [CommRing R] [CommRing R₀] [Field K]
    [Fintype I] [Fintype J] [DecidableEq J] (hIJ : Fintype.card I ≤ Fintype.card J) (φ : R →+* K)
    (hφ : Function.Injective φ) (π : R →+* R₀) (B : S → T → R) (a : S → I → K) (b : T → I → K)
    (hB : ∀ u v, φ (B u v) = a u ⬝ᵥ b v) (x : J → S) (y : J → T)
    (hxy : ∀ j j', π (B (x j) (y j')) = if j = j' then 1 else 0) (u : S) (v : T) :
    π (B u v) = ∑ j, π (B u (y j)) * π (B (x j) v) := by
  let M : Matrix (J ⊕ Unit) (J ⊕ Unit) R := .of fun p q =>
    B (Sum.elim x (fun _ => u) p) (Sum.elim y (fun _ => v) q)
  have hM : M.det = 0 := hφ <| by
    rw [RingHom.map_det, map_zero, ← det_mul_eq_zero_of_card_lt (K := K) (m := J ⊕ Unit) (n := I)
      (by rw [Fintype.card_sum, Fintype.card_unit]; omega)
      (.of fun p => a (Sum.elim x (fun _ => u) p)) (.of fun i q => b (Sum.elim y (fun _ => v) q) i)]
    exact congrArg det (Matrix.ext fun p q => hB _ _)
  have h₀ : π.mapMatrix M = fromBlocks 1 (.of fun j _ => π (B (x j) v))
      (.of fun _ j => π (B u (y j))) (.of fun _ _ => π (B u v)) := by
    ext p q
    rcases p with p | p <;> rcases q with q | q
    · simpa [M, one_apply] using hxy p q
    all_goals rfl
  have h₁ := congrArg π hM
  rw [RingHom.map_det, h₀, det_fromBlocks_one₁₁, map_zero, det_unique] at h₁
  simpa [Matrix.mul_apply, sub_eq_zero] using h₁

variable {R S T S' T' P : Type*} [CommRing R] [AddCommGroup S] [Module R S] [AddCommGroup T]
  [Module R T] [AddCommGroup S'] [Module R S'] [AddCommGroup T'] [Module R T'] [AddCommGroup P]
  [Module R P] (B : S →ₗ[R] T →ₗ[R] P) (B' : S' →ₗ[R] T' →ₗ[R] P) (f : S →ₗ[R] S')
  (g : T →ₗ[R] T')

/-- **Two universal constructions agree** when the maps `f` and `g` between their cobordisms keep
the pairings and every cobordism of the second pairs like an image. -/
noncomputable def descendEquiv (h : ∀ u v, B' (f u) (g v) = B u v)
    (hf : ∀ u', ∃ u, ∀ v', B' u' v' = B' (f u) v')
    (hg : ∀ v', ∃ v, ∀ u, B' (f u) v' = B' (f u) (g v)) :
    (S ⧸ LinearMap.ker B) ≃ₗ[R] S' ⧸ LinearMap.ker B' :=
  LinearEquiv.ofBijective (descend B B' f fun v' => (hg v').imp fun v hv u => by rw [hv, h]) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q => ?_, fun q => ?_⟩
    · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [descend_mk, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_ker, LinearMap.mem_ker]
      intro hu
      ext v
      rw [← h, hu]
      rfl
    · obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨u, hu⟩ := hf u'
      exact ⟨Submodule.Quotient.mk u, (mk_eq_mk_iff B' _ _).2 fun v' => (hu v').symm⟩

@[simp]
theorem descendEquiv_mk (h : ∀ u v, B' (f u) (g v) = B u v)
    (hf : ∀ u', ∃ u, ∀ v', B' u' v' = B' (f u) v')
    (hg : ∀ v', ∃ v, ∀ u, B' (f u) v' = B' (f u) (g v)) (u : S) :
    descendEquiv B B' f g h hf hg (Submodule.Quotient.mk u) = Submodule.Quotient.mk (f u) :=
  rfl

end LinkPoly.UniversalConstruction
