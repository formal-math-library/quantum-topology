/-
The scalars of the moment map on a subrepresentation.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.MomentDeterminant
import Canon.Lemmas.ShortProofs.QuiverStability.Destabilisation

/-!
# Subrepresentations over a scalar value of the moment map

If the moment map of a representation is the scalar `g v` at every vertex `v`, then the product of
the `g v ^ dim U v` is one for every subrepresentation `U`.

## Main results

* `FurtherProofs.QuiverAzumaya.prod_pow_eq_one_of_hom`: for an embedded representation.
* `FurtherProofs.QuiverAzumaya.prod_pow_card_eq_one`: for coordinate subspaces in some bases.
-/

noncomputable section

universe u v

open Matrix

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverStability

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]
  {d d' : Q.I₀ → ℕ} (c : k) {G : Q.MatrixFamily d B} {G' : Q.MatrixFamily d' B}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

/-- **The scalars of the moment map on an embedded representation.** -/
theorem prod_pow_eq_one_of_hom (hs : ∀ e, sourceFactor c G e * Gs e = 1)
    (ht : ∀ e, targetFactor c G e * Gt e = 1) {T : ∀ v, Matrix (Fin (d' v)) (Fin (d v)) B}
    {T' : ∀ v, Matrix (Fin (d v)) (Fin (d' v)) B} (hT' : ∀ v, T v * T' v = 1)
    (hT : ∀ x, T (Q.doubledSource x) * G x = G' x * T (Q.doubledTarget x)) {g : Q.I₀ → B}
    (hg : ∀ v, momentProduct c G Gs Gt v = g v • (1 : Matrix (Fin (d v)) (Fin (d v)) B)) :
    ∏ v, g v ^ d' v = 1 := by
  have hs' : ∀ e, sourceFactor c G' e * (T (Q.s e) * Gs e * T' (Q.s e)) = 1 := fun e => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_sourceFactor c (hT (.inl e)) (hT (.inr e)),
      Matrix.mul_assoc (T _), hs, Matrix.mul_one, hT']
  have ht' : ∀ e, targetFactor c G' e * (T (Q.t e) * Gt e * T' (Q.t e)) = 1 := fun e => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_targetFactor c (hT (.inl e)) (hT (.inr e)),
      Matrix.mul_assoc (T _), ht, Matrix.mul_one, hT']
  have hμ : ∀ v, momentProduct c G' (fun e => T (Q.s e) * Gs e * T' (Q.s e))
      (fun e => T (Q.t e) * Gt e * T' (Q.t e)) v =
        g v • (1 : Matrix (Fin (d' v)) (Fin (d' v)) B) := fun v => by
    have h := mul_momentProduct c hT hs ht (fun e => mul_eq_one_comm.1 (hs' e))
      (fun e => mul_eq_one_comm.1 (ht' e)) v
    rw [← Matrix.mul_one (momentProduct c G' _ _ v), ← hT' v, ← Matrix.mul_assoc, ← h, hg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [← prod_det_momentProduct c G' _ _ hs' ht']
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hμ, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- A sum of terms that vanish outside a set of indices, over the elements of the set in order. -/
theorem sum_eq_sum_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) {F : Fin n → ℂ}
    (hF : ∀ l ∉ S, F l = 0) : ∑ l, F l = ∑ i, F (S.orderEmbOfFin rfl i) := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ => hF l]
  exact (congrArg (fun T : Finset (Fin n) => ∑ l ∈ T, F l)
    (Finset.map_orderEmbOfFin_univ S rfl)).symm.trans (Finset.sum_map _ _ _)

/-- **The scalars of the moment map on coordinate subspaces**, preserved after a change of
basis. -/
theorem prod_pow_card_eq_one {y : Q.Entry d → ℂ}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) ℂ}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) ℂ}
    (hs : ∀ e, sourceFactor (1 : ℂ) (arrowMatrix y) e * Gs e = 1)
    (ht : ∀ e, targetFactor (1 : ℂ) (arrowMatrix y) e * Gt e = 1) {g : Q.I₀ → ℂ}
    (hg : ∀ v, momentProduct (1 : ℂ) (arrowMatrix y) Gs Gt v =
      g v • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ))
    (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (S : ∀ v, Finset (Fin (d v)))
    (h : ∀ e : Q.Entry d, e.2.1 ∈ S (Q.doubledSource e.1) → e.2.2 ∉ S (Q.doubledTarget e.1) →
        conjugate (fun v => (k v : Matrix _ _ ℂ)) (fun v => ((k v)⁻¹ : (Matrix _ _ ℂ)ˣ)) y e = 0) :
    ∏ v, g v ^ (S v).card = 1 := by
  let ι : ∀ v, Fin (S v).card → Fin (d v) := fun v => (S v).orderEmbOfFin rfl
  have hι : ∀ v, Function.Injective (ι v) := fun v => ((S v).orderEmbOfFin rfl).injective
  have hιS : ∀ v i, ι v i ∈ S v := fun v i => Finset.orderEmbOfFin_mem _ _ _
  let C : ∀ x, Matrix (Fin (d (Q.doubledSource x))) (Fin (d (Q.doubledTarget x))) ℂ := fun x =>
    (k (Q.doubledSource x) : Matrix _ _ ℂ) * arrowMatrix y x *
      (((k (Q.doubledTarget x))⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ)
  refine prod_pow_eq_one_of_hom (d' := fun v => (S v).card) (1 : ℂ)
    (G' := fun x => (C x).submatrix (ι _) (ι _)) hs ht
    (T := fun v => (k v : Matrix _ _ ℂ).submatrix (ι v) id)
    (T' := fun v => (((k v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ).submatrix id (ι v))
    (fun v => ?_) (fun x => ?_) hg
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
    exact Matrix.submatrix_one _ (hι v)
  · have hC : (k (Q.doubledSource x) : Matrix _ _ ℂ) * arrowMatrix y x =
        C x * (k (Q.doubledTarget x) : Matrix _ _ ℂ) := by
      simp only [C, Matrix.mul_assoc, ← Units.val_mul]
      rw [inv_mul_cancel, Units.val_one, Matrix.mul_one]
    ext i j
    have e := congrFun (congrFun hC (ι _ i)) j
    refine Eq.trans ?_ (e.trans ?_)
    · simp [Matrix.mul_apply]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      exact sum_eq_sum_orderEmbOfFin (S _) fun l hl => by
        rw [show C x (ι _ i) l = 0 from h ⟨x, (ι _ i, l)⟩ (hιS _ i) hl, zero_mul]

end FurtherProofs.QuiverAzumaya

end
