import Canon.Lemmas.BandInsulator.SymbolUnique
import Canon.Lemmas.FurtherTheory.BandInsulator.Cancellation
import Canon.Lemmas.FurtherTheory.BandInsulator.DirectSum

/-!
# Odd automorphisms as operators

A graded Bloch bundle has an odd automorphism exactly when the flattened Hamiltonian anticommutes
with an admissible flat Hamiltonian on the same system, the form in which a trivial system is
presented by an anticommuting matrix.  Equivalently a unitary operator of square `-1` with a
continuous Bloch symbol, the product of the two Hamiltonians, commutes with the representation and
turns the flattened Hamiltonian into its negative.

## Main results

* `FurtherTheory.BandInsulator.hasOddInvolution_iff_exists_anticommuting`: the anticommuting
  Hamiltonian.
* `Supplements.hasOddInvolution_iff_exists_isometry`: the unitary operator.
-/

noncomputable section

open KTheory Matrix Bundle AltlandZirnbauer FurtherTheory.BandInsulator
open scoped InnerProductSpace

namespace Supplements

/-- The negative of a sign field is one. -/
lemma isSign_neg {τ : EquivariantTwist} {n : Type} [Fintype n] [DecidableEq n] {B : BandFrame τ n}
    {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A) : B.IsSign fun x => -A x where
  odd := ⟨hA.odd.continuous.neg, fun x => by rw [Matrix.mul_neg, hA.odd.proj_mul],
    fun x => by rw [Matrix.neg_mul, hA.odd.mul_proj], fun e x => by
      rw [FreeFermion.cj_neg, Matrix.mul_neg, hA.odd.equiv, Matrix.neg_mul, smul_neg]⟩
  herm x := (hA.herm x).neg
  sq x := by rw [neg_mul_neg, hA.sq]

end Supplements

namespace FurtherTheory.BandInsulator

open FreeFermion (cj sgn)

/-- An odd automorphism gives a sign field anticommuting with the given one: its polar part. -/
lemma exists_anticommuting_of_hasOddInvolution {τ : EquivariantTwist} {n : Type} [Fintype n]
    [DecidableEq n] {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A)
    (h : (B.graded hA.odd hA.sq).HasOddInvolution) :
    ∃ K, B.IsSign K ∧ ∀ x, K x * A x = -(A x * K x) := by
  obtain ⟨q, hq⟩ := Supplements.hasOddInvolution_iff.1 h
  have hA' := (Supplements.isSign_neg hA).odd
  refine ⟨_, BandFrame.isSign_hermPart (B.isOddField_gradationField q) (B.gradationField_sq q),
    fun x => ?_⟩
  have key := BandFrame.polar_comm hA.odd hA' hA.herm (fun x => (hA.herm x).neg)
    (R := B.gradationField q) (fun x => Matrix.ext_of_mulVec_single fun i => ?_) x
  · rw [Matrix.neg_mul] at key
    exact key.symm
  · let v : B.twisted.bundle.E x := (B.P x).mulVecLin.rangeRestrict (Pi.single i 1)
    have hv : A x *ᵥ Pi.single i 1 = ((B.gradation hA.odd hA.sq).toFun x v).1 := by
      show _ = A x *ᵥ (B.P x *ᵥ Pi.single i 1)
      rw [mulVec_mulVec, hA.odd.mul_proj]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hv, BandFrame.gradationField,
      BandFrame.fieldOf_mulVec_coe, BandFrame.fieldOf_mulVec, neg_mulVec]
    exact (congrArg Subtype.val (hq x v)).symm

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- **Odd automorphisms are anticommuting Hamiltonians**: a Bloch transform of a system has an odd
automorphism exactly when the flattened Hamiltonian anticommutes with an admissible involution. -/
theorem hasOddInvolution_iff_exists_anticommuting (P : GappedSystem σ)
    {T : GradedTwistedBundle σ.twist (.trivial _)} (hT : P.IsBlochTransform T) :
    T.HasOddInvolution ↔ ∃ G : P.system.Hamiltonian, (∀ v, G.op (G.op v) = v) ∧
      ∀ v, G.op ((flatten P.hamiltonian).op v) = -(flatten P.hamiltonian).op (G.op v) := by
  have hF : ∀ χ, (flatten P.hamiltonian).field χ = P.hamiltonian.sign χ := fun χ =>
    field_ofField _ χ
  have hA := P.hamiltonian.isSign_sign
  constructor
  · intro h
    obtain ⟨K, hK, hKA⟩ := exists_anticommuting_of_hasOddInvolution hA
      ((GappedSystem.iso_of_isBlochTransform hT).hasOddInvolution h)
    refine ⟨ofField P.system hK.isGapped, op_op_eq_self fun χ => by
      rw [field_ofField]; exact hK.sq χ, fun v => P.system.frame.injective ?_⟩
    let L : C(σ.Torus, Matrix (Fin P.system.rank) (Fin P.system.rank) ℂ) :=
      ⟨fun χ => (ofField P.system hK.isGapped).field χ * (flatten P.hamiltonian).field χ,
        (ofField P.system hK.isGapped).field.continuous.matrix_mul
          (flatten P.hamiltonian).field.continuous⟩
    rw [map_neg, frame_op, frame_op, frame_op, frame_op, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, σ.mulOp_comp _ _ L fun _ => rfl,
      σ.mulOp_comp (flatten P.hamiltonian).field (ofField P.system hK.isGapped).field (-L)
        fun χ => ?_,
      ← neg_one_smul ℂ L, σ.mulOp_smul]
    · simp
    · show -((ofField P.system hK.isGapped).field χ * (flatten P.hamiltonian).field χ) = _
      rw [field_ofField, hF, hKA χ, neg_neg]
  · rintro ⟨G, hG, hGF⟩
    have hq : P.system.bandFrame.IsSign G.field :=
      ⟨G.isGapped_field.odd, G.isGapped_field.herm, fun χ => field_sq_of_op hG χ⟩
    refine (GappedSystem.iso_of_isBlochTransform hT).symm.hasOddInvolution
      (hasOddInvolution_of_anticommuting hA hq fun χ => ?_)
    let L : C(σ.Torus, Matrix (Fin P.system.rank) (Fin P.system.rank) ℂ) :=
      ⟨fun χ => G.field χ * (flatten P.hamiltonian).field χ,
        G.field.continuous.matrix_mul (flatten P.hamiltonian).field.continuous⟩
    let M : C(σ.Torus, Matrix (Fin P.system.rank) (Fin P.system.rank) ℂ) :=
      ⟨fun χ => -((flatten P.hamiltonian).field χ * G.field χ),
        ((flatten P.hamiltonian).field.continuous.matrix_mul G.field.continuous).neg⟩
    let M' : C(σ.Torus, Matrix (Fin P.system.rank) (Fin P.system.rank) ℂ) :=
      ⟨fun χ => (flatten P.hamiltonian).field χ * G.field χ,
        (flatten P.hamiltonian).field.continuous.matrix_mul G.field.continuous⟩
    have e : σ.mulOp L = σ.mulOp M := by
      refine ContinuousLinearMap.ext fun f => ?_
      rw [show M = (-1 : ℂ) • M' from ContinuousMap.ext fun χ => (neg_one_smul ℂ (M' χ)).symm,
        σ.mulOp_smul, ← σ.mulOp_comp _ _ L (fun _ => rfl), ← σ.mulOp_comp _ _ M' fun _ => rfl]
      have hb : ∀ (H : P.system.Hamiltonian), σ.mulOp H.field f = σ.mulOp H.field
          (P.system.frame (P.system.toSpace f)) := fun H => by
        rw [← H.inFrame_op, frame_op]
      rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hb, hb G, ← frame_op, ← frame_op, ← frame_op, ← frame_op, hGF, map_neg]
      simp
    have := DFunLike.congr_fun (σ.mulOp_injective e) χ
    have h' : G.field χ * (flatten P.hamiltonian).field χ =
        -((flatten P.hamiltonian).field χ * G.field χ) := this
    rw [hF χ] at h'
    exact h'

/-- A unitary of square `-1` that commutes with the representation and anticommutes with a flat
Hamiltonian gives an admissible involution: their product. -/
lemma exists_hamiltonian_of_isometry {S : LatticeSystem σ} {F : S.Hamiltonian}
    (hF : ∀ v, F.op (F.op v) = v) {u : S.space ≃ₗᵢ[ℂ] S.space}
    (hg : ∀ g v, u (S.rep g v) = S.rep g (u v)) (hu : ∀ v, u (u v) = -v)
    (ha : ∀ v, u (F.op v) = -F.op (u v)) (hU : ∃ U, σ.HasBlochSymbol 1 (S.inFrame u) U) :
    ∃ G : S.Hamiltonian, ∀ v, G.op v = u (F.op v) := by
  have hF' : ∀ v, F.op (u v) = -u (F.op v) := fun v => by rw [ha, neg_neg]
  let A : S.space →L[ℂ] S.space := u.toContinuousLinearEquiv.toContinuousLinearMap.comp F.op
  have hA : ∀ v, A v = u (F.op v) := fun _ => rfl
  have hAA : ∀ v, A (A v) = v := fun v => by rw [hA, hA, hF', hF, map_neg, hu, neg_neg]
  refine ⟨⟨A, fun v w => ?_, ?_, fun e v => ?_, ?_⟩, hA⟩
  · show ⟪u (F.op v), w⟫_ℂ = ⟪v, u (F.op w)⟫_ℂ
    have hw : w = u (-u w) := by rw [map_neg, hu, neg_neg]
    rw [hw, u.inner_map_map, ← hw, ha, inner_neg_right, inner_neg_right]
    exact congrArg _ (F.isSymmetric v (u w))
  · exact ⟨⟨A, A, ContinuousLinearMap.ext hAA, ContinuousLinearMap.ext hAA⟩, rfl⟩
  · rw [hA, hA, ← hg, F.rep_comm, map_smul]
  · obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := F.symbol
    have h := LatticeSymmetry.HasBlochSymbol.comp hU.op_add hU.op_smul hU.continuous_op hV.op_add
      hV.op_smul hV.continuous_op hU hV
    rw [mul_one] at h
    obtain ⟨K, hK, -⟩ := σ.exists_eq_symbolOp 1 h.op_add h.op_smul h.continuous_op h
    have hA' : S.inFrame A = σ.symbolOp 1 K := by
      rw [← hK]
      funext f
      exact (congrArg (fun v => S.frame (u v)) (S.toSpace_frame _)).symm
    have hs := σ.hasBlochSymbol_symbolOp 1 K
    simp only [LatticeSymmetry.anti, map_one, show decide ((1 : ℤˣ) = -1) = false from rfl] at hs
    exact ⟨⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (K χ)),
      (LinearMap.continuous_of_finiteDimensional
        ((toEuclideanLin (𝕜 := ℂ) (m := Fin S.rank) (n := Fin S.rank)).trans
          LinearMap.toContinuousLinearMap).toLinearMap).comp K.continuous⟩, hA' ▸ hs⟩

/-- The product of two anticommuting admissible involutions is a unitary operator of square `-1`
with a continuous Bloch symbol. -/
lemma exists_isometry_of_anticommuting {S : LatticeSystem σ} {F G : S.Hamiltonian}
    (hF : ∀ v, F.op (F.op v) = v) (hG : ∀ v, G.op (G.op v) = v)
    (ha : ∀ v, G.op (F.op v) = -F.op (G.op v)) :
    ∃ u : S.space ≃ₗᵢ[ℂ] S.space, (∀ g v, u (S.rep g v) = S.rep g (u v)) ∧ (∀ v, u (u v) = -v) ∧
      (∀ v, u (F.op v) = -F.op (u v)) ∧ ∃ U, σ.HasBlochSymbol 1 (S.inFrame u) U := by
  have hF' : ∀ v, F.op (G.op v) = -G.op (F.op v) := fun v => by rw [ha, neg_neg]
  have hn : ∀ {H : S.Hamiltonian}, (∀ v, H.op (H.op v) = v) → ∀ v, ‖H.op v‖ = ‖v‖ := by
    intro H hH v
    have h : ⟪H.op v, H.op v⟫_ℂ = ⟪v, v⟫_ℂ := (H.isSymmetric v (H.op v)).trans (by
      rw [ContinuousLinearMap.coe_coe, hH])
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)
  let u : S.space ≃ₗᵢ[ℂ] S.space :=
    { toFun := fun v => G.op (F.op v)
      invFun := fun v => F.op (G.op v)
      left_inv := fun v => (congrArg F.op (hG _)).trans (hF v)
      right_inv := fun v => (congrArg G.op (hF _)).trans (hG v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' := fun a v => by rw [map_smul, map_smul]; rfl
      norm_map' := fun v => (hn hG _).trans (hn hF v) }
  have hu : ∀ v, u v = G.op (F.op v) := fun _ => rfl
  refine ⟨u, fun g v => ?_, fun v => ?_, fun v => ?_, ?_⟩
  · rw [hu, hu, G.rep_comm, F.rep_comm, map_smul, smul_smul]
    rcases Int.units_eq_one_or (σ.hamiltonian (σ.extension.ext.rightHom g)) with h | h <;> simp [h]
  · rw [hu, hu, hF', hF, map_neg, hG]
  · rw [hu, hu, hF', hF, neg_neg]
  · obtain ⟨U, hU⟩ := G.symbol
    obtain ⟨V, hV⟩ := F.symbol
    have h := LatticeSymmetry.HasBlochSymbol.comp hU.op_add hU.op_smul hU.continuous_op hV.op_add
      hV.op_smul hV.continuous_op hU hV
    rw [mul_one] at h
    refine ⟨_, (?_ : (fun f => S.inFrame G.op (S.inFrame F.op f)) = S.inFrame u) ▸ h⟩
    funext f
    exact congrArg (fun v => S.frame (G.op v)) (S.toSpace_frame _)

end FurtherTheory.BandInsulator

/-- **Odd automorphisms are unitary operators**: a Bloch transform of a system has an odd
automorphism exactly when a unitary operator of square `-1` with a continuous Bloch symbol commutes
with the representation and anticommutes with the flattened Hamiltonian. -/
theorem Supplements.hasOddInvolution_iff_exists_isometry {d : ℕ} {σ : LatticeSymmetry d}
    (P : GappedSystem σ) {T : GradedTwistedBundle σ.twist (.trivial _)}
    (hT : P.IsBlochTransform T) :
    T.HasOddInvolution ↔ ∃ u : P.system.space ≃ₗᵢ[ℂ] P.system.space,
      (∀ g v, u (P.system.rep g v) = P.system.rep g (u v)) ∧ (∀ v, u (u v) = -v) ∧
      (∀ v, u ((flatten P.hamiltonian).op v) = -(flatten P.hamiltonian).op (u v)) ∧
      ∃ U, σ.HasBlochSymbol 1 (P.system.inFrame u) U := by
  have hF := flatten_flatten_apply P.hamiltonian
  rw [hasOddInvolution_iff_exists_anticommuting P hT]
  refine ⟨fun ⟨G, hG, h⟩ => exists_isometry_of_anticommuting hF hG h, fun ⟨u, hg, hu, ha, hU⟩ => ?_⟩
  obtain ⟨G, hG⟩ := exists_hamiltonian_of_isometry hF hg hu ha hU
  exact ⟨G, fun v => by rw [hG, hG, ha, hu, map_neg, neg_neg, hF],
    fun v => by rw [hG, hG, hF, ha, map_neg, neg_neg, hF]⟩

end
