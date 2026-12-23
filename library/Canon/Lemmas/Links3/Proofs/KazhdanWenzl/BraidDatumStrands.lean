import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Strands
import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidDatumKauffman
import Canon.Lemmas.Links3.Proofs.YangBaxter.HeckeAction
import Canon.Published3.YangBaxter.BWMRepresentation

/-!
# The algebra of Birman, Wenzl and Murakami acting on words

A braiding datum on words in the letters `ι` lets the algebra of Birman, Wenzl and Murakami act by
arrays, by `KazhdanWenzl.BraidDatum.strandHom`. An array of degrees `m` and `n` lists the
coefficients of a linear map between the tensor powers of `V = ι → k`, and under this the action is
the official representation on `V^{⊗n}`.

## Main definitions

* `Published3.Links.BraidDatum.arrayOp`: the linear map of an array.
* `Published3.Links.BraidDatum.strandOp`: the endomorphisms of a degree as operators.

## Main results

* `Published3.Links.BraidDatum.arrayOp_placeVal`: an array on two neighbouring strands is an
  operator on two neighbouring factors.
* `Published3.Links.BraidDatum.strandOp_strandHom`: the two actions agree.
-/

noncomputable section

open KazhdanWenzl KazhdanWenzl.WordArray
open scoped TensorProduct

namespace Published3.Links.BraidDatum

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

variable (k ι) in
/-- The basis of a tensor power of `ι → k` by the words. -/
abbrev wordBasis (n : ℕ) : Module.Basis (Fin n → ι) k (⨂[k]^n (ι → k)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun k ι

/-- The linear map between tensor powers of `ι → k` whose coefficients are the entries of an
array. -/
def arrayOp (m n : ℕ) (f : Arr k ι) : (⨂[k]^m (ι → k)) →ₗ[k] ⨂[k]^n (ι → k) :=
  Matrix.toLin (wordBasis k ι m) (wordBasis k ι n)
    (Matrix.of fun L K => f (List.ofFn K) (List.ofFn L))

/-- A composite of arrays is a composite of linear maps. -/
theorem arrayOp_comp (m n p : ℕ) (f g : Arr k ι) :
    arrayOp m p (comp n f g) = arrayOp n p g ∘ₗ arrayOp m n f := by
  rw [arrayOp, arrayOp, arrayOp, ← Matrix.toLin_mul]
  congr 1
  ext L K
  simp [Matrix.mul_apply, comp_apply_ofFn, mul_comm]

/-- The identity array is the identity. -/
theorem arrayOp_one (n : ℕ) : arrayOp n n (one k ι n) = LinearMap.id := by
  rw [arrayOp, ← Matrix.toLin_one (wordBasis k ι n)]
  congr 1
  ext L K
  simp [one_apply, Matrix.one_apply, eq_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem take_ofFn_eq_iff {n : ℕ} (K L : Fin n → ι) (i : ℕ) :
    (List.ofFn K).take i = (List.ofFn L).take i ↔ ∀ j : Fin n, (j : ℕ) < i → K j = L j := by
  constructor
  · intro h j hj
    have := congrArg (fun l => l[(j : ℕ)]?) h
    simpa [List.getElem?_take, hj] using this
  · intro h
    refine List.ext_getElem (by simp) fun m h1 h2 => ?_
    simp only [List.length_take, List.length_ofFn, lt_inf_iff] at h1
    simpa using h ⟨m, h1.2⟩ h1.1

omit [Fintype ι] [DecidableEq ι] in
private theorem drop_ofFn_eq_iff {n : ℕ} (K L : Fin n → ι) (i : ℕ) :
    (List.ofFn K).drop i = (List.ofFn L).drop i ↔ ∀ j : Fin n, i ≤ j → K j = L j := by
  constructor
  · intro h j hj
    have := congrArg (fun l => l[(j : ℕ) - i]?) h
    simpa [List.getElem?_drop, Nat.add_sub_cancel' hj] using this
  · intro h
    refine List.ext_getElem (by simp) fun m h1 h2 => ?_
    simp only [List.length_drop, List.length_ofFn] at h1
    simpa using h ⟨i + m, by omega⟩ (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem take_two_drop_ofFn {n : ℕ} (K : Fin n → ι) {i : ℕ} (hi : i + 1 < n) :
    ((List.ofFn K).drop i).take 2 = [K ⟨i, by omega⟩, K ⟨i + 1, hi⟩] := by
  refine List.ext_getElem (by simp; omega) fun m h1 h2 => ?_
  simp only [List.length_cons, List.length_nil, zero_add] at h2
  interval_cases m <;> simp

/-- An array on the strands `i` and `i + 1`, counted from `0`, is an operator on these two tensor
factors. -/
theorem arrayOp_placeVal {n : ℕ} (i : Fin (n - 1)) (f : Arr k ι) :
    arrayOp n n (BraidDatum.placeVal i 2 n f) =
      TensorPower.adjacentOperator k (ι → k) n i (squareOp (Pi.basisFun k ι) (pairMatrix f)) := by
  refine (LinearMap.toMatrixAlgEquiv (wordBasis k ι n)).injective ?_
  have h1 : LinearMap.toMatrixAlgEquiv (wordBasis k ι n) (arrayOp n n (BraidDatum.placeVal i 2 n f))
      = Matrix.of fun L K => BraidDatum.placeVal i 2 n f (List.ofFn K) (List.ofFn L) :=
    LinearMap.toMatrix_toLin _ _ _
  have h2 : LinearMap.toMatrixAlgEquiv ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι))
      (squareOp (Pi.basisFun k ι) (pairMatrix f)) = pairMatrix f := LinearMap.toMatrix_toLin _ _ _
  rw [HeckeAction.toMatrix_adjacentOperator, h1, h2]
  ext L K
  have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  simp only [QuantumInvariant.IsLinkValue.siteOp, Matrix.of_apply, BraidDatum.placeVal, padL, padR,
    kron_apply, one_apply, take_two_drop_ofFn _ hi, take_ofFn_eq_iff, List.drop_drop,
    drop_ofFn_eq_iff, List.length_take, List.length_drop, List.length_ofFn]
  by_cases h : ∀ j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ).succ → L j = K j
  · rw [if_pos h, if_pos ⟨fun j hj => (h j (by omega) (by omega)).symm, by omega⟩,
      if_pos ⟨fun j hj => (h j (by omega) (by omega)).symm, by omega⟩, one_mul, mul_one]
    rfl
  · rw [if_neg h]
    split_ifs with h1 h2
    · refine absurd (fun j hj hj' => ?_) h
      rcases lt_or_gt_of_ne hj with hlt | hgt
      exacts [(h1.1 j hlt).symm, (h2.1 j (by omega)).symm]
    all_goals simp

variable {P : TubaWenzl.Param k} (B : BraidDatum P ι)

/-- The endomorphisms of the degree `n` as operators on the `n`-th tensor power. -/
def strandOp (n : ℕ) : CategoryTheory.End (B.obj n) →ₐ[k] Module.End k (⨂[k]^n (ι → k)) :=
  AlgHom.ofLinearMap
    { toFun := fun f => arrayOp n n f.1
      map_add' := fun f g => by
        rw [arrayOp, arrayOp, arrayOp, ← map_add]
        rfl
      map_smul' := fun c f => by
        rw [arrayOp, arrayOp, ← map_smul]
        rfl }
    (arrayOp_one n) fun f g => arrayOp_comp n n n g.1 f.1

/-- Equal parameters give the same algebra of Birman, Wenzl and Murakami. -/
private theorem exists_algEquiv {r : kˣ} {d d' z z' : k} (hd : d = d') (hz : z = z') (n : ℕ) :
    ∃ f : BWMAlgebra k r d z n ≃ₐ[k] BWMAlgebra k r d' z' n,
      (∀ i, f (BWMAlgebra.g r d z i).val = (BWMAlgebra.g r d' z' i).val) ∧
        ∀ i, f (BWMAlgebra.e r d z i) = BWMAlgebra.e r d' z' i := by
  subst hd hz
  exact ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl⟩

/-- **The algebra of Birman, Wenzl and Murakami on words.** Its action by arrays is the official
representation on a tensor power, for the Kauffman braiding of the datum. The parameters of the
algebra are written in two ways; the isomorphism `f` is the identity on generators. -/
theorem strandOp_strandHom (n : ℕ) :
    ∃ f : BWMAlgebra k P.r P.d (-P.eta) n ≃ₐ[k]
        BWMAlgebra k P.r ((toKauffman B).cap (toKauffman B).cup) ((P.q : k)⁻¹ - P.q) n,
      (∀ i, f (BWMAlgebra.g P.r P.d (-P.eta) i).val = (BWMAlgebra.g P.r _ _ i).val) ∧
      (∀ i, f (BWMAlgebra.e P.r P.d (-P.eta) i) = BWMAlgebra.e P.r _ _ i) ∧
      ∀ x, strandOp B n (B.strandHom n x) = (toKauffman B).bwmRepresentation n (f x) := by
  obtain ⟨f, hg, he⟩ := exists_algEquiv (r := P.r) (toKauffman_cap_cup B).symm
    (show -P.eta = (P.q : k)⁻¹ - P.q from neg_sub _ _) n
  suffices h : (strandOp B n).comp (B.strandHom n) =
      ((toKauffman B).bwmRepresentation n).comp f.toAlgHom from
    ⟨f, hg, he, fun x => DFunLike.congr_fun h x⟩
  refine BWMAlgebra.algHom_ext (lam := P.r) (δ := P.d) (z := -P.eta)
    (A := Module.End k (⨂[k]^n (ι → k))) (fun i => ?_) fun i => ?_
  · have h1 : strandOp B n (B.gStrand i) =
        TensorPower.adjacentOperator k (ι → k) n i (toKauffman B).crossing.toLinearMap :=
      arrayOp_placeVal i B.X
    have h2 : (toKauffman B).bwmRepresentation n (BWMAlgebra.g P.r _ _ i).val =
        TensorPower.adjacentOperator k (ι → k) n i (toKauffman B).crossing.toLinearMap :=
      BWMAlgebra.lift_g _ i
    change strandOp B n (B.strandHom n (BWMAlgebra.g P.r P.d (-P.eta) i).val) =
      (toKauffman B).bwmRepresentation n (f (BWMAlgebra.g P.r P.d (-P.eta) i).val)
    rw [B.strandHom_g, h1, hg, h2]
  · have h1 : strandOp B n (B.eStrand i) =
        TensorPower.adjacentOperator k (ι → k) n i
          ((toKauffman B).cap.smulRight (toKauffman B).cup) :=
      (arrayOp_placeVal i B.cupCap).trans (congrArg _ (squareOp_cupCap B))
    have h2 : (toKauffman B).bwmRepresentation n (BWMAlgebra.e P.r _ _ i) =
        TensorPower.adjacentOperator k (ι → k) n i
          ((toKauffman B).cap.smulRight (toKauffman B).cup) :=
      BWMAlgebra.lift_e _ i
    change strandOp B n (B.strandHom n (BWMAlgebra.e P.r P.d (-P.eta) i)) =
      (toKauffman B).bwmRepresentation n (f (BWMAlgebra.e P.r P.d (-P.eta) i))
    rw [B.strandHom_e, h1, he, h2]

end Published3.Links.BraidDatum
