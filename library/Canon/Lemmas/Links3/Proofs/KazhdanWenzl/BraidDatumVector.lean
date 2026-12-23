import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Instances.Vector
import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidDatumKauffman
import Canon.Published3.YangBaxter.VectorOperator

/-!
# The braiding datum of a vector representation

The proofs describe the vector representation of the quantum group of `so_n` or `sp_n` by arrays of
coefficients: `KazhdanWenzl.BraidDatum.vectorCrossing`, `vectorCap` and `vectorCharge`. For a
complex parameter they are parts of the braiding datum `KazhdanWenzl.BraidDatum.ofVector`. The
official notions are the matrix `YangBaxter.vectorBraiding` and the Kauffman braiding
`Published3.vectorKauffman`.

## Main results

In the namespace `Published3.Links.BraidDatum`:

* `vectorCrossing_apply`, `vectorCap_apply`, `charge_vectorKauffman_apply`: the coefficients.
* `toKauffman_ofVector`, `toKauffman_orth`: the braiding data give the official Kauffman braidings.
-/

noncomputable section

open KazhdanWenzl KazhdanWenzl.WordArray
open scoped TensorProduct

namespace Published3.Links.BraidDatum

variable {ε : ℤˣ} {n : ℕ}

section Formulas

variable {k : Type*} [Field k]

/-- The crossing of the proofs has the entries of the official braiding matrix, and it is zero at
all words that do not have two letters. -/
theorem vectorCrossing_apply (q : k) :
    (∀ x y u v : Fin n, BraidDatum.vectorCrossing ε n q [u, v] [x, y] =
      YangBaxter.vectorBraiding ε n q (x, y) (u, v)) ∧
        BraidDatum.vectorCrossing ε n q ∈ space k (Fin n) 2 2 :=
  ⟨fun _ _ _ _ => rfl, crossingArr_mem _⟩

/-- The cap of the proofs has the values of the official cap on basis vectors, and it is zero at all
other words. -/
theorem vectorCap_apply (q : kˣ) (h : ε = 1 ∨ Even n) :
    (∀ x y, BraidDatum.vectorCap ε n (q : k) [x, y] [] =
      (vectorKauffman ε n q h).cap (Pi.single x 1 ⊗ₜ Pi.single y 1)) ∧
        BraidDatum.vectorCap ε n (q : k) ∈ space k (Fin n) 2 0 :=
  ⟨fun x y => (vectorCap_single x y).symm, capArr_mem _⟩

/-- The official charge multiplies the basis vectors by the charges of the proofs. -/
theorem charge_vectorKauffman_apply (q : kˣ) (h : ε = 1 ∨ Even n) (v : Fin n → k) (i : Fin n) :
    (vectorKauffman ε n q h).charge v i = BraidDatum.vectorCharge ε n (q : k) i * v i :=
  congrFun (charge_vectorKauffman ε n q h v) i

/-- Kauffman braidings with the same crossing, cup and cap are equal. -/
private theorem eq_cast {V : Type*} [AddCommGroup V] [Module k V] {q r r' : kˣ} (h : r' = r)
    {D : KauffmanBraiding k V q r} {D' : KauffmanBraiding k V q r'} (h1 : D.crossing = D'.crossing)
    (h2 : D.cup = D'.cup) (h3 : D.cap = D'.cap) : D = h ▸ D' := by
  subst h
  cases D
  cases D'
  cases h1
  cases h2
  cases h3
  rfl

/-- A braiding datum with the tensors of a vector representation gives the official Kauffman
braiding of this representation. -/
private theorem toKauffman_eq {P : TubaWenzl.Param k} (B : BraidDatum P (Fin n))
    (h : ε = 1 ∨ Even n) (hr : vectorTwist ε n P.q = P.r)
    (hX : B.X = BraidDatum.vectorCrossing ε n (P.q : k))
    (hC : B.C = BraidDatum.vectorCup ε n (P.q : k))
    (hD : B.D = BraidDatum.vectorCap ε n (P.q : k)) :
    toKauffman B = hr ▸ vectorKauffman ε n P.q h := by
  let b := (Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))
  refine eq_cast hr (LinearEquiv.toLinearMap_injective (b.ext fun p => ?_)) ?_ (b.ext fun p => ?_)
  · rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]
    refine (toKauffman_crossing _ _ _).trans
      (Eq.trans ?_ (vectorCrossing_single P.q.ne_zero h _ _).symm)
    rw [Fintype.sum_prod_type, hX]
    rfl
  · rw [toKauffman_cup, Finset.sum_comm, hC]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ∑ x, (if x = Fin.rev y then YangBaxter.vectorWeight ε n (P.q : k) y else 0) •
      (Pi.single x 1 ⊗ₜ[k] Pi.single y 1) = _
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]
    refine (toKauffman_cap _ _ _).trans (Eq.trans ?_ (vectorCap_single _ _).symm)
    rw [hD]
    rfl

end Formulas

/-- The coordinate data of the symplectic series have an even dimension. -/
private theorem even_of_isVector {q : ℂ} {d : BMW.Datum ℂ ℂ (Fin n)} (hd : BMW.IsVector ε n q d) :
    ε = 1 ∨ Even n := by
  refine (Int.units_eq_one_or ε).imp_right fun hε => Nat.not_odd_iff_even.1 fun ⟨r, hr⟩ => ?_
  subst hr hε
  let i : Fin (2 * r + 1) := ⟨r, by omega⟩
  have hi : Fin.rev i = i := Fin.ext (by simp [i]; omega)
  have hw : YangBaxter.vectorWeight (-1) (2 * r + 1) q i = 1 := if_pos le_rfl
  have hρ : YangBaxter.vectorRho (-1) (2 * r + 1) i = 0 := by simp [YangBaxter.vectorRho, i]
  have h := d.charge i i
  norm_num [hd.C_eq, hd.D_eq, hd.μ_eq, hi, hw, hρ] at h

/-- **Vector representations.** The braiding datum of a vector representation gives the official
Kauffman braiding of this representation. -/
theorem toKauffman_ofVector (P : TubaWenzl.Param ℂ)
    (hgen : ∀ q : ℂ, q ≠ 0 → q ^ 2 - 1 ≠ 0 → ∃ d : BMW.Datum ℂ ℂ (Fin n), BMW.IsVector ε n q d)
    {m : ℕ} (hm : (m : ℤ) = n - ε) (hr : (P.r : ℂ) = ((ε : ℤ) : ℂ) * (P.q : ℂ) ^ m)
    (hd : P.d = 1 + ((ε : ℤ) : ℂ) * TubaWenzl.qInt P.q m) :
    ∃ (h : ε = 1 ∨ Even n) (hr' : vectorTwist ε n P.q = P.r),
      toKauffman (BraidDatum.ofVector P hgen hm hr hd) = hr' ▸ vectorKauffman ε n P.q h := by
  obtain ⟨d, hd'⟩ := hgen 2 two_ne_zero (by norm_num)
  refine ⟨even_of_isVector hd', Units.ext ?_, toKauffman_eq _ _ _ rfl rfl rfl⟩
  rw [hr, vectorTwist, ← hm, zpow_natCast]
  simp [signUnit]

/-- **The orthogonal series.** The braiding datum of the orthogonal group of `N × N` matrices gives
the official Kauffman braiding of the vector representation of `so_N`. -/
theorem toKauffman_orth {N : ℕ} (hN : 1 ≤ N) (q : ℂˣ) (h : 1 + TubaWenzl.qInt q (N - 1) ≠ 0) :
    ∃ hr : vectorTwist 1 N q = (TubaWenzl.Param.orth N q h).r,
      toKauffman (BraidDatum.orth hN q h) = hr ▸ vectorKauffman 1 N q (Or.inl rfl) := by
  refine ⟨?_, toKauffman_eq _ _ _ rfl rfl rfl⟩
  rw [vectorTwist, signUnit, map_one, one_mul, Units.val_one, ← Nat.cast_one (R := ℤ),
    ← Nat.cast_sub hN, zpow_natCast]
  rfl

end Published3.Links.BraidDatum
