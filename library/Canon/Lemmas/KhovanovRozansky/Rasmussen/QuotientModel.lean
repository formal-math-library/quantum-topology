import Canon.Lemmas.KhovanovRozansky.Rasmussen.QuotientHomology
import Canon.Lemmas.Soergel.Rasmussen.Total
import Canon.Lemmas.Soergel.Rasmussen.HomologyPlus
import Canon.Lemmas.Soergel.RouquierModel

/-!
# The cube of quotients and the Koszul chains of the model of the Rouquier complex

Let `θ` be an isomorphism of rational vector spaces from the model of the Rouquier complex of a
braid word `w` onto the product, over the resolutions `ε`, of the quotients of the polynomial
ring on the marks by the ideals `innerIdeal n w ε`, under which the left multiplication by a
variable is the multiplication by the mark of level `0`, the right multiplication is the
multiplication by the mark of the last level, the differential is the signed sum of the maps
`edgeMap`, and the bigrading is the one of the cube. Reading an element of the cube of quotients
set by set through `θ` is an isomorphism `chainEquiv θ` from the cube of quotients onto the
Koszul chains of the model. It carries the three differentials `d₊`, `d₋`, `d_v` of the cube of
quotients to the Koszul differential of Hochschild homology, the exterior multiplication by the
operators `π_i` and the signed differential of the model, and the pieces of the cube of
quotients to the pieces of the chains.

## Main definitions

* `KhovanovRozansky.Rasmussen.chainEquiv`: the isomorphism of the cube of quotients with the
  Koszul chains.

## Main results

* `KhovanovRozansky.Rasmussen.chainEquiv_dPlusQ`, `chainEquiv_dMinusQ`, `chainEquiv_dVertQ`: the
  three differentials.
* `KhovanovRozansky.Rasmussen.chainEquiv_mem_piece_iff`: the degrees of a coefficient.
* `KhovanovRozansky.Rasmussen.mem_quotPiece_iff_chainEquiv_mem`: the pieces of the cube of
  quotients are the pieces of the chains.
-/

namespace KhovanovRozansky
namespace Rasmussen

open MvPolynomial MatrixFactorization

variable {n : ℕ} {m : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- A polynomial acts on the quotient by the ideal of a resolution as the multiplication by its
class. -/
theorem smul_eq_mk_mul (ε : Fin w.length → Bool) (p : MvPolynomial (Mark w) ℚ)
    (q : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :
    p • q = Ideal.Quotient.mk (innerIdeal n w ε) p * q := by
  obtain ⟨q', rfl⟩ := Ideal.Quotient.mk_surjective q
  rfl

/-- A power of minus one in the polynomial ring acts on a quotient as the same power of minus
one in the integers. -/
theorem neg_one_pow_smul_eq (ε : Fin w.length → Bool) (a : ℕ)
    (q : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :
    ((-1 : MvPolynomial (Mark w) ℚ) ^ a) • q = ((-1 : ℤ) ^ a) • q := by
  rcases Nat.even_or_odd a with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]

variable (θ : (Soergel.rouquierModel ℚ m w).carrier ≃ₗ[ℚ]
  (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε))

/-- The isomorphism of the cube of quotients of a braid word with the Koszul chains of the model
of its Rouquier complex, for an isomorphism `θ` of the model with the product of the quotients:
the chain of an element `y` takes at a set `J` of positions the value whose image under `θ` is
the family of the coefficients of `y` at `J`. -/
noncomputable def chainEquiv : QuotientCubeSpace n w ≃ₗ[ℚ]
    (Finset (Fin m) → (Soergel.rouquierModel ℚ m w).carrier) where
  toFun y J := θ.symm fun ε => y ε J
  map_add' y y' := by
    funext J
    rw [Pi.add_apply, ← map_add]
    rfl
  map_smul' c y := by
    funext J
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    rfl
  invFun f ε J := θ (f J) ε
  left_inv y := by
    funext ε J
    simp
  right_inv f := by
    funext J
    simp

/-- The image under `θ` of the value of a chain at a set of positions. -/
theorem apply_chainEquiv (y : QuotientCubeSpace n w) (J : Finset (Fin m))
    (ε : Fin w.length → Bool) : θ (chainEquiv θ y J) ε = y ε J := by
  simp [chainEquiv]

/-- A chain vanishes at a set of positions exactly when all coefficients at the set vanish. -/
theorem chainEquiv_apply_eq_zero_iff (y : QuotientCubeSpace n w) (J : Finset (Fin m)) :
    chainEquiv θ y J = 0 ↔ ∀ ε, y ε J = 0 := by
  rw [← θ.map_eq_zero_iff]
  constructor
  · intro h ε
    rw [← apply_chainEquiv θ y J ε, h]
    rfl
  · intro h
    funext ε
    rw [apply_chainEquiv, h]
    rfl

variable {θ}

/-- If an endomorphism of the model acts through `θ` as the multiplication by a polynomial, its
powers act as the multiplication by the powers of the polynomial. -/
theorem apply_pow_of_apply {T : Module.End ℚ (Soergel.rouquierModel ℚ m w).carrier}
    {P : MvPolynomial (Mark w) ℚ} (h : ∀ u ε, θ (T u) ε = P • θ u ε) (k : ℕ)
    (u : (Soergel.rouquierModel ℚ m w).carrier) (ε : Fin w.length → Bool) :
    θ ((T ^ k) u) ε = P ^ k • θ u ε := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, mul_smul]

section Operators

variable
  (hl : ∀ s u ε, θ ((Soergel.rouquierModel ℚ m w).xl s u) ε =
    (X (outerMark w s) : MvPolynomial (Mark w) ℚ) • θ u ε)
  (hr : ∀ s u ε, θ ((Soergel.rouquierModel ℚ m w).xr s u) ε =
    (X (toLex (Fin.last w.length, s)) : MvPolynomial (Mark w) ℚ) • θ u ε)

include hl hr

/-- The operator `x_s ⊗ 1 - 1 ⊗ x_s` of the model acts through `θ` as the multiplication by the
second entry of the Koszul pair of the closing arc at the position `s`. -/
theorem apply_theta (s : Fin m) (u : (Soergel.rouquierModel ℚ m w).carrier)
    (ε : Fin w.length → Bool) :
    θ ((Soergel.rouquierModel ℚ m w).theta s u) ε =
      Ideal.Quotient.mk (innerIdeal n w ε) (rowPair n w X ε (outerMark w s)).2 * θ u ε := by
  rw [Soergel.BimoduleComplex.theta, LinearMap.sub_apply, map_sub, Pi.sub_apply, hl, hr,
    ← sub_smul, smul_eq_mk_mul]
  rfl

/-- The operator `π_s` of the model acts through `θ` as the multiplication by the first entry
of the Koszul pair of the closing arc at the position `s`. -/
theorem apply_arcOp (s : Fin m) (u : (Soergel.rouquierModel ℚ m w).carrier)
    (ε : Fin w.length → Bool) :
    θ ((Soergel.rouquierModel ℚ m w).arcOp n s u) ε =
      Ideal.Quotient.mk (innerIdeal n w ε) (rowPair n w X ε (outerMark w s)).1 * θ u ε := by
  have h : (rowPair n w (X : Mark w → MvPolynomial (Mark w) ℚ) ε (outerMark w s)).1 =
      ∑ k ∈ Finset.range (n + 1),
        X (outerMark w s) ^ k * X (toLex (Fin.last w.length, s)) ^ (n - k) := rfl
  rw [h, ← smul_eq_mk_mul, Finset.sum_smul, Soergel.BimoduleComplex.arcOp, LinearMap.sum_apply,
    map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Module.End.mul_apply, apply_pow_of_apply (hl s), apply_pow_of_apply (hr s), mul_smul]

/-- The isomorphism of the cube of quotients with the Koszul chains of the model carries `d₊`
to the Koszul differential of Hochschild homology. -/
theorem chainEquiv_dPlusQ (y : QuotientCubeSpace n w) :
    chainEquiv θ (dPlusQ n w y) =
      (Soergel.rouquierModel ℚ m w).hochschildDiff (chainEquiv θ y) := by
  funext J
  apply θ.injective
  funext ε
  rw [apply_chainEquiv, dPlusQ_apply, Soergel.BimoduleComplex.hochschildDiff_eq,
    Soergel.koszulDiff_apply', map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, Pi.smul_apply, apply_theta hl hr, apply_chainEquiv, zsmul_eq_mul, mul_assoc]
  congr 1
  simp [koszulSign, Soergel.BimoduleComplex.koszulSign]

/-- The isomorphism of the cube of quotients with the Koszul chains of the model carries `d₋`
to the exterior multiplication by the operators `π_s`. -/
theorem chainEquiv_dMinusQ (y : QuotientCubeSpace n w) :
    chainEquiv θ (dMinusQ n w y) =
      (Soergel.rouquierModel ℚ m w).dMinus n (chainEquiv θ y) := by
  funext J
  apply θ.injective
  funext ε
  rw [apply_chainEquiv, dMinusQ_apply, Soergel.BimoduleComplex.dMinus_apply, map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, Pi.smul_apply, apply_arcOp hl hr, apply_chainEquiv, zsmul_eq_mul, mul_assoc]
  congr 1
  simp [koszulSign, Soergel.BimoduleComplex.koszulSign]

end Operators

/-- The isomorphism of the cube of quotients with the Koszul chains of the model carries `d_v`
to the signed differential of the model. -/
theorem chainEquiv_dVertQ
    (hd : ∀ u ε, θ ((Soergel.rouquierModel ℚ m w).d u) ε = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1 : MvPolynomial (Mark w) ℚ) ^
            (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) •
          edgeMap n w ε j (θ u (Function.update ε j (w.get j).2))
      else 0)
    (y : QuotientCubeSpace n w) :
    chainEquiv θ (dVertQ n w y) =
      (Soergel.rouquierModel ℚ m w).vertSigned (chainEquiv θ y) := by
  funext J
  apply θ.injective
  funext ε
  rw [apply_chainEquiv, dVertQ_apply, Soergel.BimoduleComplex.vertSigned_apply, map_zsmul,
    Pi.smul_apply, hd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ε j = !(w.get j).2
  · rw [if_pos h, if_pos h, apply_chainEquiv, pow_add, mul_smul, neg_one_pow_smul_eq]
  · rw [if_neg h, if_neg h, smul_zero]

/-- The degrees of the value of a chain at a set of positions, read on the coefficients: the
value lies in the part of internal degree `a` and homological degree `b` of the model exactly
when the coefficients at the resolutions of another homological degree vanish and the others
are classes of homogeneous polynomials of the degree of the resolution. -/
theorem chainEquiv_mem_piece_iff
    (hdeg : ∀ a b u, u ∈ (Soergel.rouquierModel ℚ m w).piece a b ↔ ∀ ε,
      (cubeDegree w ε + writhe w ≠ b → θ u ε = 0) ∧
      ∃ q, HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
          fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
        θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q)
    (y : QuotientCubeSpace n w) (J : Finset (Fin m)) (a b : ℤ) :
    chainEquiv θ y J ∈ (Soergel.rouquierModel ℚ m w).piece a b ↔ ∀ ε,
      (cubeDegree w ε + writhe w ≠ b → y ε J = 0) ∧
      ∃ q, HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
          fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
        y ε J = Ideal.Quotient.mk (innerIdeal n w ε) q := by
  rw [hdeg]
  simp only [apply_chainEquiv]

/-- The `q`-exponent of the generator at a set of marks of level `0`: no second mark of a
crossing lies in the set. -/
theorem qShift_outer (ε : Fin w.length → Bool) (J : Finset (Fin m)) :
    qShift w ε (outer w J) = -2 * ((Finset.univ.filter
      fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) - writhe w + m := by
  have h : (Finset.univ.filter
      fun j : Fin w.length => ε j = true ∧ secondMark w j ∈ outer w J) = ∅ := by
    refine Finset.filter_false_of_mem fun j _ hj => ?_
    exact notMem_outer_of_ne_zero w (by simp [secondMark, below]) J hj.2
  rw [qShift, h, Finset.card_empty]
  push_cast
  ring

section Pieces

variable
  (hdeg : ∀ a b u, u ∈ (Soergel.rouquierModel ℚ m w).piece a b ↔ ∀ ε,
    (cubeDegree w ε + writhe w ≠ b → θ u ε = 0) ∧
    ∃ q, HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
      θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q)

include hdeg

/-- The pieces of the cube of quotients are the pieces of the Koszul chains of the model: the
homological degree `i`, the quantum degree `j` and the filtration degree `p` of the cube are the
total degree `i + writhe w + m`, the weight `j - m - n (writhe w + m)` and the filtration degree
`p + writhe w + m` of the chains. -/
theorem mem_quotPiece_iff_chainEquiv_mem (i j p : ℤ) (y : QuotientCubeSpace n w) :
    y ∈ quotPiece n w i j p ↔
      chainEquiv θ y ∈ (Soergel.rouquierModel ℚ m w).chainPiece n (i + (writhe w + m))
        (j + (-(m : ℤ) - n * (writhe w + m))) (p + (writhe w + m)) := by
  rw [mem_quotPiece_iff, Soergel.BimoduleComplex.mem_chainPiece]
  constructor
  · intro h J
    by_cases hp : p ≤ 2 * (J.card : ℤ) - writhe w - m
    · refine ⟨(chainEquiv_mem_piece_iff hdeg y J _ _).2 fun ε => ?_, fun hlt => ?_⟩
      · by_cases hi : cubeDegree w ε + J.card - m = i
        · obtain ⟨q, hq, hqy⟩ := (h ε J).1 ⟨hi, hp⟩
          refine ⟨fun hne => absurd (by linarith) hne, q, ?_, hqy.symm⟩
          rw [qShift_outer] at hq
          exact hq.congr (by ring)
        · refine ⟨fun _ => (h ε J).2 fun hc => hi hc.1, 0, HasDegree.zero _, ?_⟩
          rw [(h ε J).2 fun hc => hi hc.1, map_zero]
      · exact absurd hp (by linarith)
    · have h0 : ∀ ε, y ε J = 0 := fun ε => (h ε J).2 fun hc => hp hc.2
      have h0' : chainEquiv θ y J = 0 := (chainEquiv_apply_eq_zero_iff θ y J).2 h0
      exact ⟨by rw [h0']; exact zero_mem _, fun _ => h0'⟩
  · intro h ε J
    constructor
    · rintro ⟨hi, -⟩
      obtain ⟨q, hq, hqy⟩ := ((chainEquiv_mem_piece_iff hdeg y J _ _).1 (h J).1 ε).2
      refine ⟨q, ?_, hqy.symm⟩
      rw [qShift_outer]
      exact hq.congr (by ring)
    · intro hc
      by_cases hi : cubeDegree w ε + J.card - m = i
      · have hp : ¬p ≤ 2 * (J.card : ℤ) - writhe w - m := fun hp => hc ⟨hi, hp⟩
        exact (chainEquiv_apply_eq_zero_iff θ y J).1 ((h J).2 (by linarith)) ε
      · exact ((chainEquiv_mem_piece_iff hdeg y J _ _).1 (h J).1 ε).1 fun hb => hi (by linarith)

end Pieces

/-- The map induced by `dTotal n` on the homology of the Koszul differential of a balanced
complex of bimodules is its differential `differentialN`. -/
theorem inducedOnHomology_hochschildDiff {k : Type} [Field k] {m : ℕ}
    (M : Soergel.BimoduleComplex k m) (N : ℕ) (hM : M.IsBalanced N) :
    inducedOnHomology M.hochschildDiff (M.dTotal N) = M.differentialN N hM := by
  have hstab : (∀ z ∈ LinearMap.ker M.hochschildDiff,
        M.dTotal N z ∈ LinearMap.ker M.hochschildDiff) ∧
      ∀ z ∈ LinearMap.range M.hochschildDiff,
        M.dTotal N z ∈ LinearMap.range M.hochschildDiff :=
    ⟨fun z hz => LinearMap.mem_ker.2 ((M.isPlusMap_dTotal N hM).1 z (LinearMap.mem_ker.1 hz)),
      fun z hz => by
        obtain ⟨g, rfl⟩ := hz
        exact (M.isPlusMap_dTotal N hM).2 g⟩
  unfold inducedOnHomology
  rw [dif_pos hstab]
  rfl

/-- **Rasmussen's complex of a braid word is the filtered complex of the model of its Rouquier
complex**, for an isomorphism `θ` of the model with the product of the quotients of the
resolutions that carries the left and the right multiplications by the variables to the
multiplications by the marks of the first and the last level, the differential to the signed
sum of the maps of the crossings, and the bigrading to the bigrading of the cube: the homology
`H⁺` is isomorphic to the homology of the Koszul differential of the model, the differential of
Rasmussen's complex corresponds to the differential induced by `dTotal n`, and the filtration
to the filtration by the Hochschild degree, with the degrees shifted. -/
theorem exists_homologyPlus_equiv_of_model
    (hl : ∀ s u ε, θ ((Soergel.rouquierModel ℚ m w).xl s u) ε =
      (X (outerMark w s) : MvPolynomial (Mark w) ℚ) • θ u ε)
    (hr : ∀ s u ε, θ ((Soergel.rouquierModel ℚ m w).xr s u) ε =
      (X (toLex (Fin.last w.length, s)) : MvPolynomial (Mark w) ℚ) • θ u ε)
    (hd : ∀ u ε, θ ((Soergel.rouquierModel ℚ m w).d u) ε = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        ((-1 : MvPolynomial (Mark w) ℚ) ^
            (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) •
          edgeMap n w ε j (θ u (Function.update ε j (w.get j).2))
      else 0)
    (hdeg : ∀ a b u, u ∈ (Soergel.rouquierModel ℚ m w).piece a b ↔ ∀ ε,
      (cubeDegree w ε + writhe w ≠ b → θ u ε = 0) ∧
      ∃ q, HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
          fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
        θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q)
    (hM : (Soergel.rouquierModel ℚ m w).IsBalanced n) :
    ∃ e : homologyPlus n w ≃ₗ[ℚ] (Soergel.rouquierModel ℚ m w).HomologyPlus,
      (∀ y, e (differential n w y) = (Soergel.rouquierModel ℚ m w).differentialN n hM (e y)) ∧
      ∀ i j p : ℤ, (filtration n w i j p).map e.toLinearMap =
        (Soergel.rouquierModel ℚ m w).filtrationN n (i + (writhe w + m))
          (j + (-(m : ℤ) - n * (writhe w + m))) (p + (writhe w + m)) := by
  obtain ⟨e₁, he₁, -, hF₁⟩ := exists_homologyPlus_equiv_quotient n w
  have hplus : ∀ z, chainEquiv θ (dPlusQuot n w z) =
      (Soergel.rouquierModel ℚ m w).hochschildDiff (chainEquiv θ z) :=
    chainEquiv_dPlusQ hl hr
  have htot : ∀ z, chainEquiv θ (dTotalQuot n w z) =
      (Soergel.rouquierModel ℚ m w).dTotal n (chainEquiv θ z) := fun z => by
    change chainEquiv θ (dMinusQ n w z + dVertQ n w z) = _
    rw [map_add, chainEquiv_dMinusQ hl hr, chainEquiv_dVertQ hd]
    rfl
  have hplus' : ∀ f, dPlusQuot n w ((chainEquiv θ).symm f) =
      (chainEquiv θ).symm ((Soergel.rouquierModel ℚ m w).hochschildDiff f) := fun f => by
    apply (chainEquiv θ).injective
    rw [hplus, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hstab : (∀ z ∈ LinearMap.ker (dPlusQuot n w),
        dTotalQuot n w z ∈ LinearMap.ker (dPlusQuot n w)) ∧
      ∀ z ∈ LinearMap.range (dPlusQuot n w),
        dTotalQuot n w z ∈ LinearMap.range (dPlusQuot n w) := by
    constructor
    · intro z hz
      rw [LinearMap.mem_ker] at hz ⊢
      apply (chainEquiv θ).injective
      rw [hplus, htot, map_zero]
      exact ((Soergel.rouquierModel ℚ m w).isPlusMap_dTotal n hM).1 _
        (by rw [← hplus, hz, map_zero])
    · rintro _ ⟨g, rfl⟩
      obtain ⟨f, hf⟩ :=
        ((Soergel.rouquierModel ℚ m w).isPlusMap_dTotal n hM).2 (chainEquiv θ g)
      refine ⟨(chainEquiv θ).symm f, ?_⟩
      rw [hplus', hf, ← hplus, ← htot, LinearEquiv.symm_apply_apply]
  obtain ⟨e₂, he₂, hcl₂⟩ : ∃ e₂ : (↥(LinearMap.ker (dPlusQuot n w)) ⧸
        (LinearMap.range (dPlusQuot n w)).submoduleOf (LinearMap.ker (dPlusQuot n w))) ≃ₗ[ℚ]
        (Soergel.rouquierModel ℚ m w).HomologyPlus,
      (∀ y, e₂ (inducedOnHomology (dPlusQuot n w) (dTotalQuot n w) y) =
        (Soergel.rouquierModel ℚ m w).differentialN n hM (e₂ y)) ∧
      ∀ (z : QuotientCubeSpace n w) (hz : z ∈ LinearMap.ker (dPlusQuot n w))
        (hz' : (Soergel.rouquierModel ℚ m w).hochschildDiff (chainEquiv θ z) = 0),
        e₂ (Submodule.Quotient.mk ⟨z, hz⟩) = Soergel.BimoduleComplex.HomologyPlus.mk _
          ⟨chainEquiv θ z, LinearMap.mem_ker.2 hz'⟩ := by
    obtain ⟨e₂, he₂, hcl₂⟩ := exists_homologyEquiv_of_surjective
      (d := dPlusQuot n w) (D := dTotalQuot n w)
      (d' := (Soergel.rouquierModel ℚ m w).hochschildDiff)
      (D' := (Soergel.rouquierModel ℚ m w).dTotal n)
      (chainEquiv θ).toLinearMap (chainEquiv θ).surjective hplus htot
      (fun z => by
        apply (chainEquiv θ).injective
        rw [hplus, hplus, (Soergel.rouquierModel ℚ m w).hochschildDiff_hochschildDiff, map_zero])
      hstab
      (fun z hz _ => ⟨0, map_zero _, by
        rw [map_zero]
        exact ((chainEquiv θ).map_eq_zero_iff.1 hz).symm⟩)
    rw [inducedOnHomology_hochschildDiff (Soergel.rouquierModel ℚ m w) n hM] at he₂
    exact ⟨e₂, he₂, fun z hz hz' => hcl₂ z hz (LinearMap.mem_ker.2 hz')⟩
  refine ⟨e₁.trans e₂, fun y => ?_, fun i j p => ?_⟩
  · rw [LinearEquiv.trans_apply, he₁, LinearEquiv.trans_apply]
    exact he₂ _
  · have hmap : (filtration n w i j p).map (e₁.trans e₂).toLinearMap =
        ((filtration n w i j p).map e₁.toLinearMap).map e₂.toLinearMap := by
      rw [← Submodule.map_comp]
      rfl
    rw [hmap, hF₁]
    ext x
    rw [Soergel.BimoduleComplex.mem_filtrationN]
    constructor
    · rintro ⟨_, ⟨⟨y, hy⟩, hyq, rfl⟩, rfl⟩
      have hy' : (Soergel.rouquierModel ℚ m w).hochschildDiff (chainEquiv θ y) = 0 := by
        rw [← hplus, LinearMap.mem_ker.1 hy, map_zero]
      exact ⟨chainEquiv θ y, (mem_quotPiece_iff_chainEquiv_mem hdeg i j p y).1 hyq, hy',
        (hcl₂ y hy hy').symm⟩
    · rintro ⟨f, hf, hf0, rfl⟩
      have hy : (chainEquiv θ).symm f ∈ LinearMap.ker (dPlusQuot n w) := by
        rw [LinearMap.mem_ker, hplus', hf0, map_zero]
      refine ⟨Submodule.Quotient.mk ⟨(chainEquiv θ).symm f, hy⟩,
        ⟨⟨(chainEquiv θ).symm f, hy⟩, ?_, rfl⟩, ?_⟩
      · change (chainEquiv θ).symm f ∈ quotPiece n w i j p
        rw [mem_quotPiece_iff_chainEquiv_mem hdeg, LinearEquiv.apply_symm_apply]
        exact hf
      · exact (hcl₂ _ hy (by rw [LinearEquiv.apply_symm_apply, hf0])).trans
          (congrArg _ (Subtype.ext (LinearEquiv.apply_symm_apply _ _)))

end Rasmussen
end KhovanovRozansky
