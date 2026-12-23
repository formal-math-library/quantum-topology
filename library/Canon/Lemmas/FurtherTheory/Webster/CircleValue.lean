/-
The invariant of a coloured circle is the trace of the inverse of the pivotal operator.
-/
import Canon.Lemmas.FloerLinks.Webster.ColouringUnique
import Canon.Lemmas.FloerLinks.Webster.CupCapValue
import Canon.Lemmas.FoamCategories.Webster.WeylModulesSl2
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.StandardForms.SkeinBaseChange.GenericPair
import Canon.Lemmas.Verlinde.RankOneCharacter
import Mathlib.LinearAlgebra.Trace

/-!
# The invariant of a coloured circle

The Reshetikhin–Turaev invariant of a circle without crossings that carries a module is a
signed quantum dimension: the trace of the inverse of the pivotal operator, so the sum of the
inverses of the pivotal scalars over a basis of weight vectors.

## Main results

* `FurtherTheory.Webster.linkInvariant_circle`: the invariant as a trace.
* `FurtherTheory.Webster.trace_pivotEquiv_symm`: the trace as a sum over a basis.
* `FurtherTheory.Webster.linkInvariant_circle_sl2`: the invariants for `SL₂`.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FurtherTheory.Webster

open FoamCat.Webster FloerLinks.Webster QuantumGroup KLR.CupCap

/-- The trace of the inverse of the pivotal operator is the sum of the inverses of the pivotal
scalars over the weights of a basis. -/
theorem trace_pivotEquiv_symm {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]
    {q : kˣ} (V : LusztigRep G k q) (φ : Λ →+ ZMod 2) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V.V) (x : ι → Λ) (hb : ∀ s, b s ∈ V.weight (x s)) :
    LinearMap.trace k V.V (V.pivotEquiv φ).symm.toLinearMap =
      ∑ s, (((G.pivotUnit q φ (x s))⁻¹ : kˣ) : k) := by
  classical
  refine (LinearMap.trace_eq_matrix_trace k b _).trans (Finset.sum_congr rfl fun s _ => ?_)
  have h : (V.pivotEquiv φ).symm (b s) = (((G.pivotUnit q φ (x s))⁻¹ : kˣ) : k) • b s := by
    rw [LinearEquiv.symm_apply_eq, V.pivotEquiv_apply, map_smul, V.pivot_apply_of_mem φ (hb s),
      smul_smul, Units.inv_mul, one_smul]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe, h, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- The circle whose left end runs upward has as invariant the trace of the inverse of the pivotal
operator of its colour. -/
theorem linkInvariant_circle (μ : I → ℕ) :
    linkInvariant col (.cup ![(μ, true), (μ, false)] 0 rfl
      (.cap ![(μ, true), (μ, false)] 0 rfl (.nil _))) =
      algebraMap ℤ[T;T⁻¹] QSeries (LinearMap.trace ℤ[T;T⁻¹] (col.obj μ).obj.V
        ((col.obj μ).obj.pivotEquiv S.datum.parity).symm.toLinearMap) := by
  let G := ReductiveDatum.simplyConnected C hC hN
  let X := col.obj μ
  have := X.property.1
  have := X.property.2
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] S.q) :=
    (S.datum.laurentRibbon S.qRoot_eq).braided
  let F := (TensorCat.RibbonStructure.mk (S.datum.laurentRibbon S.qRoot_eq).twist
    (S.datum.laurentRibbon S.qRoot_eq).isRibbon).tangleCalculus
  have hcup := calculusMap_slice_cupClass S.datum S.qRoot_eq X true (K := []) (L := []) (R := [])
    rfl rfl (1 : ℤ[T;T⁻¹]) (1 : ℤ[T;T⁻¹])
  have hcap := calculusMap_slice_capClass S.datum S.qRoot_eq X true (K' := []) (L := []) (R := [])
    rfl rfl (1 : ℤ[T;T⁻¹]) (1 : ℤ[T;T⁻¹]) (cupVector S.datum X true)
  have h0 : rowCast (G := G) (q := S.q) (K := []) rfl
      (rowTensor [] [] ((1 : ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) = (1 : ℤ[T;T⁻¹]) :=
    one_smul ℤ[T;T⁻¹] (1 : ℤ[T;T⁻¹])
  let D : Diagram (![(μ, true), (μ, false)] ∘ gapSkip 0) (![(μ, true), (μ, false)] ∘ gapSkip 0) :=
    .cup ![(μ, true), (μ, false)] 0 rfl (.cap ![(μ, true), (μ, false)] 0 rfl (.nil _))
  have h1 : F.map (D.tangleClass col.obj) =
      F.map (slice (cupClass X true) (K := []) (L := []) (R := []) rfl rfl) ≫
        F.map (slice (capClass X true) (K' := []) (L := []) (R := []) rfl rfl) :=
    (F.map_comp _ _).trans (congrArg₂ (· ≫ ·) rfl (congrArg F.map (Category.comp_id _)))
  have h2 : rtHom col D (1 : ℤ[T;T⁻¹]) =
      calculusMap S.datum S.qRoot_eq (slice (capClass X true) (L := []) (R := []) rfl rfl)
        (calculusMap S.datum S.qRoot_eq (slice (cupClass X true) (L := []) (R := []) rfl rfl)
          (1 : ℤ[T;T⁻¹])) :=
    congrArg (fun f => f.hom.1 (1 : ℤ[T;T⁻¹])) h1
  refine congrArg (algebraMap ℤ[T;T⁻¹] QSeries) (h2.trans ?_)
  rw [h0] at hcup hcap
  rw [hcup, hcap]
  refine (mul_one (capForm S.datum X true (cupVector S.datum X true))).trans ?_
  have h3 : dualTensorHom ℤ[T;T⁻¹] X.obj.V X.obj.V (cupVector S.datum X true) =
      (X.obj.pivotEquiv S.datum.parity).symm.toLinearMap :=
    (dualTensorHomEquiv ℤ[T;T⁻¹] X.obj.V X.obj.V).apply_symm_apply _
  rw [← h3]
  exact (LinearMap.trace_eq_contract_apply _ _ _).symm

/-- For `SL₂` the circle of the colour `m` has the invariant `(-1) ^ m [m + 1]`, where `q` is the
square of the variable. -/
theorem linkInvariant_circle_sl2 {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} {S : STData (CartanDatum.typeA 1) hC hN [0]}
    (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) (m : ℕ) :
    linkInvariant col (.cup ![((fun _ => m), true), ((fun _ => m), false)] 0 rfl
      (.cap ![((fun _ => m), true), ((fun _ => m), false)] 0 rfl (.nil _))) =
      algebraMap ℤ[T;T⁻¹] QSeries ((-1) ^ m *
        ∑ a ∈ Finset.range (m + 1), LaurentPolynomial.T (2 * ((m : ℤ) - 2 * a))) := by
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN
  let μ : Fin 1 → ℕ := fun _ => m
  rw [linkInvariant_circle]
  congr 1
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹])
  let Y := (sl2WeylModule hC hN S.q μ).obj
  obtain ⟨f, -, -, hf⟩ := exists_linearEquiv_of_highestWeight (qL := Units.map φ S.q) rfl
    (StandardForms.SkeinBaseChange.fractionRing_parameter_pow_ne_one S.datum S.qRoot_eq)
    (X := (col.obj μ).obj) (Y := Y) (n := μ) (fun _ => rfl) (col.vec_mem μ)
    (sl2WeylVec_mem hC hN S.q μ) (col.vec_ne_zero μ) (sl2WeylVec_ne_zero hC hN S.q μ)
    (fun i => col.E_vec μ i 1 one_ne_zero) (fun i => sl2Weyl_E_vec hC hN S.q μ i 1 one_ne_zero)
    (col.generated μ) (sl2WeylVec_generated hC hN S.q μ)
  have hroot : G.root 0 = fun _ => (2 : ℤ) := funext fun i => by
    fin_cases i
    show (CartanDatum.typeA 1).cartan 0 0 = 2
    decide
  have hrho (x : Fin 1 → ℤ) : G.twoRhoCoweight x = x 0 := by
    have h := G.twoRhoCoweight_root 0
    have h2 : (2 : ℤ) • x = x 0 • G.root 0 := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hroot]
      exact mul_comm _ _
    have h3 := congrArg G.twoRhoCoweight h2
    have hd : (G.cartan.d 0 : ℤ) = 1 := show ((CartanDatum.typeA 1).d 0 : ℤ) = 1 by decide
    rw [map_zsmul, map_zsmul, h, hd, smul_eq_mul, smul_eq_mul] at h3
    omega
  have hsign (x : Fin 1 → ℤ) (s : ℕ) (hx : x = (fun i => (μ i : ℤ)) - s • G.root 0) :
      S.datum.parity x = (m : ZMod 2) := by
    rw [hx, map_sub, map_nsmul, S.datum.parity_root, smul_zero, sub_zero, S.parity_eq]
    simp [twoRhoCheck, extremalSequence, μ]
  have hT (n : ℤ) : ((S.datum.qRoot ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, S.qRoot_eq, LaurentPolynomial.T_pow, mul_one]
    · rw [zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [Units.val_pow_eq_pow_val, S.qRoot_eq, LaurentPolynomial.T_pow, mul_one,
        ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hq (n : ℤ) : ((S.q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (2 * n) := by
    rw [← S.datum.qRoot_zpow, ← zpow_mul, hT, S.denom_eq, Verlinde.TypeA1.index_eq]
  have hunit (s : ℕ) : (((G.pivotUnit S.q S.datum.parity
      ((fun i => (μ i : ℤ)) - s • G.root 0))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ m * LaurentPolynomial.T (-(2 * ((m : ℤ) - 2 * s))) := by
    have hs : (-1 : ℤ[T;T⁻¹]ˣ) ^ (m : ZMod 2).val = (-1) ^ m := by
      rw [ZMod.val_natCast]
      rcases Nat.even_or_odd m with h | h
      · rw [Nat.even_iff.1 h, pow_zero, h.neg_one_pow]
      · rw [Nat.odd_iff.1 h, pow_one, h.neg_one_pow]
    rw [ReductiveDatum.pivotUnit, weightSign, hsign _ s rfl, hs, hrho, mul_inv, ← zpow_neg,
      Units.val_mul, hq, ← inv_pow, inv_neg_one, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Pi.sub_apply, Pi.smul_apply, hroot]
    congr 2
    simp only [nsmul_eq_mul, μ]
    ring
  let b : Module.Basis (Fin (m + 1)) ℤ[T;T⁻¹] Y.V := Pi.basisFun ℤ[T;T⁻¹] (Fin (m + 1))
  rw [trace_pivotEquiv_symm (col.obj μ).obj S.datum.parity (b.map f.symm)
    (fun s => (fun i => (μ i : ℤ)) - (s : ℕ) • G.root 0) fun s => ?_]
  · refine (Finset.sum_congr rfl fun (s : Fin (m + 1)) _ => hunit s).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun s => (LaurentPolynomial.T (-(2 * ((m : ℤ) - 2 * s))) : ℤ[T;T⁻¹])) (m + 1),
      ← Finset.sum_range_reflect]
    refine congrArg _ (Finset.sum_congr rfl fun a ha => congrArg _ ?_)
    have := Finset.mem_range.1 ha
    push_cast [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.1 this)]
    ring
  · rw [hf, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact (Pi.basisFun_apply ℤ[T;T⁻¹] (Fin (m + 1)) s) ▸ G.single_mem_weylDegree ℤ[T;T⁻¹] _ m s 1

end FurtherTheory.Webster
