/-
The differentials of the algebra of jets.
-/
import Canon.Lemmas.ClassicalLanglands.JetScheme.Connected
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The differentials of the algebra of jets

The jets of order `m` of `Spec H` are the maps `Spec R[t]/(tᵐ) → Spec H`, so a derivation of the
algebra of jets is a derivation of `H` into vectors of length `m`, `H` acting by truncated
convolution with the universal jet. Hence a basis of the differentials of `H` gives one of the
differentials of the jets, indexed by a degree below `m` and an element of the basis.

## Main results

* `LanglandsSatake.adjoin_range_coordinate`: the coordinates generate the jets.
* `LanglandsSatake.nonempty_basis_kaehlerDifferential_jetAlgebra`: the basis.
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.JetAlgebra Finset
open Polynomial (C X aeval)

namespace LanglandsSatake

variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H] {m : ℕ}

/-- The coordinates generate the algebra of jets. -/
theorem adjoin_range_coordinate :
    Algebra.adjoin k (Set.range fun p : H × Fin m => (coordinate p.1 p.2 : JetAlgebra k H m)) =
      ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, ?_⟩)
    simp only [coordinate, jetSymbol, dif_pos i.2.2]

section Convolution

variable (N : Type*) [AddCommGroup N] [Module (JetAlgebra k H m) N]

/-- A vector of length `m` as a sequence, zero from `m` on. -/
private def extend (v : Fin m → N) (i : ℕ) : N :=
  if h : i < m then v ⟨i, h⟩ else 0

omit [Module (JetAlgebra k H m) N] in
/-- The extension at a degree below `m`. -/
private theorem extend_of_lt (v : Fin m → N) {i : ℕ} (h : i < m) : extend N v i = v ⟨i, h⟩ :=
  dif_pos h

/-- The shift of the vectors of length `m`. -/
private def shiftEnd : Module.End (JetAlgebra k H m) (Fin m → N) where
  toFun v n := if 1 ≤ n.1 then extend N v (n.1 - 1) else 0
  map_add' v w := by
    funext n
    by_cases h : 1 ≤ n.1 <;> simp [extend, h, show n.1 - 1 < m by omega]
  map_smul' c v := by
    funext n
    by_cases h : 1 ≤ n.1 <;> simp [extend, h, show n.1 - 1 < m by omega]

/-- The powers of the shift. -/
private theorem shiftEnd_pow_apply (p : ℕ) (v : Fin m → N) (n : Fin m) :
    (shiftEnd (k := k) (H := H) (m := m) N ^ p) v n = if p ≤ n.1 then extend N v (n.1 - p) else 0 := by
  induction p generalizing v with
  | zero => simp [extend]
  | succ p ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases hp : p ≤ n.1
    · rw [if_pos hp, extend_of_lt N _ (show n.1 - p < m by omega)]
      by_cases hp' : p + 1 ≤ n.1
      · rw [if_pos hp']
        change (if 1 ≤ n.1 - p then _ else _) = _
        rw [if_pos (by omega), Nat.sub_sub]
      · rw [if_neg hp']
        change (if 1 ≤ n.1 - p then _ else _) = _
        rw [if_neg (by omega)]
    · rw [if_neg hp, if_neg (by omega)]

/-- The universal jet of an element, as a polynomial. -/
private def jetPolynomial (a : H) : Polynomial (JetAlgebra k H m) :=
  ∑ p ∈ range m, C (coordinate a p) * X ^ p

/-- The coefficients of the universal jet. -/
private theorem coeff_jetPolynomial (a : H) {n : ℕ} (hn : n < m) :
    (jetPolynomial (k := k) (m := m) a).coeff n = coordinate a n := by
  simp [jetPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hn]

/-- Polynomials that agree below degree `m` act alike on the vectors of length `m`. -/
private theorem aeval_shiftEnd_eq {P Q : Polynomial (JetAlgebra k H m)}
    (h : ∀ n < m, P.coeff n = Q.coeff n) :
    aeval (shiftEnd (k := k) (H := H) (m := m) N) P = aeval (shiftEnd (k := k) (H := H) (m := m) N) Q := by
  obtain ⟨R, hR⟩ : X ^ m ∣ P - Q :=
    Polynomial.X_pow_dvd_iff.2 fun n hn => by simp [h n hn]
  have hT : shiftEnd (k := k) (H := H) (m := m) N ^ m = 0 :=
    LinearMap.ext fun v => funext fun n => by
      rw [shiftEnd_pow_apply, if_neg (by omega)]
      rfl
  rw [← sub_eq_zero, ← map_sub, hR, map_mul, map_pow, Polynomial.aeval_X, hT, zero_mul]

/-- Convolution with the universal jet, an action of `H` on the vectors of length `m`. -/
private def convolutionHom : H →+* Module.End (JetAlgebra k H m) (Fin m → N) where
  toFun a := aeval (shiftEnd N) (jetPolynomial a)
  map_one' := by
    rw [aeval_shiftEnd_eq (Q := 1) N fun n hn => by
      rw [coeff_jetPolynomial _ hn, coordinate_one hn, Polynomial.coeff_one], map_one]
  map_mul' a b := by
    rw [← map_mul]
    exact aeval_shiftEnd_eq N fun n hn => by
      rw [coeff_jetPolynomial _ hn, coordinate_mul a b hn, Polynomial.coeff_mul]
      refine sum_congr rfl fun q hq => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [coeff_jetPolynomial _ (by omega), coeff_jetPolynomial _ (by omega)]
  map_zero' := by
    rw [aeval_shiftEnd_eq (Q := 0) N fun n hn => by
      rw [coeff_jetPolynomial _ hn]
      simpa using coordinate_smul (k := k) (m := m) (0 : k) (0 : H) n, map_zero]
  map_add' a b := by
    rw [← map_add]
    exact aeval_shiftEnd_eq N fun n hn => by
      simp [coeff_jetPolynomial _ hn, coordinate_add]

/-- The value of the convolution. -/
private theorem convolutionHom_apply (a : H) (v : Fin m → N) (n : Fin m) :
    convolutionHom (k := k) (H := H) (m := m) N a v n =
      ∑ q ∈ antidiagonal n.1, (coordinate a q.1 : JetAlgebra k H m) • extend N v q.2 := by
  have h : convolutionHom (k := k) (H := H) (m := m) N a v n = ∑ p ∈ range m,
      (coordinate a p : JetAlgebra k H m) • (shiftEnd (k := k) (H := H) (m := m) N ^ p) v n := by
    simp [convolutionHom, jetPolynomial, Algebra.algebraMap_eq_smul_one]
  rw [h, Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    (coordinate a i : JetAlgebra k H m) • extend N v j]
  symm
  refine (sum_congr rfl fun p hp => ?_).trans
    (sum_subset (range_subset_range.2 n.2) fun p _ hp => ?_)
  · rw [shiftEnd_pow_apply, if_pos (by simpa [Nat.lt_succ_iff] using hp)]
  · rw [shiftEnd_pow_apply, if_neg (by simpa [Nat.lt_succ_iff] using hp), smul_zero]

/-- Constants act as scalars. -/
private theorem convolutionHom_algebraMap [Module k N] [IsScalarTower k (JetAlgebra k H m) N]
    (c : k) (v : Fin m → N) :
    convolutionHom (k := k) (H := H) (m := m) N (algebraMap k H c) v = c • v := by
  funext n
  rw [convolutionHom_apply, Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    (coordinate (algebraMap k H c) i : JetAlgebra k H m) • extend N v j, sum_eq_single 0]
  · rw [Algebra.algebraMap_eq_smul_one, coordinate_smul, coordinate_one n.pos, if_pos rfl,
      smul_one_smul, Nat.sub_zero, extend_of_lt N v n.2]
    rfl
  · intro p hp hp0
    rw [Algebra.algebraMap_eq_smul_one, coordinate_smul,
      coordinate_one (by have := mem_range.1 hp; have := n.2; omega), if_neg hp0, smul_zero]
    exact zero_smul (JetAlgebra k H m) (extend N v (n.1 - p))
  · simp

end Convolution

variable (k H m) in
/-- **A basis of the differentials of `H` gives one of the differentials of the jets**, indexed by
a degree below `m` and an element of the basis. -/
theorem nonempty_basis_kaehlerDifferential_jetAlgebra {d : ℕ}
    (b : Module.Basis (Fin d) H (Ω[H⁄k])) :
    Nonempty (Module.Basis (Fin m × Fin d) (JetAlgebra k H m) (Ω[JetAlgebra k H m⁄k])) := by
  classical
  let J := JetAlgebra k H m
  let W := Fin m × Fin d → J
  let modΩ : Module H (Fin m → Ω[J⁄k]) := Module.compHom _ (convolutionHom (k := k) (H := H) (m := m) Ω[J⁄k])
  let modW : Module H (Fin m → W) := Module.compHom _ (convolutionHom (k := k) (H := H) (m := m) W)
  have hsmulΩ : ∀ (a : H) (v : Fin m → Ω[J⁄k]), a • v = convolutionHom (k := k) (H := H) (m := m) Ω[J⁄k] a v :=
    fun _ _ => rfl
  have hsmulW : ∀ (a : H) (v : Fin m → W), a • v = convolutionHom (k := k) (H := H) (m := m) W a v := fun _ _ => rfl
  have : IsScalarTower k H (Fin m → Ω[J⁄k]) := IsScalarTower.of_algebraMap_smul fun c v =>
    convolutionHom_algebraMap _ c v
  have : IsScalarTower k H (Fin m → W) := IsScalarTower.of_algebraMap_smul fun c v =>
    convolutionHom_algebraMap _ c v
  -- the derivation of `H` given by the differentials of the coordinates
  let dH : Derivation k H (Fin m → Ω[J⁄k]) := Derivation.mk'
    { toFun := fun a n => KaehlerDifferential.D k J (coordinate a n)
      map_add' := fun a b => funext fun n => by simp [coordinate_add]
      map_smul' := fun c a => funext fun n => by simp [coordinate_smul] }
    fun a b => funext fun n => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, hsmulΩ, convolutionHom_apply]
      rw [coordinate_mul a b n.2, map_sum, ← Nat.sum_antidiagonal_swap
        (f := fun q => (coordinate b q.1 : J) • _), ← sum_add_distrib]
      refine sum_congr rfl fun q hq => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [Derivation.leibniz, extend_of_lt _ _ (show q.2 < m by omega),
        Prod.snd_swap, Prod.fst_swap, extend_of_lt _ _ (show q.1 < m by omega)]
  let L : Ω[H⁄k] →ₗ[H] (Fin m → Ω[J⁄k]) := dH.liftKaehlerDifferential
  let Λ : Ω[H⁄k] →ₗ[H] (Fin m → W) := b.constr ℕ fun i q => Pi.single (q, i) 1
  let δ₀ : H → (Fin m → W) := fun a => Λ (KaehlerDifferential.D k H a)
  obtain ⟨F, hF⟩ := exists_algHom (k := k) (H := H) (m := m)
    (fun a n => (TrivSqZeroExt.inl (coordinate a n : J) + TrivSqZeroExt.inr (extend W (δ₀ a) n) :
      TrivSqZeroExt J W))
    (fun a b n hn => TrivSqZeroExt.ext (by simp [coordinate_add])
      (by simp [δ₀, extend_of_lt W _ hn]))
    (fun c a n hn => TrivSqZeroExt.ext (by simp [coordinate_smul])
      (by simp [δ₀, extend_of_lt W _ hn]))
    (fun n hn => TrivSqZeroExt.ext (by simp [coordinate_one hn]; split <;> simp)
      (by simp [δ₀, extend_of_lt W _ hn]; split <;> simp))
    (fun a b n hn => TrivSqZeroExt.ext
      (by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]
        exact coordinate_mul a b hn)
      (by
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
          TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul]
        rw [extend_of_lt W _ hn]
        simp only [δ₀, Derivation.leibniz, map_add, map_smul, Pi.add_apply, hsmulW,
          convolutionHom_apply]
        rw [sum_add_distrib]
        exact congrArg _ (Nat.sum_antidiagonal_swap
          (f := fun q => (coordinate b q.1 : J) • extend W _ q.2)).symm))
  have hfst : ∀ x, (F x).fst = x := fun x => by
    refine DFunLike.congr_fun (?_ : (TrivSqZeroExt.fstHom k J W).comp F = AlgHom.id k J) x
    exact JetAlgebra.algHom_ext fun a n hn => by
      change (F (coordinate a n)).fst = _
      simp [hF a n hn]
      rfl
  let δ : Derivation k J W := Derivation.mk'
    ((TrivSqZeroExt.sndHom J W).restrictScalars k ∘ₗ F.toLinearMap)
    fun x y => by simp [hfst]
  let Ψ : Ω[J⁄k] →ₗ[J] W := δ.liftKaehlerDifferential
  let Φ : W →ₗ[J] Ω[J⁄k] := (Pi.basisFun J (Fin m × Fin d)).constr ℕ fun p => L (b p.2) p.1
  have hΨD : ∀ a (n : Fin m), Ψ (KaehlerDifferential.D k J (coordinate a n)) = δ₀ a n :=
    fun a n => by
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change (F (coordinate a n)).snd = _
      simp [hF a n n.2, extend_of_lt W _ n.2]
  have hLD : ∀ a, L (KaehlerDifferential.D k H a) = fun n : Fin m =>
      KaehlerDifferential.D k J (coordinate a n) := fun a =>
    dH.liftKaehlerDifferential_comp_D a
  let postΨ : (Fin m → Ω[J⁄k]) →ₗ[H] (Fin m → W) :=
    { toFun := fun v n => Ψ (v n)
      map_add' := fun v w => funext fun n => map_add Ψ _ _
      map_smul' := fun a v => funext fun n => by
        simp only [RingHom.id_apply, hsmulΩ, hsmulW, convolutionHom_apply, map_sum, map_smul]
        refine sum_congr rfl fun q hq => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hq
        rw [extend_of_lt _ _ (show q.2 < m by omega), extend_of_lt _ _ (show q.2 < m by omega)] }
  let postΦ : (Fin m → W) →ₗ[H] (Fin m → Ω[J⁄k]) :=
    { toFun := fun v n => Φ (v n)
      map_add' := fun v w => funext fun n => map_add Φ _ _
      map_smul' := fun a v => funext fun n => by
        simp only [RingHom.id_apply, hsmulΩ, hsmulW, convolutionHom_apply, map_sum, map_smul]
        refine sum_congr rfl fun q hq => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hq
        rw [extend_of_lt _ _ (show q.2 < m by omega), extend_of_lt _ _ (show q.2 < m by omega)] }
  have hΨL : postΨ ∘ₗ L = Λ := Derivation.liftKaehlerDifferential_unique _ _
    (Derivation.ext fun a => funext fun n => by
      change Ψ (L (KaehlerDifferential.D k H a) n) = _
      rw [hLD]
      exact hΨD a n)
  have hΦΛ : postΦ ∘ₗ Λ = L := b.ext fun i => funext fun q => by
    change Φ (Λ (b i) q) = _
    rw [Module.Basis.constr_basis, ← Pi.basisFun_apply, Module.Basis.constr_basis]
  have h1 : Ψ ∘ₗ Φ = LinearMap.id := (Pi.basisFun J (Fin m × Fin d)).ext fun p => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply, Pi.basisFun_apply]
    have h := congrFun (LinearMap.congr_fun hΨL (b p.2)) p.1
    rw [Module.Basis.constr_basis] at h
    exact h
  have h2 : Φ ∘ₗ Ψ = LinearMap.id := Derivation.liftKaehlerDifferential_unique _ _
    (Derivation.ext_of_adjoin_eq_top _ adjoin_range_coordinate (by
      rintro _ ⟨⟨a, n⟩, rfl⟩
      change Φ (Ψ (KaehlerDifferential.D k J (coordinate a n))) =
        KaehlerDifferential.D k J (coordinate a n)
      rw [hΨD]
      have h := congrFun (LinearMap.congr_fun hΦΛ (KaehlerDifferential.D k H a)) n
      rw [hLD] at h
      exact h))
  exact ⟨(Pi.basisFun J (Fin m × Fin d)).map (LinearEquiv.ofLinearMap Φ Ψ h2 h1)⟩

end LanglandsSatake

end
