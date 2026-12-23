/-
Comparison of the Hecke maps of two Pieri systems on the alcove labels.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.BraidRel
import Canon.Lemmas.KazhdanWenzl.PieriSLnType
import Canon.Lemmas.KazhdanWenzl.PieriFinrank
import Canon.Lemmas.KazhdanWenzl.PieriTower
import Canon.Lemmas.KazhdanWenzl.PowerTowerHecke
import Canon.Lemmas.KazhdanWenzl.TowerColumn
import Canon.Lemmas.KazhdanWenzl.TowerStop
import Canon.Lemmas.KazhdanWenzl.TowerTrace

/-!
# The Hecke maps of two Pieri systems on the alcove labels

Let `X` and `X'` be objects of semisimple tensor categories over an algebraically closed
field, with Pieri systems `P` and `P'` on the alcove labels `KazhdanWenzl.Alc n l`, `n ≥ 2` and
`l ≥ n + 2`, whose objects at the column with `n` cells are the unit objects.

* `KazhdanWenzl.Tower.braid_of_hecke_braid`: for idempotents `x`, `y`, the braid relation
  between `q - (1 + q) x` and `q - (1 + q) y` gives `x y x - τ x = y x y - τ y` with
  `τ = q / (1 + q) ^ 2`.
* `KazhdanWenzl.Tower.Chain.tau_mul_of_algHom`: in a tower with a chain of length at least `2`,
  a homomorphism from the Hecke algebra on three strands that sends the generators to
  `q - (1 + q) e` forces `τ (1 + q) ^ 2 = q`.
* `KazhdanWenzl.PieriSystem.exists_heckeHom_of_alcove`: if the Hecke algebras with parameter
  `t` map onto the endomorphism algebras of the tensor powers of `X'` through the idempotent of
  the column chain of `P'`, and the idempotent of the column chain of `P` satisfies the relation
  of the Hecke algebra with the same parameter, then the Hecke algebras map onto the
  endomorphism algebras of the tensor powers of `X`, with the same kernels, and the column
  element on `n` strands goes on both sides to the idempotent of the `n`-th tensor power that
  factors through the unit object.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u v' u'

namespace Tower

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]

/-- For idempotents `x`, `y` of an algebra over a field and a scalar `q` with `1 + q ≠ 0`: if
`q - (1 + q) x` and `q - (1 + q) y` satisfy the braid relation, then
`x y x - τ x = y x y - τ y` with `τ = q / (1 + q) ^ 2`. -/
theorem braid_of_hecke_braid {B : Type*} [Ring B] [Algebra F B] (q : F) (hq1 : 1 + q ≠ 0)
    {x y : B} (hx : x * x = x) (hy : y * y = y)
    (h : (q • (1 : B) - (1 + q) • x) * (q • (1 : B) - (1 + q) • y) *
        (q • (1 : B) - (1 + q) • x) =
      (q • (1 : B) - (1 + q) • y) * (q • (1 : B) - (1 + q) • x) *
        (q • (1 : B) - (1 + q) • y)) :
    x * y * x - (q / (1 + q) ^ 2) • x = y * x * y - (q / (1 + q) ^ 2) • y := by
  have e1 : (q • (1 : B) - (1 + q) • x) * (q • (1 : B) - (1 + q) • y) *
      (q • (1 : B) - (1 + q) • x) =
      (q * q * q) • (1 : B) - (q * q * (1 + q)) • (x + y + x) +
        (q * (1 + q) * (1 + q)) • (x * y + y * x + x * x) -
        ((1 + q) * (1 + q) * (1 + q)) • (x * y * x) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub, smul_add]
    module
  have e2 : (q • (1 : B) - (1 + q) • y) * (q • (1 : B) - (1 + q) • x) *
      (q • (1 : B) - (1 + q) • y) =
      (q * q * q) • (1 : B) - (q * q * (1 + q)) • (y + x + y) +
        (q * (1 + q) * (1 + q)) • (y * x + x * y + y * y) -
        ((1 + q) * (1 + q) * (1 + q)) • (y * x * y) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub, smul_add]
    module
  rw [e1, e2, hx, hy] at h
  have h3 : ((1 + q) * (1 + q) * (1 + q)) • (x * y * x - y * x * y) =
      ((1 + q) * q) • (x - y) := by
    have h' := sub_eq_zero.2 h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h']
    module
  have h4 : x * y * x - y * x * y = (q / (1 + q) ^ 2) • (x - y) := by
    have h5 := congrArg (fun b : B => ((1 + q) * (1 + q) * (1 + q))⁻¹ • b) h3
    simp only [smul_smul] at h5
    rw [inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hq1 hq1) hq1), one_smul] at h5
    rw [h5]
    congr 1
    field_simp
  rw [sub_eq_iff_eq_add] at h4
  rw [h4]
  module

namespace Chain

variable {T : Tower F A} {N : ℕ}

/-- **The scalar of a tower from a homomorphism of the Hecke algebra on three strands.** In a
tower with a chain of length at least `2` and with different partial traces of `1` and of the
idempotent, let `q` be a scalar with `1 + q ≠ 0` and suppose that an algebra homomorphism from
the Hecke algebra on three strands with parameter `q` to the level `3` sends the generators to
`q - (1 + q) e`, with the idempotent `e` on the neighbouring strands. Then
`τ (1 + q) ^ 2 = q`. -/
theorem tau_mul_of_algHom (c : T.Chain N) (hN : 2 ≤ N) (hηd : T.η ≠ T.d) {q : F}
    (hq1 : 1 + q ≠ 0) (φ : HeckeAlgebraB F (q - 1) q 3 →ₐ[F] A 3)
    (hφ : ∀ i : Fin (3 - 1), φ (HeckeAlgebraB.T (q - 1) q i) =
      q • (1 : A 3) - (1 + q) • T.ePos 3 i) : T.τ * (1 + q) ^ 2 = q := by
  have hb := congrArg φ (HeckeAlgebraB.T_braid (q - 1) q (n := 3) (0 : Fin (3 - 1))
    (1 : Fin (3 - 1)) rfl)
  simp only [map_mul, hφ] at hb
  have h0 : T.ePos 3 ((0 : Fin (3 - 1)) : ℕ) = T.ι 2 (T.e 0) := by
    change T.ePos (2 + 1) 0 = _
    rw [T.ePos_succ_of_ne (by norm_num)]
    exact congrArg (T.ι 2) (T.ePos_last 0)
  have h1 : T.ePos 3 ((1 : Fin (3 - 1)) : ℕ) = T.e 1 := T.ePos_last 1
  rw [h0, h1] at hb
  have hx : T.ι 2 (T.e 0) * T.ι 2 (T.e 0) = T.ι 2 (T.e 0) := by
    rw [← map_mul, T.e_mul_self]
  have hτ := c.tau_eq_of_braid hN hηd
    (braid_of_hecke_braid q hq1 hx (T.e_mul_self 1) hb)
  rw [← hτ]
  field_simp

end Chain

end Tower

section KSide

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsTensor k C] [IsSemisimple C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C'] [IsTensor k C'] [IsSemisimple C']
  {n l : ℕ}

/-- **Comparison of the Hecke maps for the alcove labels.** Let `X` and `X'` be objects of
semisimple tensor categories over an algebraically closed field with Pieri systems on the
alcove labels, `n ≥ 2` and `l ≥ n + 2`, whose objects at the column with `n` cells are the unit
objects. Let `t` be a scalar with `1 + t ≠ 0` such that the idempotent of the column chain of
`X` satisfies the relation of the Hecke algebra on three strands with the scalar
`t / (1 + t) ^ 2`, and let the Hecke algebras with parameter `t` map onto the endomorphism
algebras of the tensor powers of `X'` through the idempotent of its column chain. Then they map onto the endomorphism algebras of the tensor powers of `X` through
the idempotent of its column chain, with the same kernels, and one element `z` of the Hecke
algebra on `n` strands goes to the idempotents `ν' ≫ ν` and `μ' ≫ μ` of retractions of the
`n`-th tensor powers onto the unit objects. -/
theorem PieriSystem.exists_heckeHom_of_alcove (hn : 2 ≤ n) (hl : n + 2 ≤ l) {X : C} {X' : C'}
    (P : PieriSystem k X (Alc n l) (Alc.edge n l))
    (hP : Nonempty (P.T n (Alc.colLabel n l (by omega) le_rfl) ≅ 𝟙_ C))
    (P' : PieriSystem k X' (Alc n l) (Alc.edge n l))
    (hP' : Nonempty (P'.T n (Alc.colLabel n l (by omega) le_rfl) ≅ 𝟙_ C'))
    {t : k} (ht : 1 + t ≠ 0)
    (hτ : BraidRel (P.chainIdem (Alc.colChain n l hn hl)) (t / (1 + t) ^ 2))
    (φ' : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X' m))
    (hT' : ∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X' m) - (1 + t) • ePlace (P'.chainIdem (Alc.colChain n l hn hl)) m i)
    (hφ' : ∀ m, Function.Surjective (φ' m)) :
    ∃ φ : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X m),
      (∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (t - 1) t i) =
        t • 𝟙 (lpow X m) - (1 + t) • ePlace (P.chainIdem (Alc.colChain n l hn hl)) m i) ∧
      (∀ m, Function.Surjective (φ m)) ∧ (∀ m x, φ m x = 0 ↔ φ' m x = 0) ∧
      ∃ (z : HeckeAlgebraB k (t - 1) t n) (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C)
        (μ : 𝟙_ C' ⟶ lpow X' n) (μ' : lpow X' n ⟶ 𝟙_ C'),
        ν ≫ ν' = 𝟙 (𝟙_ C) ∧ μ ≫ μ' = 𝟙 (𝟙_ C') ∧ ν' ≫ ν = φ n z ∧ μ' ≫ μ = φ' n z := by
  have hcol1 : (1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (by omega : 1 ≤ n)
  have hcol2 : (2 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hn
  have hrow2 : (2 : ℕ∞) ≤ ((l - n : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 ≤ l - n)
  have := P.simple_of_labelChain (Alc.colChain n l hn hl) hcol1
  have := P'.simple_of_labelChain (Alc.colChain n l hn hl) hcol1
  -- the two towers
  obtain ⟨T, hι, hTe, -, hηd, -, hd, -, -⟩ := P.exists_tower_of_chains hn
    (Alc.colChain n l hn hl) (Alc.rowChain n l hn hl) hrow2 (Alc.rowChain_c_one n l hn hl)
    (Alc.rowChain_c_two n l hn hl)
  obtain ⟨T', hι', hTe', -, hηd', -, hd', -, hE'⟩ := P'.exists_tower_of_chains hn
    (Alc.colChain n l hn hl) (Alc.rowChain n l hn hl) hrow2 (Alc.rowChain_c_one n l hn hl)
    (Alc.rowChain_c_two n l hn hl)
  -- the parameter `t` belongs to both towers
  have hq : T.τ * (1 + t) ^ 2 = t := by
    rw [← P.tau_eq_of_braid (Alc.colChain n l hn hl) T hι hTe hcol2 hηd hτ]
    field_simp
  have hq' : T'.τ * (1 + t) ^ 2 = t :=
    (P'.chain (Alc.colChain n l hn hl) T' hι' hTe' hcol1 n le_rfl).tau_mul_of_algHom hn hηd'
      ht (φ' 3) fun i => by
        rw [hT' 3 i, T'.ePos_eq_ePlace _ (fun _ _ => hι' _ _) hTe']
        rfl
  have hφ'eq : ∀ m, φ' m = T'.heckeHom t hq' m := fun m =>
    HeckeAlgebraB.algHom_ext (t - 1) t fun i => by
      rw [hT' m i, T'.heckeHom_T_eq_ePlace _ (fun _ _ => hι' _ _) hTe']
  -- the ratios of the partial traces agree: both column chains stop at the level `n`
  obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hNn : ((N + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hN.ge
  have hstop : ¬ ((N + 1 + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := fun hle => by
    have : N + 1 + 1 ≤ n := by exact_mod_cast hle
    omega
  have hη : T.η * T'.d = T'.η * T.d := by
    have e1 := (P.chain (Alc.colChain n l hn hl) T hι hTe hcol1 (N + 1) hNn).eta_mul_geom_sum
      ((P.ladder (Alc.colChain n l hn hl)).z_of_not_le hstop) hηd t hq
    have e2 := (P'.chain (Alc.colChain n l hn hl) T' hι' hTe' hcol1 (N + 1)
      hNn).eta_mul_geom_sum ((P'.ladder (Alc.colChain n l hn hl)).z_of_not_le hstop) hηd' t hq'
    have hs := ((P.chain (Alc.colChain n l hn hl) T hι hTe hcol1 (N + 1)
      hNn).s_mul_geom_sum_of_lt hηd t hq (Nat.lt_succ_self N)).1
    refine mul_right_cancel₀ (mul_ne_zero ht hs) ?_
    linear_combination T'.d * e1 - T.d * e2
  -- the linear forms on the endomorphisms of the unit objects
  let ε : End (lpow X 0) →ₗ[k] k :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      (IsTensor.unit_end (k := k) (C := C))).symm.toLinearMap
  let ε' : End (lpow X' 0) →ₗ[k] k :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C')))
      (IsTensor.unit_end (k := k) (C := C'))).symm.toLinearMap
  have hε : ε 1 = 1 := by
    change (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      (IsTensor.unit_end (k := k) (C := C))).symm 1 = 1
    rw [LinearEquiv.symm_apply_eq]
    exact (map_one (algebraMap k (End (𝟙_ C)))).symm
  have hε' : ε' 1 = 1 := by
    change (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C')))
      (IsTensor.unit_end (k := k) (C := C'))).symm 1 = 1
    rw [LinearEquiv.symm_apply_eq]
    exact (map_one (algebraMap k (End (𝟙_ C')))).symm
  have hεnd : ∀ a : End (lpow X' 0), a ≠ 0 → ∃ w : End (lpow X' 0), ε' (a * w) ≠ 0 :=
    fun a ha => ⟨1, by
      rw [mul_one]
      exact (LinearEquiv.map_ne_zero_iff _).2 ha⟩
  have key : ∀ m, Function.Surjective (T.heckeHom t hq m) ∧
      ∀ x, T.heckeHom t hq m x = 0 ↔ T'.heckeHom t hq' m x = 0 := fun m => by
    have := P.finite_end_lpow m
    have := P'.finite_end_lpow m
    refine Tower.heckeHom_surjective_and_eq_zero_iff T T' ε ε' hε hε' hd hd' hη t hq hq' m
      (by rw [P.finrank_end_lpow, P'.finrank_end_lpow])
      (T'.exists_trace_ne_zero ε' hεnd hE' m) ?_
    rw [← hφ'eq m]
    exact hφ' m
  -- the determinant
  obtain ⟨e⟩ := hP
  obtain ⟨e'⟩ := hP'
  have hc := Alc.colChain_c n l hn hl (le_refl n)
  let d : P.T n ((Alc.colChain n l hn hl).c n) ≅ 𝟙_ C := eqToIso (congrArg (P.T n) hc) ≪≫ e
  let d' : P'.T n ((Alc.colChain n l hn hl).c n) ≅ 𝟙_ C' :=
    eqToIso (congrArg (P'.T n) hc) ≪≫ e'
  refine ⟨fun m => T.heckeHom t hq m,
    fun m i => T.heckeHom_T_eq_ePlace _ (fun _ _ => hι _ _) hTe t hq m i,
    fun m => (key m).1, fun m x => by rw [hφ'eq m]; exact (key m).2 x,
    HeckeAlgebraB.columnElt t n, P.detIncl (Alc.colChain n l hn hl) d,
    P.detProj (Alc.colChain n l hn hl) d, P'.detIncl (Alc.colChain n l hn hl) d',
    P'.detProj (Alc.colChain n l hn hl) d', P.detIncl_detProj _ le_rfl d,
    P'.detIncl_detProj _ le_rfl d', ?_, ?_⟩
  · rw [P.detProj_detIncl _ le_rfl d]
    exact ((P.chain (Alc.colChain n l hn hl) T hι hTe hcol1 n le_rfl).heckeHom_columnElt hηd t
      hq (by omega) (Nat.le_succ n)).symm
  · rw [P'.detProj_detIncl _ le_rfl d', hφ'eq n]
    exact ((P'.chain (Alc.colChain n l hn hl) T' hι' hTe' hcol1 n le_rfl).heckeHom_columnElt
      hηd' t hq' (by omega) (Nat.le_succ n)).symm

end KSide

end KazhdanWenzl
