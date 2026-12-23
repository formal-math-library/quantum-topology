/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Sewing.LevelModule
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopCovers
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Linear forms on the vacuum module from their values on lists over a dense ring

Let `A` be a ring of functions whose expansions in a local parameter are dense in the Laurent
series.  The functions of lists with entries in `A ⊗ g` which are linear in each entry, which
satisfy the relations of the affine Lie algebra at level `ℓ`, and which vanish on the lists ending
in a function of high order, form a module of level `ℓ` of the affine Lie algebra.  So such a
function is given by a linear form on the vacuum module, provided that it satisfies the relations
of the vacuum.

## Main definitions

* `BasicBundle.Theta.smoothListFunctions κ ℓ e`: the functions of lists.
* `BasicBundle.Theta.appendTensor a x`: appending `a ⊗ x` to the lists.
* `BasicBundle.Theta.listCurrents κ ℓ he`: the currents on these functions.

## Main results

* `BasicBundle.Theta.exists_form_of_dense_lists`: the linear form of a function of lists.
* `HopfAlgebra.CellDatum.VacuumModule.exists_form`: **the case of the functions on the overlap of
  two charts of a curve.**
-/

noncomputable section

open scoped TensorProduct
open HahnSeries LieAlgebra LieAlgebra.AffineLaurent LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaurentSeries

/-- The residue pairing of two series vanishes if the sum of their orders is positive. -/
theorem residuePairing_eq_zero {f h : LaurentSeries ℂ} {a b : ℤ} (hf : f ∈ degreeGE a)
    (hh : h ∈ degreeGE b) (hab : 0 < a + b) : residuePairing ℂ f h = 0 :=
  coeff_mul_eq_zero_of_lt
    (fun k hk => show (k : ℂ) * f.coeff k = 0 by rw [hf k hk, mul_zero]) hh hab

/-- The product and the residue pairing are continuous. -/
theorem exists_mul_sub_mem_degreeGE (f h : LaurentSeries ℂ) (N : ℤ) :
    ∃ K : ℤ, ∀ f' h' : LaurentSeries ℂ, f' - f ∈ degreeGE K → h' - h ∈ degreeGE K →
      f' * h' - f * h ∈ degreeGE N ∧ residuePairing ℂ f' h' = residuePairing ℂ f h := by
  have hf : f ∈ degreeGE f.order := fun k hk => coeff_eq_zero_of_lt_order hk
  have hh : h ∈ degreeGE h.order := fun k hk => coeff_eq_zero_of_lt_order hk
  refine ⟨max h.order (max (max N 1 - h.order) (max N 1 - f.order)), fun f' h' h1 h2 => ?_⟩
  have hh' : h' ∈ degreeGE h.order := by
    simpa using add_mem (degreeGE_anti (by simp) h2) hh
  replace h1 := degreeGE_anti (m := max N 1 - h.order) (by simp) h1
  replace h2 := degreeGE_anti (m := max N 1 - f.order) (by simp) h2
  constructor
  · have h3 := degreeGE_anti (m := N) (by simp) (mul_mem_degreeGE h1 hh')
    have h4 := degreeGE_anti (m := N) (by simp) (mul_mem_degreeGE hf h2)
    convert add_mem h3 h4 using 1
    ring
  · have h3 := residuePairing_eq_zero h1 hh' (by simp)
    have h4 := residuePairing_eq_zero hf h2 (by simp)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
    rw [map_sub, sub_eq_zero] at h4
    exact h3.trans h4

end LaurentSeries

namespace BasicBundle.Theta

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (κ : LinearMap.BilinForm ℂ g) (ℓ : ℂ)
  {A : Type} [CommRing A] [Algebra ℂ A] (e : A →+* LaurentSeries ℂ)

/-- The functions of lists with entries in `A ⊗ g` that are linear in each entry, satisfy the
relations of the affine Lie algebra at level `ℓ` and vanish on the lists ending in a function of
high order. -/
def smoothListFunctions : Submodule ℂ (List (A ⊗[ℂ] g) → ℂ) where
  carrier := {φ | (∀ u v, IsLinearMap ℂ fun X => φ (u ++ X :: v)) ∧
    (∀ u v (a b : A) (x y : g),
      φ (u ++ (a ⊗ₜ x) :: (b ⊗ₜ y) :: v) - φ (u ++ (b ⊗ₜ y) :: (a ⊗ₜ x) :: v) =
        φ (u ++ ((a * b) ⊗ₜ ⁅x, y⁆) :: v) +
          ℓ * (residuePairing ℂ (e a) (e b) * κ x y) * φ (u ++ v)) ∧
    ∃ n : ℤ, ∀ u a x, e a ∈ degreeGE n → φ (u ++ [a ⊗ₜ x]) = 0}
  zero_mem' := ⟨fun _ _ => (0 : _ →ₗ[ℂ] ℂ).isLinear, by simp, 0, fun _ _ _ _ => rfl⟩
  add_mem' := fun ⟨h1, h2, n, h3⟩ ⟨k1, k2, m, k3⟩ =>
    ⟨fun u v => ((h1 u v).mk' _ + (k1 u v).mk' _).isLinear, fun u v a b x y => by
      simp only [Pi.add_apply]
      linear_combination h2 u v a b x y + k2 u v a b x y, max n m, fun u a x h => by
      rw [Pi.add_apply, h3 u a x (degreeGE_anti (le_max_left n m) h),
        k3 u a x (degreeGE_anti (le_max_right n m) h), add_zero]⟩
  smul_mem' := fun c _ ⟨h1, h2, n, h3⟩ =>
    ⟨fun u v => (c • (h1 u v).mk' _).isLinear, fun u v a b x y => by
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * h2 u v a b x y, n, fun u a x h => by
      rw [Pi.smul_apply, h3 u a x h, smul_zero]⟩

variable {κ ℓ e}

/-- Appending `b ⊗ y` to the lists. -/
def appendTensor (b : A) (y : g) (φ : smoothListFunctions κ ℓ e) : smoothListFunctions κ ℓ e :=
  ⟨fun u => φ.1 (u ++ [b ⊗ₜ y]), fun u v => by simpa using φ.2.1 u (v ++ [b ⊗ₜ y]),
    fun u v a a' x x' => by simpa using φ.2.2.1 u (v ++ [b ⊗ₜ y]) a a' x x', by
    obtain ⟨n, hn⟩ := φ.2.2.2
    have hb : e b ∈ degreeGE (e b).order := fun k hk => coeff_eq_zero_of_lt_order hk
    refine ⟨max n (max n 1 - (e b).order), fun u a x ha => ?_⟩
    have ha' := degreeGE_anti (le_max_right n _) ha
    have h1 := φ.2.2.1 u [] a b x y
    have h3 : φ.1 (u ++ [(a * b) ⊗ₜ ⁅x, y⁆]) = 0 := hn _ _ _ <| by
      rw [map_mul]
      exact degreeGE_anti (by simp) (mul_mem_degreeGE ha' hb)
    have h4 := hn (u ++ [b ⊗ₜ y]) a x (degreeGE_anti (le_max_left n _) ha)
    rw [residuePairing_eq_zero ha' hb (by simp), h3] at h1
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h4 ⊢
    linear_combination h1 + h4⟩

/-- The value after appending. -/
theorem appendTensor_apply (b : A) (y : g) (φ : smoothListFunctions κ ℓ e) (u : List (A ⊗[ℂ] g)) :
    (appendTensor b y φ).1 u = φ.1 (u ++ [b ⊗ₜ y]) := rfl

/-- Functions that agree up to the order of smoothness act in the same way. -/
theorem appendTensor_congr {φ : smoothListFunctions κ ℓ e} {n n' : ℤ} {f : LaurentSeries ℂ}
    {a a' : A} (hn : ∀ u a x, e a ∈ degreeGE n → φ.1 (u ++ [a ⊗ₜ x]) = 0)
    (h : e a - f ∈ degreeGE n) (h' : e a' - f ∈ degreeGE n') (hle : n ≤ n') (x : g) :
    appendTensor a x φ = appendTensor a' x φ :=
  Subtype.ext <| funext fun u => by
    have h0 := hn u (a - a') x (by
      rw [map_sub, ← sub_sub_sub_cancel_right (e a) (e a') f]
      exact sub_mem h (degreeGE_anti hle h'))
    rw [TensorProduct.sub_tmul, (φ.2.1 u []).map_sub] at h0
    exact sub_eq_zero.1 h0

variable (he : ∀ (f : LaurentSeries ℂ) (n : ℤ), ∃ a, e a - f ∈ degreeGE n)

/-- The action of `t ^ m ⊗ x` on the functions of lists. -/
def listMode (m : ℤ) : g →ₗ[ℂ] Module.End ℂ (smoothListFunctions κ ℓ e) :=
  LinearMap.mk₂ ℂ (fun x φ => appendTensor (he (single m 1) φ.2.2.2.choose).choose x φ)
    (fun x y φ => Subtype.ext <| funext fun u => by
      simp only [appendTensor_apply, TensorProduct.tmul_add]
      exact (φ.2.1 u []).map_add _ _)
    (fun c x φ => Subtype.ext <| funext fun u => by
      simp only [appendTensor_apply, TensorProduct.tmul_smul]
      exact (φ.2.1 u []).map_smul _ _)
    (fun x φ ψ => by
      obtain ⟨a, ha⟩ := he (single m 1) (max φ.2.2.2.choose (max ψ.2.2.2.choose
        (φ + ψ).2.2.2.choose))
      rw [appendTensor_congr φ.2.2.2.choose_spec (he _ _).choose_spec ha (by simp),
        appendTensor_congr ψ.2.2.2.choose_spec (he _ _).choose_spec ha (by simp),
        appendTensor_congr (φ + ψ).2.2.2.choose_spec (he _ _).choose_spec ha (by simp)]
      rfl)
    (fun c x φ => by
      obtain ⟨a, ha⟩ := he (single m 1) (max φ.2.2.2.choose (c • φ).2.2.2.choose)
      rw [appendTensor_congr φ.2.2.2.choose_spec (he _ _).choose_spec ha (by simp),
        appendTensor_congr (c • φ).2.2.2.choose_spec (he _ _).choose_spec ha (by simp)]
      rfl)

/-- The action of `t ^ m ⊗ x` is that of a function near to `t ^ m`. -/
theorem listMode_apply {φ : smoothListFunctions κ ℓ e} {n : ℤ} {m : ℤ} {a : A}
    (hn : ∀ u a x, e a ∈ degreeGE n → φ.1 (u ++ [a ⊗ₜ x]) = 0) (h : e a - single m 1 ∈ degreeGE n)
    (x : g) : listMode he m x φ = appendTensor a x φ := by
  rcases le_total n φ.2.2.2.choose with hle | hle
  · exact (appendTensor_congr hn h (he _ _).choose_spec hle x).symm
  · exact appendTensor_congr φ.2.2.2.choose_spec (he _ _).choose_spec h hle x

/-- The commutator of the actions of `t ^ m ⊗ x` and `t ^ n ⊗ y`. -/
theorem listMode_commutator (m n : ℤ) (x y : g) :
    listMode he m x * listMode he n y - listMode he n y * listMode he m x =
      listMode (κ := κ) (ℓ := ℓ) he (m + n) ⁅x, y⁆ +
        (if m + n = 0 then (m : ℂ) * (ℓ * κ x y) else 0) • 1 := by
  refine LinearMap.ext fun φ => ?_
  obtain ⟨N, hN⟩ := φ.2.2.2
  obtain ⟨N₁, hN₁⟩ := (listMode he m x φ).2.2.2
  obtain ⟨N₂, hN₂⟩ := (listMode he n y φ).2.2.2
  obtain ⟨K, hK⟩ := exists_mul_sub_mem_degreeGE (single m 1) (single n 1) N
  obtain ⟨a, ha⟩ := he (single m 1) (max (max N K) (max N₁ N₂))
  obtain ⟨b, hb⟩ := he (single n 1) (max (max N K) (max N₁ N₂))
  obtain ⟨h1, h2⟩ := hK (e a) (e b) (degreeGE_anti (by simp) ha) (degreeGE_anti (by simp) hb)
  rw [single_mul_single, one_mul, ← map_mul] at h1
  rw [residuePairing_single_single] at h2
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply]
  rw [listMode_apply he hN₂ (degreeGE_anti (by simp) ha),
    listMode_apply he hN₁ (degreeGE_anti (by simp) hb),
    listMode_apply he hN (degreeGE_anti (by simp) ha),
    listMode_apply he hN (degreeGE_anti (by simp) hb), listMode_apply he hN h1]
  refine Subtype.ext <| funext fun u => ?_
  have h3 := φ.2.2.1 u [] a b x y
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, appendTensor_apply, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, h2] at h3 ⊢
  rw [h3]
  split_ifs <;> ring

variable (κ ℓ) in
/-- The currents on the functions of lists. -/
def listCurrents : Currents κ ℓ (smoothListFunctions κ ℓ e) where
  mode := listMode he
  commutator := listMode_commutator he
  smooth φ := by
    obtain ⟨N, hN⟩ := φ.2.2.2
    refine ⟨N, fun m hm x => ?_⟩
    rw [listMode_apply he hN (a := 0) (by
      simpa using degreeGE_anti hm (single_mem_degreeGE m (1 : ℂ)))]
    exact Subtype.ext <| funext fun u => hN u 0 x (by simp)

/-- The action of a loop is that of a function near to it. -/
theorem loopOperator_apply (hec : ∀ (c : ℂ) a, e (c • a) = c • e a) {φ : smoothListFunctions κ ℓ e}
    {n : ℤ} {f : LaurentSeries ℂ} {a : A}
    (hn : ∀ u a x, e a ∈ degreeGE n → φ.1 (u ++ [a ⊗ₜ x]) = 0) (h : e a - f ∈ degreeGE n)
    (x : g) : (listCurrents κ ℓ he).loopOperator f x φ = appendTensor a x φ := by
  have hlo : ∀ k < f.order, f.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
  choose b hb using fun k : ℤ => he (single k 1) n
  have h1 : (listCurrents κ ℓ he).loopOperator f x φ =
      ∑ k ∈ Finset.Icc f.order (n - 1), f.coeff k • appendTensor (b k) x φ := by
    refine (seriesOperator_apply_eq_sum ((listCurrents κ ℓ he).mode_eventually_zero x) hlo
      fun k hk => ?_).trans
      (Finset.sum_congr rfl fun k _ => congrArg _ (listMode_apply he hn (hb k) x))
    exact (listMode_apply he hn (a := 0) (by
      simpa using degreeGE_anti (by omega) (single_mem_degreeGE k (1 : ℂ))) x).trans
      (Subtype.ext <| funext fun u => hn u 0 x (by simp))
  have h2 : e (∑ k ∈ Finset.Icc f.order (n - 1), f.coeff k • b k) - f ∈ degreeGE n := by
    have h3 : ∑ k ∈ Finset.Icc f.order (n - 1), f.coeff k • (e (b k) - single k 1) ∈
        degreeGE (k := ℂ) n := sum_mem fun k _ j hj => by
      rw [coeff_smul, hb k j hj, smul_zero]
    have h4 : f - truncation f f.order (n - 1) ∈ degreeGE n := fun j hj =>
      coeff_sub_truncation hlo (by omega)
    convert sub_mem h3 h4 using 1
    simp only [truncation, map_sum, hec, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [h1, ← appendTensor_congr hn h2 h le_rfl x]
  refine Subtype.ext <| funext fun u => ?_
  have h3 := map_sum ((φ.2.1 u []).mk' _) (fun k => f.coeff k • (b k ⊗ₜ[ℂ] x))
    (Finset.Icc f.order (n - 1))
  simp only [map_smul, IsLinearMap.mk'_apply] at h3
  simp only [appendTensor_apply, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', h3,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]

variable {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

/-- Commuting operators whose difference kills a vector have the same powers on it. -/
theorem pow_apply_eq_of_commute {M : Type*} [AddCommGroup M] [Module ℂ M] {T P : Module.End ℂ M}
    (h : Commute T P) {w : M} (hw : T w = P w) (k : ℕ) : (T ^ k) w = (P ^ k) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply, (h.pow_right k).eq,
      Module.End.mul_apply, hw, ← Module.End.mul_apply, ← pow_succ]

include he in
/-- **The linear form of a function of lists over a dense ring.** -/
theorem exists_form_of_dense_lists (hec : ∀ (c : ℂ) a, e (c • a) = c • e a) {ι M : Type}
    [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M) (v₀ : M) (r : ι → g)
    (hr : ∀ i, κ (r i) (r i) = 0)
    (huniv : ∀ (N : Type) [AddCommGroup N] [Module ℂ N] (π : LevelModule hκ hκs ℓ N) (w : N),
      (∀ f ∈ degreeGE 0, ∀ x, π.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0) →
      (∀ i, ∃ k : ℕ, (π.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ r i)) ^ k) w = 0) →
      ∃ G : M →ₗ[ℂ] N, G v₀ = w ∧ ∀ u y, G (ρ.toLieHom u y) = π.toLieHom u (G y))
    (Ψ : List (A ⊗[ℂ] g) → ℂ) (hlin : ∀ u v, IsLinearMap ℂ fun X => Ψ (u ++ X :: v))
    (hbr : ∀ u v (a b : A) (x y : g),
      Ψ (u ++ (a ⊗ₜ x) :: (b ⊗ₜ y) :: v) - Ψ (u ++ (b ⊗ₜ y) :: (a ⊗ₜ x) :: v) =
        Ψ (u ++ ((a * b) ⊗ₜ ⁅x, y⁆) :: v) +
          ℓ * (residuePairing ℂ (e a) (e b) * κ x y) * Ψ (u ++ v))
    (hreg : ∀ u a x, e a ∈ degreeGE 0 → Ψ (u ++ [a ⊗ₜ x]) = 0)
    (hnil : ∀ i, ∃ a, e a - single (-1) 1 ∈ degreeGE 0 ∧
      ∃ k : ℕ, ∀ u, Ψ (u ++ List.replicate k (a ⊗ₜ r i)) = 0) :
    ∃ ψ : Module.Dual ℂ M, ∀ s : List (A × g),
      ψ ((s.map fun p => ρ.toLieHom (loop hκ hκs (e p.1 ⊗ₜ p.2))).prod v₀) =
        Ψ (s.map fun p => p.1 ⊗ₜ p.2) := by
  obtain ⟨π, -, hπ, -⟩ := (listCurrents κ ℓ he).exists_levelModule hκ hκs
  have hloop : ∀ a x φ, π.toLieHom (loop hκ hκs (e a ⊗ₜ x)) φ = appendTensor a x φ := by
    intro a x φ
    obtain ⟨n, hn⟩ := φ.2.2.2
    rw [hπ]
    exact loopOperator_apply he hec hn (by simp) x
  have hprod : ∀ (s : List (A × g)) φ u,
      ((s.map fun p => π.toLieHom (loop hκ hκs (e p.1 ⊗ₜ p.2))).prod φ).1 u =
        φ.1 (u ++ s.map fun p => p.1 ⊗ₜ p.2) := fun s => by
    induction s with
    | nil => simp
    | cons p s ih =>
      intro φ u
      refine (congrArg (·.1 u) (hloop p.1 p.2 _)).trans ((ih φ _).trans ?_)
      rw [List.append_assoc, List.map_cons, List.singleton_append]
  let w : smoothListFunctions κ ℓ e := ⟨Ψ, hlin, hbr, 0, hreg⟩
  obtain ⟨G, hG, hGρ⟩ := huniv _ π w (fun f hf x => by
      rw [hπ, loopOperator_apply he hec hreg (a := 0) (by simpa using neg_mem hf)]
      exact Subtype.ext <| funext fun u => hreg u 0 x (by simp)) fun i => by
    obtain ⟨a, ha, k, hk⟩ := hnil i
    refine ⟨k, ?_⟩
    have hcomm : ⁅π.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ r i)),
        π.toLieHom (loop hκ hκs (e a ⊗ₜ r i))⁆ = 0 := by
      rw [← LieHom.map_lie, loop_lie_loop, lie_self, hr]
      simp
    rw [pow_apply_eq_of_commute (sub_eq_zero.1 hcomm) ((congrArg (· w) (hπ _ _)).trans
      ((loopOperator_apply he hec hreg ha _).trans (hloop _ _ _).symm))]
    refine Subtype.ext <| funext fun u => ?_
    have := hprod (List.replicate k (a, r i)) w u
    rw [List.map_replicate, List.prod_replicate, List.map_replicate] at this
    exact this.trans (hk u)
  refine ⟨LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) [] ∘ₗ (smoothListFunctions κ ℓ e).subtype ∘ₗ G,
    fun s => ?_⟩
  have hGs : G ((s.map fun p => ρ.toLieHom (loop hκ hκs (e p.1 ⊗ₜ p.2))).prod v₀) =
      (s.map fun p => π.toLieHom (loop hκ hκs (e p.1 ⊗ₜ p.2))).prod w := by
    induction s with
    | nil => simpa using hG
    | cons p s ih => exact (hGρ _ _).trans (congrArg (π.toLieHom _) ih)
  simpa [hGs] using hprod s w []

end BasicBundle.Theta

open ClassicalLanglands.Picard

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- The expansion is linear. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.Disc.exp_smul {C : TwoChartCurve ℂ} (E : C.Disc)
    (c : ℂ) (a : C.A) : E.exp (c • a) = HahnSeries.C c * E.exp a := by
  rw [Algebra.smul_def, map_mul, E.exp.commutes]
  exact congrArg (· * E.exp a) (ofPowerSeries_C c)

namespace HopfAlgebra.CellDatum.VacuumModule

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}

/-- **The linear form of a function of lists of functions on the overlap of two charts.** -/
theorem exists_form (N : D.VacuumModule hκ hκs ℓ) {C : TwoChartCurve ℂ} (E : C.Disc)
    (Ψ : List (C.A ⊗[ℂ] PointDerivation ℂ H) → ℂ)
    (hlin : ∀ u v, IsLinearMap ℂ fun X => Ψ (u ++ X :: v))
    (hbr : ∀ u v (a b : C.A) (x y : PointDerivation ℂ H),
      Ψ (u ++ (a ⊗ₜ x) :: (b ⊗ₜ y) :: v) - Ψ (u ++ (b ⊗ₜ y) :: (a ⊗ₜ x) :: v) =
        Ψ (u ++ ((a * b) ⊗ₜ ⁅x, y⁆) :: v) +
          ℓ * (residuePairing ℂ (E.exp a) (E.exp b) * κ x y) * Ψ (u ++ v))
    (hreg : ∀ u b x, Ψ (u ++ [C.i₁ b ⊗ₜ x]) = 0)
    (hnil : ∀ i, ∃ a, E.exp a - single (-1) 1 ∈ degreeGE 0 ∧
      ∃ k : ℕ, ∀ u, Ψ (u ++ List.replicate k (a ⊗ₜ D.rootVector i)) = 0) :
    ∃ ψ : Module.Dual ℂ N.V, ∀ s : List (C.A × PointDerivation ℂ H),
      ψ ((s.map fun p => N.ρ.toLieHom (loop hκ hκs (E.exp p.1 ⊗ₜ p.2))).prod N.v₀) =
        Ψ (s.map fun p => p.1 ⊗ₜ p.2) :=
  BasicBundle.Theta.exists_form_of_dense_lists (e := (E.exp : C.A →+* LaurentSeries ℂ))
    E.exists_sub_mem (fun c a => (E.exp_smul c a).trans C_mul_eq_smul) N.ρ N.v₀ D.rootVector
    (fun i => D.form_rootVector_self i hκ) N.exists_hom Ψ hlin hbr (fun u a x ha => by
      obtain ⟨b, rfl⟩ := (E.mem_range_iff a).2 ha
      exact hreg u b x) hnil

end HopfAlgebra.CellDatum.VacuumModule
