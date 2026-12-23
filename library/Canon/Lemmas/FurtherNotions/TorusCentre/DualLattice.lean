/-
The lattice on which a functional and its multiples by an order have integral values.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartFamily
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Dual lattices

Let the `R`-algebra `E` act on a vector space `V` over the field `K`, and let `O` be a subring of
`K`.  A functional on `V` defines a lattice over `O` that `E` keeps: the vectors on which all
multiples of the functional by members of `E` have values in `O`.

## Main definitions

* `FurtherNotions.TorusCentre.dualLattice`: this lattice.

## Main results

* `FurtherNotions.TorusCentre.fg_dualLattice`: it is finitely generated.
* `FurtherNotions.TorusCentre.span_dualLattice`: it spans the vector space.
* `FurtherNotions.TorusCentre.isChartFamily_dualLattice`: the lattices over the charts of a projective
  scheme are the sections of a sheaf.
-/

universe u

open Module
open StatementNotions.GenusOne (IsChartFamily chartRing)

namespace FurtherNotions.TorusCentre

section Definition

variable {R K V E : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Ring E] (O : Subalgebra R K) (ρ : E →+* End K V) (φ : Dual K V)

/-- The vectors on which the multiples of the functional `φ` by members of `E` have values in
`O`. -/
def dualLattice : Submodule O V where
  carrier := {v | ∀ e, φ (ρ e v) ∈ O}
  add_mem' hv hw e := by rw [map_add, map_add]; exact add_mem (hv e) (hw e)
  zero_mem' e := by rw [map_zero, map_zero]; exact zero_mem O
  smul_mem' a v hv e := by
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    exact O.mul_mem a.2 (hv e)

variable {O ρ φ}

/-- The lattice is stable under `E`. -/
theorem apply_mem_dualLattice {v : V} (hv : v ∈ dualLattice O ρ φ) (e : E) :
    ρ e v ∈ dualLattice O ρ φ := fun e' => by
  rw [← Module.End.mul_apply, ← map_mul]
  exact hv (e' * e)

/-- It suffices to test the multiples by generators of `E`. -/
theorem mem_dualLattice_of_span_eq_top [Algebra R E]
    (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e) {t : Set E}
    (ht : Submodule.span R t = ⊤) {v : V} (hv : ∀ e ∈ t, φ (ρ e v) ∈ O) :
    v ∈ dualLattice O ρ φ := fun e => by
  have he : e ∈ Submodule.span R t := ht ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem e he => exact hv e he
  | zero => simp
  | add e e' _ _ he he' =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact add_mem he he'
  | smul r e _ he =>
    rw [hsmul, LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact mul_mem (O.algebraMap_mem r) he

end Definition

section Lattice

variable {R K V E : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [AddCommGroup V]
  [Module K V] [Ring E] {O : Subalgebra R K} {ρ : E →+* End K V} {φ : Dual K V}

/-- The multiples of the functional contain a dual basis. -/
theorem exists_basis_repr_eq [FiniteDimensional K V] (hφ : φ ≠ 0)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (c : Fin (finrank K V) → E), ∀ k v,
      φ (ρ (c k) v) = b.repr v k := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  obtain ⟨v₀, hv₀⟩ : ∃ v, φ v = 1 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hφ
    exact ⟨(φ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  let b := finBasis K V
  choose r hr c hc using fun k => hspan ((b.coord k).smulRight v₀)
  refine ⟨b.unitsSMul fun k => Units.mk0 (algebraMap R K (r k))⁻¹
    (inv_ne_zero ((map_ne_zero_iff _ hinj).2 (hr k))), c, fun k v => ?_⟩
  rw [hc, Basis.repr_unitsSMul]
  simp [hv₀, Units.smul_def]

/-- The lattice is finitely generated. -/
theorem fg_dualLattice [FiniteDimensional K V] [IsNoetherianRing O] (hφ : φ ≠ 0)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g) :
    (dualLattice O ρ φ).FG := by
  obtain ⟨b, c, hb⟩ := exists_basis_repr_eq hφ hspan
  let f : dualLattice O ρ φ →ₗ[O] Fin (finrank K V) → O :=
    { toFun v k := ⟨φ (ρ (c k) v), v.2 (c k)⟩
      map_add' v w := by ext k; simp
      map_smul' a v := by
        ext k
        simp only [SetLike.val_smul, LinearMap.map_smul_of_tower]
        rfl }
  have hf : Function.Injective f := fun v w h => Subtype.ext (b.repr.injective (by
    ext k
    rw [← hb, ← hb]
    exact congrArg Subtype.val (congrFun h k)))
  have := isNoetherian_of_injective f hf
  exact Module.Finite.iff_fg.1 inferInstance

/-- The lattice spans the vector space. -/
theorem span_dualLattice [IsDomain R] [Algebra.IsAlgebraic R K] [Algebra R E] [Module.Finite R E]
    (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (hO : integralClosure R K ≤ O) : Submodule.span K (dualLattice O ρ φ : Set V) = ⊤ := by
  classical
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := E)
  obtain ⟨s, hs, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples R
    (t.image fun e => φ (ρ e v))
  have hs0 : algebraMap R K s ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hs
  rw [← inv_smul_smul₀ hs0 v]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    (mem_dualLattice_of_span_eq_top hsmul ht fun e he => ?_))
  rw [map_smul, map_smul, smul_eq_mul, ← Algebra.smul_def]
  exact hO (h _ (Finset.mem_image_of_mem _ he))

end Lattice

section Charts

variable {R K V E : Type u} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V] [Ring E] {ρ : E →+* End K V} {φ : Dual K V} {ι : Type}
  {x : ι → K}

/-- The powers of a quotient of coordinates bring the functions on one chart to another one. -/
theorem exists_pow_mul_mem_chartRing (hx : ∀ i, x i ≠ 0) {i : ι} {a : K}
    (ha : a ∈ chartRing R x i) (j : ι) :
    ∃ k : ℕ, ∀ n ≥ k, (x i / x j) ^ n * a ∈ chartRing R x j := by
  have hmem (l : ι) : x l / x j ∈ chartRing R x j := Algebra.subset_adjoin ⟨l, rfl⟩
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨l, rfl⟩ := ha
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ, mul_assoc, mul_comm (x i / x j), div_mul_div_cancel₀ (hx i)]
    exact mul_mem (pow_mem (hmem i) n) (hmem l)
  | algebraMap r => exact ⟨0, fun n _ => mul_mem (pow_mem (hmem i) n) (algebraMap_mem _ r)⟩
  | add a b _ _ ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨max k l, fun n hn => ?_⟩
    rw [mul_add]
    exact add_mem (hk n (le_of_max_le_left hn)) (hl n (le_of_max_le_right hn))
  | mul a b _ _ ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨k + l, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_add, mul_assoc, mul_comm _ (a * b), ← mul_assoc, mul_mul_mul_comm]
    exact mul_mem (mul_mem (hk k le_rfl) (hl l le_rfl)) (pow_mem (hmem i) n)

/-- The lattices over the charts are the sections of a sheaf. -/
theorem isChartFamily_dualLattice (hx : ∀ i, x i ≠ 0) [Algebra R E] [Module.Finite R E]
    (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e) :
    IsChartFamily x fun i => (dualLattice (chartRing R x i) ρ φ).restrictScalars R where
  ne_zero := hx
  smul_mem i j v hv := (dualLattice (chartRing R x i) ρ φ).smul_mem
    (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : chartRing R x i) hv
  exists_smul_mem i j v hv := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := E)
    choose k hk using fun e => exists_pow_mul_mem_chartRing hx (hv e) j
    refine ⟨t.sup k, mem_dualLattice_of_span_eq_top hsmul ht fun e he => ?_⟩
    rw [map_smul, map_smul, smul_eq_mul]
    exact hk e _ (Finset.le_sup he)

end Charts

end FurtherNotions.TorusCentre
