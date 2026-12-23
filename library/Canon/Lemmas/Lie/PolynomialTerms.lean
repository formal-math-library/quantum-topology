import Canon.Lemmas.Lie.FormulaDegree
import Canon.Lie.PolynomialFormula
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Natural formulas of bounded degree are universal formulas

A natural formula in a two-tensor `t` whose coefficients have bounded degrees in the symbols is one
polynomial expression in `t` for each power of `ℏ`, summed over all choices of terms of `t`: each
part of degree `e` is the polarisation of its value at `e` terms.  So the rational associator and
the twist between two universal associators are universal formulas.

## Main results

* `LieAlgebra.FormulaDegree.exists_universalFormula`
* `LieAlgebra.FormulaDegree.exists_value_eq_ratAssociator`
* `LieAlgebra.FormulaDegree.exists_value_eq_twistBetween`
-/

open scoped TensorProduct

attribute [local instance 2000] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v w

namespace LieAlgebra.FormulaDegree

open UniversalEnvelopingAlgebra

section Terms

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The homomorphism of free Lie algebras that sends `x j` to `x (i j)` and `y j` to `y (i j)`. -/
noncomputable def rename {e r : ℕ} (i : Fin e → Fin r) :
    FreeLieAlgebra k (Fin e ⊕ Fin e) →ₗ⁅k⁆ FreeLieAlgebra k (Fin r ⊕ Fin r) :=
  FreeLieAlgebra.lift k (Sum.elim (fun j => FreeLieAlgebra.of k (Sum.inl (i j)))
    fun j => FreeLieAlgebra.of k (Sum.inr (i j)))

/-- The endomorphism that multiplies `x j` by `c j` and fixes the `y j`. -/
noncomputable def scale {r : ℕ} (c : Fin r → k) :
    FreeLieAlgebra k (Fin r ⊕ Fin r) →ₗ⁅k⁆ FreeLieAlgebra k (Fin r ⊕ Fin r) :=
  FreeLieAlgebra.lift k (Sum.elim (fun j => c j • FreeLieAlgebra.of k (Sum.inl j))
    fun j => FreeLieAlgebra.of k (Sum.inr j))

/-- The monomials with at most `d` symbols `x j`, which scale with the product of the factors of
these symbols. -/
def monomials (k : Type u) [CommRing k] (n r d : ℕ) : Set (⨂[k] (_ : Fin n),
    UniversalEnvelopingAlgebra k (FreeLieAlgebra k (Fin r ⊕ Fin r))) :=
  {y | ∃ e ≤ d, ∃ β : Fin e → Fin r, ∀ c, mapOn k (Fin n) (scale c) y = (∏ l, c (β l)) • y}

theorem symbolSpan_pow_le_span_monomials {r : ℕ} (d : ℕ) :
    symbolSpan k (Fin r ⊕ Fin r) n ^ d ≤ Submodule.span k (monomials k n r d) := by
  have h1 : ∀ d, 1 ∈ monomials k n r d := fun d =>
    ⟨0, Nat.zero_le d, Fin.elim0, fun c => by
      rw [map_one, Finset.univ_eq_empty, Finset.prod_empty, one_smul]⟩
  have hS : symbolSpan k (Fin r ⊕ Fin r) n ≤ Submodule.span k (monomials k n r 1) := by
    refine Submodule.span_mono ?_
    rintro _ (rfl | ⟨⟨j, z⟩, rfl⟩)
    · exact h1 1
    · rcases z with z | z
      · refine ⟨1, le_rfl, fun _ => z, fun c => ?_⟩
        dsimp only
        rw [← legAt_fin, mapOn_legAt, scale, FreeLieAlgebra.lift_of_apply, Fin.prod_univ_one,
          Sum.elim_inl, map_smul]
      · refine ⟨0, Nat.zero_le 1, Fin.elim0, fun c => ?_⟩
        dsimp only
        rw [← legAt_fin, mapOn_legAt, scale, FreeLieAlgebra.lift_of_apply, Sum.elim_inr,
          Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  intro x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (h1 0))
  | add x y i _ _ hx hy => exact add_mem hx hy
  | mem_mul a ha i x _ hx =>
    have h := Submodule.mul_mem_mul (hS ha) hx
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, ⟨p, hp, β, hy⟩, z, ⟨q, hq, γ, hz⟩, rfl⟩
    refine ⟨p + q, by omega, Fin.append β γ, fun c => ?_⟩
    dsimp only
    rw [map_mul, hy, hz, smul_mul_smul_comm, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- The alternating sum over the sets that contain a fixed set other than the whole one vanishes. -/
theorem sum_ite_subset_eq_zero {e : ℕ} {T : Finset (Fin e)} (hT : T ≠ Finset.univ) :
    ∑ W : Finset (Fin e), (-1 : ℤ) ^ W.card * (if T ⊆ W then 1 else 0) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
    by_contra! h
    exact hT (Finset.eq_univ_iff_forall.2 h)
  rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase i _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun W hW => ?_
  have hiW : i ∉ W := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.1 hW h)
  have h : T ⊆ insert i W ↔ T ⊆ W := Finset.subset_insert_iff_of_notMem hi
  rw [Finset.card_insert_of_notMem hiW, pow_succ]
  simp only [h]
  ring

/-- The number of elements of `V` that `i` sends to `a`. -/
def count {e r : ℕ} (i : Fin e → Fin r) (V : Finset (Fin e)) (a : Fin r) : ℤ :=
  ∑ v, if v ∈ V ∧ i v = a then 1 else 0

/-- **Polarisation of a monomial.** -/
theorem sum_count_eq_factorial {e r : ℕ} (β : Fin e → Fin r) :
    ∑ i : Fin e → Fin r, ∑ V : Finset (Fin e), (-1 : ℤ) ^ (e + V.card) * ∏ l, count i V (β l) =
      e.factorial := by
  have h1 : ∀ (i : Fin e → Fin r) (V : Finset (Fin e)), ∏ l, count i V (β l) =
      ∑ f : Fin e → Fin e, (if Finset.univ.image f ⊆ V then 1 else 0) *
        (if i ∘ f = β then 1 else 0) := fun i V => by
    unfold count
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h : (∀ l ∈ Finset.univ, f l ∈ V ∧ i (f l) = β l) ↔
        Finset.univ.image f ⊆ V ∧ i ∘ f = β :=
      ⟨fun h => ⟨Finset.image_subset_iff.2 fun l hl => (h l hl).1,
        funext fun l => (h l (Finset.mem_univ l)).2⟩,
        fun h l hl => ⟨Finset.image_subset_iff.1 h.1 l hl, congrFun h.2 l⟩⟩
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    by_cases hAB : Finset.univ.image f ⊆ V ∧ i ∘ f = β
    · rw [if_pos (h.2 hAB), if_pos hAB.1, if_pos hAB.2, one_mul]
    · rw [if_neg (mt h.1 hAB)]
      by_cases hA : Finset.univ.image f ⊆ V
      · rw [if_neg fun hB : i ∘ f = β => hAB ⟨hA, hB⟩, mul_zero]
      · rw [if_neg hA, zero_mul]
  have h2 : ∀ f : Fin e → Fin e,
      ∑ V : Finset (Fin e), (-1 : ℤ) ^ (e + V.card) * (if Finset.univ.image f ⊆ V then 1 else 0) =
        if Function.Bijective f then 1 else 0 := fun f => by
    simp only [pow_add, mul_assoc]
    rw [← Finset.mul_sum]
    by_cases hf : Function.Bijective f
    · have h : Finset.univ.image f = Finset.univ := Finset.image_univ_of_surjective hf.2
      rw [if_pos hf, h, Finset.sum_eq_single Finset.univ]
      · rw [if_pos (Finset.Subset.refl _), Finset.card_univ, Fintype.card_fin, mul_one, ← mul_pow]
        norm_num
      · intro V _ hV
        rw [if_neg fun h => hV (Finset.univ_subset_iff.1 h), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [if_neg hf, sum_ite_subset_eq_zero, mul_zero]
      intro h
      refine hf (Finite.surjective_iff_bijective.1 fun y => ?_)
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h ▸ Finset.mem_univ y)
      exact ⟨x, hx⟩
  have h3 : ∀ f : Fin e → Fin e, Function.Bijective f →
      ∑ i : Fin e → Fin r, (if i ∘ f = β then (1 : ℤ) else 0) = 1 := fun f hf => by
    let F := Equiv.ofBijective f hf
    have h : ∀ i : Fin e → Fin r, i ∘ f = β ↔ i = β ∘ F.symm := fun i =>
      (Equiv.eq_comp_symm F i β).symm
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  have h4 : ∀ f : Fin e → Fin e, ∑ i : Fin e → Fin r, ∑ V : Finset (Fin e), (-1 : ℤ) ^ (e + V.card) *
      ((if Finset.univ.image f ⊆ V then 1 else 0) * if i ∘ f = β then 1 else 0) =
        if Function.Bijective f then 1 else 0 := fun f => by
    simp only [← mul_assoc]
    simp only [← Finset.sum_mul, h2]
    rw [← Finset.mul_sum]
    split_ifs with hf
    · rw [h3 f hf, one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun f _ => h4 f, Finset.sum_boole, ← Fintype.card_subtype]
  norm_cast
  rw [← Fintype.card_congr (Equiv.ofBijective (fun σ : Equiv.Perm (Fin e) =>
    (⟨σ, σ.bijective⟩ : {f : Fin e → Fin e // Function.Bijective f}))
      ⟨fun σ τ h => Equiv.ext fun x => congrFun (congrArg Subtype.val h) x,
        fun f => ⟨Equiv.ofBijective f.1 f.2, rfl⟩⟩), Fintype.card_perm, Fintype.card_fin]

/-- Weights that pick out the `e`-th power among those of degree at most `d`. -/
theorem exists_weights (d : ℕ) : ∃ w : ℕ → Fin (d + 1) → ℚ, ∀ e ≤ d, ∀ j ≤ d,
    ∑ l, w e l * (l : ℚ) ^ j = if e = j then 1 else 0 := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Matrix.vandermonde fun l => ((l : ℕ) : ℚ)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2
    fun x y h => Fin.ext (Nat.cast_injective h))
  refine ⟨fun e l => if h : e < d + 1 then A⁻¹ ⟨e, h⟩ l else 0, fun e he j hj => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) ⟨e, Nat.lt_succ_of_le he⟩)
    ⟨j, Nat.lt_succ_of_le hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [dif_pos (Nat.lt_succ_of_le he)]
  have h' := h.trans (if_congr Fin.mk_eq_mk rfl rfl)
  exact h'

end Terms

section Polynomials

variable {k : Type u} [CommRing k] {n : ℕ}

theorem comp_rename {g : Type u} [LieRing g] [LieAlgebra k g] {e r : ℕ} (a b : Fin r → g)
    (i : Fin e → Fin r) : (FreeLieAlgebra.lift k (Sum.elim a b)).comp (rename i) =
      FreeLieAlgebra.lift k (Sum.elim (a ∘ i) (b ∘ i)) := FreeLieAlgebra.hom_ext fun z => by
  rw [LieHom.comp_apply, rename, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
  rcases z with z | z
  · exact FreeLieAlgebra.lift_of_apply _ _
  · exact FreeLieAlgebra.lift_of_apply _ _

/-- Scaling the terms of an expression and renaming them scales the terms of the expression for the
new number of terms. -/
theorem mapOn_rename_scale (Ψ : NaturalFormula k n) (m : ℕ) {e r : ℕ} (i : Fin e → Fin r)
    (V : Finset (Fin e)) (l : ℕ) :
    mapOn k (Fin n) (rename i) (mapOn k (Fin n) (scale fun j => if j ∈ V then (l : k) else 0)
      (PowerSeries.coeff m (Ψ.expr e))) =
        mapOn k (Fin n) (scale fun a => (l : k) * (count i V a : k))
          (PowerSeries.coeff m (Ψ.expr r)) := by
  have h₁ := congrArg (PowerSeries.coeff m) (Ψ.value_eq (FreeLieAlgebra k (Fin r ⊕ Fin r)) e
    (fun j => (if j ∈ V then (l : k) else 0) • FreeLieAlgebra.of k (Sum.inl (i j)))
    fun j => FreeLieAlgebra.of k (Sum.inr (i j)))
  have h₂ := congrArg (PowerSeries.coeff m) (Ψ.value_eq (FreeLieAlgebra k (Fin r ⊕ Fin r)) r
    (fun a => ((l : k) * (count i V a : k)) • FreeLieAlgebra.of k (Sum.inl a))
    fun a => FreeLieAlgebra.of k (Sum.inr a))
  rw [PowerSeries.coeff_map] at h₁ h₂
  have ht : ∑ j, ((if j ∈ V then (l : k) else 0) •
        (FreeLieAlgebra.of k (Sum.inl (i j)) : FreeLieAlgebra k (Fin r ⊕ Fin r))) ⊗ₜ[k]
          (FreeLieAlgebra.of k (Sum.inr (i j)) : FreeLieAlgebra k (Fin r ⊕ Fin r)) =
      ∑ a, (((l : k) * (count i V a : k)) •
        (FreeLieAlgebra.of k (Sum.inl a) : FreeLieAlgebra k (Fin r ⊕ Fin r))) ⊗ₜ[k]
          (FreeLieAlgebra.of k (Sum.inr a) : FreeLieAlgebra k (Fin r ⊕ Fin r)) := by
    simp only [count, Int.cast_sum, Finset.mul_sum, Finset.sum_smul, TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (i j)]
    · by_cases hj : j ∈ V
      · simp only [hj, true_and, if_true, Int.cast_one, mul_one]
      · simp only [hj, false_and, if_false, Int.cast_zero, mul_zero]
    · intro a _ ha
      rw [if_neg fun h => ha h.2.symm, Int.cast_zero, mul_zero, zero_smul, TensorProduct.zero_tmul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [ht] at h₁
  have h₃ : (rename i).comp (scale fun j => if j ∈ V then (l : k) else 0) =
      FreeLieAlgebra.lift k (Sum.elim
        (fun j => (if j ∈ V then (l : k) else 0) • FreeLieAlgebra.of k (Sum.inl (i j)))
        fun j => FreeLieAlgebra.of k (Sum.inr (i j))) := FreeLieAlgebra.hom_ext fun z => by
    rw [LieHom.comp_apply, scale, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    rcases z with z | z
    · rw [Sum.elim_inl, Sum.elim_inl, map_smul, rename, FreeLieAlgebra.lift_of_apply, Sum.elim_inl]
    · rw [Sum.elim_inr, Sum.elim_inr, rename, FreeLieAlgebra.lift_of_apply, Sum.elim_inr]
  rw [mapOn_fin, mapOn_fin, ← AlgHom.comp_apply, ← mapTensorPower_comp, h₃]
  exact h₁.symm.trans h₂

/-- The polarisation of a monomial of degree `j`, with weights that pick out the degree `j`. -/
theorem sum_weights_eq_one {d : ℕ} {w : ℕ → Fin (d + 1) → ℚ}
    (hw : ∀ e ≤ d, ∀ j ≤ d, ∑ l, w e l * (l : ℚ) ^ j = if e = j then 1 else 0) {j r : ℕ} (hj : j ≤ d)
    (β : Fin j → Fin r) :
    ∑ e ∈ Finset.range (d + 1), ∑ i : Fin e → Fin r, ∑ V : Finset (Fin e), ∑ l : Fin (d + 1),
      ((e.factorial : ℚ)⁻¹ * (-1) ^ (e + V.card) * w e l) *
        ∏ t, ((l : ℕ) : ℚ) * (count i V (β t) : ℚ) = 1 := by
  have h : ∀ e ∈ Finset.range (d + 1), ∀ (i : Fin e → Fin r) (V : Finset (Fin e)),
      ∑ l : Fin (d + 1), ((e.factorial : ℚ)⁻¹ * (-1) ^ (e + V.card) * w e l) *
        ∏ t, ((l : ℕ) : ℚ) * (count i V (β t) : ℚ) =
      (if e = j then 1 else 0) * ((e.factorial : ℚ)⁻¹ *
        ((-1) ^ (e + V.card) * ∏ t, (count i V (β t) : ℚ))) := fun e he i V => by
    rw [← hw e (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) j hj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun V _ => h e he i V, Finset.sum_eq_single j]
  · simp only [if_true, one_mul, ← Finset.mul_sum]
    have h1 := congrArg (Int.cast : ℤ → ℚ) (sum_count_eq_factorial β)
    push_cast at h1
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))]
  · intro e _ he
    simp only [if_neg he, zero_mul, Finset.sum_const_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h

variable [Algebra ℚ k]

/-- **An expression of bounded degree is one polynomial**, summed over all choices of terms. -/
theorem exists_terms (Ψ : NaturalFormula k n) (m d : ℕ)
    (h : ∀ r, PowerSeries.coeff m (Ψ.expr r) ∈ symbolSpan k (Fin r ⊕ Fin r) n ^ d) :
    ∃ P : ∀ e : ℕ, ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (FreeLieAlgebra k (Fin e ⊕ Fin e)),
      ∀ r, PowerSeries.coeff m (Ψ.expr r) = ∑ e ∈ Finset.range (d + 1), ∑ i : Fin e → Fin r,
        mapOn k (Fin n) (rename i) (P e) := by
  obtain ⟨w, hw⟩ := exists_weights d
  refine ⟨fun e => ∑ V : Finset (Fin e), ∑ l : Fin (d + 1),
    algebraMap ℚ k ((e.factorial : ℚ)⁻¹ * (-1) ^ (e + V.card) * w e l) •
      mapOn k (Fin n) (scale fun j => if j ∈ V then ((l : ℕ) : k) else 0)
        (PowerSeries.coeff m (Ψ.expr e)), fun r => ?_⟩
  simp only [map_sum, map_smul, mapOn_rename_scale]
  have hx := symbolSpan_pow_le_span_monomials d (h r)
  generalize PowerSeries.coeff m (Ψ.expr r) = x at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, β, hx⟩ := hx
    have h1 : ∀ (e : ℕ) (i : Fin e → Fin r) (V : Finset (Fin e)) (l : Fin (d + 1)),
        algebraMap ℚ k ((e.factorial : ℚ)⁻¹ * (-1) ^ (e + V.card) * w e l) •
          mapOn k (Fin n) (scale fun a => ((l : ℕ) : k) * (count i V a : k)) x =
        algebraMap ℚ k (((e.factorial : ℚ)⁻¹ * (-1) ^ (e + V.card) * w e l) *
          ∏ t, ((l : ℕ) : ℚ) * (count i V (β t) : ℚ)) • x := fun e i V l => by
      rw [hx, smul_smul, map_mul (algebraMap ℚ k) _ (∏ t, _), map_prod]
      simp only [map_mul, map_natCast, map_intCast]
    simp only [h1, ← Finset.sum_smul, ← map_sum]
    rw [sum_weights_eq_one hw hj β, map_one, one_smul]
  | zero => simp only [map_zero, smul_zero, Finset.sum_const_zero]
  | add x y _ _ hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul c x _ hx =>
    simp only [map_smul, smul_comm _ c, ← Finset.smul_sum]
    rw [← hx]

/-- A natural formula whose coefficients have bounded degrees is a universal formula. -/
theorem exists_universalFormula (Ψ : NaturalFormula k n)
    (h : IsBounded (fun r : ℕ => doubling k (Fin r ⊕ Fin r)) Ψ.expr) :
    ∃ Ψ' : UniversalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ'.value g t = Ψ.value g t := by
  choose d hd using h
  choose P hP using fun m => exists_terms Ψ m (d m) fun r => mem_below_iff.1 (hd m r)
  refine ⟨⟨fun m => d m + 1, P, Ψ.value, fun g _ _ r a b => ?_⟩, fun _ _ _ _ => rfl⟩
  ext m
  rw [Ψ.value_eq, PowerSeries.coeff_map, PowerSeries.coeff_mk, hP m r]
  change mapTensorPower k _ n _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapOn_fin, ← AlgHom.comp_apply, ← mapTensorPower_comp, comp_rename]

omit [Algebra ℚ k] in
/-- The values of a universal formula commute with the homomorphisms of Lie algebras. -/
theorem _root_.LieAlgebra.UniversalFormula.natural (Ψ : UniversalFormula k n) {g g' : Type u}
    [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g') (t : g ⊗[k] g) :
    Ψ.value g' (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) =
      PowerSeries.map (mapTensorPower k f n).toRingHom (Ψ.value g t) := by
  obtain ⟨r, a, b, rfl⟩ := exists_eq_sum_tmul t
  have h : TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') (∑ i, a i ⊗ₜ[k] b i) =
      ∑ i, (fun i => f (a i)) i ⊗ₜ[k] (fun i => f (b i)) i := by
    simp [map_sum]
  rw [h, Ψ.value_eq, Ψ.value_eq]
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  change _ = mapTensorPower k f n _
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← AlgHom.comp_apply, ← mapTensorPower_comp]
  refine congrArg (fun F => mapTensorPower k F n (Ψ.term m e)) (FreeLieAlgebra.hom_ext fun z => ?_)
  rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
  rcases z with z | z <;> rfl

/-- The coefficients of a universal formula have bounded degrees. -/
theorem isBounded_value (Ψ : UniversalFormula k n) :
    IsBounded (fun r : ℕ => doubling k (Fin r ⊕ Fin r)) fun r =>
      Ψ.value (FreeLieAlgebra k (Fin r ⊕ Fin r))
        (∑ i, FreeLieAlgebra.of k (Sum.inl i) ⊗ₜ[k] FreeLieAlgebra.of k (Sum.inr i)) := fun m => by
  simp only [Ψ.value_eq, PowerSeries.coeff_mk]
  refine exists_sum_mem_below (Finset.range (Ψ.degree m)) (fun e (r : ℕ) => ∑ i : Fin e → Fin r,
    mapTensorPower k (FreeLieAlgebra.lift k (Sum.elim
      ((fun i : Fin r => FreeLieAlgebra.of k (Sum.inl i)) ∘ i)
      ((fun i : Fin r => FreeLieAlgebra.of k (Sum.inr i)) ∘ i))) n (Ψ.term m e)) fun e _ => ?_
  obtain ⟨N, hN⟩ := exists_mem_symbolSpan_pow (Ψ.term m e)
  refine ⟨N, fun r => sum_mem fun i _ => ?_⟩
  have h : (doubling k (Fin r ⊕ Fin r)).comp (rename i) =
      (rename i).comp (doubling k (Fin e ⊕ Fin e)) := FreeLieAlgebra.hom_ext fun z => by
    rw [LieHom.comp_apply, LieHom.comp_apply, doubling, doubling, rename,
      FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply, map_smul,
      FreeLieAlgebra.lift_of_apply]
    rcases z with z | z
    · exact FreeLieAlgebra.lift_of_apply _ _
    · exact FreeLieAlgebra.lift_of_apply _ _
  refine map_mem_below (mapTensorPower k (rename i) n).toRingHom.toAddMonoidHom (fun x => ?_)
    (mem_below_iff.2 hN)
  change mapTensorPower k (rename i) n (mapTensorPower k (doubling k _) n x) =
    mapTensorPower k (doubling k _) n (mapTensorPower k (rename i) n x)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← mapTensorPower_comp, ← mapTensorPower_comp, h]

omit [Algebra ℚ k] in
/-- Doubling the symbols multiplies the sum of the `x i ⊗ y i` by four. -/
theorem map_doubling (r : ℕ) : TensorProduct.map
    (doubling k (Fin r ⊕ Fin r) :
      FreeLieAlgebra k (Fin r ⊕ Fin r) →ₗ[k] FreeLieAlgebra k (Fin r ⊕ Fin r))
    (doubling k (Fin r ⊕ Fin r) :
      FreeLieAlgebra k (Fin r ⊕ Fin r) →ₗ[k] FreeLieAlgebra k (Fin r ⊕ Fin r))
      (∑ i : Fin r, FreeLieAlgebra.of k (Sum.inl i) ⊗ₜ[k] FreeLieAlgebra.of k (Sum.inr i)) =
    (4 : k) • ∑ i : Fin r,
      FreeLieAlgebra.of k (Sum.inl i) ⊗ₜ[k] FreeLieAlgebra.of k (Sum.inr i) := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul]
  change doubling k _ _ ⊗ₜ[k] doubling k _ _ = _
  rw [doubling, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply,
    TensorProduct.smul_tmul_smul]
  norm_num

variable (k) in
/-- **The rational associator is a universal formula.** -/
theorem exists_value_eq_ratAssociator : ∃ Ψ : UniversalFormula k 3,
    ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = ratAssociator k g t :=
  exists_universalFormula (NaturalFormula.ofNatural
    (fun g _ _ t => ratAssociator k g t) fun f t => (map_ratAssociator k f t).symm)
      (isBounded_ratAssociator map_doubling)

/-- **The twist between two universal formulas is a universal formula.** -/
theorem exists_value_eq_twistBetween (Ψ Ψ' : UniversalFormula k 3) : ∃ Ξ : UniversalFormula k 2,
    ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g), Ξ.value g t =
      (LieAlgebra.twistBetween k g (symPrimitive k g) (Ψ.value g t) (Ψ'.value g t)).val :=
  exists_universalFormula (NaturalFormula.ofNatural
    (fun g _ _ t =>
      (LieAlgebra.twistBetween k g (symPrimitive k g) (Ψ.value g t) (Ψ'.value g t)).val)
    fun f t => by
      rw [map_twistBetween f (mapTensorPower_symPrimitive f), ← Ψ.natural f t, ← Ψ'.natural f t])
    ((isBounded_value Ψ).twistBetween (isBounded_value Ψ'))

end Polynomials

end LieAlgebra.FormulaDegree
