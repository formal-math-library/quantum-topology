/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# Neighbours of a fundamental weight

Let `C` be the Cartan datum of a simple Lie algebra with highest short root `φ`.  The neighbours of
a dominant weight `x` are the dominant weights `x + γ` for the short roots `γ`; the highest one is
`x + φ`.

For the types `E₆`, `E₇`, `E₈` and `F₄` the weight `φ` is fundamental, and so belongs to a node `a`
of the Dynkin diagram.  Let `m` be a node at which the coroot of the highest root has a coefficient
of at least three.  Then `m` is the only node beside the path from `a` to a certain node `j`.  Hence
the fundamental weight of `m` is a neighbour of that of `j`, and all other neighbours but the
highest one are below it (`FurtherNotions.FusionRing.IsSecondNeighbour`).

## Main results

* `FurtherNotions.FusionRing.isSecondNeighbour_of_path`: the general criterion.
* `FurtherNotions.FusionRing.exists_isSecondNeighbour_E₆`, and the same for `E₇`, `E₈` and `F₄`.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.FusionRing

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The fundamental weight `ϖ_m` is the second of the highest neighbours of `ϖ_j`: it is the sum of
`ϖ_j` and a positive short root `β`, and all dominant weights `ϖ_j + γ`, for a short root `γ`
different from the highest one, are below it. -/
def IsSecondNeighbour (C : CartanDatum I) (j m : I) : Prop :=
  ∃ β ∈ C.shortRoots, 0 ≤ β ∧ β ≠ C.highestShortRoot ∧
    Pi.single j 1 + C.toWeight β = Pi.single m 1 ∧
    ∀ γ ∈ C.shortRoots, C.IsDominant (Pi.single j 1 + C.toWeight γ) → γ ≠ C.highestShortRoot →
      γ ≤ β

/-- **The second neighbour** from a path `P` of the Dynkin diagram, given as a sum of simple roots.
The path goes from the node `a` of the highest short root to `j`, and `m` is the only node beside
it. -/
theorem isSecondNeighbour_of_path (hC : C.IsSimple) {a j m : I}
    (hφ : C.toWeight C.highestShortRoot = Pi.single a 1) (hd : C.d a = C.d j) {P : I → ℤ}
    (hP : C.toWeight P = Pi.single a 1 + Pi.single j 1 - Pi.single m 1) (ha : P a = 1)
    (hj : P j = 1) (hm : P m = 0)
    (H : ∀ b : I → ℤ, 0 ≤ b → 0 < b a → 0 < b j →
      C.toWeight b ≤ Pi.single a 1 + Pi.single j 1 → P ≤ b) : IsSecondNeighbour C j m := by
  have hφ' := hC.1.isGreatest_highestShortRoot hC.2.1
  have hform (b : I → ℤ) (i : I) : C.form b (Pi.single i 1) = b i * C.d i := by
    simp [form, Pi.single_apply]
  have hn : C.rootNorm (C.highestShortRoot - P) = 2 := by
    rw [rootNorm_sub, hC.rootNorm_highestShortRoot, form_toWeight_comm, hφ, rootNorm, hP,
      form_sub_right, form_add_right, hform, hform, hform, ha, hj, hm, hd]
    ring
  refine ⟨C.highestShortRoot - P, mem_shortRoots_of_rootNorm_eq_two hC.1 hn, ?_, fun h => ?_, ?_,
    fun γ hγ hdom hne => ?_⟩
  · refine (nonneg_or_nonpos_of_rootNorm_eq_two hC.1 hn).resolve_right fun h => ?_
    have h1 := h m
    have h2 := hC.1.highestShortRoot_pos C hC.2.1 m
    simp only [Pi.sub_apply, hm, Pi.zero_apply] at h1
    omega
  · have h1 := congrFun (sub_eq_self.1 h) a
    rw [ha] at h1
    exact one_ne_zero h1
  · rw [toWeight_sub, hφ, hP]
    abel
  · obtain ⟨b, hb⟩ : ∃ b, b = C.highestShortRoot - γ := ⟨_, rfl⟩
    obtain rfl : γ = C.highestShortRoot - b := by rw [hb, sub_sub_cancel]
    have h0 : 0 ≤ b := hb ▸ sub_nonneg.2 (hφ'.2 hγ)
    have h2 : 0 < C.rootNorm b := hC.1 _ fun h => hne (by rw [h, sub_zero])
    have h3 : 2 * (b a * C.d a) = C.rootNorm b := by
      have h4 := (hγ.2 _ hφ'.1.1).antisymm (hφ'.1.2 _ hγ.1)
      rw [rootNorm_sub, form_toWeight_comm, hφ, hform] at h4
      omega
    have hw (i : I) : C.toWeight b i ≤ (Pi.single a 1 + Pi.single j 1 : I → ℤ) i := by
      have h4 := hdom i
      rw [toWeight_sub, hφ] at h4
      simp only [Pi.add_apply, Pi.sub_apply] at h4 ⊢
      omega
    refine sub_le_sub_left (H b h0 (pos_of_mul_pos_left (b := (C.d a : ℤ)) (by omega) (by omega))
      ((h0 j).lt_of_ne fun h4 => ?_) hw) _
    -- if `b` has no coefficient at `j`, the neighbour has a nonnegative pairing with `b`
    have h5 : C.rootNorm b ≤ C.form b (Pi.single a 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [← h4, Pi.zero_apply, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)) (h0 i)
        have h6 := hw i
        rwa [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at h6
    rw [hform] at h5
    omega

section Matrix

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {e : I ≃ Fin n}

omit [Fintype I] in
/-- The fundamental weights in the coordinates of a matrix. -/
theorem single_comp (k : Fin n) : (Pi.single k 1 : Fin n → ℤ) ∘ e = Pi.single (e.symm k) 1 := by
  ext i
  simp [Pi.single_apply, Equiv.eq_symm_apply]

variable (he : ∀ i l, C.cartan i l = M (e i) (e l))

include he

omit [DecidableEq I] in
/-- The weight of an element of the root lattice in the coordinates of a matrix. -/
theorem toWeight_comp (p : Fin n → ℤ) : C.toWeight (p ∘ e) = M.mulVec p ∘ e := by
  funext i
  rw [toWeight_apply, Function.comp_apply, Matrix.mulVec, dotProduct, ← e.sum_comp]
  exact Finset.sum_congr rfl fun l _ => by rw [he, Function.comp_apply, mul_comm]

/-- The symmetrizer and the highest short root in the coordinates of a matrix. -/
theorem highestShortRoot_eq_comp (hC : C.IsSimple) {d : Fin n → ℕ}
    (hd : ∀ k l, (d k : ℤ) * M k l = d l * M l k) {f : Fin n → ℤ} {a : Fin n} (ha : d a = 1)
    (hf : M.mulVec f = Pi.single a 1) (hfa : f a = 2) :
    C.d = d ∘ e ∧ C.highestShortRoot = f ∘ e ∧
      C.toWeight C.highestShortRoot = Pi.single (e.symm a) 1 := by
  obtain ⟨i₀, hi₀⟩ := hC.2.2
  have h := hC.2.1.d_mul_eq (d ∘ e) fun i j => by rw [he, he]; exact hd (e i) (e j)
  have h0 : d (e i₀) = 1 := by
    have h1 := h i₀ (e.symm a)
    rw [hi₀, Function.comp_apply, e.apply_symm_apply, ha] at h1
    exact Nat.eq_one_of_mul_eq_one_left h1.symm
  have h1 : C.d = d ∘ e := funext fun i => by
    have h1 := h i i₀
    rwa [hi₀, Function.comp_apply, h0, mul_one, one_mul] at h1
  have h2 : C.toWeight (f ∘ e) = Pi.single (e.symm a) 1 := by
    rw [toWeight_comp he, hf, single_comp]
  have h3 : C.highestShortRoot = f ∘ e := by
    refine eq_highestShortRoot_of_isDominant hC ?_ (h2 ▸ C.isDominant_single _)
    rw [rootNorm, h2, form]
    simp [h1, Pi.single_apply, ha, hfa]
  exact ⟨h1, h3, h3 ▸ h2⟩

/-- The criterion for the second neighbour in the coordinates of a matrix. -/
theorem isSecondNeighbour_of_matrix (hC : C.IsSimple) {a j : Fin n} {m : I}
    (hφ : C.toWeight C.highestShortRoot = Pi.single (e.symm a) 1)
    (hd : C.d (e.symm a) = C.d (e.symm j)) {p : Fin n → ℤ}
    (hp : M.mulVec p = Pi.single a 1 + Pi.single j 1 - Pi.single (e m) 1) (ha : p a = 1)
    (hj : p j = 1) (hm : p (e m) = 0)
    (H : ∀ b : Fin n → ℤ, 0 ≤ b → 0 < b a → 0 < b j →
      M.mulVec b ≤ Pi.single a 1 + Pi.single j 1 → p ≤ b) :
    IsSecondNeighbour C (e.symm j) m := by
  refine isSecondNeighbour_of_path hC hφ hd (P := p ∘ e) ?_ (by simpa) (by simpa) hm
    fun b h0 h1 h1' h2 i => ?_
  · rw [toWeight_comp he, hp, ← single_comp, ← single_comp, ← e.symm_apply_apply m, ← single_comp,
      e.symm_apply_apply]
    rfl
  · have hb : b = (b ∘ e.symm) ∘ e := by
      ext
      simp
    rw [hb, toWeight_comp he] at h2
    have h3 := H (b ∘ e.symm) (fun k => h0 _) h1 h1' (fun k => ?_) (e i)
    · simpa using h3
    · have h4 := h2 (e.symm k)
      rw [← single_comp, ← single_comp] at h4
      simpa using h4

end Matrix

/-! ### The types with equal roots -/

/-- The comarks of a simple Lie algebra whose roots have the same length. -/
theorem comark_eq_highestShortRoot (hC : C.IsSimple) (hd : C.IsSymmetric) (i : I) :
    (C.comark i : ℤ) = C.highestShortRoot i := by
  have hn (β : I → ℤ) (hβ : β ∈ C.roots) : C.rootNorm β = 2 := by
    obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
    rw [hj, hd j]
    rfl
  have h := C.comark_mul_rootNorm i
  rw [← C.highestShortRoot_eq_highestRoot fun β hβ γ hγ => (hn β hβ).trans (hn γ hγ).symm,
    hC.rootNorm_highestShortRoot, hd i] at h
  omega

/-- The second neighbours for a symmetric Cartan matrix `M`, from a list of paths. -/
theorem exists_isSecondNeighbour_of_isSymm (hC : C.IsSimple) {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {e : I ≃ Fin n} (he : ∀ i l, C.cartan i l = M (e i) (e l)) (hM : M.IsSymm)
    {f : Fin n → ℤ} {a : Fin n} (hf : M.mulVec f = Pi.single a 1) (hfa : f a = 2)
    (H : ∀ m, 3 ≤ f m → ∃ (j : Fin n) (p : Fin n → ℤ),
      M.mulVec p = Pi.single a 1 + Pi.single j 1 - Pi.single m 1 ∧ p a = 1 ∧ p j = 1 ∧ p m = 0 ∧
        ∀ b : Fin n → ℤ, 0 ≤ b → 0 < b a → 0 < b j →
          M.mulVec b ≤ Pi.single a 1 + Pi.single j 1 → p ≤ b) {m : I} (hm : 3 ≤ C.comark m) :
    ∃ j, IsSecondNeighbour C j m := by
  obtain ⟨hd, hφ, ha⟩ := highestShortRoot_eq_comp he hC (d := fun _ => 1)
    (fun k l => by rw [hM.apply]) rfl hf hfa
  have h := comark_eq_highestShortRoot hC (congrFun hd) m
  rw [hφ, Function.comp_apply] at h
  obtain ⟨j, p, hp, hpa, hpj, hpm, hb⟩ := H (e m) (by omega)
  exact ⟨_, isSecondNeighbour_of_matrix he hC ha (by rw [hd]; rfl) hp hpa hpj hpm hb⟩

/-- The fundamental weight with the comark three for `E₆`. -/
theorem exists_isSecondNeighbour_E₆ (hC : C.IsSimple) {e : I ≃ Fin 6}
    (he : ∀ i l, C.cartan i l = CartanMatrix.E₆ (e i) (e l)) {m : I} (hm : 3 ≤ C.comark m) :
    ∃ j, IsSecondNeighbour C j m := by
  refine exists_isSecondNeighbour_of_isSymm hC he CartanMatrix.E₆_isSymm
    (f := ![1, 2, 2, 3, 2, 1]) (a := 1) (by decide) rfl (fun m hm => ?_) hm
  obtain rfl : m = 3 := by decide +revert
  refine ⟨1, ![0, 1, 0, 0, 0, 0], by decide, rfl, rfl, rfl, fun b h0 h1 h2 h => ?_⟩
  simp [Pi.le_def, Fin.forall_fin_succ, CartanMatrix.E₆, dotProduct, Fin.sum_univ_succ] at h0 h ⊢
  omega

/-- The fundamental weights with comarks at least three for `E₇`. -/
theorem exists_isSecondNeighbour_E₇ (hC : C.IsSimple) {e : I ≃ Fin 7}
    (he : ∀ i l, C.cartan i l = CartanMatrix.E₇ (e i) (e l)) {m : I} (hm : 3 ≤ C.comark m) :
    ∃ j, IsSecondNeighbour C j m := by
  refine exists_isSecondNeighbour_of_isSymm hC he CartanMatrix.E₇_isSymm
    (f := ![2, 2, 3, 4, 3, 2, 1]) (a := 0) (by decide) rfl (fun m hm => ?_) hm
  obtain rfl | rfl | rfl : m = 2 ∨ m = 3 ∨ m = 4 := by decide +revert
  on_goal 1 => refine ⟨0, ![1, 0, 0, 0, 0, 0, 0], by decide, rfl, rfl, rfl, fun b h0 h1 h2 h => ?_⟩
  on_goal 2 => refine ⟨2, ![1, 0, 1, 0, 0, 0, 0], by decide, rfl, rfl, rfl, fun b h0 h1 h2 h => ?_⟩
  on_goal 3 => refine ⟨1, ![1, 1, 1, 1, 0, 0, 0], by decide, rfl, rfl, rfl, fun b h0 h1 h2 h => ?_⟩
  all_goals
    simp [Pi.le_def, Fin.forall_fin_succ, CartanMatrix.E₇, dotProduct, Fin.sum_univ_succ] at h0 h ⊢
    omega

/-- The fundamental weights with comarks at least three for `E₈`. -/
theorem exists_isSecondNeighbour_E₈ (hC : C.IsSimple) {e : I ≃ Fin 8}
    (he : ∀ i l, C.cartan i l = CartanMatrix.E₈ (e i) (e l)) {m : I} (hm : 3 ≤ C.comark m) :
    ∃ j, IsSecondNeighbour C j m := by
  refine exists_isSecondNeighbour_of_isSymm hC he CartanMatrix.E₈_isSymm
    (f := ![2, 3, 4, 6, 5, 4, 3, 2]) (a := 7) (by decide) rfl (fun m hm => ?_) hm
  obtain rfl | rfl | rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
    decide +revert
  on_goal 1 => refine ⟨0, ![1, 0, 1, 1, 1, 1, 1, 1], by decide, rfl, rfl, rfl, ?_⟩
  on_goal 2 => refine ⟨1, ![0, 1, 0, 1, 1, 1, 1, 1], by decide, rfl, rfl, rfl, ?_⟩
  on_goal 3 => refine ⟨4, ![0, 0, 0, 0, 1, 1, 1, 1], by decide, rfl, rfl, rfl, ?_⟩
  on_goal 4 => refine ⟨5, ![0, 0, 0, 0, 0, 1, 1, 1], by decide, rfl, rfl, rfl, ?_⟩
  on_goal 5 => refine ⟨6, ![0, 0, 0, 0, 0, 0, 1, 1], by decide, rfl, rfl, rfl, ?_⟩
  on_goal 6 => refine ⟨7, ![0, 0, 0, 0, 0, 0, 0, 1], by decide, rfl, rfl, rfl, ?_⟩
  all_goals
    intro b h0 h1 h2 h
    simp [Pi.le_def, Fin.forall_fin_succ, CartanMatrix.E₈, dotProduct, Fin.sum_univ_succ] at h0 h ⊢
    omega

/-! ### The type `F₄` -/

/-- A dominant element of the root lattice of `F₄` with the length of a long root. -/
theorem eq_of_dominant_F₄ {a b c d : ℤ} (h0 : b ≤ 2 * a) (h1 : a + 2 * c ≤ 2 * b)
    (h2 : b + d ≤ 2 * c) (h3 : c ≤ 2 * d)
    (h : a * (2 * a - b) + b * (2 * b - a - 2 * c) + 2 * (c * (2 * c - b - d)) +
      2 * (d * (2 * d - c)) = 4) : a = 2 ∧ b = 4 ∧ c = 3 ∧ d = 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * a - b := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * b - a - 2 * c := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * c - b - d := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * d - c := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hz, ← hw] at h
  obtain rfl : a = 2 * x + 3 * y + 4 * z + 2 * w := by omega
  obtain rfl : b = 3 * x + 6 * y + 8 * z + 4 * w := by omega
  obtain rfl : c = 2 * x + 4 * y + 6 * z + 3 * w := by omega
  obtain rfl : d = x + 2 * y + 3 * z + 2 * w := by omega
  have hx0 : 0 ≤ x := by omega
  have hy0 : 0 ≤ y := by omega
  have hz0 : 0 ≤ z := by omega
  have hw0 : 0 ≤ w := by omega
  clear hx hy hz hw h0 h1 h2 h3
  have hxy := mul_nonneg hx0 hy0
  have hxz := mul_nonneg hx0 hz0
  have hxw := mul_nonneg hx0 hw0
  have hyz := mul_nonneg hy0 hz0
  have hyw := mul_nonneg hy0 hw0
  have hzw := mul_nonneg hz0 hw0
  have h1 : x ≤ 1 := by nlinarith
  have h2 : y ≤ 0 := by nlinarith
  have h3 : z ≤ 0 := by nlinarith
  have h4 : w ≤ 1 := by nlinarith
  obtain rfl : y = 0 := by omega
  obtain rfl : z = 0 := by omega
  interval_cases x <;> interval_cases w <;> simp_all

/-- The fundamental weight with the comark three for `F₄`. -/
theorem exists_isSecondNeighbour_F₄ (hC : C.IsSimple) {e : I ≃ Fin 4}
    (he : ∀ i l, C.cartan i l = CartanMatrix.F₄ (e i) (e l)) {m : I} (hm : 3 ≤ C.comark m) :
    ∃ j, IsSecondNeighbour C j m := by
  obtain ⟨hd, -, ha⟩ := highestShortRoot_eq_comp he hC (d := ![1, 1, 2, 2]) (by decide)
    (f := ![2, 3, 2, 1]) (a := 0) rfl (by decide) rfl
  have h3 : e m = 2 := by
    have h1 := C.comark_mul_rootNorm m
    have h2 := hC.1.toWeight_highestRoot_nonneg C hC.2.1
    have h4 : C.rootNorm C.highestRoot = 4 := by
      have h5 := hC.1.rootNorm_le_rootNorm_highestRoot C hC.2.1 (C.single_mem_roots (e.symm 3))
      have h6 (k : Fin 4) : (![1, 1, 2, 2] : Fin 4 → ℕ) k ≤ 2 := by decide +revert
      obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots (hC.1.isGreatest_highestRoot hC.2.1).1
      have h7 := h6 (e i)
      rw [rootNorm_single, hi, hd, Function.comp_apply, Function.comp_apply,
        e.apply_symm_apply] at h5
      rw [hi, hd, Function.comp_apply]
      simp at h5 ⊢
      omega
    obtain ⟨t, ht⟩ : ∃ t : Fin 4 → ℤ, t ∘ e = C.highestRoot :=
      ⟨C.highestRoot ∘ e.symm, by ext; simp⟩
    rw [h4, ← ht, hd, Function.comp_apply, Function.comp_apply] at h1
    rw [← ht, toWeight_comp he] at h2
    rw [← ht, rootNorm, toWeight_comp he, form, hd, ← e.symm.sum_comp] at h4
    replace h2 := fun k => h2 (e.symm k)
    simp [Fin.forall_fin_succ, CartanMatrix.F₄, dotProduct, Fin.sum_univ_succ] at h2 h4
    obtain ⟨h5, h6, h7, h8⟩ := eq_of_dominant_F₄ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 (by linarith)
    generalize e m = m at h1
    fin_cases m <;> simp [h5, h6, h7, h8] at h1 ⊢ <;> omega
  refine ⟨e.symm 1, isSecondNeighbour_of_matrix he hC ha (by simp [hd]) (p := ![1, 1, 0, 0])
    (by rw [h3]; decide) rfl rfl (by rw [h3]; rfl) fun b h0 h1 h2 h => ?_⟩
  simp [Pi.le_def, Fin.forall_fin_succ, CartanMatrix.F₄, dotProduct, Fin.sum_univ_succ] at h0 h ⊢
  omega

end FurtherNotions.FusionRing
