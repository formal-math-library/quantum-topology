import Canon.Lemmas.GarsideBaxter.Artin.Root

/-!
# The Euler form of a Coxeter element

For an ordering `l` of the index set of a Coxeter matrix `M` the Euler form `E` is the upper
triangular half of the form of `M`, so that `E x y + E y x = ⟨x, y⟩`. The Coxeter element `c`
that is the product of the word `l` satisfies `E x (c y) = -E y x`; hence it preserves `E`.

* `GarsideBaxter.eulerForm`: the form `E`.
* `GarsideBaxter.eulerForm_coxeter_right`, `GarsideBaxter.eulerForm_coxeter`.
* `GarsideBaxter.projectiveRoot`: the roots `β_s = s_1 ⋯ s_(i-1) e_s`, `E x β_s = x s`; they are
  the positive roots that `c⁻¹` makes negative.
-/

namespace GarsideBaxter

open CoxeterSystem

variable {B : Type*} (M : CoxeterMatrix B) [DecidableEq B] (l : List B)

/-- The upper triangular half of the geometric Cartan matrix in the order of `l`. -/
noncomputable def eulerMatrix : Matrix B B ℝ :=
  Matrix.of fun a b => if a = b then 1
    else if l.idxOf a < l.idxOf b then M.geometricCartanMatrix a b else 0

variable [Fintype B]

/-- The Euler form of the ordering `l`. -/
noncomputable def eulerForm : LinearMap.BilinForm ℝ (B → ℝ) :=
  Matrix.toBilin' (eulerMatrix M l)

/-- The Euler form on two basis vectors. -/
theorem eulerForm_single (a b : B) :
    eulerForm M l (Pi.single a 1) (Pi.single b 1) = eulerMatrix M l a b := by
  simp [eulerForm]

/-- A row of the Euler form. -/
theorem eulerForm_single_left (a : B) (y : B → ℝ) :
    eulerForm M l (Pi.single a 1) y = ∑ b, eulerMatrix M l a b * y b := by
  simp [eulerForm, Matrix.toBilin'_apply, Pi.single_apply]

/-- A column of the Euler form. -/
theorem eulerForm_single_right (x : B → ℝ) (b : B) :
    eulerForm M l x (Pi.single b 1) = ∑ a, x a * eulerMatrix M l a b := by
  simp [eulerForm, Matrix.toBilin'_apply, Pi.single_apply]

variable {l} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

omit [Fintype B] in
include hmem in
/-- The two halves add up to the matrix. -/
theorem eulerMatrix_add_transpose (a b : B) :
    eulerMatrix M l a b + eulerMatrix M l b a = M.geometricCartanMatrix a b := by
  by_cases hab : a = b
  · subst hab
    norm_num [eulerMatrix, M.geometricCartanMatrix_self]
  · have hne : l.idxOf a ≠ l.idxOf b := fun h => hab ((List.idxOf_inj (hmem a)).1 h)
    rcases lt_or_gt_of_ne hne with h | h <;>
      simp [eulerMatrix, hab, Ne.symm hab, h, h.not_gt, M.geometricCartanMatrix_comm a b]

include hmem in
/-- The Euler form symmetrises to the form of `M`. -/
theorem eulerForm_add_flip (x y : B → ℝ) :
    eulerForm M l x y + eulerForm M l y x = cartanForm M x y := by
  simp only [eulerForm, cartanForm, Matrix.toBilin'_apply]
  rw [Finset.sum_comm (f := fun i j => y i * eulerMatrix M l i j * x j)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← eulerMatrix_add_transpose M hmem i j]
  ring

include hmem in
/-- The Euler form of a root with itself is `1`. -/
theorem IsRoot.eulerForm_self {α : B → ℝ} (h : IsRoot M α) : eulerForm M l α α = 1 := by
  linarith [eulerForm_add_flip M hmem α α, h.cartanForm_self]

include hl hmem in
/-- The action of a segment of the word `l`: it keeps the coordinates outside the segment, and
inside it turns the columns of the Euler form into rows. -/
theorem eulerForm_wordProd_segment (y : B → ℝ) {j : ℕ} (hj : j ≤ l.length) {k : ℕ} (hk : k ≤ j)
    (a : B) :
    ((l.idxOf a < k ∨ j ≤ l.idxOf a) →
      M.titsRepresentation (M.toCoxeterSystem.wordProd ((l.take j).drop k)) y a = y a) ∧
    (k ≤ l.idxOf a → l.idxOf a < j →
      eulerForm M l (Pi.single a 1)
          (M.titsRepresentation (M.toCoxeterSystem.wordProd ((l.take j).drop k)) y) =
        -eulerForm M l y (Pi.single a 1)) := by
  induction hk using Nat.decreasingInduction generalizing a with
  | self => exact ⟨fun _ => by simp, fun h1 h2 => absurd h2 h1.not_gt⟩
  | of_succ k hk ih =>
    set z := M.titsRepresentation (M.toCoxeterSystem.wordProd ((l.take j).drop (k + 1))) y
    have hkl : k < l.length := by omega
    set s := l[k]
    have hs : l.idxOf s = k := List.Nodup.idxOf_getElem hl k hkl
    have hidx : ∀ b, b ≠ s → l.idxOf b ≠ k := fun b hb h =>
      hb (((List.idxOf_inj (hmem b)).1 (h.trans hs.symm)))
    have hcons : M.titsRepresentation (M.toCoxeterSystem.wordProd ((l.take j).drop k)) y =
        rootReflection M (Pi.single s 1) z := by
      rw [List.drop_eq_getElem_cons (by simp; omega), wordProd_cons, map_mul,
        Module.End.mul_apply, M.toCoxeterSystem_simple, titsRepresentation_simple]
      simp [z, s]
    rw [hcons, rootReflection_apply]
    constructor
    · intro ha
      have hne : a ≠ s := by rintro rfl; omega
      simpa [hne] using (ih a).1 (by omega)
    · intro h1 h2
      rw [map_sub, map_smul, eulerForm_single, smul_eq_mul]
      by_cases has : a = s
      · subst has
        have hsub : eulerForm M l (Pi.single s 1) z - cartanForm M (Pi.single s 1) z =
            -eulerForm M l z (Pi.single s 1) := by
          linarith [eulerForm_add_flip M hmem (Pi.single s 1) z]
        rw [show eulerMatrix M l s s = 1 by simp [eulerMatrix], mul_one, hsub, neg_inj,
          eulerForm_single_right, eulerForm_single_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b = s ∨ l.idxOf b < k
        · rw [(ih b).1 (Or.inl (by rcases hb with rfl | hb <;> omega))]
        · obtain ⟨hbs, hbk⟩ := not_or.1 hb
          simp [eulerMatrix, hbs, hs, hbk]
      · have hak := hidx a has
        rw [show eulerMatrix M l a s = 0 by simp [eulerMatrix, has, hs]; omega, mul_zero,
          sub_zero]
        exact (ih a).2 (by omega) h2

include hl hmem in
/-- The Coxeter element turns the Euler form into minus its transpose. -/
theorem eulerForm_coxeter_right (x y : B → ℝ) :
    eulerForm M l x (M.titsRepresentation (M.toCoxeterSystem.wordProd l) y) =
      -eulerForm M l y x := by
  have key : (eulerForm M l).flip (M.titsRepresentation (M.toCoxeterSystem.wordProd l) y) =
      -eulerForm M l y := (Pi.basisFun ℝ B).ext fun a => by
    simpa using (eulerForm_wordProd_segment M hl hmem y le_rfl (Nat.zero_le _) a).2
      (Nat.zero_le _) (List.idxOf_lt_length_iff.2 (hmem a))
  simpa using LinearMap.congr_fun key x

include hl hmem in
/-- The Coxeter element preserves the Euler form. -/
theorem eulerForm_coxeter (x y : B → ℝ) :
    eulerForm M l (M.titsRepresentation (M.toCoxeterSystem.wordProd l) x)
      (M.titsRepresentation (M.toCoxeterSystem.wordProd l) y) = eulerForm M l x y := by
  rw [eulerForm_coxeter_right M hl hmem, eulerForm_coxeter_right M hl hmem, neg_neg]

include hl hmem in
/-- The Coxeter element turns the form of `M` into the increment of the Euler form. -/
theorem eulerForm_coxeter_sub (x y : B → ℝ) :
    eulerForm M l x (M.titsRepresentation (M.toCoxeterSystem.wordProd l) y - y) =
      -cartanForm M x y := by
  rw [map_sub, eulerForm_coxeter_right M hl hmem, ← eulerForm_add_flip M hmem x y]
  ring

/-- The root `s_1 ⋯ s_(i-1) e_s`, `s = s_i`, of the word `l`. -/
noncomputable def projectiveRoot (l : List B) (s : B) : B → ℝ :=
  M.titsRepresentation (M.toCoxeterSystem.wordProd (l.take (l.idxOf s))) (Pi.single s 1)

/-- The projective roots are roots. -/
theorem isRoot_projectiveRoot (l : List B) (s : B) : IsRoot M (projectiveRoot M l s) :=
  (isRoot_single M s).apply _

include hl hmem in
/-- The Euler form against a projective root reads off a coordinate. -/
theorem eulerForm_projectiveRoot (x : B → ℝ) (s : B) :
    eulerForm M l x (projectiveRoot M l s) = x s := by
  set i := l.idxOf s
  have hi : i < l.length := List.idxOf_lt_length_iff.2 (hmem s)
  have seg := eulerForm_wordProd_segment M hl hmem (Pi.single s 1) hi.le (Nat.zero_le i)
  have key : (eulerForm M l).flip (projectiveRoot M l s) = LinearMap.proj s :=
    (Pi.basisFun ℝ B).ext fun a => by
      simp only [Pi.basisFun_apply, LinearMap.BilinForm.flip_apply, LinearMap.proj_apply]
      by_cases hlt : l.idxOf a < i
      · have has : a ≠ s := fun h => hlt.ne (h ▸ rfl)
        have := (seg a).2 (Nat.zero_le _) hlt
        rw [List.drop_zero] at this
        rw [projectiveRoot, this, eulerForm_single]
        simp [eulerMatrix, Ne.symm has, i, hlt.not_gt]
      · rw [eulerForm_single_left]
        have : ∀ b, eulerMatrix M l a b * projectiveRoot M l s b =
            eulerMatrix M l a b * (Pi.single s 1 : B → ℝ) b := fun b => by
          by_cases hb : i ≤ l.idxOf b
          · have := (seg b).1 (Or.inr hb)
            rw [List.drop_zero] at this
            rw [projectiveRoot, this]
          · have hab : a ≠ b := by rintro rfl; omega
            simp [eulerMatrix, hab, show ¬l.idxOf a < l.idxOf b by omega]
        simp only [this]
        have h0 : eulerMatrix M l a s = (Pi.single a 1 : B → ℝ) s := by
          by_cases has : a = s
          · subst has; simp [eulerMatrix]
          · simp [eulerMatrix, has, Ne.symm has, show ¬l.idxOf a < l.idxOf s from hlt]
        simp [Pi.single_apply, h0]
  simpa using LinearMap.congr_fun key x

include hl hmem in
/-- The projective root of `s` has coordinate `1` at `s`. -/
theorem projectiveRoot_apply_self (s : B) : projectiveRoot M l s s = 1 := by
  rw [← eulerForm_projectiveRoot M hl hmem (projectiveRoot M l s) s,
    (isRoot_projectiveRoot M l s).eulerForm_self M hmem]

include hl hmem in
/-- The projective roots are positive. -/
theorem projectiveRoot_nonneg (s : B) : 0 ≤ projectiveRoot M l s := by
  refine (isRoot_projectiveRoot M l s).nonneg_or_nonpos.resolve_right fun h => ?_
  have := h s
  rw [projectiveRoot_apply_self M hl hmem] at this
  exact absurd this (by norm_num)

include hl hmem in
/-- The inverse Coxeter element makes the projective roots negative. -/
theorem coxeter_inv_projectiveRoot_nonpos (s : B) :
    M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ (projectiveRoot M l s) ≤ 0 := by
  set z := M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ (projectiveRoot M l s)
  have hz : IsRoot M z := (isRoot_projectiveRoot M l s).apply _
  refine hz.nonneg_or_nonpos.resolve_left fun h => ?_
  have h1 := eulerForm_projectiveRoot M hl hmem z s
  rw [← M.titsRepresentation.self_inv_apply (M.toCoxeterSystem.wordProd l) (projectiveRoot M l s),
    eulerForm_coxeter_right M hl hmem, hz.eulerForm_self M hmem] at h1
  have := h s
  simp only [Pi.zero_apply] at this
  linarith

/-- A positive root made negative by the inverse of a word is the projective root of a letter
that is the first of its kind among those that do so. -/
theorem exists_prefix_of_wordProd_inv_nonpos (ω : List B) {α : B → ℝ} (h : IsRoot M α)
    (hp : 0 ≤ α) (hn : M.titsRepresentation (M.toCoxeterSystem.wordProd ω)⁻¹ α ≤ 0) :
    ∃ j : Fin ω.length,
      α = M.titsRepresentation (M.toCoxeterSystem.wordProd (ω.take j)) (Pi.single ω[j] 1) := by
  induction ω generalizing α with
  | nil => exact absurd (by simpa using hn) (h.not_nonpos hp)
  | cons s ω ih =>
    by_cases hs : α = Pi.single s 1
    · exact ⟨⟨0, by simp⟩, by simp [hs]⟩
    · have hcons : M.toCoxeterSystem.wordProd (s :: ω) =
          M.simple s * M.toCoxeterSystem.wordProd ω := by
        rw [wordProd_cons, M.toCoxeterSystem_simple]
      have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
      rw [hcons, mul_inv_rev, hinv, map_mul, Module.End.mul_apply] at hn
      obtain ⟨j, hj⟩ := ih (h.apply _) (h.nonneg_simple_apply hp hs) hn
      refine ⟨⟨j + 1, by simp⟩, ?_⟩
      rw [List.take_succ_cons, wordProd_cons, M.toCoxeterSystem_simple, map_mul,
        Module.End.mul_apply]
      simp only [List.getElem_cons_succ, Fin.getElem_fin] at hj ⊢
      rw [← hj]
      conv_lhs => rw [← M.titsRepresentation.inv_self_apply (M.simple s) α, hinv]

include hl in
/-- The positive roots that the inverse Coxeter element makes negative are projective roots. -/
theorem exists_eq_projectiveRoot {α : B → ℝ} (h : IsRoot M α) (hp : 0 ≤ α)
    (hn : M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ α ≤ 0) :
    ∃ s, α = projectiveRoot M l s := by
  obtain ⟨⟨j, hj⟩, rfl⟩ := exists_prefix_of_wordProd_inv_nonpos M l h hp hn
  exact ⟨l[j], by simp [projectiveRoot, List.Nodup.idxOf_getElem hl j hj]⟩

end GarsideBaxter
