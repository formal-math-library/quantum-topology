/-
Mixed frames in the root datum of a Lie superalgebra: all the roots from two frames.
-/
import Canon.Lemmas.LieSuper.Kac.RootComponents

/-!
# Mixed frames: all the roots from two frames

A *mixed frame* of a root datum of a Lie superalgebra consists of an orthogonal frame `δ` of odd
roots of non-zero length `L`, with the vectors `±δ j ± δ l` and `±2 δ j` as the even roots not
orthogonal to it, and of a set `X` of even roots of length `-L` orthogonal to the frame, spanning
a set `P` of even roots orthogonal to all the other even roots, such that the `x + δ j` with
`x ∈ X` are odd roots.  A root datum with a mixed frame has no other roots: its even roots are
the `±δ j ± δ l`, the `±2 δ j` and the members of `P`, and its odd roots are the `±δ j` and the
`x ± δ j` with `x ∈ X`.

## Main definitions

* `LieSuperalgebraB.IsFrameRootC`: the vectors `±δ j ± δ l` with `j ≠ l` and `±2 δ j`.
* `LieSuperalgebraB.SuperRootDatum.IsMixedFrame`: a mixed frame of a root datum.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.IsMixedFrame.mem_even_iff`,
  `LieSuperalgebraB.SuperRootDatum.IsMixedFrame.mem_odd_iff`: the even roots and the odd roots
  of a root datum with a mixed frame.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

variable (K) in
/-- The vectors `±δ j ± δ l` with `j ≠ l` and `±2 δ j`: the shape of the even roots of
`osp(1 | 2n)` on a frame `δ`. -/
def IsFrameRootC {ι : Type*} (δ : ι → V) (v : V) : Prop :=
  (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
    ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j

namespace SuperRootDatum

variable (D : SuperRootDatum K V)

/-- A vector orthogonal to a frame is orthogonal to the vectors `±δ j ± δ l` and `±2 δ j`. -/
theorem _root_.LieSuperalgebraB.IsFrameRootC.form_eq_zero {ι : Type*} {δ : ι → V} {g x : V}
    (hg : IsFrameRootC K δ g) (hx : ∀ j, D.form (δ j) x = 0) : D.form g x = 0 := by
  rcases hg with ⟨j, l, s, t, -, -, -, rfl⟩ | ⟨j, s, -, rfl⟩
  · simp [hx]
  · simp [hx]

/-- A **mixed frame** of a root datum, from which a root datum with odd roots of both kinds is
recognised: an orthogonal frame `δ j` of odd roots of length `L ≠ 0`, the vectors `±δ j ± δ l`
and `±2 δ j` being even roots and all the even roots not orthogonal to the frame; a non-empty
set `X` of even roots of length `-L` orthogonal to the frame and stable under `x ↦ -x`, such
that the `x + δ j` with `x ∈ X` are odd roots and only the zero vector of the span of `X` is
orthogonal to `X`; and a set `P` of even roots that contains `X`, lies in the span of `X`, is
orthogonal to all the other even roots, and has no member of length `-L` outside `X`. -/
structure IsMixedFrame {n : ℕ} (δ : Fin n → V) (L : K) (X P : Set V) : Prop where
  ne_zero : L ≠ 0
  form_δ : ∀ j l, D.form (δ j) (δ l) = if j = l then L else 0
  nonempty : X.Nonempty
  subset : X ⊆ P
  subset_even : P ⊆ D.even
  neg_mem : ∀ x ∈ X, -x ∈ X
  form_self : ∀ x ∈ X, D.form x x = -L
  form_δ_right : ∀ x ∈ X, ∀ j, D.form x (δ j) = 0
  frameRoot_mem : ∀ v, IsFrameRootC K δ v → v ∈ D.even
  δ_mem : ∀ j, δ j ∈ D.odd
  add_mem : ∀ x ∈ X, ∀ j, x + δ j ∈ D.odd
  frameRoot_of_form_ne_zero : ∀ g ∈ D.even, ∀ j, D.form g (δ j) ≠ 0 → IsFrameRootC K δ g
  form_eq_zero : ∀ g ∈ D.even, g ∉ P → ∀ h ∈ P, D.form g h = 0
  mem_of_form_self : ∀ g ∈ P, D.form g g = -L → g ∈ X
  mem_span : ∀ g ∈ P, g ∈ Submodule.span K X
  eq_zero_of_form : ∀ v ∈ Submodule.span K X, (∀ x ∈ X, D.form v x = 0) → v = 0

namespace IsMixedFrame

variable {D} {n : ℕ} {δ : Fin n → V} {L : K} {X P : Set V}

/-- The frame is orthogonal to `X`. -/
theorem form_δ_left (h : D.IsMixedFrame δ L X P) {x : V} (hx : x ∈ X) (j : Fin n) :
    D.form (δ j) x = 0 := by
  rw [D.form_symm]
  exact h.form_δ_right x hx j

/-- The vectors `x + δ j` with `x ∈ X` have length zero. -/
theorem form_add_self (h : D.IsMixedFrame δ L X P) {x : V} (hx : x ∈ X) (j : Fin n) :
    D.form (x + δ j) (x + δ j) = 0 := by
  simp [h.form_self x hx, h.form_δ_right x hx, h.form_δ_left hx, h.form_δ]

/-- The vectors `±δ j` are odd roots. -/
theorem smul_δ_mem (h : D.IsMixedFrame δ L X P) {s : K} (hs : IsSign s) (j : Fin n) :
    s • δ j ∈ D.odd := by
  rcases hs with rfl | rfl
  · rw [one_smul]
    exact h.δ_mem j
  · rw [neg_one_smul]
    exact D.neg_mem_odd _ (h.δ_mem j)

/-- The vectors `x ± δ j` with `x ∈ X` are odd roots. -/
theorem add_smul_mem (h : D.IsMixedFrame δ L X P) {x : V} (hx : x ∈ X) {t : K} (ht : IsSign t)
    (j : Fin n) : x + t • δ j ∈ D.odd := by
  rcases ht with rfl | rfl
  · rw [one_smul]
    exact h.add_mem x hx j
  · have := D.neg_mem_odd _ (h.add_mem _ (h.neg_mem x hx) j)
    rw [neg_one_smul]
    convert this using 1
    abel

/-- An odd root of non-zero length that is not a `±δ j` is orthogonal to the frame and to
`P`. -/
theorem orthogonal_of_odd_of_form_ne_zero [CharZero K] (h : D.IsMixedFrame δ L X P) (j₀ : Fin n)
    {b : V} (hb : b ∈ D.odd) (hbb : D.form b b ≠ 0)
    (hS : ∀ j, ∀ s : K, IsSign s → b ≠ s • δ j) :
    (∀ j, D.form (δ j) b = 0) ∧ ∀ g ∈ P, D.form g b = 0 := by
  have hE : (2 : K) • b ∈ D.even := D.two_smul_mem_even b hb hbb
  have hnot : ¬ IsFrameRootC K δ ((2 : K) • b) := by
    rintro (⟨j, l, s, t, hjl, hs, ht, heq⟩ | ⟨j, s, hs, heq⟩)
    · have he : (2 * (1 : K)) • δ j ∈ D.even :=
        h.frameRoot_mem _ (Or.inr ⟨j, 1, Or.inl rfl, rfl⟩)
      obtain ⟨p, q, -, hpq⟩ := D.string_odd _ he b hb
      have h1 : 2 * D.form b ((2 * (1 : K)) • δ j) = 2 * (s * L) := by
        have : D.form ((2 : K) • b) ((2 * (1 : K)) • δ j) = 2 * (s * L) := by
          rw [heq]
          simp [h.form_δ, Ne.symm hjl]
        rw [← this]
        simp
      have h2 : D.form ((2 * (1 : K)) • δ j) ((2 * (1 : K)) • δ j) = 4 * L := by
        simp [h.form_δ]
        ring
      rw [h1, h2] at hpq
      have h3 : (((2 * ((q : ℤ) - p) : ℤ)) : K) * (2 * L) = s * (2 * L) := by
        push_cast
        linear_combination -hpq
      have h4 := mul_right_cancel₀ (mul_ne_zero two_ne_zero h.ne_zero) h3
      rcases hs with rfl | rfl
      · have : (2 * ((q : ℤ) - p) : ℤ) = 1 := by exact_mod_cast h4
        omega
      · have : (2 * ((q : ℤ) - p) : ℤ) = -1 := by exact_mod_cast h4
        omega
    · refine hS j s hs ?_
      have : (2 : K) • b = (2 : K) • (s • δ j) := by rw [heq, mul_smul]
      exact smul_right_injective V (two_ne_zero' K) this
  have hδ : ∀ j, D.form (δ j) b = 0 := by
    intro j
    by_contra hne
    refine hnot (h.frameRoot_of_form_ne_zero _ hE j ?_)
    rw [D.form_symm] at hne
    simpa using hne
  refine ⟨hδ, fun g hg => ?_⟩
  by_cases hEP : (2 : K) • b ∈ P
  · exfalso
    have hb0 : b ≠ 0 := fun h0 => D.zero_notMem_odd (h0 ▸ hb)
    have hbspan : b ∈ Submodule.span K X := by
      have := Submodule.smul_mem _ (2⁻¹ : K) (h.mem_span _ hEP)
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
    obtain ⟨ε', hε', hbε'⟩ : ∃ ε' ∈ X, D.form b ε' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb0 (h.eq_zero_of_form b hbspan hcon)
    have ha := h.add_mem ε' hε' j₀
    have haa := h.form_add_self hε' j₀
    have hab : D.form (ε' + δ j₀) b ≠ 0 := by
      simpa [hδ, D.form_symm ε' b] using hbε'
    have key : ∀ s : K, IsSign s → b + s • (ε' + δ j₀) ∈ D.even → False := by
      intro s hs hg
      have hfr : IsFrameRootC K δ (b + s • (ε' + δ j₀)) := by
        refine h.frameRoot_of_form_ne_zero _ hg j₀ ?_
        have : D.form (b + s • (ε' + δ j₀)) (δ j₀) = s * L := by
          simp [h.form_δ, h.form_δ_right ε' hε', D.form_symm b (δ j₀), hδ]
        rw [this]
        exact mul_ne_zero hs.ne_zero h.ne_zero
      have hv : b + s • ε' = 0 := by
        refine h.eq_zero_of_form _ (Submodule.add_mem _ hbspan
          (Submodule.smul_mem _ _ (Submodule.subset_span hε'))) fun x hx => ?_
        have h0 := hfr.form_eq_zero D (fun j => h.form_δ_left hx j)
        simpa [h.form_δ_left hx] using h0
      have hbe : b = -(s • ε') := eq_neg_of_add_eq_zero_left hv
      have hbX : b ∈ X := by
        rcases hs with rfl | rfl
        · rw [hbe, one_smul]
          exact h.neg_mem _ hε'
        · rw [hbe, neg_one_smul, neg_neg]
          exact hε'
      exact D.notMem_odd b (h.subset_even (h.subset hbX)) hb
    rcases D.isotropic_odd _ ha haa b hb hab with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact key 1 (Or.inl rfl) (by rwa [one_smul])
    · exact key (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])
  · have := h.form_eq_zero _ hE hEP g hg
    rw [D.form_symm]
    simpa using this

/-- The difference of a root `±δ p ± δ q` or `±2 δ p` and a member of the frame has non-zero
length. -/
theorem form_sub_self_ne_zero [CharZero K] (h : D.IsMixedFrame δ L X P) {g : V}
    (hg : IsFrameRootC K δ g) (k : Fin n) : D.form (g - δ k) (g - δ k) ≠ 0 := by
  have h3 : (3 : K) * L ≠ 0 := mul_ne_zero (by norm_num) h.ne_zero
  have h1 : (1 : K) * L ≠ 0 := mul_ne_zero (by norm_num) h.ne_zero
  have h5 : (5 : K) * L ≠ 0 := mul_ne_zero (by norm_num) h.ne_zero
  have h9 : (9 : K) * L ≠ 0 := mul_ne_zero (by norm_num) h.ne_zero
  rcases hg with ⟨p, q, u, v, hpq, hu, hv, rfl⟩ | ⟨p, u, hu, rfl⟩
  · have hval : D.form (u • δ p + v • δ q - δ k) (u • δ p + v • δ q - δ k) =
        (3 - 2 * u * (if p = k then 1 else 0) - 2 * v * (if q = k then 1 else 0)) * L := by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, h.form_δ, if_neg hpq, if_neg (Ne.symm hpq), if_pos]
      rcases eq_or_ne p k with rfl | hpk
      · simp only [if_neg (Ne.symm hpq), if_neg hpq, if_true]
        linear_combination L * (hu.mul_self + hv.mul_self)
      · rcases eq_or_ne q k with rfl | hqk
        · simp only [if_neg (Ne.symm hpq), if_neg hpq, if_true]
          linear_combination L * (hu.mul_self + hv.mul_self)
        · simp only [if_neg hpk, if_neg hqk, if_neg (Ne.symm hpk), if_neg (Ne.symm hqk)]
          linear_combination L * (hu.mul_self + hv.mul_self)
    rw [hval]
    by_cases hpk : p = k
    · have hqk : q ≠ k := fun hqk => hpq (hpk.trans hqk.symm)
      rw [if_pos hpk, if_neg hqk]
      rcases hu with rfl | rfl
      · convert h1 using 1
        ring
      · convert h5 using 1
        ring
    · by_cases hqk : q = k
      · rw [if_neg hpk, if_pos hqk]
        rcases hv with rfl | rfl
        · convert h1 using 1
          ring
        · convert h5 using 1
          ring
      · rw [if_neg hpk, if_neg hqk]
        convert h3 using 1
        ring
  · have hval : D.form ((2 * u) • δ p - δ k) ((2 * u) • δ p - δ k) =
        (5 - 4 * u * (if p = k then 1 else 0)) * L := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        h.form_δ, if_pos]
      rcases eq_or_ne p k with rfl | hpk
      · simp only [if_true]
        linear_combination 4 * L * hu.mul_self
      · simp only [if_neg hpk, if_neg (Ne.symm hpk)]
        linear_combination 4 * L * hu.mul_self
    rw [hval]
    by_cases hpk : p = k
    · rw [if_pos hpk]
      rcases hu with rfl | rfl
      · convert h1 using 1
        ring
      · convert h9 using 1
        ring
    · rw [if_neg hpk]
      convert h5 using 1
      ring

/-- An odd root of length zero that is not an `x ± δ j` with `x ∈ X` is orthogonal to the frame
and to `P`. -/
theorem orthogonal_of_odd_of_form_eq_zero [CharZero K] (h : D.IsMixedFrame δ L X P) (j₀ : Fin n)
    {b : V} (hb : b ∈ D.odd) (hbb : D.form b b = 0)
    (hS : ∀ x ∈ X, ∀ j, ∀ t : K, IsSign t → b ≠ x + t • δ j) :
    (∀ j, D.form (δ j) b = 0) ∧ ∀ g ∈ P, D.form g b = 0 := by
  have hδ : ∀ k, D.form (δ k) b = 0 := by
    intro k
    by_contra hne
    have hne' : D.form b (δ k) ≠ 0 := by rwa [D.form_symm]
    have key : ∀ s : K, IsSign s → δ k + s • b ∈ D.even → False := by
      intro s hs hg'
      have hbeq : b = s • (δ k + s • b - δ k) := by
        rw [add_sub_cancel_left, smul_smul, hs.mul_self, one_smul]
      generalize δ k + s • b = g' at hg' hbeq
      have hlen : D.form (g' - δ k) (g' - δ k) = 0 := by
        have h0 := hbb
        rw [hbeq] at h0
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
        rcases mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 hs.ne_zero
        · rcases mul_eq_zero.mp h0 with h0 | h0
          · exact absurd h0 hs.ne_zero
          · exact h0
      by_cases hfr : IsFrameRootC K δ g'
      · exact h.form_sub_self_ne_zero hfr k hlen
      · have hg'δ : ∀ j, D.form g' (δ j) = 0 := fun j => by
          by_contra hj
          exact hfr (h.frameRoot_of_form_ne_zero _ hg' j hj)
        have hg'g' : D.form g' g' = -L := by
          have h0 := hlen
          simp only [map_sub, LinearMap.sub_apply, hg'δ, D.form_symm (δ k) g', h.form_δ,
            if_true] at h0
          linear_combination h0
        by_cases hg'P : g' ∈ P
        · have hg'X := h.mem_of_form_self _ hg'P hg'g'
          rcases hs with rfl | rfl
          · refine hS g' hg'X k (-1) (Or.inr rfl) ?_
            rw [hbeq, one_smul, neg_one_smul, sub_eq_add_neg]
          · refine hS (-g') (h.neg_mem _ hg'X) k 1 (Or.inl rfl) ?_
            rw [hbeq, one_smul, neg_one_smul, neg_sub, sub_eq_add_neg, add_comm]
        · obtain ⟨ε', hε'⟩ := h.nonempty
          have hg'ε' : D.form g' ε' = 0 := h.form_eq_zero _ hg' hg'P ε' (h.subset hε')
          have ha := h.add_mem ε' hε' k
          have haa := h.form_add_self hε' k
          have hab : D.form (ε' + δ k) b ≠ 0 := by
            have : D.form (ε' + δ k) b = -(s * L) := by
              rw [hbeq]
              simp [D.form_symm ε' g', hg'ε', h.form_δ_right ε' hε', D.form_symm (δ k) g', hg'δ,
                h.form_δ]
            rw [this]
            exact neg_ne_zero.mpr (mul_ne_zero hs.ne_zero h.ne_zero)
          have key2 : ∀ t : K, IsSign t → b + t • (ε' + δ k) ∈ D.even → False := by
            intro t ht hh
            have hhP : b + t • (ε' + δ k) ∈ P := by
              by_contra hnP
              have h0 := h.form_eq_zero _ hh hnP ε' (h.subset hε')
              have : D.form (b + t • (ε' + δ k)) ε' = -(t * L) := by
                rw [hbeq]
                simp [hg'ε', h.form_δ_left hε', h.form_self ε' hε']
              rw [this] at h0
              exact neg_ne_zero.mpr (mul_ne_zero ht.ne_zero h.ne_zero) h0
            have h0 := h.form_eq_zero _ hg' hg'P _ hhP
            have : D.form g' (b + t • (ε' + δ k)) = -(s * L) := by
              rw [hbeq]
              simp [hg'ε', hg'δ, hg'g']
            rw [this] at h0
            exact neg_ne_zero.mpr (mul_ne_zero hs.ne_zero h.ne_zero) h0
          rcases D.isotropic_odd _ ha haa b hb hab with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact key2 1 (Or.inl rfl) (by rwa [one_smul])
          · exact key2 (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])
    rcases D.isotropic_odd b hb hbb (δ k) (h.δ_mem k) hne' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact key 1 (Or.inl rfl) (by rwa [one_smul])
    · exact key (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])
  refine ⟨hδ, fun g hg => ?_⟩
  by_contra hne
  obtain ⟨ε', hε', hbε'⟩ : ∃ ε' ∈ X, D.form ε' b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hne (Submodule.span_induction (p := fun v _ => D.form v b = 0)
      (fun x hx => hcon x hx) (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx]) (h.mem_span g hg))
  have ha := h.add_mem ε' hε' j₀
  have haa := h.form_add_self hε' j₀
  have hab : D.form (ε' + δ j₀) b ≠ 0 := by simpa [hδ] using hbε'
  have key : ∀ t : K, IsSign t → b + t • (ε' + δ j₀) ∈ D.even → False := by
    intro t ht hg
    have hval : ∀ j, D.form (b + t • (ε' + δ j₀)) (δ j) = if j₀ = j then t * L else 0 := by
      intro j
      simp [h.form_δ, h.form_δ_right ε' hε', D.form_symm b (δ j), hδ]
    have hfr : IsFrameRootC K δ (b + t • (ε' + δ j₀)) := by
      refine h.frameRoot_of_form_ne_zero _ hg j₀ ?_
      rw [hval, if_pos rfl]
      exact mul_ne_zero ht.ne_zero h.ne_zero
    rcases hfr with ⟨p, q, u, v, hpq, hu, hv, heq⟩ | ⟨p, u, hu, heq⟩
    · have hp := hval p
      have hq := hval q
      rw [heq] at hp hq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h.form_δ, if_neg hpq, if_neg (Ne.symm hpq), if_true, mul_zero, add_zero, zero_add]
        at hp hq
      have hp' : j₀ = p := by
        by_contra hjp
        rw [if_neg hjp] at hp
        exact mul_ne_zero hu.ne_zero h.ne_zero hp
      have hq' : j₀ = q := by
        by_contra hjq
        rw [if_neg hjq] at hq
        exact mul_ne_zero hv.ne_zero h.ne_zero hq
      exact hpq (hp'.symm.trans hq')
    · have hp := hval p
      rw [heq] at hp
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h.form_δ, if_true] at hp
      by_cases hjp : j₀ = p
      · rw [if_pos hjp] at hp
        have h2 : 2 * u = t := mul_right_cancel₀ h.ne_zero hp
        have h4 : (4 : K) = 1 := by
          have : 2 * u * (2 * u) = t * t := by rw [h2]
          rw [ht.mul_self] at this
          linear_combination this - 4 * hu.mul_self
        norm_num at h4
      · rw [if_neg hjp] at hp
        exact mul_ne_zero (mul_ne_zero two_ne_zero hu.ne_zero) h.ne_zero hp
  rcases D.isotropic_odd _ ha haa b hb hab with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact key 1 (Or.inl rfl) (by rwa [one_smul])
  · exact key (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])

/-- Every root is one of the vectors `±δ j ± δ l`, `±2 δ j`, a member of `P`, a `±δ j`, or an
`x ± δ j` with `x ∈ X`. -/
theorem mem_cases [CharZero K] (h : D.IsMixedFrame δ L X P) (j₀ : Fin n) {b : V}
    (hb : b ∈ D.even ∪ D.odd) :
    IsFrameRootC K δ b ∨ b ∈ P ∨ (∃ j, ∃ s : K, IsSign s ∧ b = s • δ j) ∨
      ∃ x ∈ X, ∃ j, ∃ t : K, IsSign t ∧ b = x + t • δ j := by
  let S : Set V := {v | IsFrameRootC K δ v ∨ v ∈ P ∨ (∃ j, ∃ s : K, IsSign s ∧ v = s • δ j) ∨
    ∃ x ∈ X, ∃ j, ∃ t : K, IsSign t ∧ v = x + t • δ j}
  have horth : ∀ a ∈ S, a ∈ D.even ∪ D.odd → ∀ b ∉ S, b ∈ D.even ∪ D.odd →
      D.form a b = 0 := by
    intro a ha _ b hbS hb
    have hb' : (∀ j, D.form (δ j) b = 0) ∧ ∀ g ∈ P, D.form g b = 0 := by
      rcases hb with hb | hb
      · refine ⟨fun j => ?_, fun g hg => ?_⟩
        · by_contra hne
          exact hbS (Or.inl (h.frameRoot_of_form_ne_zero b hb j (by rwa [D.form_symm])))
        · rw [D.form_symm]
          exact h.form_eq_zero b hb (fun hP => hbS (Or.inr (Or.inl hP))) g hg
      · by_cases hbb : D.form b b = 0
        · exact h.orthogonal_of_odd_of_form_eq_zero j₀ hb hbb fun x hx j t ht he =>
            hbS (Or.inr (Or.inr (Or.inr ⟨x, hx, j, t, ht, he⟩)))
        · exact h.orthogonal_of_odd_of_form_ne_zero j₀ hb hbb fun j s hs he =>
            hbS (Or.inr (Or.inr (Or.inl ⟨j, s, hs, he⟩)))
    rcases ha with ha | ha | ⟨j, s, -, rfl⟩ | ⟨x, hx, j, t, -, rfl⟩
    · exact ha.form_eq_zero D hb'.1
    · exact hb'.2 a ha
    · simp [hb'.1]
    · simp [hb'.1, hb'.2 x (h.subset hx)]
  exact D.mem_of_orthogonal S horth (δ j₀)
    (Or.inr (Or.inr (Or.inl ⟨j₀, 1, Or.inl rfl, (one_smul _ _).symm⟩))) (Or.inr (h.δ_mem j₀)) b hb

/-- The even roots are the vectors `±δ j ± δ l`, `±2 δ j` and the members of `P`. -/
theorem mem_even_iff [CharZero K] (h : D.IsMixedFrame δ L X P) (j₀ : Fin n) (v : V) :
    v ∈ D.even ↔ IsFrameRootC K δ v ∨ v ∈ P := by
  constructor
  · intro hv
    rcases h.mem_cases j₀ (Or.inl hv) with h1 | h1 | ⟨j, s, hs, rfl⟩ | ⟨x, hx, j, t, ht, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd (h.smul_δ_mem hs j) (D.notMem_odd _ hv)
    · exact absurd (h.add_smul_mem hx ht j) (D.notMem_odd _ hv)
  · rintro (h1 | h1)
    · exact h.frameRoot_mem v h1
    · exact h.subset_even h1

/-- The odd roots are the `±δ j` and the `x ± δ j` with `x ∈ X`. -/
theorem mem_odd_iff [CharZero K] (h : D.IsMixedFrame δ L X P) (j₀ : Fin n) (v : V) :
    v ∈ D.odd ↔ (∃ j, ∃ s : K, IsSign s ∧ v = s • δ j) ∨
      ∃ x ∈ X, ∃ j, ∃ t : K, IsSign t ∧ v = x + t • δ j := by
  constructor
  · intro hv
    rcases h.mem_cases j₀ (Or.inr hv) with h1 | h1 | h1 | h1
    · exact absurd hv (D.notMem_odd _ (h.frameRoot_mem v h1))
    · exact absurd hv (D.notMem_odd _ (h.subset_even h1))
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (⟨j, s, hs, rfl⟩ | ⟨x, hx, j, t, ht, rfl⟩)
    · exact h.smul_δ_mem hs j
    · exact h.add_smul_mem hx ht j

end IsMixedFrame

end SuperRootDatum

end LieSuperalgebraB
