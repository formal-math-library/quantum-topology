import Canon.Lemmas.KhovanovRozansky.Moves.WordCube
import Canon.Lemmas.Soergel.Rasmussen.Detection
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The quotient of a resolved word and the tower of its wide letters

A resolved word is a list of letters with a resolution each, `true` for a wide edge.  For a
marking `μ` of the levels and the positions by variables, the quotient of the polynomial ring by
the ideals of its letters is the tower of Bott–Samelson functors of the wide letters over the
polynomials in the strands, with the left multiplications the multiplications by the variables
of the level `0` and the right ones those of the last level.  The two maps between the
resolutions of a letter are the maps induced by the multiplication of a wide edge and by
`x ↦ (x_a ⊗ 1 - 1 ⊗ x_b) ⊗ x`.

## Main definitions

* `KhovanovRozansky.wideLetters`, `resolvedTower`: the tower of the wide letters.
* `KhovanovRozansky.resolvedPoly`: a polynomial for every element of the tower.
* `KhovanovRozansky.resolvedIdeal`: the ideal of a resolved word.
* `KhovanovRozansky.resolvedOp`: the multiplication by the variable of a level and a position.
* `KhovanovRozansky.resolvedCounit`, `KhovanovRozansky.resolvedUnit`: the two maps of a letter.

## Main results

* `KhovanovRozansky.resolvedPoly_resolvedOp`: the operators are the multiplications.
* `KhovanovRozansky.bijective_mk_resolvedPoly`: the tower is the quotient, with the degrees.
* `KhovanovRozansky.hasDegree_resolvedPoly`: the degree of the polynomial of an element.
* `KhovanovRozansky.resolvedPoly_resolvedCounit`, `resolvedPoly_resolvedUnit`: the two maps.
* `KhovanovRozansky.isBimodLinear_resolvedCounit`, `isBimodLinear_resolvedUnit`: they are maps of
  bimodules.
-/

noncomputable section

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {m : ℕ} {ι : Type}

/-- The letters of a resolved word with a wide edge. -/
def wideLetters : List (Fin (m - 1) × Bool) → List (Fin (m - 1))
  | [] => []
  | (i, true) :: r => i :: wideLetters r
  | (_, false) :: r => wideLetters r

/-- The tower of Bott–Samelson functors of the wide letters of a resolved word. -/
abbrev resolvedTower (r : List (Fin (m - 1) × Bool)) : BimoduleComplex ℚ m :=
  bsOn (wideLetters r) (regular ℚ m)

namespace resolvedTower

variable (i : Fin (m - 1)) (r : List (Fin (m - 1) × Bool))

/-- The tower of the empty word as polynomials. -/
def nilEquiv : (resolvedTower ([] : List (Fin (m - 1) × Bool))).carrier ≃ₗ[ℚ]
    MvPolynomial (Fin m) ℚ :=
  LinearEquiv.refl ℚ (MvPolynomial (Fin m) ℚ)

/-- The coefficient of `1 ⊗ 1` at a first letter with a wide edge. -/
def consFst : (resolvedTower ((i, true) :: r)).carrier →ₗ[ℚ] (resolvedTower r).carrier :=
  (Bfun.fst : (Bfun (lo m i) (hi m i) (resolvedTower r)).carrier →ₗ[ℚ] _)

/-- The coefficient of `x ⊗ 1` at a first letter with a wide edge. -/
def consSnd : (resolvedTower ((i, true) :: r)).carrier →ₗ[ℚ] (resolvedTower r).carrier :=
  (Bfun.snd : (Bfun (lo m i) (hi m i) (resolvedTower r)).carrier →ₗ[ℚ] _)

/-- The element `(1 ⊗ 1) ⊗ x` at a first letter with a wide edge. -/
def consInl : (resolvedTower r).carrier →ₗ[ℚ] (resolvedTower ((i, true) :: r)).carrier :=
  (Bfun.inl : _ →ₗ[ℚ] (Bfun (lo m i) (hi m i) (resolvedTower r)).carrier)

/-- The element `(x ⊗ 1) ⊗ y` at a first letter with a wide edge. -/
def consInr : (resolvedTower r).carrier →ₗ[ℚ] (resolvedTower ((i, true) :: r)).carrier :=
  (Bfun.inr : _ →ₗ[ℚ] (Bfun (lo m i) (hi m i) (resolvedTower r)).carrier)

/-- An oriented first letter leaves the tower as it is. -/
def consEquiv : (resolvedTower r).carrier ≃ₗ[ℚ] (resolvedTower ((i, false) :: r)).carrier :=
  LinearEquiv.refl ℚ (resolvedTower r).carrier

variable {i r}

/-- An element over a wide letter is determined by its two components. -/
theorem cons_ext {x y : (resolvedTower ((i, true) :: r)).carrier}
    (h₁ : consFst i r x = consFst i r y) (h₂ : consSnd i r x = consSnd i r y) : x = y :=
  Bfun.ext h₁ h₂

/-- The first component of the first inclusion. -/
@[simp] theorem consFst_consInl (x : (resolvedTower r).carrier) :
    consFst i r (consInl i r x) = x := rfl

/-- The first inclusion has second component zero. -/
@[simp] theorem consSnd_consInl (x : (resolvedTower r).carrier) :
    consSnd i r (consInl i r x) = 0 := rfl

/-- The second inclusion has first component zero. -/
@[simp] theorem consFst_consInr (x : (resolvedTower r).carrier) :
    consFst i r (consInr i r x) = 0 := rfl

/-- The second component of the second inclusion. -/
@[simp] theorem consSnd_consInr (x : (resolvedTower r).carrier) :
    consSnd i r (consInr i r x) = x := rfl

/-- An element is the sum of its two included components. -/
theorem consInl_add_consInr (x : (resolvedTower ((i, true) :: r)).carrier) :
    consInl i r (consFst i r x) + consInr i r (consSnd i r x) = x :=
  cons_ext (by rw [map_add, consFst_consInl, consFst_consInr, add_zero])
    (by rw [map_add, consSnd_consInl, consSnd_consInr, zero_add])

/-- The first component of a left multiplication over a wide letter. -/
theorem consFst_xl (s : Fin m) (x : (resolvedTower ((i, true) :: r)).carrier) :
    consFst i r ((resolvedTower ((i, true) :: r)).xl s x) =
      (resolvedTower r).xl s (consFst i r x) + eps ℚ (lo m i) (hi m i) s •
        (-(resolvedTower r).xl (lo m i) (consFst i r x) -
          (resolvedTower r).xl (lo m i) ((resolvedTower r).xl (hi m i) (consSnd i r x))) := rfl

/-- The second component of a left multiplication over a wide letter. -/
theorem consSnd_xl (s : Fin m) (x : (resolvedTower ((i, true) :: r)).carrier) :
    consSnd i r ((resolvedTower ((i, true) :: r)).xl s x) =
      (resolvedTower r).xl s (consSnd i r x) + eps ℚ (lo m i) (hi m i) s •
        (consFst i r x + (resolvedTower r).xl (hi m i) (consSnd i r x)) := rfl

/-- A piece over a wide letter consists of shifted pieces in the components. -/
theorem mem_piece_cons_iff (p b : ℤ) (x : (resolvedTower ((i, true) :: r)).carrier) :
    x ∈ (resolvedTower ((i, true) :: r)).piece p b ↔
      consFst i r x ∈ (resolvedTower r).piece (p + 1) b ∧
        consSnd i r x ∈ (resolvedTower r).piece (p - 1) b :=
  Iff.rfl

/-- A thin letter keeps the pieces. -/
theorem mem_piece_consEquiv_iff (p b : ℤ) (x : (resolvedTower r).carrier) :
    consEquiv i r x ∈ (resolvedTower ((i, false) :: r)).piece p b ↔
      x ∈ (resolvedTower r).piece p b :=
  Iff.rfl

end resolvedTower

open resolvedTower

/-- A polynomial in the variables of the levels for every element of the tower: at a wide edge
the pair `(u, v)` is `u + x v`, `x` the variable above the edge on the left. -/
def resolvedPoly : (r : List (Fin (m - 1) × Bool)) → (ℕ → Fin m → ι) →
    ((resolvedTower r).carrier →ₗ[ℚ] MvPolynomial ι ℚ)
  | [], μ => (MvPolynomial.rename (μ 0)).toLinearMap ∘ₗ nilEquiv.toLinearMap
  | (i, true) :: r, μ =>
    resolvedPoly r (fun a => μ (a + 1)) ∘ₗ consFst i r +
      LinearMap.mulLeft ℚ (X (μ 0 (lo m i))) ∘ₗ resolvedPoly r (fun a => μ (a + 1)) ∘ₗ consSnd i r
  | (i, false) :: r, μ => resolvedPoly r (fun a => μ (a + 1)) ∘ₗ (consEquiv i r).symm.toLinearMap

/-- The ideal of a resolved word: the sum of the ideals of its letters. -/
def resolvedIdeal : List (Fin (m - 1) × Bool) → (ℕ → Fin m → ι) → Ideal (MvPolynomial ι ℚ)
  | [], _ => ⊥
  | (i, b) :: r, μ => letterIdeal μ 0 i b ⊔ resolvedIdeal r fun a => μ (a + 1)

/-- The multiplication by the variable of a level and a position on the tower: from the left at
level `0`, below a letter that of the rest of the word. -/
def resolvedOp : (r : List (Fin (m - 1) × Bool)) → ℕ → Fin m →
    Module.End ℚ (resolvedTower r).carrier
  | [], _, s => (resolvedTower []).xl s
  | (i, b) :: r, 0, s => (resolvedTower ((i, b) :: r)).xl s
  | (i, true) :: r, a + 1, s =>
    consInl i r ∘ₗ resolvedOp r a s ∘ₗ consFst i r + consInr i r ∘ₗ resolvedOp r a s ∘ₗ consSnd i r
  | (i, false) :: r, a + 1, s =>
    (consEquiv i r).toLinearMap ∘ₗ resolvedOp r a s ∘ₗ (consEquiv i r).symm.toLinearMap

section Lemmas

variable {i : Fin (m - 1)} {r : List (Fin (m - 1) × Bool)}

/-- The polynomial of an element of the empty tower. -/
theorem resolvedPoly_nil (μ : ℕ → Fin m → ι) (x : (resolvedTower []).carrier) :
    resolvedPoly [] μ x = MvPolynomial.rename (μ 0) (nilEquiv x) := rfl

/-- The polynomial of an element over a wide letter. -/
theorem resolvedPoly_cons_true (μ : ℕ → Fin m → ι)
    (x : (resolvedTower ((i, true) :: r)).carrier) :
    resolvedPoly ((i, true) :: r) μ x = resolvedPoly r (fun a => μ (a + 1)) (consFst i r x) +
      X (μ 0 (lo m i)) * resolvedPoly r (fun a => μ (a + 1)) (consSnd i r x) := rfl

/-- The polynomial of an element over a thin letter. -/
theorem resolvedPoly_cons_false (μ : ℕ → Fin m → ι)
    (x : (resolvedTower ((i, false) :: r)).carrier) :
    resolvedPoly ((i, false) :: r) μ x =
      resolvedPoly r (fun a => μ (a + 1)) ((consEquiv i r).symm x) := rfl

/-- Over a thin letter the operators of higher levels are those of the rest. -/
theorem resolvedOp_succ_false (a : ℕ) (s : Fin m)
    (x : (resolvedTower ((i, false) :: r)).carrier) :
    resolvedOp ((i, false) :: r) (a + 1) s x =
      consEquiv i r (resolvedOp r a s ((consEquiv i r).symm x)) := rfl

/-- Over a wide letter a higher operator acts on the first component as in the rest. -/
theorem consFst_resolvedOp_succ (a : ℕ) (s : Fin m)
    (x : (resolvedTower ((i, true) :: r)).carrier) :
    consFst i r (resolvedOp ((i, true) :: r) (a + 1) s x) = resolvedOp r a s (consFst i r x) := by
  change consFst i r (consInl i r _ + consInr i r _) = _
  rw [map_add, consFst_consInl, consFst_consInr, add_zero]
  rfl

/-- Over a wide letter a higher operator acts on the second component as in the rest. -/
theorem consSnd_resolvedOp_succ (a : ℕ) (s : Fin m)
    (x : (resolvedTower ((i, true) :: r)).carrier) :
    consSnd i r (resolvedOp ((i, true) :: r) (a + 1) s x) = resolvedOp r a s (consSnd i r x) := by
  change consSnd i r (consInl i r _ + consInr i r _) = _
  rw [map_add, consSnd_consInl, consSnd_consInr, zero_add]
  rfl

/-- A higher operator commutes with the first inclusion. -/
theorem resolvedOp_succ_consInl (a : ℕ) (s : Fin m) (x : (resolvedTower r).carrier) :
    resolvedOp ((i, true) :: r) (a + 1) s (consInl i r x) =
      consInl i r (resolvedOp r a s x) :=
  cons_ext (by rw [consFst_resolvedOp_succ, consFst_consInl, consFst_consInl])
    (by rw [consSnd_resolvedOp_succ, consSnd_consInl, consSnd_consInl, map_zero])

/-- A higher operator commutes with the second inclusion. -/
theorem resolvedOp_succ_consInr (a : ℕ) (s : Fin m) (x : (resolvedTower r).carrier) :
    resolvedOp ((i, true) :: r) (a + 1) s (consInr i r x) =
      consInr i r (resolvedOp r a s x) :=
  cons_ext (by rw [consFst_resolvedOp_succ, consFst_consInr, consFst_consInr, map_zero])
    (by rw [consSnd_resolvedOp_succ, consSnd_consInr, consSnd_consInr])

/-- Right multiplication acts on the first component as in the rest. -/
theorem consFst_xr (s : Fin m) (x : (resolvedTower ((i, true) :: r)).carrier) :
    consFst i r ((resolvedTower ((i, true) :: r)).xr s x) =
      (resolvedTower r).xr s (consFst i r x) := rfl

/-- Right multiplication acts on the second component as in the rest. -/
theorem consSnd_xr (s : Fin m) (x : (resolvedTower ((i, true) :: r)).carrier) :
    consSnd i r ((resolvedTower ((i, true) :: r)).xr s x) =
      (resolvedTower r).xr s (consSnd i r x) := rfl

/-- A thin letter commutes with left multiplication. -/
theorem consEquiv_xl (s : Fin m) (x : (resolvedTower r).carrier) :
    consEquiv i r ((resolvedTower r).xl s x) =
      (resolvedTower ((i, false) :: r)).xl s (consEquiv i r x) := rfl

/-- A thin letter commutes with right multiplication. -/
theorem consEquiv_xr (s : Fin m) (x : (resolvedTower r).carrier) :
    consEquiv i r ((resolvedTower r).xr s x) =
      (resolvedTower ((i, false) :: r)).xr s (consEquiv i r x) := rfl

/-- In the empty tower left multiplication multiplies by the variable. -/
theorem nilEquiv_xl (s : Fin m) (x : (resolvedTower ([] : List (Fin (m - 1) × Bool))).carrier) :
    nilEquiv ((resolvedTower []).xl s x) = X s * nilEquiv x := rfl

end Lemmas

/-- The operator of level zero is left multiplication. -/
theorem resolvedOp_zero (r : List (Fin (m - 1) × Bool)) (s : Fin m) :
    resolvedOp r 0 s = (resolvedTower r).xl s := by
  rcases r with _ | ⟨⟨i, b⟩, r⟩
  · rfl
  · cases b <;> rfl

/-- The operators of the last level are the right multiplications. -/
theorem resolvedOp_length (r : List (Fin (m - 1) × Bool)) (s : Fin m) :
    resolvedOp r r.length s = (resolvedTower r).xr s := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨i, b⟩ := l
    refine LinearMap.ext fun x => ?_
    cases b
    · rw [List.length_cons, resolvedOp_succ_false, ih, consEquiv_xr, LinearEquiv.apply_symm_apply]
    · refine cons_ext ?_ ?_
      · rw [List.length_cons, consFst_resolvedOp_succ, ih, consFst_xr]
      · rw [List.length_cons, consSnd_resolvedOp_succ, ih, consSnd_xr]

/-- The operators are maps of bimodules. -/
theorem isBimodLinear_resolvedOp (r : List (Fin (m - 1) × Bool)) (a : ℕ) (s : Fin m) :
    IsBimodLinear (resolvedTower r) (resolvedTower r) (resolvedOp r a s) := by
  have hxl : ∀ M : BimoduleComplex ℚ m, IsBimodLinear M M (M.xl s) := fun M =>
    ⟨fun i x => M.xl_comm_apply s i x, fun i x => M.xl_xr_comm_apply s i x⟩
  induction r generalizing a with
  | nil => exact hxl _
  | cons l r ih =>
    obtain ⟨i, b⟩ := l
    cases a with
    | zero =>
      rw [resolvedOp_zero]
      exact hxl _
    | succ a =>
      cases b
      · refine ⟨fun t x => ?_, fun t x => ?_⟩
        · obtain ⟨y, rfl⟩ := (consEquiv i r).surjective x
          rw [← consEquiv_xl, resolvedOp_succ_false, resolvedOp_succ_false,
            LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, (ih a).1 t y, consEquiv_xl]
        · obtain ⟨y, rfl⟩ := (consEquiv i r).surjective x
          rw [← consEquiv_xr, resolvedOp_succ_false, resolvedOp_succ_false,
            LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, (ih a).2 t y, consEquiv_xr]
      · refine ⟨fun t x => cons_ext ?_ ?_, fun t x => cons_ext ?_ ?_⟩
        · simp only [consFst_resolvedOp_succ, consFst_xl, consSnd_resolvedOp_succ, map_add,
            map_smul, map_sub, map_neg, (ih a).1]
        · simp only [consSnd_resolvedOp_succ, consSnd_xl, consFst_resolvedOp_succ, map_add,
            map_smul, (ih a).1]
        · rw [consFst_resolvedOp_succ, consFst_xr, (ih a).2, consFst_xr, consFst_resolvedOp_succ]
        · rw [consSnd_resolvedOp_succ, consSnd_xr, (ih a).2, consSnd_xr, consSnd_resolvedOp_succ]

/-- The operators commute. -/
theorem resolvedOp_comm (r : List (Fin (m - 1) × Bool)) (a b : ℕ) (s t : Fin m) :
    resolvedOp r a s * resolvedOp r b t = resolvedOp r b t * resolvedOp r a s := by
  induction r generalizing a b with
  | nil => exact (resolvedTower []).xl_comm s t
  | cons l r ih =>
    obtain ⟨i, e⟩ := l
    cases a with
    | zero =>
      rw [resolvedOp_zero]
      exact LinearMap.ext fun x => ((isBimodLinear_resolvedOp ((i, e) :: r) b t).1 s x).symm
    | succ a =>
      cases b with
      | zero =>
        rw [resolvedOp_zero]
        exact LinearMap.ext fun x => (isBimodLinear_resolvedOp ((i, e) :: r) (a + 1) s).1 t x
      | succ b =>
        refine LinearMap.ext fun x => ?_
        have h := fun y => LinearMap.congr_fun (ih a b) y
        simp only [Module.End.mul_apply] at h ⊢
        cases e
        · simp only [resolvedOp_succ_false, LinearEquiv.symm_apply_apply, h]
        · refine cons_ext ?_ ?_ <;>
            simp only [consFst_resolvedOp_succ, consSnd_resolvedOp_succ, h]

/-- An operator raises the first degree by two. -/
theorem resolvedOp_mem_piece (r : List (Fin (m - 1) × Bool)) (a : ℕ) (s : Fin m) {p b : ℤ}
    {x : (resolvedTower r).carrier} (hx : x ∈ (resolvedTower r).piece p b) :
    resolvedOp r a s x ∈ (resolvedTower r).piece (p + 2) b := by
  induction r generalizing a p with
  | nil => exact (resolvedTower []).xl_mem s p b x hx
  | cons l r ih =>
    obtain ⟨i, e⟩ := l
    cases a with
    | zero =>
      rw [resolvedOp_zero]
      exact (resolvedTower ((i, e) :: r)).xl_mem s p b x hx
    | succ a =>
      cases e
      · obtain ⟨y, rfl⟩ := (consEquiv i r).surjective x
        rw [resolvedOp_succ_false, LinearEquiv.symm_apply_apply, mem_piece_consEquiv_iff]
        exact ih a ((mem_piece_consEquiv_iff p b y).1 hx)
      · obtain ⟨h₁, h₂⟩ := (mem_piece_cons_iff p b x).1 hx
        rw [mem_piece_cons_iff, consFst_resolvedOp_succ, consSnd_resolvedOp_succ,
          show p + 2 + 1 = p + 1 + 2 by ring, show p + 2 - 1 = p - 1 + 2 by ring]
        exact ⟨ih a h₁, ih a h₂⟩

/-! ### The relations of a letter -/

/-- At a position outside a letter the variables above and below agree. -/
theorem sub_mem_letterIdeal_of_ne (μ : ℕ → Fin m → ι) (i : Fin (m - 1)) (e : Bool) {s : Fin m}
    (h₁ : s ≠ lo m i) (h₂ : s ≠ hi m i) :
    (X (μ 0 s) - X (μ 1 s) : MvPolynomial ι ℚ) ∈ letterIdeal μ 0 i e :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨s, ⟨h₁, h₂⟩, rfl⟩)

/-- At an oriented resolution the variables above and below agree at every position. -/
theorem sub_mem_letterIdeal_false (μ : ℕ → Fin m → ι) (i : Fin (m - 1)) (s : Fin m) :
    (X (μ 0 s) - X (μ 1 s) : MvPolynomial ι ℚ) ∈ letterIdeal μ 0 i false := by
  by_cases h₁ : s = lo m i
  · subst h₁
    exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl rfl))
  by_cases h₂ : s = hi m i
  · subst h₂
    exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr rfl))
  exact sub_mem_letterIdeal_of_ne μ i false h₁ h₂

/-- At a wide edge the sums of the two variables above and below agree. -/
theorem add_sub_mem_letterIdeal_true (μ : ℕ → Fin m → ι) (i : Fin (m - 1)) :
    (X (μ 0 (lo m i)) + X (μ 0 (hi m i)) - (X (μ 1 (lo m i)) + X (μ 1 (hi m i))) :
      MvPolynomial ι ℚ) ∈ letterIdeal μ 0 i true := by
  rw [← sub_sub, sub_right_comm]
  exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl rfl))

/-- At a wide edge the products of the two variables above and below agree. -/
theorem mul_sub_mem_letterIdeal_true (μ : ℕ → Fin m → ι) (i : Fin (m - 1)) :
    (X (μ 0 (lo m i)) * X (μ 0 (hi m i)) - X (μ 1 (lo m i)) * X (μ 1 (hi m i)) :
      MvPolynomial ι ℚ) ∈ letterIdeal μ 0 i true := by
  rw [mul_comm (X (μ 1 (lo m i)) : MvPolynomial ι ℚ)]
  exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr rfl))

/-! ### The operators are the multiplications -/

/-- **The operators are the multiplications by the variables**, modulo the ideal. -/
theorem resolvedPoly_resolvedOp (r : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι) :
    ∀ a, a ≤ r.length → ∀ (s : Fin m) (x : (resolvedTower r).carrier),
      resolvedPoly r μ (resolvedOp r a s x) - X (μ a s) * resolvedPoly r μ x ∈
        resolvedIdeal r μ := by
  induction r generalizing μ with
  | nil =>
    intro a ha s x
    obtain rfl : a = 0 := Nat.le_zero.1 ha
    rw [resolvedOp_zero, resolvedPoly_nil, resolvedPoly_nil, nilEquiv_xl, map_mul,
      MvPolynomial.rename_X, sub_self]
    exact zero_mem _
  | cons l r ih =>
    obtain ⟨i, e⟩ := l
    intro a ha s x
    set J := resolvedIdeal ((i, e) :: r) μ with hJ
    have hI : ∀ {q}, q ∈ resolvedIdeal r (fun a => μ (a + 1)) → q ∈ J := fun hq =>
      Ideal.mem_sup_right hq
    have hL : ∀ {q}, q ∈ letterIdeal μ 0 i e → q ∈ J := fun hq => Ideal.mem_sup_left hq
    have heq : ∀ {q q' : MvPolynomial ι ℚ}, q - q' ∈ J →
        Ideal.Quotient.mk J q = Ideal.Quotient.mk J q' := fun h => Ideal.Quotient.eq.2 h
    have hrec : ∀ b, b ≤ r.length → ∀ t y, Ideal.Quotient.mk J
        (resolvedPoly r (fun a => μ (a + 1)) (resolvedOp r b t y)) =
        Ideal.Quotient.mk J (X (μ (b + 1) t)) *
          Ideal.Quotient.mk J (resolvedPoly r (fun a => μ (a + 1)) y) := fun b hb t y => by
      rw [← map_mul]
      exact heq (hI (ih _ b hb t y))
    refine Ideal.Quotient.eq.1 ?_
    cases a with
    | succ a =>
      cases e
      · rw [resolvedPoly_cons_false, resolvedPoly_cons_false, resolvedOp_succ_false,
          LinearEquiv.symm_apply_apply, map_mul]
        exact hrec a (Nat.le_of_succ_le_succ ha) s _
      · rw [resolvedPoly_cons_true, resolvedPoly_cons_true, consFst_resolvedOp_succ,
          consSnd_resolvedOp_succ]
        simp only [map_add, map_mul, hrec a (Nat.le_of_succ_le_succ ha)]
        ring
    | zero =>
      have h0 : ∀ t y, Ideal.Quotient.mk J
          (resolvedPoly r (fun a => μ (a + 1)) ((resolvedTower r).xl t y)) =
          Ideal.Quotient.mk J (X (μ 1 t)) *
            Ideal.Quotient.mk J (resolvedPoly r (fun a => μ (a + 1)) y) := fun t y => by
        rw [← resolvedOp_zero]
        exact hrec 0 (Nat.zero_le _) t y
      rw [resolvedOp_zero]
      cases e
      · obtain ⟨y, rfl⟩ := (consEquiv i r).surjective x
        rw [← consEquiv_xl, resolvedPoly_cons_false, resolvedPoly_cons_false,
          LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_mul,
          heq (hL (sub_mem_letterIdeal_false μ i s))]
        exact h0 s y
      · have hij : lo m i ≠ hi m i := lo_ne_hi m i
        have hsum := heq (hL (add_sub_mem_letterIdeal_true μ i))
        have hprod := heq (hL (mul_sub_mem_letterIdeal_true μ i))
        rw [map_add, map_add] at hsum
        rw [map_mul, map_mul] at hprod
        rw [resolvedPoly_cons_true, resolvedPoly_cons_true, consFst_xl, consSnd_xl]
        by_cases h₁ : s = lo m i
        · subst h₁
          simp only [eps_left hij, one_smul, map_add, map_sub, map_neg, map_mul, h0]
          linear_combination (-(Ideal.Quotient.mk J
              (resolvedPoly r (fun a => μ (a + 1)) (consSnd i r x))) *
            Ideal.Quotient.mk J (X (μ 0 (lo m i)))) * hsum +
            Ideal.Quotient.mk J (resolvedPoly r (fun a => μ (a + 1)) (consSnd i r x)) * hprod
        by_cases h₂ : s = hi m i
        · subst h₂
          simp only [eps_right hij, neg_smul, one_smul, map_add, map_sub, map_neg, map_mul, h0]
          linear_combination -(Ideal.Quotient.mk J
              (resolvedPoly r (fun a => μ (a + 1)) (consFst i r x))) * hsum -
            Ideal.Quotient.mk J (resolvedPoly r (fun a => μ (a + 1)) (consSnd i r x)) * hprod
        · simp only [eps_of_ne h₁ h₂, zero_smul, add_zero, map_add, map_mul, h0]
          rw [heq (hL (sub_mem_letterIdeal_of_ne μ i true h₁ h₂))]
          ring

/-! ### The tower is the quotient -/

section Evaluation

open Algebra
open scoped IsMulCommutative

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- The evaluation of polynomials at commuting endomorphisms. -/
def evalOps (T : ι → Module.End ℚ V) (h : ∀ x y, T x * T y = T y * T x) :
    MvPolynomial ι ℚ →ₐ[ℚ] Module.End ℚ V :=
  haveI := isMulCommutative_adjoin ℚ (s := Set.range T)
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact h x y)
  (Subalgebra.val _).comp
    (MvPolynomial.aeval fun x => (⟨T x, subset_adjoin ⟨x, rfl⟩⟩ : adjoin ℚ (Set.range T)))

/-- The evaluation at a variable is its operator. -/
theorem evalOps_X (T : ι → Module.End ℚ V) (h : ∀ x y, T x * T y = T y * T x) (x : ι) :
    evalOps T h (X x) = T x := by
  simp [evalOps]

variable (T : ι → Module.End ℚ V) (hT : ∀ x y, T x * T y = T y * T x)

/-- Evaluating the polynomial of an element at operators that a map of the tower intertwines
with those of the levels gives the image of the element from that of `1`. -/
theorem evalOps_resolvedPoly (r : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι) :
    ∃ one ∈ (resolvedTower r).piece (-((wideLetters r).length : ℤ)) 0,
      resolvedPoly r μ one = 1 ∧
      ∀ g : (resolvedTower r).carrier →ₗ[ℚ] V,
        (∀ a, a ≤ r.length → ∀ s x, T (μ a s) (g x) = g (resolvedOp r a s x)) →
        ∀ u, evalOps T hT (resolvedPoly r μ u) (g one) = g u := by
  induction r generalizing μ with
  | nil =>
    refine ⟨nilEquiv.symm 1, ?_, ?_, fun g hg u => ?_⟩
    · change (1 : MvPolynomial (Fin m) ℚ) ∈
        (if (0 : ℤ) = 0 then polyPiece ℚ m (-((([] : List (Fin (m - 1)))).length : ℤ)) else ⊥)
      simpa using one_mem_polyPiece ℚ m
    · rw [resolvedPoly_nil, LinearEquiv.apply_symm_apply, map_one]
    · have key : ∀ p : MvPolynomial (Fin m) ℚ, evalOps T hT (MvPolynomial.rename (μ 0) p)
          (g (nilEquiv.symm 1)) = g (nilEquiv.symm p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
            Module.algebraMap_end_apply, ← map_smul, ← map_smul,
            ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
        | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
        | mul_X p s hp =>
          have he : nilEquiv.symm (p * X s) =
              (resolvedTower ([] : List (Fin (m - 1) × Bool))).xl s (nilEquiv.symm p) :=
            nilEquiv.symm_apply_eq.2 (by rw [nilEquiv_xl, LinearEquiv.apply_symm_apply, mul_comm])
          rw [map_mul, mul_comm, map_mul, Module.End.mul_apply, hp, MvPolynomial.rename_X,
            evalOps_X, hg 0 (Nat.zero_le _), resolvedOp_zero, he]
      have h := key (nilEquiv u)
      rwa [LinearEquiv.symm_apply_apply, ← resolvedPoly_nil] at h
  | cons l r ih =>
    obtain ⟨i, e⟩ := l
    obtain ⟨one, hone, hone1, hrec⟩ := ih fun a => μ (a + 1)
    cases e with
    | false =>
      refine ⟨consEquiv i r one, (mem_piece_consEquiv_iff _ _ _).2 hone, ?_, fun g hg u => ?_⟩
      · rw [resolvedPoly_cons_false, LinearEquiv.symm_apply_apply, hone1]
      · have h := hrec (g ∘ₗ (consEquiv i r).toLinearMap) (fun a ha s x => by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [hg (a + 1) (Nat.succ_le_succ ha), resolvedOp_succ_false,
            LinearEquiv.symm_apply_apply]) ((consEquiv i r).symm u)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply] at h
        rw [resolvedPoly_cons_false]
        exact h
    | true =>
      refine ⟨consInl i r one, ?_, ?_, fun g hg u => ?_⟩
      · rw [mem_piece_cons_iff, consFst_consInl, consSnd_consInl]
        refine ⟨?_, zero_mem _⟩
        rw [show -((wideLetters ((i, true) :: r)).length : ℤ) + 1 =
          -((wideLetters r).length : ℤ) by simp [wideLetters]]
        exact hone
      · rw [resolvedPoly_cons_true, consFst_consInl, consSnd_consInl, map_zero, mul_zero,
          add_zero, hone1]
      · have h1 : ∀ y, evalOps T hT (resolvedPoly r (fun a => μ (a + 1)) y)
            (g (consInl i r one)) = g (consInl i r y) := fun y =>
          hrec (g ∘ₗ consInl i r) (fun a ha s x => (hg (a + 1) (Nat.succ_le_succ ha) s _).trans
            (congrArg g (resolvedOp_succ_consInl a s x))) y
        have h2 : ∀ y : (resolvedTower r).carrier,
            T (μ 0 (lo m i)) (g (consInl i r y)) = g (consInr i r y) := fun y => by
          rw [hg 0 (Nat.zero_le _), resolvedOp_zero]
          refine congrArg g (cons_ext ?_ ?_)
          · rw [consFst_xl, eps_left (lo_ne_hi m i), consFst_consInl, consSnd_consInl,
              consFst_consInr, one_smul, map_zero, map_zero, sub_zero, add_neg_cancel]
          · rw [consSnd_xl, eps_left (lo_ne_hi m i), consFst_consInl, consSnd_consInl,
              consSnd_consInr, one_smul, map_zero, map_zero, add_zero, zero_add]
        rw [resolvedPoly_cons_true, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply,
          h1, h1, evalOps_X, h2, ← map_add, consInl_add_consInr]

/-- The operators that a map of the tower intertwines satisfy the relations of the ideal on
its image. -/
theorem evalOps_apply_eq_zero (r : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι) :
    ∀ g : (resolvedTower r).carrier →ₗ[ℚ] V,
      (∀ a, a ≤ r.length → ∀ s x, T (μ a s) (g x) = g (resolvedOp r a s x)) →
      ∀ q ∈ resolvedIdeal r μ, ∀ x, evalOps T hT q (g x) = 0 := by
  induction r generalizing μ with
  | nil =>
    intro g _ q hq x
    rw [Ideal.mem_bot.1 hq, map_zero, LinearMap.zero_apply]
  | cons l r ih =>
    obtain ⟨i, e⟩ := l
    intro g hg q hq x
    let K : Ideal (MvPolynomial ι ℚ) :=
      { carrier := {q | ∀ x, evalOps T hT q (g x) = 0}
        add_mem' := fun {p q} hp hq x => by rw [map_add, LinearMap.add_apply, hp x, hq x, add_zero]
        zero_mem' := fun x => by rw [map_zero, LinearMap.zero_apply]
        smul_mem' := fun c q hq x => by
          rw [smul_eq_mul, map_mul, Module.End.mul_apply, hq x, map_zero] }
    suffices h : resolvedIdeal ((i, e) :: r) μ ≤ K from h hq x
    have hX : ∀ a, a ≤ r.length + 1 → ∀ s x, evalOps T hT (X (μ a s)) (g x) =
        g (resolvedOp ((i, e) :: r) a s x) := fun a ha s x => by
      rw [evalOps_X]
      exact hg a ha s x
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [QuotientCube.resolutionIdeal]
      cases e
      · simp only [Bool.false_eq_true, if_false]
        rw [Ideal.span_le]
        rintro _ (rfl | rfl) y <;> obtain ⟨z, rfl⟩ := (consEquiv i r).surjective y <;>
          rw [map_sub, LinearMap.sub_apply, hX _ (Nat.zero_le _), hX 1 (by omega), ← map_sub,
            resolvedOp_zero, resolvedOp_succ_false, resolvedOp_zero, LinearEquiv.symm_apply_apply,
            consEquiv_xl, sub_self, map_zero]
      · simp only [if_true]
        rw [Ideal.span_le]
        rintro _ (rfl | rfl) y
        · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
            hX _ (Nat.zero_le _), hX 1 (by omega)]
          simp only [← map_add g, ← map_sub g]
          refine (congrArg g (cons_ext ?_ ?_)).trans (map_zero g) <;>
            simp only [map_add, map_sub, map_zero, resolvedOp_zero, consFst_resolvedOp_succ,
              consSnd_resolvedOp_succ, consFst_xl, consSnd_xl, eps_left (lo_ne_hi m i),
              eps_right (lo_ne_hi m i), one_smul, neg_smul] <;> abel
        · simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
            hX _ (Nat.zero_le _), hX 1 (by omega)]
          simp only [← map_sub g]
          refine (congrArg g (cons_ext ?_ ?_)).trans (map_zero g) <;>
            simp only [map_add, map_sub, map_zero, map_neg, resolvedOp_zero,
              consFst_resolvedOp_succ, consSnd_resolvedOp_succ, consFst_xl, consSnd_xl,
              eps_left (lo_ne_hi m i), eps_right (lo_ne_hi m i), one_smul, neg_smul,
              (resolvedTower r).xl_comm_apply (hi m i) (lo m i)] <;> abel
    · rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩ y
      rw [map_sub, LinearMap.sub_apply, hX _ (Nat.zero_le _), hX 1 (by omega), ← map_sub]
      refine (congrArg g ?_).trans (map_zero g)
      rw [resolvedOp_zero, sub_eq_zero]
      cases e
      · obtain ⟨z, rfl⟩ := (consEquiv i r).surjective y
        rw [resolvedOp_succ_false, resolvedOp_zero, LinearEquiv.symm_apply_apply, consEquiv_xl]
      · refine cons_ext ?_ ?_
        · rw [consFst_xl, eps_of_ne hs.1 hs.2, zero_smul, add_zero, consFst_resolvedOp_succ,
            resolvedOp_zero]
        · rw [consSnd_xl, eps_of_ne hs.1 hs.2, zero_smul, add_zero, consSnd_resolvedOp_succ,
            resolvedOp_zero]
    · intro q' hq' y
      cases e with
      | false =>
        obtain ⟨z, rfl⟩ := (consEquiv i r).surjective y
        exact ih _ (g ∘ₗ (consEquiv i r).toLinearMap) (fun a ha s x => by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [hg (a + 1) (Nat.succ_le_succ ha), resolvedOp_succ_false,
            LinearEquiv.symm_apply_apply]) q' hq' z
      | true =>
        have h1 : evalOps T hT q' (g (consInl i r (consFst i r y))) = 0 :=
          ih _ (g ∘ₗ consInl i r) (fun a ha s x => (hg (a + 1) (Nat.succ_le_succ ha) s _).trans
            (congrArg g (resolvedOp_succ_consInl a s x))) q' hq' (consFst i r y)
        have h2 : evalOps T hT q' (g (consInr i r (consSnd i r y))) = 0 :=
          ih _ (g ∘ₗ consInr i r) (fun a ha s x => (hg (a + 1) (Nat.succ_le_succ ha) s _).trans
            (congrArg g (resolvedOp_succ_consInr a s x))) q' hq' (consSnd i r y)
        rw [← consInl_add_consInr y, map_add, map_add, h1, h2, add_zero]

/-- Evaluating a homogeneous polynomial at operators of degree two raises the degree by its
degree. -/
theorem evalOps_mem (P : ℤ → Submodule ℚ V) (hP : ∀ x p v, v ∈ P p → T x v ∈ P (p + 2)) {d : ℤ}
    {q : MvPolynomial ι ℚ} (hq : HasDegree q d) {p : ℤ} {v : V} (hv : v ∈ P p) :
    evalOps T hT q v ∈ P (p + d) := by
  classical
  rw [q.as_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e he => ?_
  have hdeg : Finsupp.weight (fun _ : ι => (2 : ℤ)) e = d := hq (MvPolynomial.mem_support_iff.1 he)
  rw [← hdeg]
  clear he hdeg
  generalize q.coeff e = c
  induction e using Finsupp.induction generalizing p v c with
  | zero =>
    rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Module.algebraMap_end_apply, map_zero, add_zero]
    exact Submodule.smul_mem _ c hv
  | single_add x k e hx hk ih =>
    clear hx hk
    rw [MvPolynomial.monomial_single_add, map_mul, Module.End.mul_apply, map_add]
    have h := ih hv c
    generalize evalOps T hT (MvPolynomial.monomial e c) v = w at h
    clear ih
    induction k generalizing w with
    | zero =>
      rw [pow_zero, map_one, Module.End.one_apply, Finsupp.single_zero, map_zero, zero_add]
      exact h
    | succ k ihk =>
      rw [pow_succ', map_mul, Module.End.mul_apply, evalOps_X]
      have h2 := hP x _ _ (ihk w h)
      simp only [Finsupp.weight_single, nsmul_eq_mul] at h2 ⊢
      push_cast at h2 ⊢
      convert h2 using 2
      ring

end Evaluation

/-- The polynomials of the homogeneous elements are homogeneous. -/
theorem hasDegree_resolvedPoly (r : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι) :
    ∀ {p : ℤ} {u : (resolvedTower r).carrier}, u ∈ (resolvedTower r).piece p 0 →
      HasDegree (resolvedPoly r μ u) (p + (wideLetters r).length) := by
  induction r generalizing μ with
  | nil =>
    intro p u hu
    have hu' : MvPolynomial.IsWeightedHomogeneous (fun _ : Fin m => (2 : ℤ)) (nilEquiv u) p := by
      have h : nilEquiv u ∈ (if (0 : ℤ) = 0 then polyPiece ℚ m p else ⊥) := hu
      rwa [if_pos rfl, polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at h
    rw [resolvedPoly_nil]
    intro d hd
    obtain ⟨e, rfl, he⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
    rw [show p + ((wideLetters ([] : List (Fin (m - 1) × Bool))).length : ℤ) = p by
      simp [wideLetters], ← hu' he]
    simp [Finsupp.weight, Finsupp.linearCombination_mapDomain, Function.comp_def]
  | cons l r ih =>
    obtain ⟨i, e⟩ := l
    intro p u hu
    cases e with
    | false =>
      obtain ⟨y, rfl⟩ := (consEquiv i r).surjective u
      rw [resolvedPoly_cons_false, LinearEquiv.symm_apply_apply]
      exact ih _ ((mem_piece_consEquiv_iff p 0 y).1 hu)
    | true =>
      obtain ⟨h₁, h₂⟩ := (mem_piece_cons_iff p 0 u).1 hu
      rw [resolvedPoly_cons_true]
      refine ((ih _ h₁).congr ?_).add (((HasDegree.X _).mul (ih _ h₂)).congr ?_) <;>
        simp only [wideLetters, List.length_cons] <;> push_cast <;> ring

/-- **The tower of the wide letters is the quotient of the resolved word**, when every variable
marks exactly one level and position: the map is bijective and the class of a homogeneous
polynomial comes from the part of the tower of the matching degree. -/
theorem bijective_mk_resolvedPoly (r : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι)
    (hinj : ∀ a b s t, a ≤ r.length → b ≤ r.length → μ a s = μ b t → a = b ∧ s = t)
    (hsurj : ∀ x, ∃ a ≤ r.length, ∃ s, μ a s = x) :
    Function.Bijective
        (fun u => Ideal.Quotient.mk (resolvedIdeal r μ) (resolvedPoly r μ u)) ∧
      ∀ (d : ℤ) q, HasDegree q d →
        ∃ u ∈ (resolvedTower r).piece (d - (wideLetters r).length) 0,
          resolvedPoly r μ u - q ∈ resolvedIdeal r μ := by
  choose lev hlev pos hpos using hsurj
  let T : ι → Module.End ℚ (resolvedTower r).carrier := fun x => resolvedOp r (lev x) (pos x)
  have hT : ∀ x y, T x * T y = T y * T x := fun x y => resolvedOp_comm r _ _ _ _
  have hTμ : ∀ a, a ≤ r.length → ∀ s x, T (μ a s) x = resolvedOp r a s x := fun a ha s x => by
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ (hlev (μ a s)) ha (hpos (μ a s))
    change resolvedOp r (lev (μ a s)) (pos (μ a s)) x = _
    rw [h1, h2]
  obtain ⟨one, hone, hone1, hev⟩ := evalOps_resolvedPoly T hT r μ
  have hev' : ∀ u, evalOps T hT (resolvedPoly r μ u) one = u :=
    fun u => hev LinearMap.id hTμ u
  have hinv : ∀ q, resolvedPoly r μ (evalOps T hT q one) - q ∈ resolvedIdeal r μ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
        hone1, Algebra.algebraMap_eq_smul_one, sub_self]
      exact zero_mem _
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p x hp =>
      rw [mul_comm p, map_mul, Module.End.mul_apply, evalOps_X,
        show X x * p = X (μ (lev x) (pos x)) * p by rw [hpos]]
      have h2 := resolvedPoly_resolvedOp r μ (lev x) (hlev x) (pos x) (evalOps T hT p one)
      have h3 := Ideal.mul_mem_left (resolvedIdeal r μ) (X (μ (lev x) (pos x))) hp
      rw [mul_sub] at h3
      have h4 := add_mem h2 h3
      rwa [sub_add_sub_cancel] at h4
  refine ⟨⟨fun u v huv => ?_, fun y => ?_⟩, fun d q hq => ⟨evalOps T hT q one, ?_, hinv q⟩⟩
  · have h := evalOps_apply_eq_zero T hT r μ LinearMap.id hTμ _ (Ideal.Quotient.eq.1 huv) one
    rw [map_sub, LinearMap.id_apply, LinearMap.sub_apply, hev', hev', sub_eq_zero] at h
    exact h
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨evalOps T hT q one, Ideal.Quotient.eq.2 (hinv q)⟩
  · have h := evalOps_mem T hT (fun p => (resolvedTower r).piece p 0)
      (fun x p v hv => resolvedOp_mem_piece r (lev x) (pos x) hv) hq hone
    rwa [show -((wideLetters r).length : ℤ) + d = d - (wideLetters r).length by ring] at h

/-! ### The two maps of a letter -/

/-- The map of a letter from the wide edge to the oriented resolution, induced by the
multiplication. -/
def resolvedCounit (i : Fin (m - 1)) (r₂ : List (Fin (m - 1) × Bool)) :
    (r₁ : List (Fin (m - 1) × Bool)) →
      ((resolvedTower (r₁ ++ (i, true) :: r₂)).carrier →ₗ[ℚ]
        (resolvedTower (r₁ ++ (i, false) :: r₂)).carrier)
  | [] => (consEquiv i r₂).toLinearMap ∘ₗ
      (consFst i r₂ + (resolvedTower r₂).xl (lo m i) ∘ₗ consSnd i r₂)
  | (j, true) :: r₁ =>
    consInl j _ ∘ₗ resolvedCounit i r₂ r₁ ∘ₗ consFst j _ +
      consInr j _ ∘ₗ resolvedCounit i r₂ r₁ ∘ₗ consSnd j _
  | (j, false) :: r₁ =>
    (consEquiv j _).toLinearMap ∘ₗ resolvedCounit i r₂ r₁ ∘ₗ (consEquiv j _).symm.toLinearMap

/-- The map of a letter from the oriented resolution to the wide edge, induced by
`x ↦ (x_a ⊗ 1 - 1 ⊗ x_b) ⊗ x`. -/
def resolvedUnit (i : Fin (m - 1)) (r₂ : List (Fin (m - 1) × Bool)) :
    (r₁ : List (Fin (m - 1) × Bool)) →
      ((resolvedTower (r₁ ++ (i, false) :: r₂)).carrier →ₗ[ℚ]
        (resolvedTower (r₁ ++ (i, true) :: r₂)).carrier)
  | [] => (consInr i r₂ - consInl i r₂ ∘ₗ (resolvedTower r₂).xl (hi m i)) ∘ₗ
      (consEquiv i r₂).symm.toLinearMap
  | (j, true) :: r₁ =>
    consInl j _ ∘ₗ resolvedUnit i r₂ r₁ ∘ₗ consFst j _ +
      consInr j _ ∘ₗ resolvedUnit i r₂ r₁ ∘ₗ consSnd j _
  | (j, false) :: r₁ =>
    (consEquiv j _).toLinearMap ∘ₗ resolvedUnit i r₂ r₁ ∘ₗ (consEquiv j _).symm.toLinearMap

/-- The map from the wide edge to the oriented resolution is the projection. -/
theorem resolvedPoly_resolvedCounit (i : Fin (m - 1)) (r₁ r₂ : List (Fin (m - 1) × Bool))
    (μ : ℕ → Fin m → ι) (u : (resolvedTower (r₁ ++ (i, true) :: r₂)).carrier) :
    resolvedPoly (r₁ ++ (i, false) :: r₂) μ (resolvedCounit i r₂ r₁ u) -
        resolvedPoly (r₁ ++ (i, true) :: r₂) μ u ∈
      resolvedIdeal (r₁ ++ (i, false) :: r₂) μ := by
  induction r₁ generalizing μ with
  | nil =>
    have h1 := resolvedPoly_resolvedOp r₂ (fun a => μ (a + 1)) 0 (Nat.zero_le _) (lo m i)
      (consSnd i r₂ u)
    rw [resolvedOp_zero] at h1
    have h2 := sub_mem (Ideal.mem_sup_right (S := letterIdeal μ 0 i false) h1)
      (Ideal.mem_sup_left (T := resolvedIdeal r₂ fun a => μ (a + 1))
        (Ideal.mul_mem_right (resolvedPoly r₂ (fun a => μ (a + 1)) (consSnd i r₂ u)) _
          (sub_mem_letterIdeal_false μ i (lo m i))))
    change resolvedPoly ((i, false) :: r₂) μ (consEquiv i r₂ (consFst i r₂ u +
      (resolvedTower r₂).xl (lo m i) (consSnd i r₂ u))) - resolvedPoly ((i, true) :: r₂) μ u ∈
      letterIdeal μ 0 i false ⊔ resolvedIdeal r₂ fun a => μ (a + 1)
    rw [resolvedPoly_cons_false, LinearEquiv.symm_apply_apply, resolvedPoly_cons_true, map_add,
      add_sub_add_left_eq_sub]
    convert h2 using 1
    simp only [Nat.zero_add]
    ring
  | cons l r₁ ih =>
    obtain ⟨j, e⟩ := l
    cases e with
    | false =>
      refine Ideal.mem_sup_right ?_
      have h := ih (fun a => μ (a + 1)) ((consEquiv j _).symm u)
      exact h
    | true =>
      refine Ideal.mem_sup_right ?_
      have h := add_mem (ih (fun a => μ (a + 1)) (consFst j _ u))
        (Ideal.mul_mem_left _ (X (μ 0 (lo m j))) (ih (fun a => μ (a + 1)) (consSnd j _ u)))
      rw [mul_sub, sub_add_sub_comm] at h
      change resolvedPoly ((j, true) :: (r₁ ++ (i, false) :: r₂)) μ
        (consInl j _ (resolvedCounit i r₂ r₁ (consFst j _ u)) +
          consInr j _ (resolvedCounit i r₂ r₁ (consSnd j _ u))) -
        resolvedPoly ((j, true) :: (r₁ ++ (i, true) :: r₂)) μ u ∈
        resolvedIdeal (r₁ ++ (i, false) :: r₂) fun a => μ (a + 1)
      simp only [resolvedPoly_cons_true, map_add, consFst_consInl, consFst_consInr,
        consSnd_consInl, consSnd_consInr, map_zero, mul_zero, add_zero, zero_add]
      exact h

/-- The map from the oriented resolution to the wide edge is the multiplication by the variable
above the letter on the left minus the variable below it on the right. -/
theorem resolvedPoly_resolvedUnit (i : Fin (m - 1)) (r₁ r₂ : List (Fin (m - 1) × Bool))
    (μ : ℕ → Fin m → ι) (u : (resolvedTower (r₁ ++ (i, false) :: r₂)).carrier) :
    resolvedPoly (r₁ ++ (i, true) :: r₂) μ (resolvedUnit i r₂ r₁ u) -
        (X (μ r₁.length (lo m i)) - X (μ (r₁.length + 1) (hi m i))) *
          resolvedPoly (r₁ ++ (i, false) :: r₂) μ u ∈
      resolvedIdeal (r₁ ++ (i, true) :: r₂) μ := by
  induction r₁ generalizing μ with
  | nil =>
    change resolvedPoly ((i, true) :: r₂) μ (consInr i r₂ ((consEquiv i r₂).symm u) -
        consInl i r₂ ((resolvedTower r₂).xl (hi m i) ((consEquiv i r₂).symm u))) -
      (X (μ 0 (lo m i)) - X (μ 1 (hi m i))) *
        resolvedPoly r₂ (fun a => μ (a + 1)) ((consEquiv i r₂).symm u) ∈
      letterIdeal μ 0 i true ⊔ resolvedIdeal r₂ fun a => μ (a + 1)
    have h1 := resolvedPoly_resolvedOp r₂ (fun a => μ (a + 1)) 0 (Nat.zero_le _) (hi m i)
      ((consEquiv i r₂).symm u)
    rw [resolvedOp_zero] at h1
    have h2 := Ideal.mem_sup_right (S := letterIdeal μ 0 i true) (neg_mem h1)
    simp only [resolvedPoly_cons_true, map_sub, consFst_consInl, consFst_consInr,
      consSnd_consInl, consSnd_consInr, map_zero]
    convert h2 using 1
    simp only [Nat.zero_add]
    ring
  | cons l r₁ ih =>
    obtain ⟨j, e⟩ := l
    cases e with
    | false =>
      refine Ideal.mem_sup_right ?_
      have h := ih (fun a => μ (a + 1)) ((consEquiv j _).symm u)
      exact h
    | true =>
      refine Ideal.mem_sup_right ?_
      have h := add_mem (ih (fun a => μ (a + 1)) (consFst j _ u))
        (Ideal.mul_mem_left _ (X (μ 0 (lo m j))) (ih (fun a => μ (a + 1)) (consSnd j _ u)))
      change resolvedPoly ((j, true) :: (r₁ ++ (i, true) :: r₂)) μ
        (consInl j _ (resolvedUnit i r₂ r₁ (consFst j _ u)) +
          consInr j _ (resolvedUnit i r₂ r₁ (consSnd j _ u))) -
        (X (μ (r₁.length + 1) (lo m i)) - X (μ (r₁.length + 1 + 1) (hi m i))) *
          resolvedPoly ((j, true) :: (r₁ ++ (i, false) :: r₂)) μ u ∈
        resolvedIdeal (r₁ ++ (i, true) :: r₂) fun a => μ (a + 1)
      simp only [resolvedPoly_cons_true, map_add, consFst_consInl, consFst_consInr,
        consSnd_consInl, consSnd_consInr, map_zero, mul_zero, add_zero, zero_add]
      convert h using 1
      ring

section Cons

variable {j : Fin (m - 1)} {r r' : List (Fin (m - 1) × Bool)}
  {g : (resolvedTower r).carrier →ₗ[ℚ] (resolvedTower r').carrier}

/-- A map of bimodules between the towers of two words gives one between those of the two words
with a wide edge in front. -/
theorem isBimodLinear_cons_true (hg : IsBimodLinear (resolvedTower r) (resolvedTower r') g) :
    IsBimodLinear (resolvedTower ((j, true) :: r)) (resolvedTower ((j, true) :: r'))
      (consInl j r' ∘ₗ g ∘ₗ consFst j r + consInr j r' ∘ₗ g ∘ₗ consSnd j r) := by
  refine ⟨fun t x => cons_ext ?_ ?_, fun t x => cons_ext ?_ ?_⟩ <;>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_zero, map_smul, map_sub,
      map_neg, consFst_consInl, consFst_consInr, consSnd_consInl, consSnd_consInr, add_zero,
      zero_add, consFst_xl, consSnd_xl, consFst_xr, consSnd_xr, hg.1, hg.2, smul_zero, sub_zero,
      neg_zero, zero_sub, smul_sub, smul_add, smul_neg] <;> abel

/-- A map of bimodules between the towers of two words gives one between those of the two words
with an oriented resolution in front. -/
theorem isBimodLinear_cons_false (hg : IsBimodLinear (resolvedTower r) (resolvedTower r') g) :
    IsBimodLinear (resolvedTower ((j, false) :: r)) (resolvedTower ((j, false) :: r'))
      ((consEquiv j r').toLinearMap ∘ₗ g ∘ₗ (consEquiv j r).symm.toLinearMap) :=
  ⟨fun t x => by
    obtain ⟨y, rfl⟩ := (consEquiv j r).surjective x
    rw [← consEquiv_xl]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg.1]
    exact consEquiv_xl t _, fun t x => by
    obtain ⟨y, rfl⟩ := (consEquiv j r).surjective x
    rw [← consEquiv_xr]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg.2]
    exact consEquiv_xr t _⟩

/-- A shift of the degree passes to the words with a wide edge in front. -/
theorem mem_piece_cons_true {c b : ℤ}
    (hg : ∀ p x, x ∈ (resolvedTower r).piece p b → g x ∈ (resolvedTower r').piece (p + c) b)
    {p : ℤ} {x : (resolvedTower ((j, true) :: r)).carrier}
    (hx : x ∈ (resolvedTower ((j, true) :: r)).piece p b) :
    (consInl j r' ∘ₗ g ∘ₗ consFst j r + consInr j r' ∘ₗ g ∘ₗ consSnd j r) x ∈
      (resolvedTower ((j, true) :: r')).piece (p + c) b := by
  obtain ⟨h₁, h₂⟩ := (mem_piece_cons_iff p b x).1 hx
  refine (mem_piece_cons_iff (p + c) b _).2 ⟨?_, ?_⟩ <;>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, consFst_consInl,
      consFst_consInr, consSnd_consInl, consSnd_consInr, add_zero, zero_add]
  · rw [add_right_comm]
    exact hg _ _ h₁
  · rw [← sub_add_eq_add_sub]
    exact hg _ _ h₂

/-- A shift of the degree passes to the words with an oriented resolution in front. -/
theorem mem_piece_cons_false {c b : ℤ}
    (hg : ∀ p x, x ∈ (resolvedTower r).piece p b → g x ∈ (resolvedTower r').piece (p + c) b)
    {p : ℤ} {x : (resolvedTower ((j, false) :: r)).carrier}
    (hx : x ∈ (resolvedTower ((j, false) :: r)).piece p b) :
    ((consEquiv j r').toLinearMap ∘ₗ g ∘ₗ (consEquiv j r).symm.toLinearMap) x ∈
      (resolvedTower ((j, false) :: r')).piece (p + c) b := by
  obtain ⟨y, rfl⟩ := (consEquiv j r).surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (mem_piece_consEquiv_iff (p + c) b _).2 (hg p y ((mem_piece_consEquiv_iff p b y).1 hx))

end Cons

/-- The map to the oriented resolution is a map of bimodules. -/
theorem isBimodLinear_resolvedCounit (i : Fin (m - 1)) (r₁ r₂ : List (Fin (m - 1) × Bool)) :
    IsBimodLinear (resolvedTower (r₁ ++ (i, true) :: r₂)) (resolvedTower (r₁ ++ (i, false) :: r₂))
      (resolvedCounit i r₂ r₁) := by
  induction r₁ with
  | nil =>
    have h : IsBimodLinear (resolvedTower ((i, true) :: r₂)) (resolvedTower ((i, false) :: r₂))
        ((consEquiv i r₂).toLinearMap ∘ₗ
          (consFst i r₂ + (resolvedTower r₂).xl (lo m i) ∘ₗ consSnd i r₂)) := by
      refine ⟨fun t x => ?_, fun t x => ?_⟩ <;>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply]
      · rw [← consEquiv_xl, consFst_xl, consSnd_xl]
        congr 1
        simp only [map_add, map_smul, (resolvedTower r₂).xl_comm_apply (lo m i) t, smul_add,
          smul_sub, smul_neg]
        abel
      · rw [← consEquiv_xr, consFst_xr, consSnd_xr]
        simp only [map_add, (resolvedTower r₂).xl_xr_comm_apply (lo m i) t]
    exact h
  | cons l r₁ ih =>
    obtain ⟨j, e⟩ := l
    cases e
    · exact isBimodLinear_cons_false ih
    · exact isBimodLinear_cons_true ih

/-- The map to the wide edge is a map of bimodules. -/
theorem isBimodLinear_resolvedUnit (i : Fin (m - 1)) (r₁ r₂ : List (Fin (m - 1) × Bool)) :
    IsBimodLinear (resolvedTower (r₁ ++ (i, false) :: r₂)) (resolvedTower (r₁ ++ (i, true) :: r₂))
      (resolvedUnit i r₂ r₁) := by
  induction r₁ with
  | nil =>
    have h : IsBimodLinear (resolvedTower ((i, false) :: r₂)) (resolvedTower ((i, true) :: r₂))
        ((consInr i r₂ - consInl i r₂ ∘ₗ (resolvedTower r₂).xl (hi m i)) ∘ₗ
          (consEquiv i r₂).symm.toLinearMap) := by
      refine ⟨fun t x => ?_, fun t x => ?_⟩
      · obtain ⟨y, rfl⟩ := (consEquiv i r₂).surjective x
        rw [← consEquiv_xl]
        refine cons_ext ?_ ?_ <;>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
            LinearEquiv.symm_apply_apply, map_sub, map_zero, consFst_consInl,
            consFst_consInr, consSnd_consInl, consSnd_consInr, consFst_xl, consSnd_xl,
            (resolvedTower r₂).xl_comm_apply (hi m i) t] <;> module
      · obtain ⟨y, rfl⟩ := (consEquiv i r₂).surjective x
        rw [← consEquiv_xr]
        refine cons_ext ?_ ?_ <;>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
            LinearEquiv.symm_apply_apply, map_sub, map_zero, consFst_consInl,
            consFst_consInr, consSnd_consInl, consSnd_consInr, consFst_xr, consSnd_xr,
            (resolvedTower r₂).xl_xr_comm_apply (hi m i) t]
    exact h
  | cons l r₁ ih =>
    obtain ⟨j, e⟩ := l
    cases e
    · exact isBimodLinear_cons_false ih
    · exact isBimodLinear_cons_true ih

/-- The map to the oriented resolution raises the internal degree of the tower by one. -/
theorem resolvedCounit_mem_piece (i : Fin (m - 1)) (r₁ r₂ : List (Fin (m - 1) × Bool)) {b : ℤ} :
    ∀ (p : ℤ) (u : (resolvedTower (r₁ ++ (i, true) :: r₂)).carrier),
      u ∈ (resolvedTower (r₁ ++ (i, true) :: r₂)).piece p b →
      resolvedCounit i r₂ r₁ u ∈ (resolvedTower (r₁ ++ (i, false) :: r₂)).piece (p + 1) b := by
  induction r₁ with
  | nil =>
    intro p u hu
    obtain ⟨h₁, h₂⟩ := (mem_piece_cons_iff p b u).1 hu
    refine (mem_piece_consEquiv_iff (p + 1) b _).2 (add_mem h₁ ?_)
    have h := (resolvedTower r₂).xl_mem (lo m i) _ _ _ h₂
    rwa [show p - 1 + 2 = p + 1 by ring] at h
  | cons l r₁ ih =>
    obtain ⟨j, e⟩ := l
    intro p u hu
    cases e
    · exact mem_piece_cons_false ih hu
    · exact mem_piece_cons_true ih hu

/-- The map to the wide edge raises the internal degree of the tower by one. -/
theorem resolvedUnit_mem_piece (i : Fin (m - 1)) (r₁ r₂ : List (Fin (m - 1) × Bool)) {b : ℤ} :
    ∀ (p : ℤ) (u : (resolvedTower (r₁ ++ (i, false) :: r₂)).carrier),
      u ∈ (resolvedTower (r₁ ++ (i, false) :: r₂)).piece p b →
      resolvedUnit i r₂ r₁ u ∈ (resolvedTower (r₁ ++ (i, true) :: r₂)).piece (p + 1) b := by
  induction r₁ with
  | nil =>
    have h : ∀ (p : ℤ) (u : (resolvedTower ((i, false) :: r₂)).carrier),
        u ∈ (resolvedTower ((i, false) :: r₂)).piece p b →
        ((consInr i r₂ - consInl i r₂ ∘ₗ (resolvedTower r₂).xl (hi m i)) ∘ₗ
          (consEquiv i r₂).symm.toLinearMap) u ∈
            (resolvedTower ((i, true) :: r₂)).piece (p + 1) b := by
      intro p u hu
      obtain ⟨y, rfl⟩ := (consEquiv i r₂).surjective u
      have hy := (mem_piece_consEquiv_iff p b y).1 hu
      refine (mem_piece_cons_iff (p + 1) b _).2 ⟨?_, ?_⟩ <;>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
          LinearEquiv.symm_apply_apply, map_sub, consFst_consInl, consFst_consInr,
          consSnd_consInl, consSnd_consInr, zero_sub, sub_zero]
      · rw [show p + 1 + 1 = p + 2 by ring]
        exact neg_mem ((resolvedTower r₂).xl_mem (hi m i) _ _ _ hy)
      · rwa [add_sub_cancel_right]
    exact h
  | cons l r₁ ih =>
    obtain ⟨j, e⟩ := l
    intro p u hu
    cases e
    · exact mem_piece_cons_false ih hu
    · exact mem_piece_cons_true ih hu

end KhovanovRozansky
