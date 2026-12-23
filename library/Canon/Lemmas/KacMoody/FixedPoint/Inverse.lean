/-
The fixed-point model of Rouquier's 2-category of `sl₂` satisfies the inversion relations.
-/
import Canon.Lemmas.KacMoody.FixedPoint.Core

/-!
# The inversion relations in the fixed-point model of `sl₂`

In the fixed-point model (`Canon.Lemmas.KacMoody.FixedPoint.Model`) the sideways crossing `σ`
sends the path of `E F` that removes `x` from `A` and adds it again to the sum over `a ∉ A` of
the paths of `F E` that add `a` and remove it again, divided by `t_a - t_x`
(`KacMoody.FixedPoint.pathOp_sigma_self`), and it sends the path of `E F` that removes `y` and
adds `x ≠ y` to the path of `F E` that adds `x` and removes `y`, divided by `t_y - t_x`
(`KacMoody.FixedPoint.pathOp_sigma_ne`). With the dotted units and counits these are the entries
of the matrix `KacMoody.FixedPoint.rhoMatrix`, and the generators `ψ`, `φ_n`, `χ_n` are the
entries of its inverse, so the operators of the model satisfy the relations `KacMoody.invRel`
(`KacMoody.FixedPoint.pathOp_invRel`).
-/

namespace KacMoody.FixedPoint

open PresentedBicategory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {t : ι → K}

section Algebra

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- A power of an operator on a vector that it multiplies by a scalar. -/
theorem pow_apply_of_apply_eq_smul {T : Module.End K M} {v : M} {c : K} (h : T v = c • v)
    (n : ℕ) : (T ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- A combination of combinations, with the coefficients collected. -/
theorem sum_smul_sum_smul {α β : Type*} (s : Finset α) (u : Finset β) (f : α → K) (g : β → α → K)
    (v : β → M) :
    ∑ x ∈ s, f x • ∑ y ∈ u, g y x • v y = ∑ y ∈ u, (∑ x ∈ s, g y x * f x) • v y := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

/-- A combination of multiples of one vector, with the coefficients collected. -/
theorem sum_smul_smul {α : Type*} (s : Finset α) (f g : α → K) (v : M) :
    ∑ x ∈ s, f x • g x • v = (∑ x ∈ s, g x * f x) • v := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, mul_comm]

end Algebra

section Sigma

variable (k : Type*) [CommRing k] [Algebra k K]

/-- The crossing in the middle of the word `F E E F`. -/
theorem labelOp_cross_one_one (i j : Fin 1) (μ : ℤ) (C A : Finset ι) {B : Finset ι} {a x : ι}
    (ha : a ∉ B) (hx : x ∉ B) (hax : a ≠ x) :
    labelOp (loc t) 1 1 (Gen.cross i j μ)
        (Finsupp.single [C, insert a (insert x B), insert x B, B, A] 1) =
      (t a - t x)⁻¹ • (Finsupp.single [C, insert a (insert x B), insert x B, B, A] 1 +
        Finsupp.single [C, insert x (insert a B), insert a B, B, A] 1) := by
  refine (labelOp_single_of_eq (loc t) (Gen.cross i j μ) (pre := [C])
    (m := [insert a (insert x B), insert x B, B]) (post := [A]) rfl rfl rfl
    (locCross_apply ha hx hax)).trans ?_
  rw [map_smul, map_add, embed_single, embed_single]
  rfl

/-- The sideways crossing on a path of `E F`. -/
theorem pathOp_sigma (lam : ℤ) (i j : Fin 1) {B : Finset ι} {x : ι} (y : ι) (hx : x ∉ B) :
    pathOp k (loc t) (sigma k root lam i j) (Finsupp.single [insert x B, B, insert y B] 1) =
      ∑ a ∈ (insert x B)ᶜ, (t a - t x)⁻¹ •
        ((if insert x B = insert y B then
            Finsupp.single [insert x B, insert a (insert x B), insert y B] 1 else 0) +
          if insert a B = insert y B then
            Finsupp.single [insert x B, insert x (insert a B), insert y B] 1 else 0) := by
  simp only [sigma, pathOp_mul, pathOp_gen, LinearMap.comp_apply, List.length_nil,
    List.length_cons, zero_add, Nat.reduceAdd]
  rw [labelOp_unit_zero_two, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≠ x ∧ a ∉ B := by simpa using ha
  rw [labelOp_cross_one_one j i _ _ _ ha'.2 hx ha'.1, map_smul, map_add,
    labelOp_counit_two_zero, labelOp_counit_two_zero]

/-- The sideways crossing on the path of `E F` that removes `x` and adds it again. -/
theorem pathOp_sigma_self (lam : ℤ) (i j : Fin 1) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    pathOp k (loc t) (sigma k root lam i j) (Finsupp.single [A, A.erase x, A] 1) =
      ∑ a ∈ Aᶜ, (t a - t x)⁻¹ • Finsupp.single [A, insert a A, A] 1 := by
  have h := pathOp_sigma (t := t) k lam i j x (Finset.notMem_erase x A)
  rw [Finset.insert_erase hx] at h
  rw [h]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ∉ A := Finset.mem_compl.1 ha
  have hax : a ≠ x := fun e => ha' (e ▸ hx)
  have hne : insert a (A.erase x) ≠ A := by
    intro e
    exact ha' (e ▸ Finset.mem_insert_self a _)
  rw [if_pos rfl, if_neg hne, add_zero]

/-- The sideways crossing on the path of `E F` that removes `y` and adds another element `x`. -/
theorem pathOp_sigma_ne (lam : ℤ) (i j : Fin 1) {B : Finset ι} {x y : ι} (hxy : x ≠ y)
    (hx : x ∉ B) (hy : y ∉ B) :
    pathOp k (loc t) (sigma k root lam i j) (Finsupp.single [insert x B, B, insert y B] 1) =
      (t y - t x)⁻¹ •
        Finsupp.single [insert x B, insert y (insert x B), insert y B] 1 := by
  rw [pathOp_sigma k lam i j y hx, Finset.sum_eq_single y]
  · rw [if_neg (insert_ne_insert hxy hx), if_pos rfl, zero_add, Finset.insert_comm x y B]
  · intro a ha hay
    have ha' : a ≠ x ∧ a ∉ B := by simpa using ha
    rw [if_neg (insert_ne_insert hxy hx), if_neg (insert_ne_insert hay ha'.2), add_zero,
      smul_zero]
  · intro h
    exact absurd (by simp [hxy.symm, hy]) h

end Sigma

section Operators

variable (k : Type*) [CommRing k] [Algebra k K]

/-- The generator `ψ` on a path of `F E` that adds `a` and removes it again. -/
theorem pathOp_psi_self (lam : ℤ) (i j : Fin 1) {A : Finset ι} {a : ι} (ha : a ∉ A) :
    pathOp k (loc t) (psi k coroot lam i j) (Finsupp.single [A, insert a A, A] 1) =
      ∑ x ∈ A, psiCoeff t A lam x a • Finsupp.single [A, A.erase x, A] 1 := by
  simp only [psi, pathOp_ι, List.length_nil]
  rw [labelOp_zero_zero]
  exact locPsi_self ha lam

/-- The generator `ψ` on a path of `F E` that adds `y` and removes another element `x`. -/
theorem pathOp_psi_ne (lam : ℤ) (i j : Fin 1) {B : Finset ι} {x y : ι} (hxy : x ≠ y)
    (hx : x ∉ B) (hy : y ∉ B) :
    pathOp k (loc t) (psi k coroot lam i j)
        (Finsupp.single [insert x B, insert y (insert x B), insert y B] 1) =
      (t y - t x) • Finsupp.single [insert x B, B, insert y B] 1 := by
  simp only [psi, pathOp_ι, List.length_nil]
  rw [labelOp_zero_zero]
  exact locPsi_ne hxy hx hy lam

/-- The generator `φ_n` on a subset. -/
theorem pathOp_phi (lam : ℤ) (i : Fin 1) (n : Fin (coroot i lam).toNat) (A : Finset ι) :
    pathOp k (loc t) (phi k coroot lam i n) (Finsupp.single [A] 1) =
      ∑ x ∈ A, phiCoeff t A lam x n • Finsupp.single [A, A.erase x, A] 1 := by
  simp only [phi, pathOp_ι, List.length_nil]
  rw [labelOp_zero_zero]
  rfl

/-- The generator `χ_n` on a path of `F E` that adds `a` and removes it again. -/
theorem pathOp_chi_self (lam : ℤ) (i : Fin 1) (n : Fin (-coroot i lam).toNat) {A : Finset ι}
    {a : ι} (ha : a ∉ A) :
    pathOp k (loc t) (chi k coroot lam i n) (Finsupp.single [A, insert a A, A] 1) =
      chiCoeff t A lam n a • Finsupp.single [A] 1 := by
  simp only [chi, pathOp_ι, List.length_nil]
  rw [labelOp_zero_zero]
  exact locChi_self ha lam n

/-- The generator `χ_n` vanishes on a path of `F E` that adds `y` and removes another element
`x`. -/
theorem pathOp_chi_ne (lam : ℤ) (i : Fin 1) (n : Fin (-coroot i lam).toNat) {B : Finset ι}
    {x y : ι} (hxy : x ≠ y) (hx : x ∉ B) :
    pathOp k (loc t) (chi k coroot lam i n)
        (Finsupp.single [insert x B, insert y (insert x B), insert y B] 1) = 0 := by
  simp only [chi, pathOp_ι, List.length_nil]
  rw [labelOp_zero_zero]
  exact locChi_ne hxy hx lam n

/-- A dot on the strand `E` of `E F` that adds `x`. -/
theorem labelOp_dot_zero_one (i : Fin 1) (μ : ℤ) {B : Finset ι} {x : ι} (hx : x ∉ B)
    (Y : Finset ι) :
    labelOp (loc t) 0 1 (Gen.dot i μ) (Finsupp.single [insert x B, B, Y] 1) =
      t x • Finsupp.single [insert x B, B, Y] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.dot i μ) (pre := []) (m := [insert x B, B])
    (post := [Y]) rfl rfl rfl (locDot_apply hx)).trans ?_
  rw [map_smul, embed_single]
  rfl

/-- A dot on the strand `E` of `F E` that adds `a`. -/
theorem labelOp_dot_one_zero (i : Fin 1) (μ : ℤ) (C : Finset ι) {A : Finset ι} {a : ι}
    (ha : a ∉ A) :
    labelOp (loc t) 1 0 (Gen.dot i μ) (Finsupp.single [C, insert a A, A] 1) =
      t a • Finsupp.single [C, insert a A, A] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.dot i μ) (pre := [C]) (m := [insert a A, A])
    (post := []) rfl rfl rfl (locDot_apply ha)).trans ?_
  rw [map_smul, embed_single]
  rfl

/-- Dots on the strand `E` of `E F` that adds `x`. -/
theorem pathOp_dot_pow_EF (lam : ℤ) (i : Fin 1) (n : ℕ) {B : Finset ι} {x : ι} (hx : x ∉ B)
    (Y : Finset ι) :
    pathOp k (loc t) (gen k root lam [] (Gen.dot i) [((-1 : ℤˣ), i)] ^ n)
        (Finsupp.single [insert x B, B, Y] 1) =
      t x ^ n • Finsupp.single [insert x B, B, Y] 1 := by
  rw [pathOp_pow]
  refine pow_apply_of_apply_eq_smul ?_ n
  rw [pathOp_gen]
  exact labelOp_dot_zero_one i _ hx Y

/-- Dots on the strand `E` of `F E` that adds `a`. -/
theorem pathOp_dot_pow_FE (lam : ℤ) (i : Fin 1) (n : ℕ) (C : Finset ι) {A : Finset ι} {a : ι}
    (ha : a ∉ A) :
    pathOp k (loc t) (gen k root lam [((-1 : ℤˣ), i)] (Gen.dot i) [] ^ n)
        (Finsupp.single [C, insert a A, A] 1) =
      t a ^ n • Finsupp.single [C, insert a A, A] 1 := by
  rw [pathOp_pow]
  refine pow_apply_of_apply_eq_smul ?_ n
  rw [pathOp_gen]
  exact labelOp_dot_one_zero i _ C ha

/-- The counit on three subsets. -/
theorem pathOp_counit (lam : ℤ) (i : Fin 1) (C B A : Finset ι) :
    pathOp k (loc t) (gen k root lam [] (Gen.counit i) []) (Finsupp.single [C, B, A] 1) =
      if C = A then Finsupp.single [A] 1 else 0 := by
  rw [pathOp_gen]
  exact labelOp_counit_zero_zero i _ C B A

/-- The unit on a subset. -/
theorem pathOp_unit (lam : ℤ) (i : Fin 1) (A : Finset ι) :
    pathOp k (loc t) (gen k root lam [] (Gen.unit i) []) (Finsupp.single [A] 1) =
      ∑ b ∈ Aᶜ, Finsupp.single [A, insert b A, A] 1 := by
  rw [pathOp_gen]
  exact labelOp_unit_zero_zero i _ A

/-- Dots and then the counit on the path of `E F` that removes `x` and adds it again. -/
theorem pathOp_dot_pow_counit_self (lam : ℤ) (i : Fin 1) (n : ℕ) {A : Finset ι} {x : ι}
    (hx : x ∈ A) :
    pathOp k (loc t) (gen k root lam [] (Gen.counit i) [])
        (pathOp k (loc t) (gen k root lam [] (Gen.dot i) [((-1 : ℤˣ), i)] ^ n)
          (Finsupp.single [A, A.erase x, A] 1)) =
      t x ^ n • Finsupp.single [A] 1 := by
  have h := pathOp_dot_pow_EF (t := t) k lam i n (Finset.notMem_erase x A) A
  rw [Finset.insert_erase hx] at h
  rw [h, map_smul, pathOp_counit, if_pos rfl]

/-- Dots and then the counit vanish on the path of `E F` that removes `y` and adds another
element `x`. -/
theorem pathOp_dot_pow_counit_ne (lam : ℤ) (i : Fin 1) (n : ℕ) {B : Finset ι} {x y : ι}
    (hxy : x ≠ y) (hx : x ∉ B) :
    pathOp k (loc t) (gen k root lam [] (Gen.counit i) [])
        (pathOp k (loc t) (gen k root lam [] (Gen.dot i) [((-1 : ℤˣ), i)] ^ n)
          (Finsupp.single [insert x B, B, insert y B] 1)) = 0 := by
  rw [pathOp_dot_pow_EF k lam i n hx, map_smul, pathOp_counit, if_neg (insert_ne_insert hxy hx),
    smul_zero]

/-- The unit and then dots on a subset. -/
theorem pathOp_unit_dot_pow (lam : ℤ) (i : Fin 1) (n : ℕ) (A : Finset ι) :
    pathOp k (loc t) (gen k root lam [((-1 : ℤˣ), i)] (Gen.dot i) [] ^ n)
        (pathOp k (loc t) (gen k root lam [] (Gen.unit i) []) (Finsupp.single [A] 1)) =
      ∑ a ∈ Aᶜ, t a ^ n • Finsupp.single [A, insert a A, A] 1 := by
  rw [pathOp_unit, map_sum]
  exact Finset.sum_congr rfl fun a ha => pathOp_dot_pow_FE k lam i n A (Finset.mem_compl.1 ha)

/-- The generator `ψ` on a combination of the paths of `F E` with both outer subsets `A`. -/
theorem pathOp_psi_sum (lam : ℤ) (i j : Fin 1) (A : Finset ι) (f : ι → K) :
    pathOp k (loc t) (psi k coroot lam i j)
        (∑ a ∈ Aᶜ, f a • Finsupp.single [A, insert a A, A] 1) =
      ∑ x ∈ A, (∑ a ∈ Aᶜ, psiCoeff t A lam x a * f a) • Finsupp.single [A, A.erase x, A] 1 := by
  rw [map_sum, ← sum_smul_sum_smul]
  exact Finset.sum_congr rfl fun a ha => by
    rw [map_smul, pathOp_psi_self k lam i j (Finset.mem_compl.1 ha)]

/-- The sideways crossing on a combination of the paths of `E F` with both outer subsets `A`. -/
theorem pathOp_sigma_sum (lam : ℤ) (i j : Fin 1) (A : Finset ι) (f : ι → K) :
    pathOp k (loc t) (sigma k root lam i j)
        (∑ x ∈ A, f x • Finsupp.single [A, A.erase x, A] 1) =
      ∑ a ∈ Aᶜ, (∑ x ∈ A, (t a - t x)⁻¹ * f x) • Finsupp.single [A, insert a A, A] 1 := by
  rw [map_sum, ← sum_smul_sum_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [map_smul, pathOp_sigma_self k lam i j hx]

/-- The generator `χ_n` on a combination of the paths of `F E` with both outer subsets `A`. -/
theorem pathOp_chi_sum (lam : ℤ) (i : Fin 1) (n : Fin (-coroot i lam).toNat) (A : Finset ι)
    (f : ι → K) :
    pathOp k (loc t) (chi k coroot lam i n)
        (∑ a ∈ Aᶜ, f a • Finsupp.single [A, insert a A, A] 1) =
      (∑ a ∈ Aᶜ, chiCoeff t A lam n a * f a) • Finsupp.single [A] 1 := by
  rw [map_sum, ← sum_smul_smul]
  exact Finset.sum_congr rfl fun a ha => by
    rw [map_smul, pathOp_chi_self k lam i n (Finset.mem_compl.1 ha)]

/-- Dots and then the counit on a combination of the paths of `E F` with both outer subsets
`A`. -/
theorem pathOp_dot_pow_counit_sum (lam : ℤ) (i : Fin 1) (n : ℕ) (A : Finset ι) (f : ι → K) :
    pathOp k (loc t) (gen k root lam [] (Gen.counit i) [])
        (pathOp k (loc t) (gen k root lam [] (Gen.dot i) [((-1 : ℤˣ), i)] ^ n)
          (∑ x ∈ A, f x • Finsupp.single [A, A.erase x, A] 1)) =
      (∑ x ∈ A, t x ^ n * f x) • Finsupp.single [A] 1 := by
  rw [map_sum, map_sum, ← sum_smul_smul]
  exact Finset.sum_congr rfl fun x hx => by
    rw [map_smul, map_smul, pathOp_dot_pow_counit_self k lam i n hx]

end Operators

section Relations

variable (k : Type*) [CommRing k] [Algebra k K]

/-- The operators of the fixed-point model satisfy the inversion relations of Rouquier's
2-category, when the points `t_i` are distinct. -/
theorem pathOp_invRel (ht : Function.Injective t) (lam : ℤ) (x y : List (Letter (Fin 1)))
    {ρ : PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (InvGen coroot))}
    (hρ : ρ ∈ invRel k root coroot lam x y) (s : List (Finset ι))
    (hs : IsPath okLabel stepLabel lam x s) :
    pathOp k (loc t) ρ (Finsupp.single s 1) = 0 := by
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij
  · -- `σ ; ψ + ∑ xⁿ ; ε ; φ_n = 1` on `E F`
    obtain ⟨B, x, y, hx, hy, hok, rfl⟩ := exists_of_isPath_EF hs
    simp only [map_sub, map_add, map_sum, pathOp_mul, pathOp_one, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨A, hA, hxA, rfl⟩ : ∃ A, okLabel lam A ∧ x ∈ A ∧ B = A.erase x :=
        ⟨insert x B, hok, Finset.mem_insert_self x B, (Finset.erase_insert hx).symm⟩
      rw [Finset.insert_erase hxA]
      rw [pathOp_sigma_self k lam i i hxA, pathOp_psi_sum]
      simp only [pathOp_dot_pow_counit_self k lam i _ hxA, map_smul, pathOp_phi]
      rw [sum_smul_sum_smul, ← Finset.sum_add_distrib]
      have h3 : ∀ j ∈ A, (∑ a ∈ Aᶜ, psiCoeff t A lam j a * (t a - t x)⁻¹) •
            Finsupp.single [A, A.erase j, A] (1 : K) +
          (∑ n : Fin (coroot i lam).toNat, phiCoeff t A lam j n * t x ^ (n : ℕ)) •
            Finsupp.single [A, A.erase j, A] 1 =
          (if j = x then (1 : K) else 0) • Finsupp.single [A, A.erase j, A] 1 := fun j hj => by
        rw [← add_smul]
        exact congrArg (· • _) (sum_psiCoeff_add_sum_phiCoeff ht hA hxA hj)
      rw [Finset.sum_congr rfl h3, Finset.sum_eq_single_of_mem x hxA, if_pos rfl, one_smul,
        sub_self]
      intro j _ hjx
      rw [if_neg hjx, zero_smul]
    · have hne : t y - t x ≠ 0 := sub_ne_zero.2 (ht.ne (Ne.symm hxy))
      rw [pathOp_sigma_ne k lam i i hxy hx hy, map_smul, pathOp_psi_ne k lam i i hxy hx hy,
        smul_smul, inv_mul_cancel₀ hne, one_smul]
      simp only [pathOp_dot_pow_counit_ne k lam i _ hxy hx, map_zero, Finset.sum_const_zero,
        add_zero, sub_self]
  · -- `ψ ; σ + ∑ χ_n ; η ; xⁿ = 1` on `F E`
    simp only [map_sub, map_add, map_sum, pathOp_mul, pathOp_one, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rcases exists_of_isPath_FE hs with ⟨A, a, ha, hA, rfl⟩ | ⟨B, x, y, hxy, hx, hy, -, rfl⟩
    · rw [pathOp_psi_self k lam i i ha, pathOp_sigma_sum]
      simp only [pathOp_chi_self k lam i _ ha, map_smul, pathOp_unit_dot_pow]
      rw [sum_smul_sum_smul, ← Finset.sum_add_distrib]
      have h3 : ∀ a' ∈ Aᶜ, (∑ j ∈ A, (t a' - t j)⁻¹ * psiCoeff t A lam j a) •
            Finsupp.single [A, insert a' A, A] (1 : K) +
          (∑ n : Fin (-coroot i lam).toNat, t a' ^ (n : ℕ) * chiCoeff t A lam n a) •
            Finsupp.single [A, insert a' A, A] 1 =
          (if a' = a then (1 : K) else 0) • Finsupp.single [A, insert a' A, A] 1 :=
        fun a' ha' => by
          rw [← add_smul]
          exact congrArg (· • _)
            (sum_inv_mul_psiCoeff_add_sum_chiCoeff ht hA ha (Finset.mem_compl.1 ha'))
      rw [Finset.sum_congr rfl h3, Finset.sum_eq_single_of_mem a (Finset.mem_compl.2 ha),
        if_pos rfl, one_smul, sub_self]
      intro a' _ ha'a
      rw [if_neg ha'a, zero_smul]
    · have hne : t y - t x ≠ 0 := sub_ne_zero.2 (ht.ne (Ne.symm hxy))
      rw [pathOp_psi_ne k lam i i hxy hx hy, map_smul, pathOp_sigma_ne k lam i i hxy hx hy,
        smul_smul, mul_inv_cancel₀ hne, one_smul]
      simp only [pathOp_chi_ne k lam i _ hxy hx, map_zero, Finset.sum_const_zero, add_zero,
        sub_self]
  · -- `ψ ; xⁿ ; ε = 0`
    simp only [pathOp_mul, LinearMap.comp_apply]
    rcases exists_of_isPath_FE hs with ⟨A, a, ha, hA, rfl⟩ | ⟨B, x, y, hxy, hx, hy, -, rfl⟩
    · rw [pathOp_psi_self k lam i i ha, pathOp_dot_pow_counit_sum,
        sum_pow_mul_psiCoeff ht hA n.2 ha, zero_smul]
    · rw [pathOp_psi_ne k lam i i hxy hx hy, map_smul, map_smul,
        pathOp_dot_pow_counit_ne k lam i _ hxy hx, smul_zero]
  · -- `φ_n ; σ = 0`
    obtain ⟨A, hA, rfl⟩ := exists_of_isPath_nil hs
    simp only [pathOp_mul, LinearMap.comp_apply]
    rw [pathOp_phi, pathOp_sigma_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [sum_inv_mul_phiCoeff ht hA n.2 (Finset.mem_compl.1 ha), zero_smul]
  · -- `φ_n ; xᵐ ; ε = 0` for `m ≠ n`
    obtain ⟨A, hA, rfl⟩ := exists_of_isPath_nil hs
    simp only [pathOp_mul, LinearMap.comp_apply]
    rw [pathOp_phi, pathOp_dot_pow_counit_sum, sum_pow_mul_phiCoeff ht hA n.2 m.2,
      if_neg (fun h => hmn (Fin.ext h)), zero_smul]
  · -- `φ_n ; xⁿ ; ε = 1`
    obtain ⟨A, hA, rfl⟩ := exists_of_isPath_nil hs
    simp only [map_sub, pathOp_mul, pathOp_one, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rw [pathOp_phi, pathOp_dot_pow_counit_sum, sum_pow_mul_phiCoeff ht hA n.2 n.2, if_pos rfl,
      one_smul, sub_self]
  · -- `σ ; χ_n = 0`
    obtain ⟨B, x, y, hx, hy, hok, rfl⟩ := exists_of_isPath_EF hs
    simp only [pathOp_mul, LinearMap.comp_apply]
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨A, hA, hxA, rfl⟩ : ∃ A, okLabel lam A ∧ x ∈ A ∧ B = A.erase x :=
        ⟨insert x B, hok, Finset.mem_insert_self x B, (Finset.erase_insert hx).symm⟩
      rw [Finset.insert_erase hxA]
      rw [pathOp_sigma_self k lam i i hxA, pathOp_chi_sum, sum_chiCoeff_mul_inv ht hA n.2 hxA,
        zero_smul]
    · rw [pathOp_sigma_ne k lam i i hxy hx hy, map_smul, pathOp_chi_ne k lam i n hxy hx,
        smul_zero]
  · -- `η ; xⁿ ; ψ = 0`
    obtain ⟨A, hA, rfl⟩ := exists_of_isPath_nil hs
    simp only [pathOp_mul, LinearMap.comp_apply]
    rw [pathOp_unit_dot_pow, pathOp_psi_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [sum_psiCoeff_mul_pow ht hA n.2 hj, zero_smul]
  · -- `η ; xᵐ ; χ_n = 0` for `m ≠ n`
    obtain ⟨A, hA, rfl⟩ := exists_of_isPath_nil hs
    simp only [pathOp_mul, LinearMap.comp_apply]
    rw [pathOp_unit_dot_pow, pathOp_chi_sum, sum_chiCoeff_mul_pow ht hA n.2 m.2,
      if_neg (fun h => hmn (Fin.ext h.symm)), zero_smul]
  · -- `η ; xⁿ ; χ_n = 1`
    obtain ⟨A, hA, rfl⟩ := exists_of_isPath_nil hs
    simp only [map_sub, pathOp_mul, pathOp_one, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rw [pathOp_unit_dot_pow, pathOp_chi_sum, sum_chiCoeff_mul_pow ht hA n.2 n.2, if_pos rfl,
      one_smul, sub_self]

end Relations

end KacMoody.FixedPoint
