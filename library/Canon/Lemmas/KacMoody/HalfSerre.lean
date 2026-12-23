/-
Three strands of colours `s`, `t`, `s` in Rouquier's category of quiver Hecke algebras: when
`Q_st` is linear in its first variable, `E_s E_t E_s` is the sum of `E_t E_s^{(2)}` and
`E_s^{(2)} E_t`.
-/
import Canon.Lemmas.KacMoody.Half
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The object `E_s E_t E_s` of the category `B` when `Q_st` is linear in `u`

Let `s ≠ t` be two colours such that the monomials of `Q s t` are `u` and powers of `v`, as for
a Cartan matrix with `a_st = -1`, with `Q_ts(u, v) = Q_st(v, u)`, and let `c` be the
coefficient of `u`. On `E_s E_t E_s` the
braid relation reads `τ₁ τ₂ τ₁ - τ₂ τ₁ τ₂ = c` (`KacMoody.B.braid_sts_sub`), the first product
going through `E_t E_s E_s` and the second through `E_s E_s E_t`. With an inverse `r` of `c`
this splits the identity of `E_s E_t E_s` into two orthogonal idempotents:

* `KacMoody.B.stsProjTss`, `KacMoody.B.tssInclSts`: the 2-morphisms between `E_s E_t E_s` and
  `E_t E_s E_s` whose composite on `E_t E_s E_s` is the idempotent `b_2` on the two strands of
  colour `s` (`KacMoody.B.tssInclSts_comp_stsProjTss`);
* `KacMoody.B.stsProjSst`, `KacMoody.B.sstInclSts`: the same for `E_s E_s E_t`
  (`KacMoody.B.sstInclSts_comp_stsProjSst`);
* `KacMoody.B.tssInclSts_comp_stsProjSst`, `KacMoody.B.sstInclSts_comp_stsProjTss`: the mixed
  composites vanish;
* `KacMoody.B.stsProj_comp_incl_add`: the two composites on `E_s E_t E_s` add up to the
  identity.

So `E_s E_t E_s` is the sum of the image `E_t E_s^{(2)}` of `b_2` on `E_t E_s E_s` and of the
image `E_s^{(2)} E_t` of `b_2` on `E_s E_s E_t`, which is the Serre relation for `a_st = -1`.
-/

universe u w

open PresentedBicategory CategoryTheory Bicategory

namespace KLRAlgebra

variable {k : Type*} [CommRing k] {A : Type*} [Semiring A] [Algebra k A]

/-- The divided difference `(p(u, v) - p(w, v)) / (u - w)` of a polynomial `p` whose monomials
are `u` and powers of `v` is the coefficient of `u`. -/
theorem divDiff_of_forall_eq_single (p : MvPolynomial (Fin 2) k)
    (hp : ∀ m ∈ p.support, m = Finsupp.single 0 1 ∨ m 0 = 0) (e x y z : A) :
    divDiff p e x y z = p.coeff (Finsupp.single 0 1) • e := by
  unfold divDiff
  rw [Finset.sum_eq_single (Finsupp.single 0 1)]
  · simp
  · intro m hm hne
    rcases hp m hm with h | h
    · exact absurd h hne
    · rw [h, Finset.range_zero, Finset.sum_empty, smul_zero]
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, zero_smul]

end KLRAlgebra

namespace KacMoody

section Swap

variable {k : Type*} [CommRing k]

/-- The coefficient of `v` in the polynomial `p(v, u)` is the coefficient of `u` in
`p(u, v)`. -/
theorem coeff_single_one_rename_swap (p : MvPolynomial (Fin 2) k) :
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p).coeff (Finsupp.single 1 1) =
      p.coeff (Finsupp.single 0 1) := by
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _) p (Finsupp.single 0 1)
  rwa [Finsupp.mapDomain_single, Equiv.swap_apply_left] at h

/-- If the monomials of `p(u, v)` are `u` and powers of `v`, then the monomials of `p(v, u)`
are `v` and powers of `u`. -/
theorem forall_support_rename_swap (p : MvPolynomial (Fin 2) k)
    (hp : ∀ m ∈ p.support, m = Finsupp.single 0 1 ∨ m 0 = 0) :
    ∀ m ∈ (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p).support,
      m = Finsupp.single 1 1 ∨ m 1 = 0 := by
  intro m hm
  obtain ⟨m', rfl, hm'⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.1 hm)
  rcases hp m' (MvPolynomial.mem_support_iff.2 hm') with h | h
  · left
    rw [h, Finsupp.mapDomain_single, Equiv.swap_apply_left]
  · right
    have h2 := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m' 0
    rw [Equiv.swap_apply_left] at h2
    rw [h2, h]

/-- If every monomial of `p` is `u`, or `v^q`, or `u^r v^j` with `r < 1` and `j < q`, as for
the polynomial `Q_st` of a Cartan matrix with `a_st = -1`, then the monomials of `p` are `u`
and powers of `v`. -/
theorem forall_support_of_lt_one {p : MvPolynomial (Fin 2) k} {q : ℕ}
    (h : ∀ m ∈ p.support, m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 q ∨
      (m 0 < 1 ∧ m 1 < q)) :
    ∀ m ∈ p.support, m = Finsupp.single 0 1 ∨ m 0 = 0 := by
  intro m hm
  rcases h m hm with h | h | h
  · exact Or.inl h
  · right
    rw [h]
    simp
  · exact Or.inr (Nat.lt_one_iff.1 h.1)

/-- The monomials of `u + v` are `u` and `v`. -/
theorem forall_support_X_add_X :
    ∀ m ∈ (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k).support,
      m = Finsupp.single 0 1 ∨ m 0 = 0 := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_X,
    MvPolynomial.coeff_X] at hm
  by_cases h0 : Finsupp.single 0 1 = m
  · exact Or.inl h0.symm
  · by_cases h1 : Finsupp.single 1 1 = m
    · right
      rw [← h1]
      simp
    · rw [if_neg h0, if_neg h1, add_zero] at hm
      exact absurd rfl hm

/-- The coefficient of `u` in `u + v` is a unit. -/
theorem isUnit_coeff_X_add_X :
    IsUnit ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k).coeff
      (Finsupp.single 0 1)) := by
  classical
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl,
    if_neg (by simp [Finsupp.single_eq_single_iff]), add_zero]
  exact isUnit_one

/-- The polynomial `u + v` is symmetric in `u` and `v`. -/
theorem X_add_X_eq_rename_swap :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
      MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [map_add, MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, add_comm]

end Swap

section Linear

variable {k : Type*} [CommRing k] {C : Type*} [Category C] {X : C}

/-- The powers of an endomorphism that commutes with `b` commute with `b`. -/
theorem pow_comp_of_comp (b z : X ⟶ X) (hz : z ≫ b = b ≫ z) (n : ℕ) :
    (End.of z ^ n : X ⟶ X) ≫ b = b ≫ (End.of z ^ n : X ⟶ X) := by
  induction n with
  | zero => exact (Category.id_comp b).trans (Category.comp_id b).symm
  | succ n ih =>
    rw [pow_succ]
    change (z ≫ (End.of z ^ n : X ⟶ X)) ≫ b = b ≫ z ≫ (End.of z ^ n : X ⟶ X)
    rw [Category.assoc, ih, ← Category.assoc, hz, Category.assoc]

variable [Preadditive C] [Linear k C]

/-- Let `b`, `y`, `z` be endomorphisms with `b ≫ b = 0`, `z` commuting with `b` and
`b ≫ y ≫ b = ε b`, and let `p` be a polynomial whose monomials are `v` and powers of `u`. Then
`b ≫ p(z, y) ≫ b` is `ε b` times the coefficient of `v`. -/
theorem comp_sum_comp_of_single_one (b y z : X ⟶ X) (ε : k) (hb : b ≫ b = 0)
    (hz : z ≫ b = b ≫ z) (hy : b ≫ y ≫ b = ε • b) (p : MvPolynomial (Fin 2) k)
    (hp : ∀ m ∈ p.support, m = Finsupp.single 1 1 ∨ m 1 = 0) :
    b ≫ (∑ m ∈ p.support, p.coeff m • ((End.of z ^ m 0 : X ⟶ X) ≫ (End.of y ^ m 1 : X ⟶ X))) ≫
        b = (p.coeff (Finsupp.single 1 1) * ε) • b := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single (Finsupp.single 1 1)]
  · have h0 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 0 := by simp
    have h1 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = 1 := by simp
    rw [h0, h1, pow_zero, pow_one, Linear.smul_comp, Linear.comp_smul, mul_smul]
    congr 1
    exact (congrArg (b ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (b ≫ ·) (Category.id_comp _)).trans hy)
  · intro m hm hne
    rcases hp m hm with h | h
    · exact absurd h hne
    · rw [h, pow_zero, Linear.smul_comp, Linear.comp_smul]
      have h0 : b ≫ ((End.of z ^ m 0 : X ⟶ X) ≫ (1 : End X)) ≫ b = 0 := by
        change b ≫ ((End.of z ^ m 0 : X ⟶ X) ≫ 𝟙 X) ≫ b = 0
        rw [Category.comp_id, pow_comp_of_comp b z hz, ← Category.assoc, hb, Limits.zero_comp]
      rw [h0, smul_zero]
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, zero_smul, Limits.zero_comp, Limits.comp_zero]

/-- Let `b`, `y`, `z` be endomorphisms with `b ≫ b = 0`, `z` commuting with `b` and
`b ≫ y ≫ b = ε b`, and let `p` be a polynomial whose monomials are `u` and powers of `v`. Then
`b ≫ p(y, z) ≫ b` is `ε b` times the coefficient of `u`. -/
theorem comp_sum_comp_of_single_zero (b y z : X ⟶ X) (ε : k) (hb : b ≫ b = 0)
    (hz : z ≫ b = b ≫ z) (hy : b ≫ y ≫ b = ε • b) (p : MvPolynomial (Fin 2) k)
    (hp : ∀ m ∈ p.support, m = Finsupp.single 0 1 ∨ m 0 = 0) :
    b ≫ (∑ m ∈ p.support, p.coeff m • ((End.of y ^ m 0 : X ⟶ X) ≫ (End.of z ^ m 1 : X ⟶ X))) ≫
        b = (p.coeff (Finsupp.single 0 1) * ε) • b := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single (Finsupp.single 0 1)]
  · have h0 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 1 := by simp
    have h1 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = 0 := by simp
    rw [h0, h1, pow_zero, pow_one, Linear.smul_comp, Linear.comp_smul, mul_smul]
    congr 1
    exact (congrArg (fun f => b ≫ f ≫ b) (Category.comp_id _)).trans hy
  · intro m hm hne
    rcases hp m hm with h | h
    · exact absurd h hne
    · rw [h, pow_zero, Linear.smul_comp, Linear.comp_smul]
      have h0 : b ≫ ((1 : End X) ≫ (End.of z ^ m 1 : X ⟶ X)) ≫ b = 0 := by
        change b ≫ (𝟙 X ≫ (End.of z ^ m 1 : X ⟶ X)) ≫ b = 0
        rw [Category.id_comp, pow_comp_of_comp b z hz, ← Category.assoc, hb, Limits.zero_comp]
      rw [h0, smul_zero]
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, zero_smul, Limits.zero_comp, Limits.comp_zero]

end Linear

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (s t : I)

/-- The crossing of the first two strands, from `E_s E_t E_s` to `E_t E_s E_s`. -/
def stsToTss : word k Q [s, t, s] ⟶ word k Q [t, s, s] :=
  cell _ _ (halfCross k [] s t [s]) (halfCross_mem_cells [] s t [s])

/-- The crossing of the first two strands, from `E_t E_s E_s` to `E_s E_t E_s`. -/
def tssToSts : word k Q [t, s, s] ⟶ word k Q [s, t, s] :=
  cell _ _ (halfCross k [] t s [s]) (halfCross_mem_cells [] t s [s])

/-- The crossing of the last two strands, from `E_s E_t E_s` to `E_s E_s E_t`. -/
def stsToSst : word k Q [s, t, s] ⟶ word k Q [s, s, t] :=
  cell _ _ (halfCross k [s] t s []) (halfCross_mem_cells [s] t s [])

/-- The crossing of the last two strands, from `E_s E_s E_t` to `E_s E_t E_s`. -/
def sstToSts : word k Q [s, s, t] ⟶ word k Q [s, t, s] :=
  cell _ _ (halfCross k [s] s t []) (halfCross_mem_cells [s] s t [])

/-- The crossing of the two strands of colour `s` of `E_t E_s E_s`. -/
def tssCross : word k Q [t, s, s] ⟶ word k Q [t, s, s] :=
  cell _ _ (halfCross k [t] s s []) (halfCross_mem_cells [t] s s [])

/-- The dot on the first of the two strands of colour `s` of `E_t E_s E_s`. -/
def tssDot : word k Q [t, s, s] ⟶ word k Q [t, s, s] :=
  cell _ _ (halfDot k [t] s [s]) (halfDot_mem_cells [t] s [s])

/-- The dot on the second of the two strands of colour `s` of `E_t E_s E_s`. -/
def tssDotSnd : word k Q [t, s, s] ⟶ word k Q [t, s, s] :=
  cell _ _ (halfDot k [t, s] s []) (halfDot_mem_cells [t, s] s [])

/-- The dot on the strand of colour `t` of `E_t E_s E_s`. -/
def tssDotOther : word k Q [t, s, s] ⟶ word k Q [t, s, s] :=
  cell _ _ (halfDot k [] t [s, s]) (halfDot_mem_cells [] t [s, s])

/-- The crossing of the two strands of colour `s` of `E_s E_s E_t`. -/
def sstCross : word k Q [s, s, t] ⟶ word k Q [s, s, t] :=
  cell _ _ (halfCross k [] s s [t]) (halfCross_mem_cells [] s s [t])

/-- The dot on the first of the two strands of colour `s` of `E_s E_s E_t`. -/
def sstDot : word k Q [s, s, t] ⟶ word k Q [s, s, t] :=
  cell _ _ (halfDot k [] s [s, t]) (halfDot_mem_cells [] s [s, t])

/-- The dot on the second of the two strands of colour `s` of `E_s E_s E_t`. -/
def sstDotSnd : word k Q [s, s, t] ⟶ word k Q [s, s, t] :=
  cell _ _ (halfDot k [s] s [t]) (halfDot_mem_cells [s] s [t])

/-- The dot on the strand of colour `t` of `E_s E_s E_t`. -/
def sstDotOther : word k Q [s, s, t] ⟶ word k Q [s, s, t] :=
  cell _ _ (halfDot k [s, s] t []) (halfDot_mem_cells [s, s] t [])

/-- On `E_t E_s E_s` the endomorphism `b_2` of the two strands of colour `s` is the dot on the
first of them followed by their crossing. -/
theorem divIdem_two_whiskerRight :
    divIdem k Q s 2 ▷ E k Q t = tssDot k Q s t ≫ tssCross k Q s t := by
  refine (cell_whiskerRight (halfWord [t]) _).trans (cell_congr ?_)
  simp [halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι, List.range_succ]

/-- On `E_s E_s E_t` the endomorphism `b_2` of the two strands of colour `s` is the dot on the
first of them followed by their crossing. -/
theorem whiskerLeft_divIdem_two :
    E k Q t ◁ divIdem k Q s 2 = sstDot k Q s t ≫ sstCross k Q s t := by
  refine (whiskerLeft_cell (halfWord [t]) _).trans (cell_congr ?_)
  simp [halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι, List.range_succ]

/-- On `E_t E_s E_s` the crossing of the two strands of colour `s` squares to zero. -/
theorem tssCross_comp_self : tssCross k Q s t ≫ tssCross k Q s t = 0 := by
  have h := whisk_mem_ideal (a := ()) [t] ([] : List I)
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩)))
  simp only [map_mul, halfCross, whisk_ι, List.append_nil] at h
  exact cell_eq_zero_iff.2 h

/-- On `E_s E_s E_t` the crossing of the two strands of colour `s` squares to zero. -/
theorem sstCross_comp_self : sstCross k Q s t ≫ sstCross k Q s t = 0 := by
  have h := whisk_mem_ideal (a := ()) ([] : List I) [t]
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩)))
  simp only [map_mul, halfCross, whisk_ι, List.nil_append] at h
  exact cell_eq_zero_iff.2 h

/-- On `E_t E_s E_s`, with `x`, `x'` the dots on the two strands of colour `s` and `τ` their
crossing: `x ; τ = τ ; x' + 1`. -/
theorem tssDot_comp_tssCross :
    tssDot k Q s t ≫ tssCross k Q s t = tssCross k Q s t ≫ tssDotSnd k Q s t + 𝟙 _ := by
  have h := whisk_mem_ideal (a := ()) [t] ([] : List I)
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩))))))
  simp only [map_mul, map_sub, map_one, halfCross, halfDot, whisk_ι, List.append_nil] at h
  rw [← sub_add_eq_sub_sub] at h
  exact cell_eq_cell_iff.2 h

/-- On `E_s E_s E_t`, with `x`, `x'` the dots on the two strands of colour `s` and `τ` their
crossing: `x ; τ = τ ; x' + 1`. -/
theorem sstDot_comp_sstCross :
    sstDot k Q s t ≫ sstCross k Q s t = sstCross k Q s t ≫ sstDotSnd k Q s t + 𝟙 _ := by
  have h := whisk_mem_ideal (a := ()) ([] : List I) [t]
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩))))))
  simp only [map_mul, map_sub, map_one, halfCross, halfDot, whisk_ι, List.nil_append] at h
  rw [← sub_add_eq_sub_sub] at h
  exact cell_eq_cell_iff.2 h

/-- On `E_s E_s E_t`, with `x`, `x'` the dots on the two strands of colour `s` and `τ` their
crossing: `x' ; τ = τ ; x - 1`. -/
theorem sstDotSnd_comp_sstCross :
    sstDotSnd k Q s t ≫ sstCross k Q s t = sstCross k Q s t ≫ sstDot k Q s t - 𝟙 _ := by
  have h := whisk_mem_ideal (a := ()) ([] : List I) [t]
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩)))))))
  simp only [map_mul, map_sub, map_add, map_one, halfCross, halfDot, whisk_ι,
    List.nil_append] at h
  rw [sub_add] at h
  exact cell_eq_cell_iff.2 h

/-- On `E_t E_s E_s` the dot on the strand of colour `t` commutes with the crossing of the
other two strands. -/
theorem tssDotOther_comp_tssCross :
    tssDotOther k Q s t ≫ tssCross k Q s t = tssCross k Q s t ≫ tssDotOther k Q s t := by
  have h := halfExch_mem_ideal (k := k) (R := fun _ x y => halfRel k Q x y)
    [] [] [] (t, none) (s, some s) rfl rfl
  simp only [HalfGen.dom, List.nil_append, List.append_nil] at h
  exact cell_eq_cell_iff.2 h

/-- On `E_s E_s E_t` the dot on the strand of colour `t` commutes with the crossing of the
other two strands. -/
theorem sstDotOther_comp_sstCross :
    sstDotOther k Q s t ≫ sstCross k Q s t = sstCross k Q s t ≫ sstDotOther k Q s t := by
  have h := halfExch_mem_ideal (k := k) (R := fun _ x y => halfRel k Q x y)
    [] [] [] (s, some s) (t, none) rfl rfl
  simp only [HalfGen.dom, List.nil_append, List.append_nil] at h
  refine Eq.symm ?_
  exact cell_eq_cell_iff.2 h

/-- On `E_t E_s E_s`, with `x` the dot on the first strand of colour `s` and `τ` the crossing
of the two strands of colour `s`: `τ ; x ; τ = τ`. -/
theorem tssCross_comp_tssDot_comp_tssCross :
    tssCross k Q s t ≫ tssDot k Q s t ≫ tssCross k Q s t = tssCross k Q s t := by
  rw [tssDot_comp_tssCross, Preadditive.comp_add, ← Category.assoc, tssCross_comp_self,
    Limits.zero_comp, zero_add, Category.comp_id]

/-- On `E_s E_s E_t`, with `x` the dot on the first strand of colour `s` and `τ` the crossing
of the two strands of colour `s`: `τ ; x ; τ = τ`. -/
theorem sstCross_comp_sstDot_comp_sstCross :
    sstCross k Q s t ≫ sstDot k Q s t ≫ sstCross k Q s t = sstCross k Q s t := by
  rw [sstDot_comp_sstCross, Preadditive.comp_add, ← Category.assoc, sstCross_comp_self,
    Limits.zero_comp, zero_add, Category.comp_id]

/-- On `E_s E_s E_t`, with `x'` the dot on the second strand of colour `s` and `τ` the crossing
of the two strands of colour `s`: `τ ; x' ; τ = -τ`. -/
theorem sstCross_comp_sstDotSnd_comp_sstCross :
    sstCross k Q s t ≫ sstDotSnd k Q s t ≫ sstCross k Q s t = (-1 : k) • sstCross k Q s t := by
  rw [sstDotSnd_comp_sstCross, Preadditive.comp_sub, ← Category.assoc, sstCross_comp_self,
    Limits.zero_comp, zero_sub, Category.comp_id, neg_smul, one_smul]

/-- The 2-morphism from `E_s E_t E_s` to `E_t E_s E_s` that crosses the first two strands and
then the two strands of colour `s`: the projection of `E_s E_t E_s` to its summand
`E_t E_s^{(2)}`. -/
def stsProjTss : word k Q [s, t, s] ⟶ word k Q [t, s, s] :=
  stsToTss k Q s t ≫ tssCross k Q s t

/-- The 2-morphism from `E_t E_s E_s` to `E_s E_t E_s`, with a scalar `r`: the dot on the first
strand of colour `s`, the crossing of the two strands of colour `s`, and then the crossing of
the first two strands. For `r` the inverse of the coefficient of `u` in `Q s t` it is the
inclusion of the summand `E_t E_s^{(2)}` of `E_s E_t E_s`. -/
def tssInclSts (r : k) : word k Q [t, s, s] ⟶ word k Q [s, t, s] :=
  r • (tssDot k Q s t ≫ tssCross k Q s t ≫ tssToSts k Q s t)

/-- The 2-morphism from `E_s E_t E_s` to `E_s E_s E_t` that crosses the last two strands and
then the two strands of colour `s`, with the sign `-1`: the projection of `E_s E_t E_s` to its
summand `E_s^{(2)} E_t`. -/
def stsProjSst : word k Q [s, t, s] ⟶ word k Q [s, s, t] :=
  -(stsToSst k Q s t ≫ sstCross k Q s t)

/-- The 2-morphism from `E_s E_s E_t` to `E_s E_t E_s`, with a scalar `r`: the dot on the first
strand, the crossing of the two strands of colour `s`, and then the crossing of the last two
strands. For `r` the inverse of the coefficient of `u` in `Q s t` it is the inclusion of the
summand `E_s^{(2)} E_t` of `E_s E_t E_s`. -/
def sstInclSts (r : k) : word k Q [s, s, t] ⟶ word k Q [s, t, s] :=
  r • (sstDot k Q s t ≫ sstCross k Q s t ≫ sstToSts k Q s t)

variable {s t}

/-- The braid relation from `E_t E_s E_s` to `E_s E_s E_t`, for `s ≠ t`. -/
theorem tssToSts_comp_stsToSst_comp_sstCross (hst : s ≠ t) :
    tssToSts k Q s t ≫ stsToSst k Q s t ≫ sstCross k Q s t =
      tssCross k Q s t ≫ tssToSts k Q s t ≫ stsToSst k Q s t := by
  have h := halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨t, s, s, Or.inl (Ne.symm hst), rfl, rfl, rfl⟩)))))))
  simp only [mul_assoc] at h
  exact cell_eq_cell_iff.2 h

/-- The braid relation from `E_s E_s E_t` to `E_t E_s E_s`, for `s ≠ t`. -/
theorem sstCross_comp_sstToSts_comp_stsToTss (hst : s ≠ t) :
    sstCross k Q s t ≫ sstToSts k Q s t ≫ stsToTss k Q s t =
      sstToSts k Q s t ≫ stsToTss k Q s t ≫ tssCross k Q s t := by
  have h := halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨s, s, t, Or.inl hst, rfl, rfl, rfl⟩)))))))
  simp only [mul_assoc] at h
  exact cell_eq_cell_iff.2 h

/-- The braid relation on `E_s E_t E_s`, for `s ≠ t` and `Q s t` with the monomials `u` and
powers of `v`: the two ways of crossing all the strands differ by the coefficient of `u`. -/
theorem braid_sts_sub (hst : s ≠ t)
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) :
    stsToTss k Q s t ≫ tssCross k Q s t ≫ tssToSts k Q s t -
        stsToSst k Q s t ≫ sstCross k Q s t ≫ sstToSts k Q s t =
      (Q s t).coeff (Finsupp.single 0 1) • 𝟙 (word k Q [s, t, s]) := by
  have h := halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨s, t, hst, rfl, rfl, rfl⟩)))))))
  rw [KLRAlgebra.divDiff_of_forall_eq_single _ hm] at h
  simp only [mul_assoc] at h
  exact cell_eq_cell_iff.2 h

/-- On `E_t E_s E_s`, for `s ≠ t`, the two crossings of the first two strands, to `E_s E_t E_s`
and back, are `Q_ts(x₁, x₂)`: the sum over the monomials `c u^p v^q` of `Q t s` of `c` times
`p` dots on the strand of colour `t` followed by `q` dots on the first strand of colour `s`. -/
theorem tssToSts_comp_stsToTss (hst : s ≠ t) :
    tssToSts k Q s t ≫ stsToTss k Q s t =
      ∑ m ∈ (Q t s).support, (Q t s).coeff m •
        ((End.of (tssDotOther k Q s t) ^ m 0) ≫ (End.of (tssDot k Q s t) ^ m 1)) := by
  have h := whisk_mem_ideal (a := ()) ([] : List I) [s]
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inl ⟨t, s, Ne.symm hst, rfl, rfl, rfl⟩))
  simp only [map_mul, map_sub, map_one, KLRAlgebra.map_evalTwo, halfCross, halfDot, whisk_ι,
    List.nil_append, List.append_nil, List.cons_append] at h
  have e : tssToSts k Q s t ≫ stsToTss k Q s t =
      cell (word k Q [t, s, s]) (word k Q [t, s, s])
        (KLRAlgebra.evalTwo (Q t s) 1 (halfDot k [] t [s, s]) (halfDot k [t] s [s]))
        (halfEvalTwo_mem_cells _ (halfDot_mem_cells [] t [s, s]) (halfDot_mem_cells [t] s [s])) :=
    cell_eq_cell_iff.2 h
  exact e.trans (cell_evalTwo (f := word k Q [t, s, s]) (Q t s)
    (halfDot_mem_cells [] t [s, s]) (halfDot_mem_cells [t] s [s]) _)

/-- On `E_s E_s E_t`, for `s ≠ t`, the two crossings of the last two strands, to `E_s E_t E_s`
and back, are `Q_st(x₂, x₃)`: the sum over the monomials `c u^p v^q` of `Q s t` of `c` times
`p` dots on the second strand of colour `s` followed by `q` dots on the strand of colour
`t`. -/
theorem sstToSts_comp_stsToSst (hst : s ≠ t) :
    sstToSts k Q s t ≫ stsToSst k Q s t =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m •
        ((End.of (sstDotSnd k Q s t) ^ m 0) ≫ (End.of (sstDotOther k Q s t) ^ m 1)) := by
  have h := whisk_mem_ideal (a := ()) [s] ([] : List I)
    (halfRel_mem_ideal (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) (Q := Q)
      (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩))
  simp only [map_mul, map_sub, map_one, KLRAlgebra.map_evalTwo, halfCross, halfDot, whisk_ι,
    List.nil_append, List.append_nil, List.cons_append] at h
  have e : sstToSts k Q s t ≫ stsToSst k Q s t =
      cell (word k Q [s, s, t]) (word k Q [s, s, t])
        (KLRAlgebra.evalTwo (Q s t) 1 (halfDot k [s] s [t]) (halfDot k [s, s] t []))
        (halfEvalTwo_mem_cells _ (halfDot_mem_cells [s] s [t]) (halfDot_mem_cells [s, s] t [])) :=
    cell_eq_cell_iff.2 h
  exact e.trans (cell_evalTwo (f := word k Q [s, s, t]) (Q s t)
    (halfDot_mem_cells [s] s [t]) (halfDot_mem_cells [s, s] t []) _)

section Factor

variable (hst : s ≠ t) (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0)
  (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))

include hst hm hQs in
/-- On `E_t E_s E_s`, when the monomials of `Q s t` are `u` and powers of `v` and
`Q_ts(u, v) = Q_st(v, u)`: between two crossings of the strands of colour `s`, the two
crossings of the first two strands, to `E_s E_t E_s` and back, are the coefficient of `u` in
`Q s t`. -/
theorem tssCross_comp_tssToSts_comp_stsToTss_comp_tssCross :
    tssCross k Q s t ≫ tssToSts k Q s t ≫ stsToTss k Q s t ≫ tssCross k Q s t =
      (Q s t).coeff (Finsupp.single 0 1) • tssCross k Q s t := by
  have hm' : ∀ m ∈ (Q t s).support, m = Finsupp.single 1 1 ∨ m 1 = 0 := by
    rw [hQs]
    exact forall_support_rename_swap _ hm
  have h := comp_sum_comp_of_single_one (tssCross k Q s t) (tssDot k Q s t)
    (tssDotOther k Q s t) (1 : k) (tssCross_comp_self k Q s t)
    (tssDotOther_comp_tssCross k Q s t)
    ((tssCross_comp_tssDot_comp_tssCross k Q s t).trans (one_smul k _).symm) (Q t s) hm'
  rw [← tssToSts_comp_stsToTss k Q hst, mul_one, hQs, coeff_single_one_rename_swap,
    Category.assoc] at h
  exact h

include hst hm in
/-- On `E_s E_s E_t`, when the monomials of `Q s t` are `u` and powers of `v`: between two
crossings of the strands of colour `s`, the two crossings of the last two strands, to
`E_s E_t E_s` and back, are minus the coefficient of `u`. -/
theorem sstCross_comp_sstToSts_comp_stsToSst_comp_sstCross :
    sstCross k Q s t ≫ sstToSts k Q s t ≫ stsToSst k Q s t ≫ sstCross k Q s t =
      (-(Q s t).coeff (Finsupp.single 0 1)) • sstCross k Q s t := by
  have h := comp_sum_comp_of_single_zero (sstCross k Q s t) (sstDotSnd k Q s t)
    (sstDotOther k Q s t) (-1 : k) (sstCross_comp_self k Q s t)
    (sstDotOther_comp_sstCross k Q s t)
    (sstCross_comp_sstDotSnd_comp_sstCross k Q s t) (Q s t) hm
  rw [← sstToSts_comp_stsToSst k Q hst, mul_neg_one, Category.assoc] at h
  exact h

include hst hm hQs in
/-- The inclusion of `E_t E_s^{(2)}` in `E_s E_t E_s` with the scalar `r`, followed by the
projection, is `r c` times the endomorphism `b_2` of the two strands of colour `s`, where `c`
is the coefficient of `u` in `Q s t`. -/
theorem tssInclSts_comp_stsProjTss (r : k) :
    tssInclSts k Q s t r ≫ stsProjTss k Q s t =
      (r * (Q s t).coeff (Finsupp.single 0 1)) • (tssDot k Q s t ≫ tssCross k Q s t) := by
  rw [tssInclSts, stsProjTss, Linear.smul_comp, Category.assoc, Category.assoc,
    tssCross_comp_tssToSts_comp_stsToTss_comp_tssCross k Q hst hm hQs, Linear.comp_smul,
    smul_smul]

include hst hm in
/-- The inclusion of `E_s^{(2)} E_t` in `E_s E_t E_s` with the scalar `r`, followed by the
projection, is `r c` times the endomorphism `b_2` of the two strands of colour `s`, where `c`
is the coefficient of `u` in `Q s t`. -/
theorem sstInclSts_comp_stsProjSst (r : k) :
    sstInclSts k Q s t r ≫ stsProjSst k Q s t =
      (r * (Q s t).coeff (Finsupp.single 0 1)) • (sstDot k Q s t ≫ sstCross k Q s t) := by
  rw [sstInclSts, stsProjSst, Preadditive.comp_neg, Linear.smul_comp, Category.assoc,
    Category.assoc, sstCross_comp_sstToSts_comp_stsToSst_comp_sstCross k Q hst hm,
    Linear.comp_smul, smul_smul, ← neg_smul, mul_neg, neg_neg]

include hst in
/-- The inclusion of `E_t E_s^{(2)}` in `E_s E_t E_s` followed by the projection to
`E_s^{(2)} E_t` is zero. -/
theorem tssInclSts_comp_stsProjSst (r : k) :
    tssInclSts k Q s t r ≫ stsProjSst k Q s t = 0 := by
  rw [tssInclSts, stsProjSst, Preadditive.comp_neg, Linear.smul_comp, Category.assoc,
    Category.assoc, tssToSts_comp_stsToSst_comp_sstCross k Q hst,
    reassoc_of% (tssCross_comp_self k Q s t), Limits.zero_comp, Limits.comp_zero, smul_zero,
    neg_zero]

include hst in
/-- The inclusion of `E_s^{(2)} E_t` in `E_s E_t E_s` followed by the projection to
`E_t E_s^{(2)}` is zero. -/
theorem sstInclSts_comp_stsProjTss (r : k) :
    sstInclSts k Q s t r ≫ stsProjTss k Q s t = 0 := by
  rw [sstInclSts, stsProjTss, Linear.smul_comp, Category.assoc, Category.assoc,
    reassoc_of% (sstCross_comp_sstToSts_comp_stsToTss k Q hst), tssCross_comp_self,
    Limits.comp_zero, Limits.comp_zero, Limits.comp_zero, smul_zero]

include hst hm in
/-- On `E_s E_t E_s`, the projections to `E_t E_s^{(2)}` and to `E_s^{(2)} E_t` followed by
the inclusions with the scalar `r` add up to `r c` times the identity, where `c` is the
coefficient of `u` in `Q s t`. -/
theorem stsProj_comp_incl_add (r : k) :
    stsProjTss k Q s t ≫ tssInclSts k Q s t r + stsProjSst k Q s t ≫ sstInclSts k Q s t r =
      (r * (Q s t).coeff (Finsupp.single 0 1)) • 𝟙 (word k Q [s, t, s]) := by
  rw [tssInclSts, stsProjTss, sstInclSts, stsProjSst, Linear.comp_smul, Linear.comp_smul,
    Preadditive.neg_comp, Category.assoc, Category.assoc,
    reassoc_of% (tssCross_comp_tssDot_comp_tssCross k Q s t),
    reassoc_of% (sstCross_comp_sstDot_comp_sstCross k Q s t), ← smul_add, ← sub_eq_add_neg,
    braid_sts_sub k Q hst hm, smul_smul]

end Factor

end B

end KacMoody
