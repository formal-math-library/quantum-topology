/-
The values of functions of generators modulo two on cycles and cocycles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Boundary

/-!
# Values on cycles and cocycles modulo two

A function of the generators at all ends of a four-orbifold has a value on functions of the
generators at each end.  The value of a boundary is a sum over the ends, where the differential is
applied to the function at one end.  So boundaries vanish on cycles at the incoming ends and
cocycles at the outgoing ends.

If a four-orbifold is cut in two along a slice, then cycles and cocycles on the first part leave a
cycle of this slice, those on the second part leave a cocycle, and the value for the whole is the
pairing of these two.

## Main definitions

* `FurtherProofs.Orbifold.ModTwoSlice.IsCycle`, `FurtherProofs.Orbifold.ModTwoSlice.IsCocycle`
* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.value`
* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.restLeft`,
  `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.restRight`: what is left at the middle.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_dotProduct_ne_zero`: cocycles detect homology.
* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.value_boundary`
* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.value_composite`: **the pairing**.
-/

open Function Matrix Finset

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType Bordism

/-- Sums over the functions on a disjoint union. -/
theorem sum_sum_pi {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {S : α ⊕ β → Type*} [∀ k, Fintype (S k)] [AddCommMonoid R] (g : (∀ k, S k) → R) :
    ∑ x, g x = ∑ x : ∀ i, S (.inl i), ∑ y : ∀ k, S (.inr k), g (Sum.rec x y) :=
  ((Equiv.sumPiEquivProdPi S).symm.sum_comp g).symm.trans (Fintype.sum_prod_type _)

/-- A matrix at one place goes from one factor to the other. -/
private theorem sum_prod_mul_sum {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {S : κ → Type*} [∀ k, Fintype (S k)] (f : ∀ k, S k → R) (b : (∀ k, S k) → R) {k : κ}
    (D : S k → S k → R) :
    ∑ x : ∀ k, S k, (∏ j, f j (x j)) * ∑ s, D s (x k) * b (update x k s) =
      ∑ x : ∀ k, S k, (∏ j, update f k (fun s => ∑ t, D s t * f k t) j (x j)) * b x := by
  set e := (Equiv.piSplitAt k S).symm
  have h1 (p : S k × ∀ j : {j // j ≠ k}, S j) : e p k = p.1 := by simp [e, Equiv.piSplitAt]
  have h2 (p : S k × ∀ j : {j // j ≠ k}, S j) (j : {j // j ≠ k}) : e p j = p.2 j := by
    simp [e, Equiv.piSplitAt, j.2]
  have h3 (p : S k × ∀ j : {j // j ≠ k}, S j) (s : S k) : update (e p) k s = e (s, p.2) := by
    ext j
    obtain rfl | hj := eq_or_ne j k
    · rw [update_self, h1]
    · rw [update_of_ne hj]
      exact (h2 p ⟨j, hj⟩).trans (h2 (s, p.2) ⟨j, hj⟩).symm
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun r _ => ?_
  simp only [Fintype.prod_eq_mul_prod_subtype_ne _ k, h1, h2, h3, update_self, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have h4 (j : {j // j ≠ k}) : update f k (fun s => ∑ t, D s t * f k t) j = f j :=
    update_of_ne j.2 _ _
  simp only [h4]
  ring

namespace ModTwoSlice

variable {N : ModTwoSlice}

variable (N) in
/-- Cycles modulo two, as functions of the generators. -/
def IsCycle (a : N.Generator → ZMod 2) : Prop := a ᵥ* N.differential = 0

variable (N) in
/-- Cocycles modulo two. -/
def IsCocycle (φ : N.Generator → ZMod 2) : Prop := N.differential *ᵥ φ = 0

theorem coe_boundary (v : N.Generator →₀ ZMod 2) : ⇑(N.boundary v) = v ᵥ* N.differential := by
  ext t
  simp [boundary, Finsupp.linearCombination_apply, Finsupp.sum_fintype, vecMul, dotProduct]

/-- **Cocycles detect homology.** -/
theorem exists_dotProduct_ne_zero (h : ¬ N.IsExact) :
    ∃ a φ, N.IsCycle a ∧ N.IsCocycle φ ∧ a ⬝ᵥ φ ≠ 0 := by
  obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv' inferInstance
  have h1 (u : N.Generator →₀ ZMod 2) : f u = u ⬝ᵥ fun s => f (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.univ_sum_single u]
    rw [map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_one (u s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, smul_eq_mul,
      mul_one]
  refine ⟨v, fun s => f (Finsupp.single s 1), ?_, funext fun s => ?_, h1 v ▸ hf⟩
  · rw [IsCycle, ← coe_boundary, LinearMap.mem_ker.1 hv, Finsupp.coe_zero]
  · have h2 : f (N.boundary (Finsupp.single s 1)) = 0 :=
      LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hf' ⟨_, rfl⟩)
    rw [h1, coe_boundary, Finsupp.single_eq_pi_single, single_one_vecMul] at h2
    exact h2

/-- On exact slices cycles are boundaries. -/
theorem IsExact.exists_eq_vecMul (h : N.IsExact) {a : N.Generator → ZMod 2} (ha : N.IsCycle a) :
    ∃ b, a = b ᵥ* N.differential := by
  obtain ⟨u, hu⟩ := h (x := Finsupp.equivFunOnFinite.symm a)
    (LinearMap.mem_ker.2 (DFunLike.coe_injective ((coe_boundary _).trans ha)))
  exact ⟨u, (congrArg (⇑) hu).symm.trans (coe_boundary u)⟩

section

variable (N) (hN : Nat.card N.Generator = 1)
include hN

theorem differential_eq_zero_of_card : N.differential = 0 := by
  obtain ⟨s, hs⟩ := Nat.card_eq_one_iff_exists.1 hN
  ext t u
  rw [hs t, hs u, N.differential_self, Matrix.zero_apply]

theorem isCycle_of_card (a : N.Generator → ZMod 2) : N.IsCycle a := by
  rw [IsCycle, differential_eq_zero_of_card N hN, vecMul_zero]

theorem isCocycle_of_card (φ : N.Generator → ZMod 2) : N.IsCocycle φ := by
  rw [IsCocycle, differential_eq_zero_of_card N hN, zero_mulVec]

end

namespace EndFunction

section

variable {κ : Type*} {N : κ → ModTwoSlice} {ε : κ → ℝ} [Fintype κ] [DecidableEq κ]

/-- The value of a function of the generators at all ends on functions of those at each end. -/
def value (f : ∀ k, (N k).Generator → ZMod 2) (c : EndFunction N) : ZMod 2 :=
  ∑ x, (∏ k, f k (x k)) * c x

omit [Fintype κ] [DecidableEq κ] in
variable (N ε) in
/-- The differential at one end, on functions of the generators. -/
def dual (k : κ) (f : (N k).Generator → ZMod 2) : (N k).Generator → ZMod 2 :=
  if 0 < ε k then (N k).differential *ᵥ f else f ᵥ* (N k).differential

/-- **The values of boundaries.** -/
theorem value_boundary (f : ∀ k, (N k).Generator → ZMod 2) (c : EndFunction N) :
    value f (boundary ε c) = ∑ k, value (update f k (dual N ε k (f k))) c := by
  simp only [value, boundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_sum (s := univ) (ι := κ)]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h1 := sum_prod_mul_sum f c (k := k) fun s t =>
    if 0 < ε k then (N k).differential s t else (N k).differential t s
  have h2 : dual N ε k (f k) = fun s => ∑ t,
      (if 0 < ε k then (N k).differential s t else (N k).differential t s) * f k t := by
    unfold dual
    split_ifs
    exacts [rfl, funext fun s => sum_congr rfl fun t _ => mul_comm _ _]
  rw [h2]
  refine Eq.trans (sum_congr rfl fun x _ => congrArg _ ?_) h1
  refine (finsum_eq_sum_of_fintype _).trans (sum_congr rfl fun s _ => congrArg _ (congrArg c ?_))
  congr!

theorem value_zero (f : ∀ k, (N k).Generator → ZMod 2) : value f 0 = 0 :=
  sum_eq_zero fun _ _ => mul_zero _

theorem value_add (f : ∀ k, (N k).Generator → ZMod 2) (c c' : EndFunction N) :
    value f (c + c') = value f c + value f c' :=
  (sum_congr rfl fun _ _ => mul_add _ _ _).trans sum_add_distrib

theorem value_update_zero (f : ∀ k, (N k).Generator → ZMod 2) (k : κ) (c : EndFunction N) :
    value (update f k 0) c = 0 :=
  sum_eq_zero fun x _ => mul_eq_zero_of_left (prod_eq_zero (mem_univ k) (by
    rw [update_self]
    rfl)) _

end

/-- Boundaries vanish on cycles at the incoming ends and cocycles at the outgoing ends. -/
theorem value_boundary_eq_zero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice} {a : ∀ i, (N i).Generator → ZMod 2}
    {φ : ∀ k, (N' k).Generator → ZMod 2} (ha : ∀ i, (N i).IsCycle (a i))
    (hφ : ∀ k, (N' k).IsCocycle (φ k)) (c : EndFunction (Sum.elim N N')) :
    value (Sum.rec a φ) (boundary (endSign ι κ) c) = 0 := by
  rw [value_boundary]
  refine sum_eq_zero fun k _ => ?_
  have h : dual (Sum.elim N N') (endSign ι κ) k
      ((Sum.rec a φ : ∀ k, (Sum.elim N N' k).Generator → ZMod 2) k) = 0 := by
    obtain i | k := k
    exacts [(if_neg (by simp [endSign])).trans (ha i), (if_pos (by simp [endSign])).trans (hφ k)]
  rw [h]
  exact value_update_zero ..

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁]
  [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] {N₁ : ι₁ → ModTwoSlice}
  {N₂ : ι₂ → ModTwoSlice} {N₁' : κ₁ → ModTwoSlice} {N₂' : κ₂ → ModTwoSlice} {K : ModTwoSlice}
  (a₁ : ∀ i, (N₁ i).Generator → ZMod 2) (a₂ : ∀ i, (N₂ i).Generator → ZMod 2)
  (φ₁ : ∀ k, (N₁' k).Generator → ZMod 2) (φ₂ : ∀ k, (N₂' k).Generator → ZMod 2)
  (A : EndFunction (Sum.elim (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)))
  (B : EndFunction (Sum.elim (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)))

/-- What is left at the last outgoing end of functions at the other ends. -/
def restLeft (s : K.Generator) : ZMod 2 :=
  ∑ x : ∀ i, (N₁ i).Generator, ∑ y : ∀ k, (N₁' k).Generator, (∏ i, a₁ i (x i)) *
    (∏ k, φ₁ k (y k)) * A (Sum.rec (Sum.rec x isEmptyElim) (Sum.rec y fun _ => s))

/-- What is left at the last incoming end. -/
def restRight (s : K.Generator) : ZMod 2 :=
  ∑ x : ∀ i, (N₂ i).Generator, ∑ y : ∀ k, (N₂' k).Generator, (∏ i, a₂ i (x i)) *
    (∏ k, φ₂ k (y k)) * B (Sum.rec (Sum.rec x fun _ => s) (Sum.rec y isEmptyElim))

theorem value_left (ψ : K.Generator → ZMod 2) :
    value (Sum.rec (Sum.rec a₁ isEmptyElim) (Sum.rec φ₁ fun _ => ψ)) A =
      restLeft a₁ φ₁ A ⬝ᵥ ψ := by
  rw [value, sum_sum_pi, sum_sum_pi]
  simp only [Fintype.sum_unique, sum_sum_pi (α := κ₁), dotProduct, restLeft, sum_mul]
  rw [sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun y _ =>
    Fintype.sum_equiv (Equiv.funUnique Unit K.Generator) _ _ fun u => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type (α₁ := ι₁), Fintype.prod_sum_type (α₁ := κ₁),
    univ_eq_empty (α := Empty), prod_empty, mul_one, univ_unique (α := Unit), prod_singleton]
  have h : (default : ∀ i : Empty, (Sum.elim (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)
    (.inl (.inr i))).Generator) = isEmptyElim := Subsingleton.elim _ _
  rw [h, ← mul_assoc]
  exact mul_right_comm _ _ _

theorem value_right (ψ : K.Generator → ZMod 2) :
    value (Sum.rec (Sum.rec a₂ fun _ => ψ) (Sum.rec φ₂ isEmptyElim)) B =
      ψ ⬝ᵥ restRight a₂ φ₂ B := by
  rw [value, sum_sum_pi, sum_sum_pi, dotProduct_comm]
  simp only [sum_sum_pi (α := κ₂), Fintype.sum_unique, dotProduct, restRight, sum_mul]
  rw [sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun x _ =>
    Fintype.sum_equiv (Equiv.funUnique Unit K.Generator) _ _ fun u => sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type (α₁ := ι₂), Fintype.prod_sum_type (α₁ := κ₂),
    univ_eq_empty (α := Empty), prod_empty, mul_one, univ_unique (α := Unit), prod_singleton]
  have h : (default : ∀ i : Empty, (Sum.elim (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)
    (.inr (.inr i))).Generator) = isEmptyElim := Subsingleton.elim _ _
  rw [h, mul_right_comm _ _ (ψ _), mul_right_comm _ _ (ψ _)]
  rfl

/-- **The value of a composite** is the pairing of what the two parts leave. -/
theorem value_composite : value (N := Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
    (Sum.rec (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂)) (fun x => ∑ s : K.Generator,
      A (Sum.rec (Sum.rec (fun i => x (.inl (.inl i))) isEmptyElim)
          (Sum.rec (fun k => x (.inr (.inl k))) fun _ => s)) *
        B (Sum.rec (Sum.rec (fun i => x (.inl (.inr i))) fun _ => s)
          (Sum.rec (fun k => x (.inr (.inr k))) isEmptyElim))) =
      restLeft a₁ φ₁ A ⬝ᵥ restRight a₂ φ₂ B := by
  rw [value, sum_sum_pi, sum_sum_pi, dotProduct]
  simp only [sum_sum_pi (α := κ₁), restLeft, restRight, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun x₂ _ => ?_
  refine (sum_congr rfl fun x₁ _ => sum_comm).trans ?_
  rw [sum_comm, sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun y₂ _ => ?_
  rw [sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [sum_comm (s := univ (α := K.Generator))]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type (α₁ := ι₁), Fintype.prod_sum_type (α₁ := κ₁)]
  ring

variable {a₁ a₂ φ₁ φ₂ A B}

/-- What is left of cycles and cocycles at the last outgoing end is a cycle. -/
theorem isCycle_restLeft (ha : ∀ i, (N₁ i).IsCycle (a₁ i)) (hφ : ∀ k, (N₁' k).IsCocycle (φ₁ k))
    (hA : boundary (endSign (ι₁ ⊕ Empty) (κ₁ ⊕ Unit)) A = 0) : K.IsCycle (restLeft a₁ φ₁ A) := by
  refine dotProduct_eq_zero _ fun ψ => ?_
  have h1 := value_boundary (ε := endSign (ι₁ ⊕ Empty) (κ₁ ⊕ Unit))
    (Sum.rec (Sum.rec a₁ isEmptyElim) (Sum.rec φ₁ fun _ => ψ)) A
  rw [hA, value_zero, Fintype.sum_eq_single (.inr (.inr ())) fun k hk => ?_] at h1
  · rw [← dotProduct_mulVec, ← value_left, h1]
    congr 1
    funext k
    obtain (i | i) | (k | u) := k
    · exact (update_of_ne (by simp) _ _).symm
    · exact i.elim
    · exact (update_of_ne (by simp) _ _).symm
    · cases u
      rw [update_self]
      exact (if_pos (c := (0 : ℝ) < 1) one_pos).symm
  · refine Eq.trans (congrArg (fun f => value (update _ k f) A) ?_) (value_update_zero _ k A)
    obtain (i | i) | (k | u) := k
    · exact (if_neg (c := (0 : ℝ) < -1) (by norm_num)).trans (ha i)
    · exact i.elim
    · exact (if_pos (c := (0 : ℝ) < 1) one_pos).trans (hφ k)
    · exact absurd rfl hk

/-- What is left of cycles and cocycles at the last incoming end is a cocycle. -/
theorem isCocycle_restRight (ha : ∀ i, (N₂ i).IsCycle (a₂ i)) (hφ : ∀ k, (N₂' k).IsCocycle (φ₂ k))
    (hB : boundary (endSign (ι₂ ⊕ Unit) (κ₂ ⊕ Empty)) B = 0) :
    K.IsCocycle (restRight a₂ φ₂ B) := by
  refine dotProduct_eq_zero _ fun ψ => ?_
  have h1 := value_boundary (ε := endSign (ι₂ ⊕ Unit) (κ₂ ⊕ Empty))
    (Sum.rec (Sum.rec a₂ fun _ => ψ) (Sum.rec φ₂ isEmptyElim)) B
  rw [hB, value_zero, Fintype.sum_eq_single (.inl (.inr ())) fun k hk => ?_] at h1
  · rw [dotProduct_comm, dotProduct_mulVec, ← value_right, h1]
    congr 1
    funext k
    obtain (i | u) | (k | k) := k
    · exact (update_of_ne (by simp) _ _).symm
    · cases u
      rw [update_self]
      exact (if_neg (c := (0 : ℝ) < -1) (by norm_num)).symm
    · exact (update_of_ne (by simp) _ _).symm
    · exact k.elim
  · refine Eq.trans (congrArg (fun f => value (update _ k f) B) ?_) (value_update_zero _ k B)
    obtain (i | u) | (k | k) := k
    · exact (if_neg (c := (0 : ℝ) < -1) (by norm_num)).trans (ha i)
    · exact absurd rfl hk
    · exact (if_pos (c := (0 : ℝ) < 1) one_pos).trans (hφ k)
    · exact k.elim

end EndFunction

end ModTwoSlice

end FurtherProofs.Orbifold
