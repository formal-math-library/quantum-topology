/-
The differential of the block states on monomial generators, away from the two corners.
-/
import Canon.Lemmas.Grid.Torsion.BlockSumComplex
import Canon.Lemmas.GridConcordance.Kunneth.MonomialHat

/-!
# The differential of the block states away from the corners

Let the `O`s of a diagram `H` of size `o + 1 + k` be those of two parts, one on the first `o + 1`
lines with an `O` in its top right square, the other on the last `k` lines with an `O` in its top
right square; the `X`s are arbitrary, the differential does not see them.  On the block states the
count of the rectangles that avoid the `O`s of the two corners is the sum of the counts of the two
parts.  The count of the second part is the same for every first part, so it may be read on the
same part placed at the left edge, where `o = 0`.

## Main definitions

* `GridConcordance.glueGen`: a generator of each part as a generator of the whole.
* `GridConcordance.innerCount`: the count of the second part.

## Main results

* `GridConcordance.avoidOp_glueGen`: the differential of the block states.
* `GridConcordance.avoidOp_glueGen_edge`: the same at the left edge.
* `GridConcordance.avoidOp_apply_of_free`: away from the avoided variables the coefficients are
  those of the count of all rectangles.
-/

open Fin Grid Grid.Diagram MonomialGenerators

namespace GridConcordance

variable {n o k : ℕ}

/-- The exponent of the variables of the marks inside the rectangle from `x` with sides on the
columns `a` and `b`. -/
def rectExp (σ x : Equiv.Perm (Fin n)) (a b : Fin n) : Fin n → ℕ :=
  fun i => if InArc a b i ∧ InArc (x a) (x b) (σ i) then 1 else 0

/-- The differential on a generator, as a sum over pairs of columns. -/
theorem avoidOp_single_eq_sum (G : Diagram n) (Z : Finset (Fin n)) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    avoidOp G Z (Finsupp.single (x, m) 1) = ∑ a, ∑ b,
      if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          (∀ i ∈ Z, ¬ (InArc a b i ∧ InArc (x a) (x b) (G.O i))) then
        Finsupp.single (x * Equiv.swap a b, m + rectExp G.O x a b) (1 : ZMod 2) else 0 := by
  classical
  rw [avoidOp_single, ← Finset.sum_filter, Finset.filter_filter]
  refine EmptyRectB.sum_filter_src x _ _ _ _ (fun a b hab h => ?_) (fun a b hab h => ?_)
  · refine forall₂_congr fun i _ => ?_
    rw [EmptyRectB.chain_ofCols]
    split_ifs with h' <;> simp [h']
  · rw [(EmptyRectB.ofCols x a b hab h).tgt_eq]
    refine congrArg (fun e => Finsupp.single (x * Equiv.swap a b, m + e) (1 : ZMod 2))
      (funext fun i => ?_)
    simp only [chainExponent, EmptyRectB.chain_ofCols, rectExp]
    split_ifs <;> simp

/-- **Away from the avoided variables** the coefficients are those of the count of all
rectangles. -/
theorem avoidOp_apply_of_free (G : Diagram n) (Z : Finset (Fin n)) (z : Gens n)
    {q : Equiv.Perm (Fin n) × (Fin n → ℕ)} (hq : ∀ i ∈ Z, q.2 i = 0) :
    avoidOp G Z z q = G.rectOp (ZMod 2) (fun _ => 1) ∅ z q := by
  classical
  suffices key : ∀ x m, avoidOp G Z (Finsupp.single (x, m) 1) q =
      G.rectOp (ZMod 2) (fun _ => 1) ∅ (Finsupp.single (x, m) 1) q by
    refine LinearMap.congr_fun (f := Finsupp.lapply q ∘ₗ avoidOp G Z)
      (g := Finsupp.lapply q ∘ₗ G.rectOp (ZMod 2) (fun _ => 1) ∅) ?_ z
    exact Finsupp.lhom_ext' fun p => LinearMap.ext_ring (key p.1 p.2)
  intro x m
  rw [avoidOp_single, rectOp_empty_single, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · simp
  · rw [Finsupp.zero_apply, eq_comm]
    by_contra hne
    push Not at h
    obtain ⟨i, hi, hri⟩ := h
    refine hri ?_
    have hc := G.coe_chainExponent_chain r.rect i
    have hqi := hq i hi
    rw [Finsupp.single_apply] at hne
    obtain ⟨heq, -⟩ := ite_ne_right_iff.1 hne
    rw [← heq] at hqi
    simp only [Pi.add_apply] at hqi
    omega

/-- A generator of each part as a generator of the whole. -/
def glueGen (u : Equiv.Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ))
    (v : Equiv.Perm (Fin k) × (Fin k → ℕ)) :
    Equiv.Perm (Fin (o + 1 + k)) × (Fin (o + 1 + k) → ℕ) :=
  (blockPerm u.1 v.1, Fin.append u.2 v.2)

/-- The gluing determines both generators. -/
theorem glueGen_inj {u u' : Equiv.Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ)}
    {v v' : Equiv.Perm (Fin k) × (Fin k → ℕ)} :
    glueGen u v = glueGen u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨h1, h2⟩ := blockPerm_inj.1 (congrArg Prod.fst h)
  have h3 := congrArg Prod.snd h
  exact ⟨Prod.ext h1 (funext fun i => by simpa [glueGen] using congrFun h3 (castAdd k i)),
    Prod.ext h2 (funext fun j => by simpa [glueGen] using congrFun h3 (natAdd (o + 1) j))⟩

/-- The count of the second part: its rectangles that contain neither the corner at the lower
left nor the `O` of the line `l`, the variables being those of `q`. -/
noncomputable def innerCount (q : Equiv.Perm (Fin k)) (l : Fin k)
    (v : Equiv.Perm (Fin k) × (Fin k → ℕ)) : (Equiv.Perm (Fin k) × (Fin k → ℕ)) →₀ ZMod 2 :=
  ∑ a, ∑ b,
    if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (v.1 a) (v.1 b) (v.1 i)) ∧
        ¬ (b < a ∧ v.1 b < v.1 a) ∧ ¬ (InArc a b l ∧ InArc (v.1 a) (v.1 b) (q l)) then
      Finsupp.single (v.1 * Equiv.swap a b, v.2 + rectExp q v.1 a b) (1 : ZMod 2) else 0

section Parts

variable {p x : Equiv.Perm (Fin (o + 1))} {q y : Equiv.Perm (Fin k)} {l : Fin k}
  {m₁ : Fin (o + 1) → ℕ} {m₂ : Fin k → ℕ}

/-- A rectangle that joins the two parts of a block state contains one of the two corners. -/
theorem inArc_castAdd_natAdd_corner (hp : p (last o) = last o) (hl : blockTop o k = natAdd (o + 1) l)
    (hq : q l = l) (a : Fin (o + 1)) (b : Fin k) :
    (InArc (castAdd k a) (natAdd (o + 1) b) (castAdd k (last o)) ∧
      InArc (blockPerm x y (castAdd k a)) (blockPerm x y (natAdd (o + 1) b))
        (blockPerm p q (castAdd k (last o)))) ∧
    (InArc (natAdd (o + 1) b) (castAdd k a) (blockTop o k) ∧
      InArc (blockPerm x y (natAdd (o + 1) b)) (blockPerm x y (castAdd k a))
        (blockPerm p q (blockTop o k))) := by
  have hlk : (l : ℕ) + 1 = k := by
    have h := congrArg Fin.val hl
    simp only [val_blockTop, val_natAdd] at h
    omega
  rw [hl]
  simp only [blockPerm_castAdd, blockPerm_natAdd, hp, hq, InArc, Fin.lt_def, Fin.le_def,
    val_castAdd, val_natAdd, val_last]
  omega

/-- A rectangle among the first lines. -/
theorem ite_single_castAdd_eq (hp : p (last o) = last o) (hl : blockTop o k = natAdd (o + 1) l)
    (hq : q l = l) (a b : Fin (o + 1)) :
    (if castAdd k a ≠ castAdd k b ∧ (∀ i, InOpenArc (castAdd k a) (castAdd k b) i →
        ¬ InOpenArc (blockPerm x y (castAdd k a)) (blockPerm x y (castAdd k b))
          (blockPerm x y i)) ∧
        (∀ i ∈ ({castAdd k (last o), blockTop o k} : Finset _),
          ¬ (InArc (castAdd k a) (castAdd k b) i ∧
            InArc (blockPerm x y (castAdd k a)) (blockPerm x y (castAdd k b))
              (blockPerm p q i))) then
      Finsupp.single (blockPerm x y * Equiv.swap (castAdd k a) (castAdd k b),
        Fin.append m₁ m₂ + rectExp (blockPerm p q) (blockPerm x y) (castAdd k a) (castAdd k b))
        (1 : ZMod 2) else 0) =
    if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        (∀ i ∈ ({last o} : Finset _), ¬ (InArc a b i ∧ InArc (x a) (x b) (p i))) then
      Finsupp.single (glueGen (x * Equiv.swap a b, m₁ + rectExp p x a b) (y, m₂)) (1 : ZMod 2)
    else 0 := by
  rw [hl]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, forall_fin_add (m := o + 1) (n := k), blockPerm_castAdd, blockPerm_natAdd,
    inArc_castAdd_iff, inArc_castAdd_natAdd_iff, inOpenArc_castAdd_iff,
    inOpenArc_castAdd_natAdd_iff, hp, hq, inArc_last_iff, ne_eq, (castAdd_injective _ _).eq_iff,
    blockPerm_mul_swap_castAdd, and_self]
  refine if_ctx_congr ?_ (fun h => ?_) fun _ => rfl
  · exact ⟨fun ⟨h1, ⟨h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, fun _ h h' => h3 ⟨h, h'⟩⟩, h3⟩⟩
  · refine congrArg (fun e => Finsupp.single (_, e) (1 : ZMod 2)) (funext fun i => ?_)
    have hc : ¬ (b < a ∧ x b < x a) := h.2.2
    induction i using Fin.addCases with
    | left i => simp [rectExp, inArc_castAdd_iff]
    | right j => simp [rectExp, inArc_castAdd_natAdd_iff, hc]

/-- A rectangle among the last lines sees the first part as one corner at the lower left. -/
theorem ite_single_natAdd_eq (hl : blockTop o k = natAdd (o + 1) l) (hp : p (last o) = last o)
    (a b : Fin k) :
    (if natAdd (o + 1) a ≠ natAdd (o + 1) b ∧
        (∀ i, InOpenArc (natAdd (o + 1) a) (natAdd (o + 1) b) i →
          ¬ InOpenArc (blockPerm x y (natAdd (o + 1) a)) (blockPerm x y (natAdd (o + 1) b))
            (blockPerm x y i)) ∧
        (∀ i ∈ ({castAdd k (last o), blockTop o k} : Finset _),
          ¬ (InArc (natAdd (o + 1) a) (natAdd (o + 1) b) i ∧
            InArc (blockPerm x y (natAdd (o + 1) a)) (blockPerm x y (natAdd (o + 1) b))
              (blockPerm p q i))) then
      Finsupp.single (blockPerm x y * Equiv.swap (natAdd (o + 1) a) (natAdd (o + 1) b),
        Fin.append m₁ m₂ +
          rectExp (blockPerm p q) (blockPerm x y) (natAdd (o + 1) a) (natAdd (o + 1) b))
        (1 : ZMod 2) else 0) =
    if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
        ¬ (b < a ∧ y b < y a) ∧ ¬ (InArc a b l ∧ InArc (y a) (y b) (q l)) then
      Finsupp.single (glueGen (x, m₁) (y * Equiv.swap a b, m₂ + rectExp q y a b)) (1 : ZMod 2)
    else 0 := by
  rw [hl]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, forall_fin_add (m := o + 1) (n := k), blockPerm_castAdd, blockPerm_natAdd,
    inArc_natAdd_iff, inArc_natAdd_castAdd_iff, inOpenArc_natAdd_iff,
    inOpenArc_natAdd_castAdd_iff, hp, ne_eq, (natAdd_injective _ _).eq_iff,
    blockPerm_mul_swap_natAdd]
  refine if_ctx_congr ?_ (fun h => ?_) fun _ => rfl
  · exact ⟨fun ⟨h1, ⟨_, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨fun _ h h' => h3 ⟨h, h'⟩, h2⟩, h3, h4⟩⟩
  · refine congrArg (fun e => Finsupp.single (_, e) (1 : ZMod 2)) (funext fun i => ?_)
    have hc : ¬ (b < a ∧ y b < y a) := h.2.2.1
    induction i using Fin.addCases with
    | left i => simp [rectExp, inArc_natAdd_castAdd_iff, hc]
    | right j => simp [rectExp, inArc_natAdd_iff]

end Parts

/-- The differential of a block state away from the corners, the first part given by the
positions of its `O`s only. -/
theorem avoidOp_glueGen_eq_sum {H : Diagram (o + 1 + k)} {p : Equiv.Perm (Fin (o + 1))}
    {q : Equiv.Perm (Fin k)} {l : Fin k} (hO : H.O = blockPerm p q) (hp : p (last o) = last o)
    (hl : blockTop o k = natAdd (o + 1) l) (hq : q l = l)
    (u : Equiv.Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ)) (v : Equiv.Perm (Fin k) × (Fin k → ℕ)) :
    avoidOp H {castAdd k (last o), blockTop o k} (Finsupp.single (glueGen u v) 1) =
      (∑ a, ∑ b,
        if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (u.1 a) (u.1 b) (u.1 i)) ∧
            (∀ i ∈ ({last o} : Finset _), ¬ (InArc a b i ∧ InArc (u.1 a) (u.1 b) (p i))) then
          Finsupp.single (glueGen (u.1 * Equiv.swap a b, u.2 + rectExp p u.1 a b) v) (1 : ZMod 2)
        else 0) +
        Finsupp.mapDomain (fun w => glueGen u w) (innerCount q l v) := by
  classical
  obtain ⟨x, m₁⟩ := u
  obtain ⟨y, m₂⟩ := v
  rw [show glueGen (x, m₁) (y, m₂) = (blockPerm x y, Fin.append m₁ m₂) from rfl,
    avoidOp_single_eq_sum, hO, innerCount]
  simp only [Finsupp.mapDomain_finsetSum, apply_ite, Finsupp.mapDomain_zero,
    Finsupp.mapDomain_single]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add (a := o + 1) (b := k), Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero (f := fun a => ∑ b : Fin k, ite (castAdd k a ≠ natAdd (o + 1) b ∧ _) _ _)
      fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h =>
        h.2.2 _ (Finset.mem_insert_self _ _) (inArc_castAdd_natAdd_corner hp hl hq a b).1,
    Finset.sum_eq_zero (f := fun b => ∑ a : Fin (o + 1),
        ite (natAdd (o + 1) b ≠ castAdd k a ∧ _) _ _)
      fun b _ => Finset.sum_eq_zero fun a _ => if_neg fun h =>
        h.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (inArc_castAdd_natAdd_corner hp hl hq a b).2,
    add_zero, zero_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ite_single_castAdd_eq hp hl hq a b)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ite_single_natAdd_eq hl hp a b)

/-- **The differential of the block states away from the corners** is the sum of the
differential of the first diagram away from its corner and the count of the second part. -/
theorem avoidOp_glueGen {H : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)}
    {q : Equiv.Perm (Fin k)} {l : Fin k} (hO : H.O = blockPerm G₁.O q)
    (h₁ : G₁.O (last o) = last o) (hl : blockTop o k = natAdd (o + 1) l) (hq : q l = l)
    (u : Equiv.Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ)) (v : Equiv.Perm (Fin k) × (Fin k → ℕ)) :
    avoidOp H {castAdd k (last o), blockTop o k} (Finsupp.single (glueGen u v) 1) =
      Finsupp.mapDomain (fun w => glueGen w v) (avoidOp G₁ {last o} (Finsupp.single u 1)) +
        Finsupp.mapDomain (fun w => glueGen u w) (innerCount q l v) := by
  rw [avoidOp_glueGen_eq_sum hO h₁ hl hq, ← Prod.mk.eta (p := u), avoidOp_single_eq_sum]
  simp only [Finsupp.mapDomain_finsetSum, apply_ite, Finsupp.mapDomain_zero,
    Finsupp.mapDomain_single]

/-- **At the left edge** the first part is one corner, and only the count of the second part is
left. -/
theorem avoidOp_glueGen_edge {D : Diagram (0 + 1 + k)} {q : Equiv.Perm (Fin k)} {l : Fin k}
    (hO : D.O = blockPerm 1 q) (hl : blockTop 0 k = natAdd (0 + 1) l) (hq : q l = l)
    (u : Equiv.Perm (Fin (0 + 1)) × (Fin (0 + 1) → ℕ)) (v : Equiv.Perm (Fin k) × (Fin k → ℕ)) :
    avoidOp D {castAdd k (last 0), blockTop 0 k} (Finsupp.single (glueGen u v) 1) =
      Finsupp.mapDomain (fun w => glueGen u w) (innerCount q l v) := by
  rw [avoidOp_glueGen_eq_sum hO rfl hl hq, Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero
    fun b _ => if_neg fun h => h.1 (Subsingleton.elim (α := Fin 1) a b)]
  exact zero_add _

end GridConcordance
