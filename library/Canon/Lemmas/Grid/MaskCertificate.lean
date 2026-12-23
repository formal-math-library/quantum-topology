/-
Certificates, made of tables of natural numbers read as bit masks, for the grid τ-invariant
through `Ĉ(G)`.
-/
import Canon.Lemmas.Grid.ConstantTerms
import Canon.Lemmas.Grid.RectSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bit-mask certificates for the grid `τ`-invariant through `Ĉ(G)`

The reduction of `Canon/Lemmas/Grid/ConstantTerms.lean` leaves statements about the vector space
`C̃(G)` over the field with two elements on the grid states.  Here a combination of grid states
is written as a natural number, its bit of index `Grid.permRank x` being the coefficient of the
state `x` (`Grid.maskVec`), and a linear map as the list of the numbers of the images of the
states (`Grid.tableOp`).  Sums become bitwise exclusive ors, so that identities between such
maps are decidable statements about natural numbers that the kernel evaluates.

* `Grid.Diagram.rectCount_single_eq_maskVec`: the maps counting rectangles, on a state;
* `Grid.Diagram.not_hasHatCycle_of_tables`: every chain of the level `k` of the Alexander
  filtration that is a cycle modulo `U_i` is a boundary modulo `U_i` (every cycle of `F̂(G, k)`
  is a boundary of `Ĉ(G)`), from tables `Th`, `Tπ`, `TL j`, `TK` such that, with `D` the map
  counting the rectangles without `O` and `Φ j` the one counting the rectangles with the `O` of
  column `j` only, `1 = D h + h D + π`, `π D = 0` and `π = ∑ L j π Φ j + K D` on the states of
  Alexander grading at most `k`;
* `Grid.Diagram.hasHatCycle_of_tables`: some chain of the level `k` is a cycle and not a
  boundary modulo `U_i`, from a list of states of Alexander grading at most `k` whose sum is
  killed by the maps counting the rectangles without the `O` of column `i` and not by `π`.
-/

namespace Grid

/-- The rank of a permutation of `Fin n` in the lexicographic order of the lists of its values:
the sum over `i` of the number of `j > i` with `x j < x i`, times `(n - 1 - i)!`. -/
def permRank {n : ℕ} (x : Equiv.Perm (Fin n)) : ℕ :=
  ((List.finRange n).map fun i =>
    ((List.finRange n).filter fun j => i < j ∧ x j < x i).length * (n - 1 - i.val).factorial).sum

/-- The bitwise exclusive or of the numbers `g a`, for `a` in a list. -/
def xorSum {α : Type*} (l : List α) (g : α → ℕ) : ℕ :=
  l.foldr (fun a acc => g a ^^^ acc) 0

/-- The image of the combination of states with mask `m` under the linear map with table `T`:
the exclusive or of the entries of `T` at the indices of the bits of `m` below `N`. -/
def applyTable (N : ℕ) (T : List ℕ) (m : ℕ) : ℕ :=
  xorSum (List.range N) fun r => if m.testBit r then T.getD r 0 else 0

section MaskVec

variable {S : Type*} [Fintype S] (rk : S → ℕ)

/-- The combination, over the field with two elements, of the elements `s` of a finite type
whose bit of index `rk s` in the number `m` is set. -/
noncomputable def maskVec (m : ℕ) : S →₀ ZMod 2 :=
  Finsupp.equivFunOnFinite.symm fun s => if m.testBit (rk s) then 1 else 0

/-- The coefficients of `Grid.maskVec`. -/
theorem maskVec_apply (m : ℕ) (s : S) : maskVec rk m s = if m.testBit (rk s) then 1 else 0 :=
  rfl

/-- The mask `0` is the zero combination. -/
theorem maskVec_zero : maskVec rk 0 = 0 := by
  ext s
  rw [maskVec_apply, Nat.zero_testBit]
  rfl

/-- The exclusive or of two masks is the sum of the two combinations. -/
theorem maskVec_xor (a b : ℕ) : maskVec rk (a ^^^ b) = maskVec rk a + maskVec rk b := by
  ext s
  rw [Finsupp.add_apply, maskVec_apply, maskVec_apply, maskVec_apply, Nat.testBit_xor]
  cases a.testBit (rk s) <;> cases b.testBit (rk s) <;> decide

/-- The combination of a mask chosen by a condition. -/
theorem maskVec_ite (c : Prop) [Decidable c] (a : ℕ) :
    maskVec rk (if c then a else 0) = if c then maskVec rk a else 0 := by
  split_ifs
  · rfl
  · exact maskVec_zero rk

/-- The combination of an exclusive or over a list is the sum of the combinations. -/
theorem maskVec_xorSum {α : Type*} (l : List α) (g : α → ℕ) :
    maskVec rk (xorSum l g) = (l.map fun a => maskVec rk (g a)).sum := by
  induction l with
  | nil => exact maskVec_zero rk
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact maskVec_xor rk _ _

/-- For an injective numbering, the mask `2 ^ rk s` is the element `s`. -/
theorem maskVec_two_pow (hinj : Function.Injective rk) (s : S) :
    maskVec rk (2 ^ rk s) = Finsupp.single s 1 := by
  classical
  ext t
  rw [maskVec_apply, Nat.testBit_two_pow, Finsupp.single_apply]
  by_cases h : s = t
  · subst h
    simp
  · have h' : rk s ≠ rk t := fun e => h (hinj e)
    simp [h, h']

/-- The linear map, over the field with two elements, that sends the element `s` to the
combination with mask the entry of index `rk s` of the list `T`. -/
noncomputable def tableOp (T : List ℕ) : (S →₀ ZMod 2) →ₗ[ZMod 2] (S →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun s => maskVec rk (T.getD (rk s) 0)

/-- `Grid.tableOp` on an element. -/
theorem tableOp_single (T : List ℕ) (s : S) :
    tableOp rk T (Finsupp.single s 1) = maskVec rk (T.getD (rk s) 0) := by
  rw [tableOp, Finsupp.linearCombination_single, one_smul]

/-- For a numbering that is a bijection onto the numbers below `N`, the image under
`Grid.tableOp` of the combination with mask `m` has mask `Grid.applyTable N T m`. -/
theorem tableOp_maskVec (hinj : Function.Injective rk) {N : ℕ} (hN : ∀ s, rk s < N)
    (hcard : Fintype.card S = N) (T : List ℕ) (m : ℕ) :
    tableOp rk T (maskVec rk m) = maskVec rk (applyTable N T m) := by
  classical
  have himg : Finset.univ.image rk = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (hN s)
    · rw [Finset.card_range, Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  have h1 : tableOp rk T (maskVec rk m) =
      ∑ s : S, if m.testBit (rk s) then maskVec rk (T.getD (rk s) 0) else 0 := by
    conv_lhs => rw [← Finsupp.univ_sum_single (maskVec rk m), map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [maskVec_apply]
    split_ifs
    · exact tableOp_single rk T s
    · rw [Finsupp.single_zero, map_zero]
  have h2 : maskVec rk (applyTable N T m) =
      ∑ r ∈ Finset.range N, if m.testBit r then maskVec rk (T.getD r 0) else 0 := by
    unfold applyTable
    rw [maskVec_xorSum, ← List.toFinset_range, List.sum_toFinset _ (List.nodup_range (n := N))]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    exact maskVec_ite rk _ _
  rw [h1, h2, ← himg, Finset.sum_image fun a _ b _ h => hinj h]

end MaskVec

/-- Two linear maps on the combinations of the elements of `S` that agree on the elements
agree. -/
theorem linearMap_ext_single {S V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f g : (S →₀ ZMod 2) →ₗ[ZMod 2] V} (h : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  exact h s

/-- **Boundaries from a splitting.**  Let `D`, `h`, `π`, `K` and families `Φ j`, `L j` be
endomorphisms of a module with `1 = D h + h D + π` and `π D = 0`, and let `S` be a submodule on
which `π = ∑ j ∈ J, L j π Φ j + K D`.  Then an element `v` of `S` with `D v = 0` whose images
`Φ j v`, `j ∈ J`, are in the range of `D` is in the range of `D`. -/
theorem mem_range_of_splitting {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (J : Finset ι) (D h π K : V →ₗ[R] V) (Φ L : ι → V →ₗ[R] V) (S : Submodule R V)
    (H1 : ∀ v, v = D (h v) + h (D v) + π v) (H2 : ∀ v, π (D v) = 0)
    (H3 : ∀ v ∈ S, π v = ∑ j ∈ J, L j (π (Φ j v)) + K (D v))
    {v : V} (hv : v ∈ S) (hD : D v = 0) (hΦ : ∀ j ∈ J, Φ j v ∈ LinearMap.range D) :
    v ∈ LinearMap.range D := by
  have hπ : π v = 0 := by
    rw [H3 v hv, hD, map_zero, add_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨w, hw⟩ := hΦ j hj
    rw [← hw, H2, map_zero]
  refine ⟨h v, ?_⟩
  have := H1 v
  rw [hD, map_zero, hπ, add_zero, add_zero] at this
  exact this.symm

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- `G.RectCond s x a b`: the columns `a`, `b` bound an empty rectangle leaving the grid state
`x` whose `O`s are exactly those of the columns in `s`. -/
def RectCond (s : Finset (Fin n)) (x : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
    ∀ j, (InArc a b j ∧ InArc (x a) (x b) (G.O j)) ↔ j ∈ s

/-- The condition `G.RectCond s x a b` is decidable. -/
instance (s : Finset (Fin n)) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    Decidable (G.RectCond s x a b) := by
  unfold RectCond
  infer_instance

/-- The mask of the sum of the states where the empty rectangles from `x` whose `O`s are those
of the columns in `s` end. -/
def rectMask (s : Finset (Fin n)) (x : Equiv.Perm (Fin n)) : ℕ :=
  xorSum (List.finRange n) fun a => xorSum (List.finRange n) fun b =>
    if G.RectCond s x a b then 2 ^ permRank (x * Equiv.swap a b) else 0

/-- **The maps counting rectangles, on a state.**  When the rank of the permutations of `Fin n`
is injective, the image of the state `x` under the map counting the empty rectangles whose `O`s
are those of `s` is the combination with mask `G.rectMask s x`. -/
theorem rectCount_single_eq_maskVec
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ)) (s : Finset (Fin n))
    (x : Equiv.Perm (Fin n)) :
    G.rectCount s (Finsupp.single x 1) = maskVec permRank (G.rectMask s x) := by
  have h1 : G.rectCount s (Finsupp.single x 1) =
      ∑ a, ∑ b, if G.RectCond s x a b then
        (Finsupp.single (x * Equiv.swap a b) 1 : Equiv.Perm (Fin n) →₀ ZMod 2) else 0 := by
    rw [rectCount_single, ← Finset.sum_filter, Finset.filter_filter]
    refine EmptyRectB.sum_filter_src x (fun r => G.rectContent r.rect = s) _
      (fun a b => ∀ j, (InArc a b j ∧ InArc (x a) (x b) (G.O j)) ↔ j ∈ s) _ ?_ ?_
    · intro a b hab h
      rw [Finset.ext_iff]
      refine forall_congr' fun j => ?_
      rw [rectContent, Finset.mem_filter, EmptyRectB.chain_ofCols]
      simp
    · intro a b hab h
      rfl
  rw [h1, rectMask, maskVec_xorSum, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [maskVec_xorSum, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  rw [maskVec_ite, maskVec_two_pow _ hinj]

/-- **The lower bound from tables.**  Let `G` be a grid diagram all of whose columns lie on the
component of the column `i`.  Let `TD` and `TΦ j`, `j ≠ i`, be the tables of the map `D`
counting the empty rectangles without `O` and of the maps `Φ j` counting the empty rectangles
with the `O` of the column `j` only, and let `Th`, `Tπ`, `TK`, `TL j` be tables of maps with
`1 = D h + h D + π`, `π D = 0`, and `π = ∑ j ≠ i, L j π Φ j + K D` on the states whose bit in
`low` is set, among them all the states of Alexander grading at most `k`.  Then every chain of
the level `k` of the Alexander filtration that is a cycle modulo `U_i` is a boundary modulo
`U_i`. -/
theorem not_hasHatCycle_of_tables (i : Fin n) (k : ℤ) (N : ℕ)
    (TD Th Tπ TK : List ℕ) (TΦ TL : Fin n → List ℕ) (low : ℕ)
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ))
    (hN : ∀ x : Equiv.Perm (Fin n), permRank x < N)
    (hcard : Fintype.card (Equiv.Perm (Fin n)) = N)
    (hG : ∀ j, G.comp j = G.comp i)
    (hD : ∀ x, G.rectMask ∅ x = TD.getD (permRank x) 0)
    (hΦ : ∀ j, j ≠ i → ∀ x, G.rectMask {j} x = (TΦ j).getD (permRank x) 0)
    (hlow : ∀ x, (∀ comp, G.alexander x comp ≤ (k : ℚ)) → low.testBit (permRank x) = true)
    (H1 : ∀ r < N, 2 ^ r =
      applyTable N TD (Th.getD r 0) ^^^ applyTable N Th (TD.getD r 0) ^^^ Tπ.getD r 0)
    (H2 : ∀ r < N, applyTable N Tπ (TD.getD r 0) = 0)
    (H3 : ∀ r < N, low.testBit r = true → Tπ.getD r 0 =
      xorSum ((List.finRange n).filter fun j => j ≠ i)
          (fun j => applyTable N (TL j) (applyTable N Tπ ((TΦ j).getD r 0))) ^^^
        applyTable N TK (TD.getD r 0)) :
    ¬ G.HasHatCycle i k := by
  classical
  have hDop : G.rectCount ∅ = tableOp permRank TD := linearMap_ext_single fun x => by
    rw [G.rectCount_single_eq_maskVec hinj, hD, tableOp_single]
  have hΦop : ∀ j, j ≠ i → G.rectCount {j} = tableOp permRank (TΦ j) := fun j hj =>
    linearMap_ext_single fun x => by
      rw [G.rectCount_single_eq_maskVec hinj, hΦ j hj, tableOp_single]
  have hmv := fun (T : List ℕ) (m : ℕ) => tableOp_maskVec permRank hinj hN hcard T m
  refine G.not_hasHatCycle_of_rectCount i hG k fun v hv h0 h1 => ?_
  refine mem_range_of_splitting (Finset.univ.erase i) (G.rectCount ∅) (tableOp permRank Th)
    (tableOp permRank Tπ) (tableOp permRank TK) (fun j => G.rectCount {j})
    (fun j => tableOp permRank (TL j))
    (Finsupp.supported (ZMod 2) (ZMod 2) {x | ∀ comp, G.alexander x comp ≤ (k : ℚ)})
    ?_ ?_ ?_ hv h0 (fun j hj => h1 j (Finset.ne_of_mem_erase hj))
  · intro v
    have h : (LinearMap.id : (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] _) =
        G.rectCount ∅ ∘ₗ tableOp permRank Th + tableOp permRank Th ∘ₗ G.rectCount ∅ +
          tableOp permRank Tπ := linearMap_ext_single fun x => by
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply]
      rw [hDop, tableOp_single, tableOp_single, tableOp_single, hmv, hmv, ← maskVec_xor,
        ← maskVec_xor, ← H1 _ (hN x), maskVec_two_pow _ hinj]
    exact LinearMap.congr_fun h v
  · intro v
    have h : tableOp permRank Tπ ∘ₗ G.rectCount ∅ = 0 := linearMap_ext_single fun x => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hDop, tableOp_single, hmv, H2 _ (hN x), maskVec_zero]
    exact LinearMap.congr_fun h v
  · intro v hv
    have key : ∀ x : Equiv.Perm (Fin n), (∀ comp, G.alexander x comp ≤ (k : ℚ)) →
        tableOp permRank Tπ (Finsupp.single x 1) =
          ∑ j ∈ Finset.univ.erase i, tableOp permRank (TL j)
            (tableOp permRank Tπ (G.rectCount {j} (Finsupp.single x 1))) +
          tableOp permRank TK (G.rectCount ∅ (Finsupp.single x 1)) := by
      intro x hx
      have hsum : ∑ j ∈ Finset.univ.erase i, tableOp permRank (TL j)
          (tableOp permRank Tπ (G.rectCount {j} (Finsupp.single x 1))) =
          maskVec permRank (xorSum ((List.finRange n).filter fun j => j ≠ i) fun j =>
            applyTable N (TL j) (applyTable N Tπ ((TΦ j).getD (permRank x) 0))) := by
        have hset : ((List.finRange n).filter fun j => j ≠ i).toFinset = Finset.univ.erase i := by
          ext j
          simp
        rw [maskVec_xorSum, ← List.sum_toFinset _ ((List.nodup_finRange n).filter _), hset]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hΦop j (Finset.ne_of_mem_erase hj), tableOp_single, hmv, hmv]
      rw [hsum, tableOp_single, hDop, tableOp_single, hmv, ← maskVec_xor,
        ← H3 _ (hN x) (hlow x hx)]
    have hlin : tableOp permRank Tπ v =
        (∑ j ∈ Finset.univ.erase i, tableOp permRank (TL j) ∘ₗ tableOp permRank Tπ ∘ₗ
          G.rectCount {j} + tableOp permRank TK ∘ₗ G.rectCount ∅) v := by
      rw [Finsupp.supported_eq_span_single] at hv
      refine LinearMap.eqOn_span ?_ hv
      rintro _ ⟨x, hx, rfl⟩
      rw [key x hx]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [hlin]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]

/-- **The upper bound from tables.**  Let `TD` be the table of the map `D` counting the empty
rectangles without `O` and `Tπ` a table of a map `π` with `π D = 0`.  Let `cyc` be a list of grid
states of Alexander grading at most `k` whose sum is killed by every map counting the empty
rectangles whose `O`s are those of a set of columns without `i`, and whose image under `π` has
a non-zero coefficient at some state `y₀`.  Then some chain of the level `k` of the Alexander
filtration is a cycle and not a boundary modulo `U_i`. -/
theorem hasHatCycle_of_tables (i : Fin n) (k : ℤ) (N : ℕ) (TD Tπ : List ℕ)
    (cyc : List (Equiv.Perm (Fin n))) (y₀ : Equiv.Perm (Fin n))
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ))
    (hN : ∀ x : Equiv.Perm (Fin n), permRank x < N)
    (hcard : Fintype.card (Equiv.Perm (Fin n)) = N)
    (hD : ∀ x, G.rectMask ∅ x = TD.getD (permRank x) 0)
    (H2 : ∀ r < N, applyTable N Tπ (TD.getD r 0) = 0)
    (hcycA : ∀ x ∈ cyc, ∀ comp, G.alexander x comp ≤ (k : ℚ))
    (hcyc : ∀ s : Finset (Fin n), i ∉ s → xorSum cyc (fun x => G.rectMask s x) = 0)
    (hnb : (xorSum cyc fun x => Tπ.getD (permRank x) 0).testBit (permRank y₀) = true) :
    G.HasHatCycle i k := by
  have hDop : G.rectCount ∅ = tableOp permRank TD := linearMap_ext_single fun x => by
    rw [G.rectCount_single_eq_maskVec hinj, hD, tableOp_single]
  have hπD : ∀ w, tableOp permRank Tπ (G.rectCount ∅ w) = 0 := by
    intro w
    have h : tableOp permRank Tπ ∘ₗ G.rectCount ∅ = 0 := linearMap_ext_single fun x => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hDop, tableOp_single, tableOp_maskVec permRank hinj hN hcard, H2 _ (hN x),
        maskVec_zero]
    exact LinearMap.congr_fun h w
  refine G.hasHatCycle_of_rectCount i k
    ((cyc.map fun x => (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ ZMod 2)).sum) ?_ ?_ ?_
  · refine list_sum_mem fun c hc => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    exact Finsupp.single_mem_supported _ _ (hcycA x hx)
  · intro s hs
    rw [map_list_sum, List.map_map]
    have h : cyc.map (G.rectCount s ∘ fun x => (Finsupp.single x 1 :
        Equiv.Perm (Fin n) →₀ ZMod 2)) =
        cyc.map fun x => maskVec permRank (G.rectMask s x) :=
      List.map_congr_left fun x _ => G.rectCount_single_eq_maskVec hinj s x
    rw [h, ← maskVec_xorSum, hcyc s hs, maskVec_zero]
  · rintro ⟨w, hw⟩
    have h1 := hπD w
    rw [hw, map_list_sum, List.map_map] at h1
    have h : cyc.map (tableOp permRank Tπ ∘ fun x => (Finsupp.single x 1 :
        Equiv.Perm (Fin n) →₀ ZMod 2)) =
        cyc.map fun x => maskVec permRank (Tπ.getD (permRank x) 0) :=
      List.map_congr_left fun x _ => tableOp_single _ _ _
    rw [h, ← maskVec_xorSum] at h1
    have h2 := DFunLike.congr_fun h1 y₀
    rw [maskVec_apply, hnb, if_pos rfl, Finsupp.zero_apply] at h2
    exact one_ne_zero h2

end Diagram

/-- There are six permutations of `Fin 3`. -/
theorem card_perm_fin_three : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The rank of a permutation of `Fin 3` is less than `6`. -/
theorem permRank_lt_three (x : Equiv.Perm (Fin 3)) : permRank x < 6 := by
  revert x
  decide +kernel

/-- The rank of the permutations of `Fin 3` is injective. -/
theorem permRank_injective_three :
    Function.Injective (permRank : Equiv.Perm (Fin 3) → ℕ) := by
  intro x y
  revert x y
  decide +kernel

/-- There are `120` permutations of `Fin 5`. -/
theorem card_perm_fin_five : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

set_option maxRecDepth 100000 in
/-- The rank of a permutation of `Fin 5` is less than `120`. -/
theorem permRank_lt_five (x : Equiv.Perm (Fin 5)) : permRank x < 120 := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The rank of the permutations of `Fin 5` is injective. -/
theorem permRank_injective_five :
    Function.Injective (permRank : Equiv.Perm (Fin 5) → ℕ) := by
  intro x y
  revert x y
  decide +kernel

end Grid
