import Canon.Lemmas.Links2.Proofs.Subfactor.LowestWeight
import Canon.Lemmas.Subfactor.ADE.ExceptionalFields

/-!
# The lowest weight vectors of `E₆`

In the planar algebra of the Dynkin diagram `E₆` the official lowest weight vectors of weight `3`
whose eigenvalue under the rotation is a given primitive cube root of unity form a line.  The
function on closed walks that the proofs give by a table spans it.

It is the only such function with the value `1` at the walk from the end of a long arm to the first
vertex of the other long arm and back.  Indeed the closed walks can be put in an order in which each
of them is the only new one in the equation of some cap, or has period `2`; that the order has this
property is checked by evaluation in the kernel.

## Main results

* `Published2.Links.FieldE6.eq_zero_of_climb`: a cap-free function is determined by this value
* `Published2.Links.FieldE6.isLowestWeightVector_iff`: the lowest weight vectors
-/

open ShadedPlanar BipartiteMultigraph Subfactor Subfactor.WalkTable

namespace Published2.Links.FieldE6

section

variable {n L : ℕ}

/-- Some rotation of the code belongs to the list. -/
def known (n L : ℕ) (K : List ℕ) (c : ℕ) : Bool :=
  (List.range L).any fun i => K.contains ((rotate n L)^[i] c)

/-- Each code of the second list is that of a walk of period `2`, or the only new one in the
equation of the cap at its first vertex, when those of the first list and the ones before it are
known. -/
def eliminates (n L : ℕ) (adj : ℕ → ℕ → Bool) (K : List ℕ) : List ℕ → Bool
  | [] => true
  | c :: S => (rotate n L (rotate n L c) == c ||
      (c / n ^ (L - 1) % n == c / n % n && (List.range n).all fun b =>
        b == c % n || !adj b (c / n % n) || known n L K (setFirst n c b))) &&
    eliminates n L adj (c :: K) S

variable [NeZero L]

/-- A walk is determined by its code. -/
theorem code_injective {l l' : ZMod L → Fin n} (h : code n (digits l) = code n (digits l')) :
    l = l' :=
  funext fun j => Fin.ext (by rw [← digit_eq, ← digit_eq, h])

variable {adj : Fin n → Fin n → Prop} {g : (ZMod L → Fin n) → ℂ} {η : ℂ}

omit [NeZero L] in
/-- Turning a walk by several vertices multiplies a cap-free function by a power. -/
theorem apply_add_natCast (hg : CupInsertion.IsCapFree adj g η) (l : ZMod L → Fin n) (i : ℕ) :
    g (fun j => l (j + i)) = η ^ i * g l := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := hg.rot fun j => l (j + i)
    rw [ih, ← mul_assoc, ← pow_succ'] at this
    rw [← this]
    congr 1
    funext j
    push_cast
    ring_nf

/-- A cap-free function that vanishes at the codes of a list vanishes at their rotations. -/
theorem eq_zero_of_known (hg : CupInsertion.IsCapFree adj g η) (hη : η ≠ 0) {K : List ℕ}
    (hK : ∀ l, code n (digits l) ∈ K → g l = 0) {l : ZMod L → Fin n}
    (h : known n L K (code n (digits l)) = true) : g l = 0 := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.1 h
  rw [← code_iterate, List.contains_iff_mem] at hi
  have := hK _ hi
  rw [apply_add_natCast hg] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hη)

/-- A cap-free function that vanishes at the codes of a list vanishes at those that are eliminated
after them. -/
theorem eq_zero_of_eliminates (hg : CupInsertion.IsCapFree adj g η) (hL : 1 < L) (hη : η ≠ 0)
    (hη' : η ^ 2 ≠ 1) {adjB : ℕ → ℕ → Bool} (hadj : ∀ a b : Fin n, adj a b → adjB a b = true)
    {S K : List ℕ} (hK : ∀ l, code n (digits l) ∈ K → g l = 0)
    (h : eliminates n L adjB K S = true) : ∀ l, code n (digits l) ∈ S ++ K → g l = 0 := by
  induction S generalizing K with
  | nil => exact hK
  | cons c S ih =>
    rw [eliminates, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      beq_iff_eq] at h
    have := ih (K := c :: K) (fun l hl => ?_) h.2
    · simpa [or_left_comm] using this
    · rcases List.mem_cons.1 hl with rfl | hl
      · rcases h.1 with h₁ | ⟨h₁, h₂⟩
        · rw [← code_rotate, ← code_rotate] at h₁
          have h₃ := hg.rot fun j => l (j + 1)
          rw [code_injective h₁, hg.rot, ← mul_assoc, ← sq] at h₃
          exact (mul_eq_zero.1 (show (η ^ 2 - 1) * g l = 0 by rw [sub_one_mul, ← h₃, sub_self])
            ).resolve_left (sub_ne_zero.2 hη')
        · have : Fact (1 < L) := ⟨hL⟩
          have hd (j : ZMod L) := digit_eq l j
          have h₃ : (-1 : ZMod L).val = L - 1 := by
            obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
            exact ZMod.val_neg_one M
          have hd₀ := hd 0
          have hd₁ := hd 1
          have hd₂ := hd (-1)
          rw [ZMod.val_zero, pow_zero, Nat.div_one] at hd₀
          rw [ZMod.val_one, pow_one] at hd₁
          rw [h₃] at hd₂
          have h₄ := hg.cap l 0 (Fin.ext (by rw [zero_sub, zero_add, ← hd₁, ← hd₂, h₁]))
          rw [Finset.sum_eq_single (l 0) (fun b _ hb => ?_) (by simp),
            Function.update_eq_self] at h₄
          · exact h₄
          have h₅ := List.all_eq_true.1 h₂ b.val (List.mem_range.2 b.isLt)
          rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, hd₀, hd₁, ← code_update] at h₅
          rcases h₅ with (h₅ | h₅) | h₅
          · exact absurd (Fin.ext h₅) hb
          · by_contra h₆
            have h₇ := hadj _ _ (hg.supp _ h₆ 0)
            rw [Function.update_self, zero_add, Function.update_of_ne one_ne_zero] at h₇
            simp [h₇] at h₅
          · exact eq_zero_of_known hg hη hK h₅
      · exact hK l hl

end

/-- Codes of closed walks in an order in which the caps determine a cap-free function. -/
def steps : List ℕ :=
  [7998, 17329, 26660, 42656, 35991, 10662, 1765, 11096, 29324, 41792, 42224, 26662, 16901, 17333,
    22515, 17403, 17475, 20067, 26230, 27094]

/-- The equations of the caps can be solved in this order, starting from the value at the walk with
the code `11094`. -/
theorem eliminates_steps :
    eliminates 6 6 (fun a b => decide (ArmRel 2 2 a b)) [11094] steps = true := by
  decide +kernel

/-- Every closed walk is a rotation of one of these. -/
theorem known_steps : ∀ a b c : Fin 6, ArmRel 2 2 a b → ArmRel 2 2 b c →
    ∀ d e : Fin 6, ArmRel 2 2 c d → ArmRel 2 2 d e → ∀ f : Fin 6, ArmRel 2 2 e f →
    ArmRel 2 2 f a → known 6 6 (steps ++ [11094]) (code 6 [a, b, c, d, e, f]) := by
  decide +kernel

variable {η : ℂ}

/-- A cap-free function on the closed walks of `E₆` is zero if it vanishes at the walk from the end
of a long arm to the first vertex of the other long arm and back. -/
theorem eq_zero_of_climb (hη : η ^ 2 + η + 1 = 0) {g : (ZMod 6 → Fin 6) → ℂ}
    (hg : CupInsertion.IsCapFree (fun a b : Fin 6 => ArmRel 2 2 a b) g η)
    (h₀ : g ![0, 1, 2, 3, 2, 1] = 0) : g = 0 := by
  funext l
  by_contra hl
  have hw := hg.supp l hl
  have hk := known_steps _ _ _ (hw 0) (hw 1) _ _ (hw 2) (hw 3) _ (hw 4) (hw 5)
  have hη₀ : η ≠ 0 := fun h => by simp [h] at hη
  have hη₁ : η ^ 2 ≠ 1 := fun h => by
    have h' : η = -2 := by linear_combination hη - h
    norm_num [h'] at h
  refine hl (eq_zero_of_known hg hη₀ (eq_zero_of_eliminates hg (by norm_num) hη₀ hη₁
    (fun a b h => decide_eq_true h) (fun l' hl' => ?_) eliminates_steps) ?_)
  · have h₁ : code 6 (digits (L := 6) (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 6)) = 11094 := by
      decide +kernel
    rw [code_injective ((List.mem_singleton.1 hl').trans h₁.symm)]
    exact h₀
  · rw [show digits l = [(l 0).val, (l 1).val, (l 2).val, (l 3).val, (l 4).val, (l 5).val] by
      simp only [digits, List.ofFn_succ, List.ofFn_zero]
      rfl]
    exact hk

/-- The cap-free functions with one eigenvalue form a subspace. -/
theorem isCapFree_add_smul {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {adj : V → V → Prop}
    {g h : (ZMod n → V) → ℂ} (hg : CupInsertion.IsCapFree adj g η)
    (hh : CupInsertion.IsCapFree adj h η) (c : ℂ) :
    CupInsertion.IsCapFree adj (g + c • h) η where
  supp l hl := by
    by_contra h'
    have h₁ : g l = 0 := by_contra fun h => h' (hg.supp l h)
    have h₂ : h l = 0 := by_contra fun h => h' (hh.supp l h)
    simp [h₁, h₂] at hl
  cap l t ht := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hg.cap l t ht, hh.cap l t ht]
  rot l := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg.rot l, hh.rot l]
    ring

/-- **The function of `E₆` spans the lowest weight vectors.** Let `η` be a primitive cube root of
unity, and let the vertices of the Dynkin diagram `E₆` have any positive weights.  The official
lowest weight vectors of weight `3` with eigenvalue `η ^ 2` in the planar algebra of this graph are
the multiples of the one that the function of the proofs gives, each in exactly one way. -/
theorem isLowestWeightVector_iff (hη : η ^ 2 + η + 1 = 0) {G : BipartiteMultigraph (Fin 6)}
    (hG : G.adj = (PointedGraph.dynkinTypeE 6).adj) {μ : Fin 6 → ℝ} (hμ : IsSpinVector μ)
    {s : Bool} (f : G.Loop (s, 3) → ℂ) :
    AnnularTangle.IsLowestWeightVector (G.planarAlgebra μ hμ) (η ^ 2) f ↔
      ∃! c : ℂ, f = c • LoopFunction.loopFun μ (fieldE6 η) := by
  have hadj (v w : Fin 6) : G.adj v w = if ArmRel 2 2 v w then 1 else 0 := by
    rw [hG]
    exact threeArmTree_adj 2 2 1 v w
  have hrel : (fun v w => G.adj v w ≠ 0) = fun a b : Fin 6 => ArmRel 2 2 a b := by
    funext v w
    rw [hadj]
    split_ifs with h <;> simp [h]
  have hb : Set.BijOn (fun g : (ZMod 6 → Fin 6) → ℂ =>
      (LoopFunction.loopFun μ g : G.Loop (s, 3) → ℂ))
      {g | CupInsertion.IsCapFree (fun a b : Fin 6 => ArmRel 2 2 a b) g η}
      {f | AnnularTangle.IsLowestWeightVector (G.planarAlgebra μ hμ) (η ^ 2) f} := by
    have := LoopFunction.bijOn_loopFun (m := 2) (s := s) hμ
      (fun v w => by rw [hadj]; split_ifs <;> simp) η
    rwa [hrel] at this
  have hE : CupInsertion.IsCapFree (fun a b : Fin 6 => ArmRel 2 2 a b) (fieldE6 η) η :=
    isCapFree_fieldE6 hη
  have hzero : CupInsertion.IsCapFree (fun a b : Fin 6 => ArmRel 2 2 a b)
      (0 : (ZMod 6 → Fin 6) → ℂ) η :=
    ⟨fun _ h => (h rfl).elim, fun _ _ _ => by simp, fun _ => by simp⟩
  have hsmul (c : ℂ) (g : (ZMod 6 → Fin 6) → ℂ) : (LoopFunction.loopFun μ (c • g) :
      G.Loop (s, 3) → ℂ) = c • LoopFunction.loopFun μ g := funext fun l => mul_div_assoc _ _ _
  obtain ⟨w, hw⟩ : ∃ w : ZMod 6 → Fin 6, w = ![0, 1, 2, 3, 2, 1] := ⟨_, rfl⟩
  have hE₁ : fieldE6 η w = 1 := by
    rw [hw]
    exact (fieldE6_climb η).1
  constructor
  · intro hf
    obtain ⟨g, hg, rfl⟩ := hb.surjOn hf
    have key := eq_zero_of_climb hη (isCapFree_add_smul hg hE (-g w)) (by
      rw [← hw]
      simp [hE₁])
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at key
    refine ⟨g w, by simp only [← hsmul, ← key], fun c hc => ?_⟩
    have := hb.injOn hg (by simpa using isCapFree_add_smul hzero hE c) (hc.trans (hsmul _ _).symm)
    rw [this]
    simp [hE₁]
  · rintro ⟨c, rfl, -⟩
    have := hb.mapsTo (isCapFree_add_smul hzero hE c)
    rw [zero_add] at this
    exact hsmul c _ ▸ this

end Published2.Links.FieldE6
