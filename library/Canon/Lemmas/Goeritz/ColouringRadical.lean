/-
The corner signature at a smoothing that gains Fox colourings.
-/
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Goeritz.Duality
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.Localization.Integer

/-!
# A smoothing with more Fox colourings

Let the `0`-smoothing of a crossing of a diagram have more Fox colourings modulo a large prime
`p` than the diagram.  Then one of them gives the two arcs of the smoothing different colours;
read on the faces of one colour it is a vector in the radical, modulo `p`, of the form of the
graph with the edge of the crossing deleted, and it is not constant at the ends of that edge.
So there is such a vector over the reals, and the corner signature of the smoothing is one more
than that of the diagram, whatever the two determinants.

## Main results

* `Diagram.PD.numFoxColourings_resolve`: the colourings of a smoothing, on the darts of the
  diagram;
* `Matrix.exists_mulVec_eq_zero_or_exists_mulVec_eq`: a vector is a rational combination of the
  columns of a symmetric integer matrix, or some kernel vector sees it;
* `Goeritz.exists_forall_cornerSig_resolve_false_eq`: the corner signature of the smoothing.
-/

open Function Matrix QuadraticMap Module

namespace Diagram.PD

variable {D : PD} {p : ℕ}

/-- The smoothing of the constant state at a crossing is that of any state with the same value
there. -/
theorem smooth_eq_smooth_of_eq {s t : D.State} {c : D.Crossing} (h : s c = t c) (i : ZMod 4) :
    D.smooth s (c, i) = D.smooth t (c, i) := by
  simp only [smooth, h]

/-- **The Fox colourings of a smoothing, on the darts of the diagram**: functions constant on
the edges that follow the rule away from the crossing and are constant on the two arcs of the
smoothing, together with a colour for each component without crossings. -/
theorem numFoxColourings_resolve (D : PD) (c : D.Crossing) (b : Bool) (p : ℕ) :
    (D.resolve c b).numFoxColourings p =
      Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧
        (∀ d, d.1 = c → κ (D.smooth (fun _ => b) d) = κ d) ∧ ∀ d, d.1 ≠ c → D.FoxRule κ d} *
          Nat.card (ZMod p) ^ D.loops := by
  classical
  set s : D.Dart → D.Dart := D.smooth (fun _ => b) with hs
  have hs0 : s (c, 0) = (c, 1) ∧ s (c, 2) = (c, 3) ∧ s (c, 1) = (c, 0) ∧ s (c, 3) = (c, 2) ∨
      s (c, 0) = (c, 3) ∧ s (c, 2) = (c, 1) ∧ s (c, 1) = (c, 2) ∧ s (c, 3) = (c, 0) := by
    have o1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    have o2 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
    have o3 : D.isOver (c, 3) = !D.isOver (c, 2) := D.isOver_rot c 2
    simp only [hs, smooth, o1, o2, o3]
    cases D.isOver (c, 0) <;> cases b <;> simp <;> decide
  have hne : ∀ i j : ZMod 4, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun i j h =>
    mk_ne_mk_of_ne c h
  have a0 : ((c, 0) : D.Dart) ≠ s (c, 0) ∧ ((c, 2) : D.Dart) ≠ s (c, 2) ∧
      ((c, 0) : D.Dart) ≠ s (c, 2) ∧ ((c, 2) : D.Dart) ≠ s (c, 0) ∧ s (c, 0) ≠ s (c, 2) := by
    rcases hs0 with ⟨e0, e2, -, -⟩ | ⟨e0, e2, -, -⟩ <;> rw [e0, e2] <;>
      exact ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
        hne _ _ (by decide)⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := a0
  have hall : ∀ κ : D.Dart → ZMod p, (∀ d, d.1 = c → κ (s d) = κ d) ↔
      κ (c, 0) = κ (s (c, 0)) ∧ κ (c, 2) = κ (s (c, 2)) := fun κ => by
    refine ⟨fun h => ⟨(h (c, 0) rfl).symm, (h (c, 2) rfl).symm⟩, ?_⟩
    rintro ⟨h0, h2⟩ ⟨k, i⟩ (rfl : k = c)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
    rcases hs0 with ⟨e0, e2, e1, e3⟩ | ⟨e0, e2, e1, e3⟩ <;> rw [e0] at h0 <;>
      rw [e2] at h2 <;> rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3, h0, h2]
  let P : (D.Dart → ZMod p) → Prop := fun κ => ∀ d, d.1 ≠ c → D.FoxRule κ d
  have hP : ∀ κ κ' : D.Dart → ZMod p, (∀ d, d.1 ≠ c → κ d = κ' d) → (P κ ↔ P κ') :=
    fun κ κ' hκ => forall_congr' fun d => imp_congr_right fun hd => by
      unfold FoxRule
      rw [hκ d hd, hκ (D.opp d) hd, hκ (D.rot d) hd]
  -- the two arcs of the smoothing are cut out
  have h1 : Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧
      (∀ d, d.1 = c → κ (s d) = κ d) ∧ P κ} =
      Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧
        κ (c, 0) = κ (s (c, 0)) ∧ (κ (c, 2) = κ (s (c, 2)) ∧ P κ)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun κ => by rw [hall]; tauto)
  have hfst : ∀ i, (s (c, i)).1 = c := fun i => D.smooth_fst _ _
  have h2 := card_detach D.edge_edge D.edge_ne a1
    (fun κ : D.Dart → ZMod p => κ (c, 2) = κ (s (c, 2)) ∧ P κ) fun κ κ' hκ => by
    rw [hκ (c, 2) (hne _ _ (by decide)) a4, hκ (s (c, 2)) a3.symm a5.symm,
      hP κ κ' fun d hd => hκ d (fun e => hd (congrArg Prod.fst e))
        fun e => hd ((congrArg Prod.fst e).trans (hfst 0))]
  have h3 : Nat.card {κ : D.Dart → ZMod p //
      (∀ d, κ (detach D.edge (c, 0) (s (c, 0)) d) = κ d) ∧ κ (c, 0) = 0 ∧ κ (s (c, 0)) = 0 ∧
        (κ (c, 2) = κ (s (c, 2)) ∧ P κ)} =
      Nat.card {κ : D.Dart → ZMod p //
        (∀ d, κ (detach D.edge (c, 0) (s (c, 0)) d) = κ d) ∧ κ (c, 2) = κ (s (c, 2)) ∧
          (κ (c, 0) = 0 ∧ κ (s (c, 0)) = 0 ∧ P κ)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun κ => by tauto)
  have h4 := card_detach (detach_detach D.edge_edge (c, 0) (s (c, 0)))
    (detach_ne D.edge_ne (c, 0) (s (c, 0))) a2
    (fun κ : D.Dart → ZMod p => κ (c, 0) = 0 ∧ κ (s (c, 0)) = 0 ∧ P κ) fun κ κ' hκ => by
    rw [hκ (c, 0) (hne _ _ (by decide)) a3, hκ (s (c, 0)) a4.symm a5,
      hP κ κ' fun d hd => hκ d (fun e => hd (congrArg Prod.fst e))
        fun e => hd ((congrArg Prod.fst e).trans (hfst 2))]
  -- and the darts of the smoothing are the others
  have h5 : Nat.card {κ : D.Dart → ZMod p //
      (∀ d, κ (detach (detach D.edge (c, 0) (s (c, 0))) (c, 2) (s (c, 2)) d) = κ d) ∧
        κ (c, 2) = 0 ∧ κ (s (c, 2)) = 0 ∧ (κ (c, 0) = 0 ∧ κ (s (c, 0)) = 0 ∧ P κ)} =
      Nat.card {κ : (D.resolve c b).Dart → ZMod p //
        (∀ d, κ ((D.resolve c b).edge d) = κ d) ∧ ∀ d, (D.resolve c b).FoxRule κ d} := by
    rw [← D.resolveEdge_eq_detach c b]
    let lift : ((D.resolve c b).Dart → ZMod p) → D.Dart → ZMod p := fun κ d =>
      if h : d.1 = c then 0 else κ (unskip c d.1 h, d.2)
    have hlc : ∀ (κ : (D.resolve c b).Dart → ZMod p) (d : D.Dart), d.1 = c → lift κ d = 0 :=
      fun κ d h => dif_pos h
    have hlj : ∀ (κ : (D.resolve c b).Dart → ZMod p) x,
        lift κ (D.resolveDart c b x) = κ x := fun κ x => by
      show (if h : skip c x.1 = c then 0 else κ (unskip c (skip c x.1) h, x.2)) = κ x
      rw [dif_neg (skip_ne c x.1)]
      exact congrArg κ (Prod.ext (unskip_skip c x.1) rfl)
    have hsurj : ∀ d : D.Dart, d.1 ≠ c → ∃ x, D.resolveDart c b x = d := fun d hd =>
      ⟨(unskip c d.1 hd, d.2), Prod.ext (skip_unskip c d.1 hd) rfl⟩
    have hrule : ∀ (κ : D.Dart → ZMod p) x, D.FoxRule κ (D.resolveDart c b x) ↔
        (D.resolve c b).FoxRule (κ ∘ D.resolveDart c b) x := fun κ x => Iff.rfl
    refine Nat.card_congr
      { toFun := fun κ => ⟨κ.1 ∘ D.resolveDart c b, fun x => ?_, fun x => (hrule _ x).1 ?_⟩
        invFun := fun κ => ⟨lift κ.1, fun d => ?_, hlc _ _ rfl, hlc _ _ (hfst 2), hlc _ _ rfl,
          hlc _ _ (hfst 0), fun d hd => ?_⟩
        left_inv := fun κ => Subtype.ext (funext fun d => ?_)
        right_inv := fun κ => Subtype.ext (funext fun x => hlj _ x) }
    · show κ.1 (D.resolveDart c b ((D.resolve c b).edge x)) = _
      rw [D.resolveDart_edge, κ.2.1]
      rfl
    · exact κ.2.2.2.2.2.2 _ (skip_ne c x.1)
    · by_cases hd : d.1 = c
      · obtain ⟨k, i⟩ := d
        subst hd
        rw [hlc _ _ (D.resolveEdge_fst_eq _ b i), hlc _ _ rfl]
      · obtain ⟨x, rfl⟩ := hsurj d hd
        rw [← D.resolveDart_edge, hlj, hlj, κ.2.1]
    · obtain ⟨x, rfl⟩ := hsurj d hd
      refine (hrule _ x).2 ?_
      rw [show lift κ.1 ∘ D.resolveDart c b = κ.1 from funext (hlj _)]
      exact κ.2.2 x
    · show lift (κ.1 ∘ D.resolveDart c b) d = κ.1 d
      by_cases hd : d.1 = c
      · obtain ⟨-, h2z, h2s, h0z, h0s, -⟩ := κ.2
        obtain ⟨k, i⟩ := d
        subst hd
        rw [hlc _ _ rfl]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
          (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
        rcases hs0 with ⟨e0, e2, -, -⟩ | ⟨e0, e2, -, -⟩ <;>
          rcases hi with rfl | rfl | rfl | rfl <;>
          first
            | exact h0z.symm
            | exact ((congrArg κ.1 e0).symm.trans h0s).symm
            | exact h2z.symm
            | exact ((congrArg κ.1 e2).symm.trans h2s).symm
      · obtain ⟨x, rfl⟩ := hsurj d hd
        exact hlj _ x
  rw [numFoxColourings_eq_card_mul, ← h5, h1, h2, h3, h4,
    show (D.resolve c b).loops = D.loops + D.resolveLoops c b from rfl,
    D.resolveLoops_eq_detach c b, ← hs, pow_add, pow_add]
  ring

/-- If a smoothing has more Fox colourings than the diagram, one of its colourings gives the two
arcs of the smoothing different colours. -/
theorem exists_colouring_ne_of_lt [NeZero p] {c : D.Crossing} {b : Bool}
    (h : D.numFoxColourings p < (D.resolve c b).numFoxColourings p) :
    ∃ κ : D.Dart → ZMod p, (∀ d, κ (D.edge d) = κ d) ∧
      (∀ d, d.1 = c → κ (D.smooth (fun _ => b) d) = κ d) ∧
        (∀ d, d.1 ≠ c → D.FoxRule κ d) ∧ κ (c, 0) ≠ κ (c, 2) := by
  by_contra hcon
  refine not_le.2 h ?_
  rw [numFoxColourings_resolve, numFoxColourings_eq_card_mul]
  refine Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun κ => (⟨κ.1, κ.2.1, fun d => ?_⟩ :
      {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, D.FoxRule κ d}))
    fun a a' e => Subtype.ext (congrArg Subtype.val e :))
  obtain ⟨h1, h2, h3⟩ := κ.2
  by_cases hd : d.1 = c
  · have h02 : κ.1 (c, 0) = κ.1 (c, 2) := by
      by_contra hne
      exact hcon ⟨κ.1, h1, h2, h3, hne⟩
    have hc : ∀ i, κ.1 (c, i) = κ.1 (c, 0) := by
      have e0 := h2 (c, 0) rfl
      have e2 := h2 (c, 2) rfl
      have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
        rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
      simp only [smooth, o2] at e0 e2
      intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
        (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
      split_ifs at e0 e2 <;>
        simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
          show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl] at e0 e2 <;>
        rcases hi with rfl | rfl | rfl | rfl <;>
        first
          | rfl
          | exact h02.symm
          | exact e0
          | exact e2.trans h02.symm
    obtain ⟨k, i⟩ := d
    subst hd
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · exact (hc _).trans (hc _).symm
    · show κ.1 (k, i) + κ.1 (k, i + 2) = 2 * κ.1 (k, i + 1)
      rw [hc i, hc (i + 2), hc (i + 1), two_mul]
  · exact h3 d hd

end Diagram.PD

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a symmetric integer matrix either some integer vector of the kernel pairs nontrivially
with `b`, or a nonzero multiple of `b` is the image of an integer vector. -/
theorem exists_mulVec_eq_zero_or_exists_mulVec_eq {M : Matrix V V ℤ} (hM : M.IsSymm)
    (b : V → ℤ) :
    (∃ x, M *ᵥ x = 0 ∧ b ⬝ᵥ x ≠ 0) ∨ ∃ z, ∃ N : ℤ, N ≠ 0 ∧ M *ᵥ z = N • b := by
  set Mq := M.map (Int.cast : ℤ → ℚ)
  have hclear : ∀ q : V → ℚ, ∃ (N : ℤ) (z : V → ℤ), N ≠ 0 ∧ ∀ i, (z i : ℚ) = N * q i := by
    intro q
    obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
    choose z hz using fun i => hN i (Finset.mem_univ i)
    exact ⟨N, z, nonZeroDivisors.ne_zero N.2, fun i => by simpa using hz i⟩
  have hcast : ∀ (z : V → ℤ) i, (((M *ᵥ z) i : ℤ) : ℚ) = (Mq *ᵥ fun j => (z j : ℚ)) i :=
    fun z i => by simp [Mq, mulVec, dotProduct]
  by_cases hb : (fun i => (b i : ℚ)) ∈ LinearMap.range Mq.mulVecLin
  · obtain ⟨q, hq⟩ := hb
    obtain ⟨N, z, hN, hz⟩ := hclear q
    refine Or.inr ⟨z, N, hN, funext fun i => ?_⟩
    have h : (((M *ᵥ z) i : ℤ) : ℚ) = ((N * b i : ℤ) : ℚ) := by
      have hq' : (Mq *ᵥ q) i = (b i : ℚ) := congrFun hq i
      rw [hcast, show (fun j => (z j : ℚ)) = (N : ℚ) • q from funext hz, mulVec_smul,
        Pi.smul_apply, hq', smul_eq_mul]
      push_cast
      ring
    simpa using (Int.cast_injective h : (M *ᵥ z) i = N * b i)
  · obtain ⟨φ, hφb, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
    set q := (dotProductEquiv ℚ V).symm φ with hq
    have hφq : ∀ y, φ y = q ⬝ᵥ y := fun y => by
      rw [hq, ← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨N, x, hN, hx⟩ := hclear q
    have hxe : (fun j => (x j : ℚ)) = (N : ℚ) • q := funext hx
    have hMq : Mq *ᵥ q = 0 := funext fun i => by
      have h : φ (Mq.mulVecLin (Pi.single i 1)) = 0 :=
        (Submodule.eq_bot_iff _).1 hφ _ ⟨_, LinearMap.mem_range_self _ _, rfl⟩
      rw [hφq, mulVecLin_apply, dotProduct_mulVec, dotProduct_single, mul_one] at h
      rw [← vecMul_transpose, show Mqᵀ = Mq from by rw [← transpose_map, hM.eq], h]
      rfl
    refine Or.inl ⟨x, funext fun i => ?_, fun h => ?_⟩
    · have h : (((M *ᵥ x) i : ℤ) : ℚ) = 0 := by
        rw [hcast, hxe, mulVec_smul, hMq, smul_zero]
        rfl
      exact_mod_cast h
    · refine hφb ?_
      have h' : ((fun j => (b j : ℚ)) ⬝ᵥ fun j => (x j : ℚ)) = 0 := by
        have := congrArg (Int.cast : ℤ → ℚ) h
        simpa [dotProduct] using this
      rw [hxe, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h'
      rw [hφq, dotProduct_comm]
      exact h'.resolve_left (by exact_mod_cast hN)

end Matrix

namespace Goeritz

open Diagram

variable {D : PD} {χ : D.Dart → Bool}

/-- **A colouring of a smoothing in the radical.**  A colouring of the smoothing of `c` that the
state of the colours has at `c`, with two different colours on its arcs, gives a vector in the
radical, modulo `p`, of the graph of that state without the edge of `c` that is not constant at
its ends. -/
theorem exists_radical_of_colouring {p : ℕ} [Fact p.Prime]
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {I : Type}
    [Fintype I] {r : D.Dart → I} (hr : D.IsCircleLabel (D.checkerState χ) r) (hs : Surjective r)
    {c : D.Crossing} {b : Bool} (hb : D.checkerState χ c = b) {κ : D.Dart → ZMod p}
    (hκ : ∀ d, κ (D.edge d) = κ d) (hκc : ∀ d, d.1 = c → κ (D.smooth (fun _ => b) d) = κ d)
    (hκr : ∀ d, d.1 ≠ c → D.FoxRule κ d) (hne : κ (c, 0) ≠ κ (c, 2)) :
    ∃ g : I → ZMod p, g (r (c, 0)) - g (r (c, 2)) ≠ 0 ∧ ∀ f : I → ZMod p,
      ∑ k, (if k = c then 0 else if D.checkerState χ k = true then -1 else 1) *
        (g (r (k, 0)) - g (r (k, 2))) * (f (r (k, 0)) - f (r (k, 2))) = 0 := by
  classical
  set t := D.checkerState χ with ht
  let V' := Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.compState t)))
  have : Fintype V' := Fintype.ofFinite V'
  let r' : D.Dart → V' := Quotient.mk _
  have hr' : D.IsCircleLabel (D.compState t) r' := fun _ _ => Quotient.eq
  have ho2 : ∀ k, D.isOver (k, 2) = D.isOver (k, 0) := fun k => by
    rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have ho1 : ∀ k, D.isOver (k, 1) = !D.isOver (k, 0) := fun k => D.isOver_rot k 0
  -- opposite darts have one sum at every crossing
  have hsum : ∀ k, κ (k, 0) + κ (k, 2) = κ (k, 1) + κ (k, 3) := by
    intro k
    by_cases hk : k = c
    · subst hk
      have e0 := hκc (k, 0) rfl
      have e2 := hκc (k, 2) rfl
      simp only [PD.smooth, ho2] at e0 e2
      split_ifs at e0 e2 <;>
        simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
          show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl] at e0 e2 <;>
        rw [← e0, ← e2]
      exact add_comm _ _
    · have f0 := hκr (k, 0) hk
      have f1 := hκr (k, 1) hk
      simp only [PD.FoxRule, PD.opp, PD.rot, ho1, show (0 : ZMod 4) + 2 = 2 from rfl,
        show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
        show (1 : ZMod 4) + 1 = 2 from rfl] at f0 f1
      cases ho : D.isOver (k, 0)
      · rw [f0.2 ho, f1.1 (by simp [ho]), two_mul]
      · rw [f1.2 (by simp [ho]), f0.1 ho, two_mul]
  -- the differences across the two smoothings
  let y : D.Crossing → ZMod p := fun k => κ (k, 0) - κ (D.smooth t (k, 0))
  let y' : D.Crossing → ZMod p := fun k => κ (k, 0) - κ (D.smooth (D.compState t) (k, 0))
  have hpair : ∀ (s : D.State) {J : Type _} (q : D.Dart → J), D.IsCircleLabel s q →
      ∀ f : J → ZMod p, ∑ k, colourSign χ (k, 0) *
        ((f (q (k, 0)) - f (q (k, 2))) * (κ (k, 0) - κ (D.smooth s (k, 0)))) = 0 := by
    intro s J q hq f
    rw [← sum_colourSign_mul_eq_zero h2 (G := fun d => f (q d)) (y := κ)
      (fun d => congrArg f (circleLabel_edge hq d)) hκ, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => (sum_colourSign_mul_at h1 h2 s
      (G := fun d => f (q d)) (fun d => congrArg f (hq.apply_smooth d)) k (hsum k)).symm
  obtain ⟨g, hg⟩ := exists_cutMap_eq h1 h2 hr hs hr' Quotient.mk_surjective y' fun f => by
    rw [← hpair _ r' hr' f]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hgk : ∀ k, g (r (k, 0)) - g (r (k, 2)) = y' k := fun k => congrFun hg k
  refine ⟨g, ?_, fun f => ?_⟩
  · rw [hgk]
    intro h0
    refine hne ?_
    have e0 := hκc (c, 0) rfl
    have e2 := hκc (c, 2) rfl
    simp only [y', PD.smooth, PD.compState, hb, ho2] at h0 e0 e2
    rcases Bool.eq_false_or_eq_true (D.isOver (c, 0)) with ho | ho <;>
      rcases Bool.eq_false_or_eq_true b with hbb | hbb <;>
      simp only [ho, hbb, Bool.not_false, Bool.not_true, reduceCtorEq, if_true, if_false,
        show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl] at h0 e0 e2 <;>
      rw [sub_eq_zero.1 h0, e2]
  · have hk : ∀ k, (if k = c then 0 else if t k = true then -1 else 1) *
        (g (r (k, 0)) - g (r (k, 2))) * (f (r (k, 0)) - f (r (k, 2))) =
        -(colourSign χ (k, 0) * ((f (r (k, 0)) - f (r (k, 2))) * y k)) := by
      intro k
      rw [hgk]
      by_cases hkc : k = c
      · subst hkc
        have e0 := hκc (k, 0) rfl
        rw [show D.smooth (fun _ => b) (k, 0) = D.smooth t (k, 0) from
          PD.smooth_eq_smooth_of_eq hb.symm 0] at e0
        simp [y, e0]
      · rw [if_neg hkc]
        have htk : t k = (D.isOver (k, 0) != χ (k, 0)) := rfl
        have f0 := hκr (k, 0) hkc
        have f1 := hκr (k, 1) hkc
        simp only [PD.FoxRule, PD.opp, PD.rot, ho1, show (0 : ZMod 4) + 2 = 2 from rfl,
          show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
          show (1 : ZMod 4) + 1 = 2 from rfl] at f0 f1
        simp only [y, y', PD.smooth, PD.compState, colourSign, htk]
        cases ho : D.isOver (k, 0) <;> cases hc : χ (k, 0) <;>
          simp only [ho, Bool.not_false, Bool.not_true, Bool.bne_false,
            Bool.bne_true, reduceCtorEq, if_true, if_false, forall_true_left,
            IsEmpty.forall_iff, true_and, and_true, show (0 : ZMod 4) + 1 = 1 from rfl,
            show (0 : ZMod 4) - 1 = 3 from rfl] at f0 f1 ⊢ <;>
          first
            | (rw [f1]; ring)
            | linear_combination (f (r (k, 0)) - f (r (k, 2))) * f1
            | linear_combination -(f (r (k, 0)) - f (r (k, 2))) * f1
            | linear_combination (f (r (k, 0)) - f (r (k, 2))) * f1 +
                2 * (f (r (k, 0)) - f (r (k, 2))) * f0
            | linear_combination -(f (r (k, 0)) - f (r (k, 2))) * f1 -
                2 * (f (r (k, 0)) - f (r (k, 2))) * f0
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib, hpair _ r hr f, neg_zero]

/-- **The corner signature of a smoothing with more colourings.**  If the `0`-smoothing of a
crossing has more Fox colourings than the diagram modulo a prime beyond a bound depending on the
diagram, its corner signature is one more than that of the diagram. -/
theorem exists_forall_cornerSig_resolve_false_eq (c : D.Crossing) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      D.numFoxColourings p < (D.resolve c false).numFoxColourings p →
      cornerSig (D.resolve c false) = cornerSig D + 1 := by
  classical
  obtain ⟨χ, h1, h2, ht⟩ := exists_checkerboard_false c
  let V := Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)))
  have : Fintype V := Fintype.ofFinite V
  let r : D.Dart → V := Quotient.mk _
  have hr : D.IsCircleLabel (D.checkerState χ) r := fun _ _ => Quotient.eq
  let u : D.Crossing → V := fun k => r (k, 0)
  let v : D.Crossing → V := fun k => r (k, 2)
  let wZ : D.Crossing → ℤ := fun k =>
    if k = c then 0 else if D.checkerState χ k = true then -1 else 1
  let M : Matrix V V ℤ := MatrixTree.laplacian u v wZ
  let l : V → ℤ := fun i => MatrixTree.inc u v i c
  have hMsym : M.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [M, MatrixTree.laplacian, Matrix.of_apply]
    exact Finset.sum_congr rfl fun e _ => by rw [mul_comm (MatrixTree.inc u v i e)]
  have hinc : ∀ {R : Type} [CommRing R] (e : D.Crossing) (g : V → R),
      ∑ i, (MatrixTree.inc u v i e : R) * g i = g (u e) - g (v e) := by
    intro R _ e g
    simp only [MatrixTree.inc, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (u e) (fun i _ hi => if_neg (Ne.symm hi)) (by simp),
      Finset.sum_eq_single (v e) (fun i _ hi => if_neg (Ne.symm hi)) (by simp), if_pos rfl,
      if_pos rfl]
  have hbil : ∀ {R : Type} [CommRing R] (g : V → R) (z : V → ℤ),
      ∑ i, g i * (((M *ᵥ z) i : ℤ) : R) = ∑ e, (wZ e : R) * (g (u e) - g (v e)) *
        ((z (u e) : R) - (z (v e) : R)) := by
    intro R _ g z
    calc ∑ i, g i * (((M *ᵥ z) i : ℤ) : R) = ∑ i, ∑ j, ∑ e, (wZ e : R) *
          ((MatrixTree.inc u v i e : R) * g i) * ((MatrixTree.inc u v j e : R) * (z j : R)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [M, MatrixTree.laplacian, mulVec, dotProduct, Matrix.of_apply, Int.cast_id,
            Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e, ∑ i, ∑ j, (wZ e : R) * ((MatrixTree.inc u v i e : R) * g i) *
          ((MatrixTree.inc u v j e : R) * (z j : R)) :=
          (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_assoc, ← hinc e g, ← hinc e fun i => (z i : R), Finset.sum_mul_sum,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rcases exists_mulVec_eq_zero_or_exists_mulVec_eq hMsym l with ⟨x, hx, hlx⟩ | ⟨z, N, hN, hz⟩
  · refine ⟨0, fun p _ _ _ => ?_⟩
    let g : V → ℝ := fun i => (x i : ℝ)
    have hlg : g (u c) - g (v c) ≠ 0 := by
      have : ((l ⬝ᵥ x : ℤ) : ℝ) = g (u c) - g (v c) := by
        rw [← hinc c g]
        simp [dotProduct, l, g]
      rw [← this]
      exact_mod_cast hlx
    have hw : ∀ e, (wZ e : ℝ) =
        update (fun k => stateWeight (D.checkerState χ k)) c 0 e := by
      intro e
      by_cases he : e = c
      · subst he; simp [wZ]
      · simp only [wZ, update_of_ne he, if_neg he, stateWeight]
        split_ifs <;> simp
    have hz0 : ∀ f : V → ℝ, ∑ e, update (fun k => stateWeight (D.checkerState χ k)) c 0 e *
        (f (u e) - f (v e)) * (g (u e) - g (v e)) = 0 := by
      intro f
      have h := hbil f x
      rw [hx] at h
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero] at h
      exact (Finset.sum_congr rfl fun e _ => by rw [hw]).trans h.symm
    let lf : (V → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (u c) : (V → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (v c)
    have hsig := sig_add_sq_of_pos
      (edgeForm u v fun k => stateWeight (D.checkerState χ k))
      (edgeForm u v (update (fun k => stateWeight (D.checkerState χ k)) c 0)) lf g hlg
      (fun f s => by
        rw [edgeForm_add_smul, hz0, edgeForm_apply u v _ g,
          show ∑ e, update (fun k => stateWeight (D.checkerState χ k)) c 0 e *
            (g (u e) - g (v e)) ^ 2 = 0 from
            (Finset.sum_congr rfl fun e _ => by ring).trans (hz0 g)]
        ring)
      one_pos fun f => by
        rw [edgeForm_update, ht, show stateWeight false = 1 from if_neg Bool.false_ne_true]
        simp only [lf, LinearMap.sub_apply, LinearMap.proj_apply]
        ring
    have hdel := checkerSig_resolve_self c hr
    rw [ht] at hdel
    have e := cornerSig_eq_sum_sub_checkerSig h1 h2
    have e' := cornerSig_eq_sum_sub_checkerSig (resolveColour_checkerboard c false h1 h2).1
      (resolveColour_checkerboard c false h1 h2).2
    rw [sum_crossing_skip c false, ht, show stateWeight false = 1 from if_neg Bool.false_ne_true,
      checkerSig_eq hr, show taitForm D (D.checkerState χ) r =
        edgeForm u v fun k => stateWeight (D.checkerState χ k) from rfl, hsig] at e
    simp only [checkerState_resolveColour] at e'
    rw [hdel] at e'
    push_cast at e
    exact_mod_cast (by push_cast; linarith :
      ((cornerSig (D.resolve c false) : ℤ) : ℝ) = ((cornerSig D + 1 : ℤ) : ℝ))
  · refine ⟨N.natAbs, fun p hp hNp hlt => ?_⟩
    exfalso
    have : Fact p.Prime := ⟨hp⟩
    have hNp' : (N : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hN) (Int.natCast_dvd.1 hd)) (not_le.2 hNp)
    obtain ⟨κ, hκ, hκc, hκr, hne⟩ := PD.exists_colouring_ne_of_lt hlt
    obtain ⟨g, hgl, hg⟩ := exists_radical_of_colouring h1 h2 hr Quotient.mk_surjective ht
      hκ hκc hκr hne
    have h := hbil g z
    rw [hz] at h
    refine mul_ne_zero hNp' hgl ?_
    calc (N : ZMod p) * (g (r (c, 0)) - g (r (c, 2))) =
          ∑ i, g i * (((N • l) i : ℤ) : ZMod p) := by
          rw [← hinc c g, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [l, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
            ring
      _ = _ := h
      _ = 0 := by
          rw [← hg fun i => (z i : ZMod p)]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [wZ, u, v]
          split_ifs <;> push_cast <;> rfl

end Goeritz
