/-
Rungs at distant nodes pass each other by a sign in the model of foams.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FoamCategories.Sl2.ExchangeColouring
import Canon.Lemmas.FoamCategories.Sl2.FoamMoves
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Rungs

/-!
# Passing rungs of both labels

Two thin rungs at nodes without a common upright are exchanged by the elementary foam, whose
scalar in the model is one.  For a thick rung one opens it into two thin ones, puts a dot on one,
passes both and closes again; the scalar is then a sign.

## Main definitions

* `FoamCat.Sl2.Passes`: a foam of degree zero passes one rung past another with a sign.

## Main results

* `FoamCat.Sl2.passes_of_far`: rungs of any labels at distant nodes pass each other.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K]

open Colouring in
/-- For some sign, over every region a foam of degree zero takes the rung `k` above the rung `l`
to `l` above `k` and acts on each path by that sign, the colouring between the rungs becoming
the sum modulo two of the three. -/
def Passes (x : Bool → K) (k l : Rung m) : Prop :=
  ∃ ε : ℤˣ, ∀ b : Option (Labels m), ∃ g ∈ foamCells b [k, l] [l, k], g ∈ degreePart 0 ∧
    ∀ L M R, IsPath fits rungMove b [k, l] [L, M, R] →
      pathOp ℤ (genOp x) g (Finsupp.single [L, M, R] 1) =
        ((ε : ℤ) : K) • Finsupp.single [L, xor₃ L R M, R] 1

namespace Colouring

variable {x : Bool → K} {a : Step m} {l : Rung m} {p q : Bool} {L M R : Colouring m}

/-- A rung changes nothing at the uprights of a step at a distant node. -/
theorem eq_of_far (h : rungMove l M R) (hne : a.2 ≠ l.step.2) (hfar : ¬ a.Near l.step) (c : Bool) :
    M c a.source = R c a.source ∧ M c a.target = R c a.target := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Step.uprights_ne hne hfar
  cases l with
  | single b =>
    obtain ⟨p, -, rfl⟩ := h
    exact ⟨move_of_site h₁ h₂, move_of_site h₃ h₄⟩
  | double b =>
    obtain ⟨p, -, -, rfl⟩ := h
    exact ⟨(move_of_site h₁ h₂).trans (move_of_site h₁ h₂),
      (move_of_site h₃ h₄).trans (move_of_site h₃ h₄)⟩

/-- Where two colourings agree at a step, a move of the one is that of the other, read through
the sum modulo two. -/
theorem xor₃_move (h : ∀ c, M c a.source = R c a.source ∧ M c a.target = R c a.target) :
    xor₃ (move a p M) R M = move a p R := by
  funext c u
  by_cases hs : u = a.source
  · subst hs
    simp only [xor₃, move, (h c).1]
    cases R c a.source <;> split_ifs <;> rfl
  · by_cases ht : u = a.target
    · subst ht
      simp only [xor₃, move, (h c).2]
      cases R c a.target <;> split_ifs <;> rfl
    · simp only [xor₃, move_of_site hs ht]
      cases M c u <;> cases R c u <;> rfl

/-- The same for both pigments. -/
theorem xor₃_move_both
    (h : ∀ c, M c a.source = R c a.source ∧ M c a.target = R c a.target) :
    xor₃ (move a (!p) (move a p M)) R M = move a (!p) (move a p R) := by
  funext c u
  by_cases hs : u = a.source
  · subst hs
    simp only [xor₃, move, (h c).1]
    cases R c a.source <;> split_ifs <;> rfl
  · by_cases ht : u = a.target
    · subst ht
      simp only [xor₃, move, (h c).2]
      cases R c a.target <;> split_ifs <;> rfl
    · simp only [xor₃, move_of_site hs ht]
      cases M c u <;> cases R c u <;> rfl

/-- A pigment can move where it can on a colouring that agrees at the step. -/
theorem canMove_of_agree (h : ∀ c, M c a.source = R c a.source ∧ M c a.target = R c a.target)
    (hp : CanMove a p M) : CanMove a p R :=
  ⟨(h p).1.symm.trans hp.1, (h p).2.symm.trans hp.2⟩

/-- Where a foam sends a path to a sign times a list, that list is a path. -/
theorem isPath_of_apply_eq {B : Option (Labels m)} {u v : List (Rung m)} {g : Cell m}
    {s t : List (Colouring m)} {ε : ℤˣ} (hg : g ∈ foamCells B u v)
    (hs : IsPath fits rungMove B u s)
    (h : pathOp ℤ (genOp x) g (Finsupp.single s 1) = ((ε : ℤ) : K) • Finsupp.single t 1) :
    IsPath fits rungMove B v t := by
  have hm := pathOp_mem_paths fits_step (genOp_mem (x := x)) hg
    (Finsupp.single_mem_supported K (1 : K) (show s ∈ {s | IsPath fits rungMove B u s} from hs))
  rw [h, Finsupp.mem_supported] at hm
  refine hm (Finsupp.mem_support_iff.2 ?_)
  rcases Int.units_eq_one_or ε with e | e <;> simp [e]

/-- The scalar of opening, dotting and closing a thick rung. -/
theorem sum_split_dot_merge (hx : x false ≠ x true) (a : Step m) :
    ∑ r, splitCoeff x a r * x r * mergeCoeff x a r = ((a.1 : ℤ) : K) := by
  have hd : x true - x false ≠ 0 := sub_ne_zero.2 hx.symm
  simp only [Fintype.sum_bool, mul_right_comm _ (x _), split_mul_merge]
  rw [show diff x false = -diff x true from diff_not true]
  have hd' : diff x true = x true - x false := rfl
  rw [hd', inv_neg]
  field_simp
  ring

end Colouring

open Colouring

variable {x : Bool → K}

/-- Thin rungs at distant nodes. -/
theorem passes_single (a b : Step m) (hne : a.2 ≠ b.2) (hfar : ¬ a.Near b) :
    Passes x (.single a) (.single b) := by
  refine ⟨1, fun B => ⟨foamCell B [] (.exchange a b) [], ?_, ?_, fun L M R hs => ?_⟩⟩
  · exact foamCell_mem_of_eq (p := .exchange a b) rfl rfl
  · exact mem_homogeneousPart_of_eq exchange_mem (if_neg fun h => hfar h.2)
  · obtain ⟨p, q, R', hq, hp, e⟩ := isChain_pair_iff.1 hs.1
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hagree := eq_of_far (a := a) (l := .single b) ⟨q, hq, rfl⟩ hne hfar
    rw [pathOp_foamCell (x := x) (u := []) (v := []) (.exchange a b) hs, xor₃_move (hagree)]
    rw [show labelOp (pieceOp x) ([] : List (Rung m)).length ([] : List (Rung m)).length
        (.exchange a b) (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
      labelOp_exchange (pre := []) (post := []) hne hq rfl hp rfl rfl rfl,
      if_pos (show IndepMove a p b q from Or.inr hfar)]
    simp only [Step.Near, not_or] at hfar
    simp [exchangeCoeff, hfar.1, hfar.2]

/-- A thick rung above, from a thin one. -/
theorem Passes.double_left (hx : x false ≠ x true) {a : Step m} {l : Rung m}
    (hne : a.2 ≠ l.step.2) (hfar : ¬ a.Near l.step) (h : Passes x (.single a) l) :
    Passes x (.double a) l := by
  obtain ⟨ε, h⟩ := h
  refine ⟨a.1, fun B => ?_⟩
  obtain ⟨g₁, hg₁, hd₁, hop₁⟩ := h B
  obtain ⟨g₂, hg₂, hd₂, hop₂⟩ := h (wordAct Rung.act [Rung.single a] B)
  let ρ := foamCell B [] (.split a) [l] * foamCell B [.single a] (.rungDot a) [l] *
    whisk ℤ [Rung.single a] [] g₁ * whisk ℤ [] [Rung.single a] g₂ *
    foamCell B [l] (.merge a) []
  refine ⟨ρ, ?_, ?_, fun L M R hs => ?_⟩
  · have h₁ : foamCell B [] (.split a) [l] ∈
        foamCells B [.double a, l] [.single a, .single a, l] :=
      foamCell_mem_of_eq (p := .split a) rfl rfl
    have h₂ : foamCell B [.single a] (.rungDot a) [l] ∈
        foamCells B [.single a, .single a, l] [.single a, .single a, l] :=
      foamCell_mem_of_eq (p := .rungDot a) rfl rfl
    have h₃ : whisk ℤ [Rung.single a] [] g₁ ∈
        foamCells B [.single a, .single a, l] [.single a, l, .single a] :=
      by
        have h := whisk_mem_cells (a := B) [Rung.single a] [] hg₁
        simp only [List.cons_append, List.nil_append, List.append_nil] at h
        exact h
    have h₄ : whisk ℤ [] [Rung.single a] g₂ ∈
        foamCells B [.single a, l, .single a] [l, .single a, .single a] :=
      by
        have h := whisk_mem_cells (a := B) [] [Rung.single a] hg₂
        simp only [List.cons_append, List.nil_append] at h
        exact h
    have h₅ : foamCell B [l] (.merge a) [] ∈
        foamCells B [l, .single a, .single a] [l, .double a] :=
      foamCell_mem_of_eq (p := .merge a) rfl rfl
    exact mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells h₁ h₂) h₃) h₄) h₅
  · exact mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl) rungDot_mem)
        (whisk_mem_homogeneousPart _ _ hd₁)) (whisk_mem_homogeneousPart _ _ hd₂))
        (foamCell_mem (d := -1) fun _ _ => rfl)) (by norm_num)
  · obtain ⟨⟨c, d, s', e, ⟨q, hq, hq', hL⟩, hl⟩, R', hR', hok⟩ := hs
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain rfl : R = R' := by simpa using hR'
    subst hL
    obtain ⟨c, d, s', e, hl, -⟩ := hl
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    have hagree := eq_of_far hl hne hfar
    have hM : ∀ r, CanMove a r M := canMove_both hq hq'
    have hR : ∀ r, CanMove a r R := fun r => canMove_of_agree hagree (hM r)
    have hstage : ∀ r,
        pathOp ℤ (genOp x) (whisk ℤ [Rung.single a] [] g₁ * whisk ℤ [] [Rung.single a] g₂ *
          foamCell B [l] (.merge a) [])
          (Finsupp.single [move a (!r) (move a r M), move a r M, M, R] 1) =
        mergeCoeff x a r • Finsupp.single
          [move a (!r) (move a r M), move a (!r) (move a r R), R] 1 := by
      intro r
      have h₁ : IsPath fits rungMove B [Rung.single a, l] [move a r M, M, R] :=
        ⟨⟨_, _, _, rfl, ⟨r, hM r, rfl⟩, _, _, _, rfl, hl, R, rfl⟩, R, rfl, hok⟩
      have e₁ : pathOp ℤ (genOp x) (whisk ℤ [Rung.single a] [] g₁)
          (Finsupp.single [move a (!r) (move a r M), move a r M, M, R] 1) =
          ((ε : ℤ) : K) •
            Finsupp.single [move a (!r) (move a r M), move a r M, move a r R, R] 1 := by
        have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [Rung.single a] []
          (pre := [move a (!r) (move a r M)]) (post := []) rfl rfl g₁)
          (Finsupp.single [move a r M, M, R] 1)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hop₁ _ _ _ h₁, xor₃_move hagree, map_smul,
          embed_single, embed_single] at h
        simpa using h
      have hpath : IsPath fits rungMove B [l, Rung.single a] [move a r M, move a r R, R] :=
        isPath_of_apply_eq hg₁ h₁ ((hop₁ _ _ _ h₁).trans (by rw [xor₃_move hagree]))
      obtain ⟨⟨c, d, s', e, hl', -⟩, -⟩ := hpath
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have h₂ : IsPath fits rungMove (wordAct Rung.act [Rung.single a] B) [Rung.single a, l]
          [move a (!r) (move a r M), move a r M, move a r R] := by
        refine ⟨⟨_, _, _, rfl, ⟨!r, (canMove_move_of_ne (Bool.not_ne_self r)).2 (hM _), rfl⟩,
          _, _, _, rfl, hl', _, rfl⟩, _, rfl, ?_⟩
        exact fits_step (.single a) _ _ R ⟨r, hR r, rfl⟩ hok
      have hagree' : ∀ c, move a r M c a.source = move a r R c a.source ∧
          move a r M c a.target = move a r R c a.target := fun c => by
        simp only [move, (hagree c).1, (hagree c).2, and_self]
      have e₂ : pathOp ℤ (genOp x) (whisk ℤ [] [Rung.single a] g₂)
          (Finsupp.single [move a (!r) (move a r M), move a r M, move a r R, R] 1) =
          ((ε : ℤ) : K) • Finsupp.single
            [move a (!r) (move a r M), move a (!r) (move a r R), move a r R, R] 1 := by
        have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [] [Rung.single a]
          (pre := []) (post := [R]) rfl rfl g₂)
          (Finsupp.single [move a (!r) (move a r M), move a r M, move a r R] 1)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hop₂ _ _ _ h₂, xor₃_move hagree',
          map_smul, embed_single, embed_single] at h
        simpa using h
      have e₃ : pathOp ℤ (genOp x) (foamCell B [l] (.merge a) [])
          (Finsupp.single [move a (!r) (move a r M), move a (!r) (move a r R), move a r R, R] 1) =
          mergeCoeff x a r • Finsupp.single
            [move a (!r) (move a r M), move a (!r) (move a r R), R] 1 := by
        have hl'' : rungMove l (move a (!r) (move a r M)) (move a (!r) (move a r R)) := by
          obtain ⟨⟨c, d, s', e, hl'', -⟩, -⟩ := isPath_of_apply_eq hg₂ h₂
            ((hop₂ _ _ _ h₂).trans (by rw [xor₃_move hagree']))
          simp only [List.cons.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          exact hl''
        have hc : IsPath fits rungMove B ([l] ++ [Rung.single a, .single a] ++ [])
            [move a (!r) (move a r M), move a (!r) (move a r R), move a r R, R] :=
          ⟨⟨_, _, _, rfl, hl'', _, _, _, rfl,
            ⟨!r, (canMove_move_of_ne (Bool.not_ne_self r)).2 (hR _), rfl⟩,
            _, _, _, rfl, ⟨r, hR r, rfl⟩, R, rfl⟩, R, rfl, hok⟩
        rw [pathOp_foamCell (x := x) (.merge a) hc]
        exact labelOp_merge (pre := [move a (!r) (move a r M)]) (post := []) (hR r) (hR _) rfl rfl
          rfl rfl
      rw [pathOp_mul, pathOp_mul, LinearMap.comp_apply, LinearMap.comp_apply, e₁, map_smul, e₂,
        map_smul, map_smul, e₃, smul_smul, smul_smul]
      congr 1
      rcases Int.units_eq_one_or ε with e | e <;> simp [e]
    have e₀ : pathOp ℤ (genOp x) (foamCell B [] (.split a) [l] *
          foamCell B [.single a] (.rungDot a) [l])
        (Finsupp.single [move a (!q) (move a q M), M, R] 1) =
        ∑ r, (splitCoeff x a r * x r) •
          Finsupp.single [move a (!q) (move a q M), move a r M, M, R] 1 := by
      have hpath : IsPath fits rungMove B ([] ++ [Rung.double a] ++ [l])
          [move a (!q) (move a q M), M, R] :=
        ⟨⟨_, _, _, rfl, ⟨q, hq, hq', rfl⟩, _, _, _, rfl, hl, R, rfl⟩, R, rfl, hok⟩
      rw [pathOp_mul, LinearMap.comp_apply, pathOp_foamCell (x := x) (.split a) hpath,
        show labelOp (pieceOp x) ([] : List (Rung m)).length [l].length (.split a)
            (Finsupp.single [move a (!q) (move a q M), M, R] 1) = _ from
          labelOp_split (pre := []) (post := [R]) hq hq' rfl rfl rfl, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.cons_append, List.nil_append, map_smul]
      have hc : IsPath fits rungMove B ([Rung.single a] ++ [Rung.single a] ++ [l])
          [move a (!q) (move a q M), move a r M, M, R] :=
        ⟨⟨_, _, _, rfl,
          ⟨!r, (canMove_move_of_ne (Bool.not_ne_self r)).2 (hM _), move_both r⟩,
          _, _, _, rfl, ⟨r, hM r, rfl⟩, _, _, _, rfl, hl, R, rfl⟩, R, rfl, hok⟩
      rw [pathOp_foamCell (x := x) (.rungDot a) hc,
        show labelOp (pieceOp x) [Rung.single a].length [l].length (.rungDot a)
            (Finsupp.single [move a (!q) (move a q M), move a r M, M, R] 1) = _ from
          labelOp_rungDot (pre := [move a (!q) (move a q M)]) (post := [R]) (hM r) rfl rfl rfl,
        smul_smul]
      rfl
    show pathOp ℤ (genOp x) ρ _ = _
    simp only [ρ, mul_assoc]
    rw [← mul_assoc (foamCell B [] (.split a) [l]), pathOp_mul, LinearMap.comp_apply, e₀, map_sum,
      xor₃_move_both hagree, ← sum_split_dot_merge hx a, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, move_both (R := M) (q := q) r, ← mul_assoc, hstage r, smul_smul,
      move_both (R := R) (q := q) r]

/-- A thick rung below, from a thin one. -/
theorem Passes.double_right (hx : x false ≠ x true) {a : Step m} {k : Rung m}
    (hne : a.2 ≠ k.step.2) (hfar : ¬ a.Near k.step) (h : Passes x k (.single a)) :
    Passes x k (.double a) := by
  obtain ⟨ε, h⟩ := h
  refine ⟨a.1, fun B => ?_⟩
  obtain ⟨g₁, hg₁, hd₁, hop₁⟩ := h (wordAct Rung.act [Rung.single a] B)
  obtain ⟨g₂, hg₂, hd₂, hop₂⟩ := h B
  let ρ := foamCell B [k] (.split a) [] * foamCell B [k, .single a] (.rungDot a) [] *
    whisk ℤ [] [Rung.single a] g₁ * whisk ℤ [Rung.single a] [] g₂ *
    foamCell B [] (.merge a) [k]
  refine ⟨ρ, ?_, ?_, fun L M R hs => ?_⟩
  · have h₁ : foamCell B [k] (.split a) [] ∈
        foamCells B [k, .double a] [k, .single a, .single a] :=
      foamCell_mem_of_eq (p := .split a) rfl rfl
    have h₂ : foamCell B [k, .single a] (.rungDot a) [] ∈
        foamCells B [k, .single a, .single a] [k, .single a, .single a] :=
      foamCell_mem_of_eq (p := .rungDot a) rfl rfl
    have h₃ : whisk ℤ [] [Rung.single a] g₁ ∈
        foamCells B [k, .single a, .single a] [.single a, k, .single a] := by
      have h := whisk_mem_cells (a := B) [] [Rung.single a] hg₁
      simp only [List.cons_append, List.nil_append] at h
      exact h
    have h₄ : whisk ℤ [Rung.single a] [] g₂ ∈
        foamCells B [.single a, k, .single a] [.single a, .single a, k] := by
      have h := whisk_mem_cells (a := B) [Rung.single a] [] hg₂
      simp only [List.cons_append, List.nil_append] at h
      exact h
    have h₅ : foamCell B [] (.merge a) [k] ∈
        foamCells B [.single a, .single a, k] [.double a, k] :=
      foamCell_mem_of_eq (p := .merge a) rfl rfl
    exact mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells h₁ h₂) h₃) h₄) h₅
  · exact mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl) rungDot_mem)
        (whisk_mem_homogeneousPart _ _ hd₁)) (whisk_mem_homogeneousPart _ _ hd₂))
        (foamCell_mem (d := -1) fun _ _ => rfl)) (by norm_num)
  · obtain ⟨⟨c, d, s', e, hk, hl⟩, R', hR', hok⟩ := hs
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain rfl : R = R' := by simpa using hR'
    obtain ⟨c, d, s', e, ⟨q, hq, hq', hM⟩, -⟩ := hl
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    subst hM
    have hR : ∀ r, CanMove a r R := canMove_both hq hq'
    have hstage : ∀ r,
        pathOp ℤ (genOp x) (whisk ℤ [] [Rung.single a] g₁ * whisk ℤ [Rung.single a] [] g₂ *
          foamCell B [] (.merge a) [k])
          (Finsupp.single [L, move a (!r) (move a r R), move a r R, R] 1) =
        mergeCoeff x a r •
          Finsupp.single [L, xor₃ L R (move a (!r) (move a r R)), R] 1 := by
      intro r
      obtain ⟨N, hN⟩ : ∃ N, N = move a r R := ⟨_, rfl⟩
      obtain ⟨M, hMN⟩ : ∃ M, M = move a (!r) N := ⟨_, rfl⟩
      rw [← hN, ← hMN]
      have hNc : CanMove a (!r) N := hN ▸ (canMove_move_of_ne (Bool.not_ne_self r)).2 (hR _)
      have hkL : rungMove k L M := by
        rwa [move_both (R := R) (q := q) r, ← hN, ← hMN] at hk
      have h₁ : IsPath fits rungMove (wordAct Rung.act [Rung.single a] B) [k, Rung.single a]
          [L, M, N] :=
        ⟨⟨_, _, _, rfl, hkL, _, _, _, rfl, ⟨!r, hNc, hMN⟩, N, rfl⟩, N, rfl,
          fits_step (.single a) _ _ R ⟨r, hR r, hN⟩ hok⟩
      obtain ⟨P, hP⟩ : ∃ P, xor₃ L N M = P := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, xor₃ L R M = Q := ⟨_, rfl⟩
      rw [hQ]
      obtain ⟨⟨c, d, s', e, ⟨t', ht', hLP⟩, hPN⟩, -⟩ :=
        isPath_of_apply_eq hg₁ h₁ ((hop₁ _ _ _ h₁).trans (by rw [hP]))
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨c, d, s', e, hkP, -⟩ := hPN
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have h₂ : IsPath fits rungMove B [k, Rung.single a] [P, N, R] :=
        ⟨⟨_, _, _, rfl, hkP, _, _, _, rfl, ⟨r, hR r, hN⟩, R, rfl⟩, R, rfl, hok⟩
      have hPQ : xor₃ P R N = Q := by
        rw [← hP, ← hQ]
        funext c u
        show xor (xor (xor (xor (L c u) (N c u)) (M c u)) (R c u)) (N c u) =
          xor (xor (L c u) (R c u)) (M c u)
        cases L c u <;> cases N c u <;> cases M c u <;> cases R c u <;> rfl
      obtain ⟨⟨c, d, s', e, ⟨t, ht, hPQ'⟩, hQR⟩, -⟩ :=
        isPath_of_apply_eq hg₂ h₂ ((hop₂ _ _ _ h₂).trans (by rw [hPQ]))
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨c, d, s', e, hkQ, -⟩ := hQR
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have hQr : CanMove a r Q := ⟨(eq_of_far hkQ hne hfar r).1.trans (hR r).1,
        (eq_of_far hkQ hne hfar r).2.trans (hR r).2⟩
      obtain rfl : t = r := by
        by_contra hne'
        have h := (eq_of_far hkP hne hfar r).2
        rw [hPQ', move_of_ne (Ne.symm hne'), hQr.2, hN, move_target] at h
        exact Bool.false_ne_true h
      obtain rfl : t' = !t := Bool.eq_not_of_ne (ne_of_canMove_move (hPQ' ▸ ht'))
      have e₁ : pathOp ℤ (genOp x) (whisk ℤ [] [Rung.single a] g₁)
          (Finsupp.single [L, M, N, R] 1) = ((ε : ℤ) : K) • Finsupp.single [L, P, N, R] 1 := by
        have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [] [Rung.single a]
          (pre := []) (post := [R]) rfl rfl g₁) (Finsupp.single [L, M, N] 1)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hop₁ _ _ _ h₁, hP, map_smul, embed_single,
          embed_single] at h
        simpa using h
      have e₂ : pathOp ℤ (genOp x) (whisk ℤ [Rung.single a] [] g₂)
          (Finsupp.single [L, P, N, R] 1) = ((ε : ℤ) : K) • Finsupp.single [L, P, Q, R] 1 := by
        have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (genOp x) [Rung.single a] []
          (pre := [L]) (post := []) rfl rfl g₂) (Finsupp.single [P, N, R] 1)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hop₂ _ _ _ h₂, hPQ, map_smul, embed_single,
          embed_single] at h
        simpa using h
      have e₃ : pathOp ℤ (genOp x) (foamCell B [] (.merge a) [k])
          (Finsupp.single [L, P, Q, R] 1) = mergeCoeff x a t • Finsupp.single [L, Q, R] 1 := by
        have hc : IsPath fits rungMove B ([] ++ [Rung.single a, .single a] ++ [k]) [L, P, Q, R] :=
          ⟨⟨_, _, _, rfl, ⟨_, ht', hLP⟩, _, _, _, rfl, ⟨t, hQr, hPQ'⟩,
            _, _, _, rfl, hkQ, R, rfl⟩, R, rfl, hok⟩
        rw [pathOp_foamCell (x := x) (.merge a) hc]
        exact labelOp_merge (pre := []) (post := [R]) hQr
          ((canMove_move_of_ne (Bool.not_ne_self t)).1 (hPQ' ▸ ht')) hPQ' hLP rfl rfl
      rw [pathOp_mul, pathOp_mul, LinearMap.comp_apply, LinearMap.comp_apply, e₁, map_smul, e₂,
        map_smul, map_smul, e₃, smul_smul, smul_smul]
      congr 1
      rcases Int.units_eq_one_or ε with e | e <;> simp [e]
    have e₀ : pathOp ℤ (genOp x) (foamCell B [k] (.split a) [] *
          foamCell B [k, .single a] (.rungDot a) [])
        (Finsupp.single [L, move a (!q) (move a q R), R] 1) =
        ∑ r, (splitCoeff x a r * x r) •
          Finsupp.single [L, move a (!q) (move a q R), move a r R, R] 1 := by
      have hpath : IsPath fits rungMove B ([k] ++ [Rung.double a] ++ [])
          [L, move a (!q) (move a q R), R] :=
        ⟨⟨_, _, _, rfl, hk, _, _, _, rfl, ⟨q, hq, hq', rfl⟩, R, rfl⟩, R, rfl, hok⟩
      rw [pathOp_mul, LinearMap.comp_apply, pathOp_foamCell (x := x) (.split a) hpath,
        show labelOp (pieceOp x) [k].length ([] : List (Rung m)).length (.split a)
            (Finsupp.single [L, move a (!q) (move a q R), R] 1) = _ from
          labelOp_split (pre := [L]) (post := []) hq hq' rfl rfl rfl, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.cons_append, List.nil_append, map_smul]
      have hc : IsPath fits rungMove B ([k, Rung.single a] ++ [Rung.single a] ++ [])
          [L, move a (!q) (move a q R), move a r R, R] :=
        ⟨⟨_, _, _, rfl, hk, _, _, _, rfl,
          ⟨!r, (canMove_move_of_ne (Bool.not_ne_self r)).2 (hR _), move_both r⟩,
          _, _, _, rfl, ⟨r, hR r, rfl⟩, R, rfl⟩, R, rfl, hok⟩
      rw [pathOp_foamCell (x := x) (.rungDot a) hc,
        show labelOp (pieceOp x) [k, Rung.single a].length ([] : List (Rung m)).length (.rungDot a)
            (Finsupp.single [L, move a (!q) (move a q R), move a r R, R] 1) = _ from
          labelOp_rungDot (pre := [L, move a (!q) (move a q R)]) (post := []) (hR r) rfl rfl rfl,
        smul_smul]
      rfl
    show pathOp ℤ (genOp x) ρ _ = _
    simp only [ρ, mul_assoc]
    rw [← mul_assoc (foamCell B [k] (.split a) []), pathOp_mul, LinearMap.comp_apply, e₀, map_sum,
      ← sum_split_dot_merge hx a, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, move_both (R := R) (q := q) r, ← mul_assoc, hstage r, smul_smul]

/-- **Rungs of both labels at distant nodes pass each other by a sign.** -/
theorem passes_of_far (hx : x false ≠ x true) (k l : Rung m) (hne : k.step.2 ≠ l.step.2)
    (hfar : ¬ k.step.Near l.step) : Passes x k l := by
  have key : ∀ (a : Step m) (l : Rung m), a.2 ≠ l.step.2 → ¬ a.Near l.step →
      Passes x (.single a) l := by
    intro a l hne hfar
    cases l with
    | single b => exact passes_single a b hne hfar
    | double b =>
      exact (passes_single a b hne hfar).double_right hx hne.symm fun h => hfar h.symm
  cases k with
  | single a => exact key a l hne hfar
  | double a => exact (key a l hne hfar).double_left hx hne hfar

end FoamCat.Sl2
