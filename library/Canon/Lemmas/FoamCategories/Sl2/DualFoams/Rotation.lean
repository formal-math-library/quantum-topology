/-
Dual families of foams when the top rung of a closed ladder moves to the bottom.
-/
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Basic
import Canon.Lemmas.FoamCategories.Sl2.LetterMoves

/-!
# Rotating a closed ladder

The top rung of a closed ladder can be moved to its bottom.  The foams from the trivial ladder to
the two ladders correspond: a creation, the foam between the new rungs, and an annihilation.

## Main results

* `FoamCat.Sl2.evaluation_create`, `FoamCat.Sl2.evaluation_annihilate`: the values.
* `FoamCat.Sl2.HasDualFoams.rotate_single`: a ladder has dual families if it has them with the top
  rung moved to the bottom.
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

open Colouring

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {ℓ ℓ' : Labels m}
  {u z : List (Rung m)} {a : Step m} {p : Bool} {L R : Colouring m} {pre : List (Colouring m)}

variable (x a p R) in
/-- The factor of the creation of a rung and its opposite for the pigment `p` that moves. -/
def cupFactor : K := if R (!p) a.source then across x a p (!p) else 1

variable (x a p R) in
/-- The factor of the annihilation of a rung and its opposite for the pigment `p` that moves. -/
def capFactor : K := if R (!p) a.target then (across x a (!p) p)⁻¹ else 1

/-- The factors of a creation and of an annihilation do not vanish. -/
theorem cupFactor_mul_capFactor_ne_zero (hx : x false ≠ x true) :
    cupFactor x a p R * capFactor x a p R ≠ 0 := by
  have h : ∀ {s t : Bool}, s ≠ t → across x a t s ≠ 0 := fun {s t} hst => by
    refine mul_ne_zero ?_ (sub_ne_zero.2 ?_)
    · rcases Int.units_eq_one_or a.1 with e | e <;> simp [e]
    · cases s <;> cases t <;> simp_all [eq_comm]
  unfold cupFactor capFactor
  split_ifs <;> simp [h]

/-- The colourings of a rung after its opposite that is created on the colouring `R`. -/
theorem isChain_digon (hp : CanMove a.reverse p R) :
    IsChain rungMove [.single a, .single a.reverse] [R, move a.reverse p R, R] :=
  ⟨_, _, _, rfl, ⟨p, canMove_move_reverse, (move_move_reverse hp).symm⟩, _, _, _, rfl, ⟨p, hp, rfl⟩,
    _, rfl⟩

/-- The value of a creation at the bottom of a ladder. -/
theorem evaluation_create (hR : labels R = ℓ) (hpre : pre.length = u.length) :
    evaluation x (foamCell (some ℓ) u (.create a) []) (single (pre ++ [R]) 1) =
      ∑ p, if CanMove a.reverse p R then
        cupFactor x a p R • single (pre ++ [R, move a.reverse p R, R]) 1 else 0 := by
  subst hR
  have hv : wordAct Rung.act [] (some (labels R)) = some (labels R) := rfl
  unfold foamCell
  rw [hv]
  dsimp only
  split_ifs with hf
  · rw [evaluation, pathOp_ι, ← List.append_nil (pre ++ [R])]
    refine (labelOp_single_context (t := [R]) (post := []) _ _ hpre rfl).trans ?_
    simp only [pieceValue, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp [embed_single, cupFactor, *]
  · rw [evaluation, map_zero, LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun p _ => if_neg fun hp => hf ?_).symm
    have h := wordAct_labels (isChain_digon hp) rfl rfl
    exact ⟨rfl, h.symm, trivial⟩

/-- The value of an annihilation at the bottom of a ladder. -/
theorem evaluation_annihilate (hp : CanMove a.reverse p R) (hR : labels R = ℓ)
    (hpre : pre.length = u.length) :
    evaluation x (foamCell (some ℓ) u (.annihilate a) [])
        (single (pre ++ [L, move a.reverse p R, R]) 1) =
      if L = R then capFactor x a p R • single (pre ++ [R]) 1 else 0 := by
  subst hR
  have hv : wordAct Rung.act [] (some (labels R)) = some (labels R) := rfl
  unfold foamCell
  rw [hv]
  dsimp only
  split_ifs with hf h h
  · subst h
    rw [evaluation, pathOp_ι, ← List.append_nil (pre ++ _)]
    refine (labelOp_single_context (t := [L, move a.reverse p L, L]) (post := []) _ _ hpre
      rfl).trans ?_
    simp only [pieceValue]
    rw [sum_eq_single_pigment p fun q hq => if_neg fun e => hq (move_inj_pigment hp e.2).symm,
      if_pos ⟨trivial, rfl⟩, embed_single, capFactor, Finsupp.smul_single, smul_eq_mul, mul_one,
      List.append_nil]
  · rw [evaluation, pathOp_ι, ← List.append_nil (pre ++ _)]
    refine (labelOp_single_context (t := [L, move a.reverse p R, R]) (post := []) _ _ hpre
      rfl).trans ?_
    simp [pieceValue, h]
  · subst h
    have h := wordAct_labels (isChain_digon hp) rfl rfl
    exact absurd ⟨Option.isSome_iff_exists.2 ⟨_, h⟩, h.trans rfl, trivial⟩ hf
  · simp [evaluation]

/-- The weight of the spheres on the two sides of a rung. -/
theorem sphereWeight_move (hx : x false ≠ x true) (hp : CanMove a.reverse p R) :
    sphereWeight x R * (cupFactor x a p R * capFactor x a p R) ^ 2 =
      (-1) ^ (number R a.source + number R a.target + 1) *
        sphereWeight x (move a.reverse p R) := by
  classical
  obtain ⟨h₁, h₂⟩ := canMove_reverse_iff.1 hp
  set M := move a.reverse p R with hM
  let f : Colouring m → Fin m → K := fun R j =>
    if R false j = R true j then 1 else (x (R true j) - x (!R true j))⁻¹
  have hst := a.source_ne_target
  have split : ∀ R, sphereWeight x R = f R a.source * (f R a.target *
      ∏ j ∈ (Finset.univ.erase a.source).erase a.target, f R j) := fun R => by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hst.symm, Finset.mem_univ _⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    rfl
  have rest : ∏ j ∈ (Finset.univ.erase a.source).erase a.target, f M j =
      ∏ j ∈ (Finset.univ.erase a.source).erase a.target, f R j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_erase] at hj
    have h : ∀ c, M c j = R c j := fun c => move_of_site (by simpa [Step.source_reverse] using hj.1)
      (by simpa [Step.target_reverse] using hj.2.1)
    simp only [f, h]
  have h₃ : M p a.source = true := by
    simpa [Step.target_reverse] using move_target (a := a.reverse) (p := p) (R := R)
  have h₄ : M p a.target = false := by
    simpa [Step.source_reverse] using move_source (a := a.reverse) (p := p) (R := R)
  have h₅ : ∀ j, M (!p) j = R (!p) j := fun j => move_of_ne (by simp) j
  have hd : x p - x (!p) ≠ 0 := by
    cases p
    exacts [sub_ne_zero.2 hx, sub_ne_zero.2 hx.symm]
  have ha : ((a.1 : ℤ) : K) ^ 2 = 1 := by
    rcases Int.units_eq_one_or a.1 with e | e <;> simp [e]
  have hf : ∀ (R : Colouring m) j, f R j = if R p j = R (!p) j then 1 else
      if R p j then (x p - x (!p))⁻¹ else (-(x p - x (!p)))⁻¹ := fun R j => by
    cases p <;> cases h : R false j <;> cases h' : R true j <;> simp [f, h, h']
  have hn : ∀ j, number R j = (R p j).toNat + (R (!p) j).toNat := fun j => by
    cases p
    exacts [rfl, add_comm _ _]
  have key : f R a.source * f R a.target * (cupFactor x a p R * capFactor x a p R) ^ 2 =
      (-1) ^ (number R a.source + number R a.target + 1) * (f M a.source * f M a.target) := by
    have hc : x (!p) - x p = -(x p - x (!p)) := (neg_sub _ _).symm
    simp only [hf, hn, h₁, h₂, h₃, h₄, h₅, cupFactor, capFactor, across, hc]
    generalize x p - x (!p) = d at hd
    cases R (!p) a.source <;> cases R (!p) a.target <;>
      simp [mul_pow, ha, hd] <;> field_simp
  rw [split R, split M, rest]
  linear_combination (∏ j ∈ (Finset.univ.erase a.source).erase a.target, f R j) * key

/-- The foam to the ladder with the rung on top, for a foam to the one with the rung below. -/
def rotateTo (ℓ : Labels m) (a : Step m) (z : List (Rung m)) (e : Cell m) : Cell m :=
  foamCell (some ℓ) [] (.create a) [] * (whisk ℤ [.single a] [.single a.reverse] e *
    foamCell (some ℓ) (.single a :: z) (.annihilate a) [])

/-- The foam from the ladder with the rung on top, for a foam from the one with the rung below. -/
def rotateFrom (ℓ : Labels m) (a : Step m) (z : List (Rung m)) (g : Cell m) : Cell m :=
  foamCell (some ℓ) (.single a :: z) (.create a) [] *
    (whisk ℤ [.single a] [.single a.reverse] g * foamCell (some ℓ) [] (.annihilate a) [])

/-- The ends of the rotated foam. -/
theorem rotateTo_mem (ha : (Rung.single a).act (some ℓ') = some ℓ) {e : Cell m}
    (he : e ∈ foamCells (some ℓ') [] (z ++ [.single a])) :
    rotateTo ℓ a z e ∈ foamCells (some ℓ) [] (.single a :: z) :=
  mul_mem_cells (y := [.single a, .single a.reverse]) (foamCell_mem_of_eq (by simp) (by simp))
    (mul_mem_cells (y := .single a :: z ++ [.single a, .single a.reverse])
      (Hom₂.whisk_mem_cells_of_eq _ _ (wordAct_singleton (act_rev (l := .single a) ha))
        (by simp [Rung.rev]) (by simp [Rung.rev]) he)
      (foamCell_mem_of_eq (by simp) (by simp)))

/-- The ends of the rotated foam. -/
theorem rotateFrom_mem (ha : (Rung.single a).act (some ℓ') = some ℓ) {g : Cell m}
    (hg : g ∈ foamCells (some ℓ') (z ++ [.single a]) []) :
    rotateFrom ℓ a z g ∈ foamCells (some ℓ) (.single a :: z) [] :=
  mul_mem_cells (y := .single a :: z ++ [.single a, .single a.reverse])
    (foamCell_mem_of_eq (by simp) (by simp))
    (mul_mem_cells (y := [.single a, .single a.reverse])
      (Hom₂.whisk_mem_cells_of_eq _ _ (wordAct_singleton (act_rev (l := .single a) ha))
        (by simp [Rung.rev]) (by simp [Rung.rev]) hg)
      (foamCell_mem_of_eq (by simp) (by simp)))

/-- The labels below the top rung. -/
theorem labels_move (ha : (Rung.single a).act (some ℓ') = some ℓ) (hR : labels R = ℓ)
    (hp : CanMove a.reverse p R) : labels (move a.reverse p R) = ℓ' := by
  have e := act_single_labels hp
  rw [hR] at e
  exact (Option.some_injective _ ((act_rev (l := .single a) ha).symm.trans e)).symm

/-- The value of the rotated foam. -/
theorem evaluation_rotateTo (hR : labels R = ℓ) (e : Cell m) :
    evaluation x (rotateTo ℓ a z e) (single [R] 1) = ∑ p, if CanMove a.reverse p R then
      cupFactor x a p R • evaluation x (foamCell (some ℓ) (.single a :: z) (.annihilate a) [])
        (embed K [R] [R] (evaluation x e (single [move a.reverse p R] 1))) else 0 := by
  rw [rotateTo, evaluation_mul, ← List.nil_append [R], evaluation_create hR rfl, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [map_smul, evaluation_mul, List.nil_append, ← evaluation_whisk (u := [.single a])
      (v := [.single a.reverse]) rfl rfl, embed_single]
    rfl
  · rw [map_zero]

/-- The value of the rotated foam. -/
theorem evaluation_rotateFrom (hx : x false ≠ x true)
    (ha : (Rung.single a).act (some ℓ') = some ℓ) (hR : labels R = ℓ) (hp : CanMove a.reverse p R)
    {q : List (Colouring m)} (hq : IsChain rungMove z (q ++ [R]))
    (hh : (q ++ [R]).head? = some (move a.reverse p R)) {g : Cell m}
    (hg : g ∈ foamCells (some ℓ') (z ++ [.single a]) []) :
    evaluation x (rotateFrom ℓ a z g) (single (R :: (q ++ [R])) 1) =
      (cupFactor x a p R * capFactor x a p R *
        evaluation x g (single (q ++ [R, move a.reverse p R]) 1) [move a.reverse p R]) •
          single [R] 1 := by
  have hlen : (R :: q).length = (Rung.single a :: z).length := by simpa using hq.length_eq
  have hpath : ∀ {p'}, CanMove a.reverse p' R → IsPath fits rungMove (some ℓ') (z ++ [.single a])
      (q ++ [R, move a.reverse p' R]) := fun {p'} h => ⟨isChain_append_iff.2 ⟨q, R, _, rfl, hq,
    isChain_single_iff.2 ⟨p', _, canMove_move_reverse, by rw [move_move_reverse h]⟩⟩, _, by simp,
      congrArg some (labels_move ha hR h).symm⟩
  have hw : ∀ {p'}, evaluation x (whisk ℤ [.single a] [.single a.reverse] g)
      (single (R :: q ++ [R, move a.reverse p' R, R]) 1) =
        embed K [R] [R] (evaluation x g (single (q ++ [R, move a.reverse p' R]) 1)) := by
    intro p'
    rw [← evaluation_whisk (u := [.single a]) (v := [.single a.reverse]) rfl rfl, embed_single]
    simp
  rw [rotateFrom, evaluation_mul, evaluation_mul, ← List.cons_append, evaluation_create hR hlen,
    map_sum, map_sum, sum_eq_single_pigment p]
  · have e := evaluation_annihilate (x := x) (L := R) (u := []) (pre := []) hp hR rfl
    have hk := evaluation_closed hx hg (hpath hp) (L := move a.reverse p R) (by simpa using hh)
    generalize evaluation x g _ [move a.reverse p R] = κ at hk ⊢
    rw [if_pos hp, map_smul, map_smul, hw, hk, map_smul, map_smul, embed_single]
    simp only [List.nil_append, if_pos, List.cons_append] at e ⊢
    rw [e, smul_smul, smul_smul]
    congr 1
    ring
  · intro p' hp'
    split_ifs with h
    · rw [map_smul, map_smul, hw, evaluation_eq_zero_of_open hx hg (hpath h), map_zero, map_zero,
        smul_zero]
      have h₁ : (q ++ [R, move a.reverse p' R]).head? = some (move a.reverse p R) := by
        simpa using hh
      have h₂ : (q ++ [R, move a.reverse p' R]).getLast? = some (move a.reverse p' R) := by simp
      rw [h₁, h₂]
      exact fun e => hp' (move_inj_pigment hp (Option.some_injective _ e)).symm
    · simp

/-- **The top rung of a closed ladder can move to the bottom**, if it is labelled `1`. -/
theorem HasDualFoams.rotate_single (h : HasDualFoams ℓ' (z ++ [.single a]))
    (ha : (Rung.single a).act (some ℓ') = some ℓ) : HasDualFoams ℓ (.single a :: z) := by
  obtain ⟨ι, _, e, g, he, hg, hd⟩ := h
  refine ⟨ι, inferInstance, fun i => (-1 : ℤ) ^ ((ℓ a.source : ℕ) + (ℓ a.target : ℕ) + 1) •
      rotateTo ℓ a z (e i), fun i => rotateFrom ℓ a z (g i),
    fun i => Submodule.smul_mem _ _ (rotateTo_mem ha (he i)), fun i => rotateFrom_mem ha (hg i),
    fun {K} _ {x} hx h0 c c' s hc hs hs₁ hs₂ => ?_⟩
  -- the path with its top colouring moved to the bottom
  obtain ⟨⟨p, N, s', hN, hq, rfl⟩, R, hR, hfit⟩ := hs.imp_left isChain_cons_single_iff.1
  obtain rfl : R = c' := Option.some_injective _ (hR.symm.trans hs₂)
  obtain rfl : ℓ = labels R := Option.some_injective _ hfit
  have hNR : move a p N = R := by simpa using hs₁
  have hp : CanMove a.reverse p R := hNR ▸ canMove_reverse_move
  obtain rfl : N = move a.reverse p R := by rw [← hNR, move_reverse_move hN]
  obtain ⟨q, hqR⟩ : ∃ q, move a.reverse p R :: s' = q ++ [R] :=
    List.getLast?_eq_some_iff.1 (by simpa using hs₂)
  have hh : (q ++ [R]).head? = some (move a.reverse p R) := by rw [← hqR]; rfl
  rw [hqR] at hq
  rw [hNR, hqR]
  set N := move a.reverse p R with hN
  have ht : IsPath fits rungMove (some ℓ') (z ++ [.single a]) (q ++ [R, N]) :=
    ⟨isChain_append_iff.2 ⟨q, R, _, rfl, hq, isChain_single_iff.2 ⟨p, _, canMove_move_reverse, by
      rw [move_move_reverse hp]⟩⟩, N, by simp, congrArg some (labels_move ha rfl hp).symm⟩
  have hd' : ∀ p', CanMove a.reverse p' c → ∑ i, (sphereWeight x N *
      evaluation x (g i) (single (q ++ [R, N]) 1) [N]) • evaluation x (e i)
        (single [move a.reverse p' c] 1) = if move a.reverse p' c = N then
          single (q ++ [R, N]) 1 else 0 := fun p' h =>
    hd hx h0 _ N _ (labels_move ha hc h) ht (by simpa using hh) (by simp)
  have hw := sphereWeight_move hx hp
  have hs₀ := cupFactor_mul_capFactor_ne_zero (a := a) (p := p) (R := R) hx
  have hlen : (c :: q).length = (Rung.single a :: z).length := by simpa using hq.length_eq
  calc
    _ = (cupFactor x a p R * capFactor x a p R)⁻¹ • ∑ i, (sphereWeight x N *
        evaluation x (g i) (single (q ++ [R, N]) 1) [N]) •
          evaluation x (rotateTo (labels R) a z (e i)) (single [c] 1) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evaluation_rotateFrom hx ha rfl hp hq hh (hg i), Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, evaluation_zsmul, smul_smul, smul_smul]
      congr 1
      have hσ : (-1 : K) ^ (number R a.source + number R a.target + 1) *
          (-1) ^ (number R a.source + number R a.target + 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      push_cast
      rw [eq_inv_mul_iff_mul_eq₀ hs₀, labels_val, labels_val]
      linear_combination (-1) ^ (number R a.source + number R a.target + 1) *
        evaluation x (g i) (single (q ++ [R, N]) 1) [N] * hw +
          sphereWeight x N * evaluation x (g i) (single (q ++ [R, N]) 1) [N] * hσ
    _ = (cupFactor x a p R * capFactor x a p R)⁻¹ • ∑ p', if CanMove a.reverse p' c then
        cupFactor x a p' c • evaluation x (foamCell (some (labels R)) (.single a :: z)
          (.annihilate a) []) (embed K [c] [c] (if move a.reverse p' c = N then
            single (q ++ [R, N]) 1 else 0)) else 0 := by
      congr 1
      simp_rw [evaluation_rotateTo hc, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => ?_
      by_cases h : CanMove a.reverse p' c
      · simp only [if_pos h]
        rw [← hd' p' h, map_sum, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_comm]
      · simp only [if_neg h, smul_zero, Finset.sum_const_zero]
    _ = _ := by
      have key : ∀ p', CanMove a.reverse p' c → move a.reverse p' c = N →
          evaluation x (foamCell (some (labels R)) (.single a :: z) (.annihilate a) [])
            (embed K [c] [c] (single (q ++ [R, N]) 1)) =
              if R = c then capFactor x a p' c • single (c :: (q ++ [c])) 1 else 0 :=
        fun p' h h' => by
          have e := evaluation_annihilate (x := x) (L := R) h hc hlen
          rw [h'] at e
          rw [embed_single]
          simpa using e
      rcases eq_or_ne c R with rfl | hcR
      · rw [sum_eq_single_pigment p, if_pos hp, if_pos rfl, if_pos rfl, key p hp rfl, if_pos rfl,
          smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hs₀, one_smul]
        intro p' hp'
        have hne : move a.reverse p' c ≠ N := fun e => hp' (move_inj_pigment hp e.symm).symm
        rw [if_neg hne, map_zero, map_zero, smul_zero, ite_self]
      · rw [if_neg hcR]
        refine (congrArg _ (Finset.sum_eq_zero fun p' _ => ?_)).trans (smul_zero _)
        split_ifs with h h'
        · rw [key p' h h', if_neg hcR.symm, smul_zero]
        · simp
        · rfl

end FoamCat.Sl2

end
