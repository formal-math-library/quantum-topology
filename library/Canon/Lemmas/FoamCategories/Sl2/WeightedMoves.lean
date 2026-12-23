/-
Every move of ladders is weighted in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Square
import Canon.Lemmas.FoamCategories.Sl2.RungPassing
import Canon.Lemmas.FoamCategories.Sl2.WeightedCube

/-!
# The foams of the moves

For each move of the reduction of closed ladders two foams between its sides act, colouring by
colouring, by scalars whose product is a sign, times the weight of the pigment for a circle: the
exchanges, the sideways moves, digon cups and caps, and the folds.  With the induction over
closed ladders this gives every closed web its cup and cap.

## Main results

* `FoamCat.Sl2.isWeightedMove_of_mul`: foams that compose to a sign.
* `FoamCat.Sl2.exists_weighted_moveEquiv`: every move is weighted.
* `FoamCat.Sl2.exists_cube_hasCupCap`: every closed web has a cup and a cap.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K]

open Colouring in
/-- Between words with at most one colouring for given ends, two foams of degree zero that
compose to a sign give a weighted move. -/
theorem isWeightedMove_of_mul {x : Bool → K} {μ : Labels m} {mid mid' : List (Rung m)}
    (e : MoveEquiv μ mid mid' false)
    (hsub : ∀ L M, HasLabels M μ → Subsingleton (ColouredPaths mid' L M))
    {f g : Cell m} (hf : f ∈ foamCells (some μ) mid' mid) (hfd : f ∈ degreePart 0)
    (hg : g ∈ foamCells (some μ) mid mid') (hgd : g ∈ degreePart 0) (ε : ℤˣ)
    (h : ∀ s, IsPath fits rungMove (some μ) mid' s →
      pathOp ℤ (genOp x) (f * g) (Finsupp.single s 1) = ((ε : ℤ) : K) • Finsupp.single s 1) :
    IsWeightedMove x e := by
  classical
  let σ : List (Colouring m) → List (Colouring m) := fun t =>
    if hh : ∃ s', IsChain Colouring.rungStep (mid'.map Rung.colour) s' ∧
        s'.head? = t.head? ∧ s'.getLast? = t.getLast?
    then hh.choose else t
  refine ⟨f, g, fun t => pathOp ℤ (genOp x) f (Finsupp.single (σ t) 1) t,
    fun t => pathOp ℤ (genOp x) g (Finsupp.single t 1) (σ t), ε, hf, by simpa using hfd, hg,
    by simpa using hgd, fun L M hM => ?_⟩
  have : Subsingleton (ColouredPaths mid' L M) := hsub L M hM
  have : Subsingleton (ColouredPaths mid L M) :=
    ⟨fun s t => (e L M hM).injective
      (Prod.ext (funext fun i => i.elim0) ((hsub L M hM).elim _ _))⟩
  have hσ : ∀ (s : ColouredPaths mid L M) (s' : ColouredPaths mid' L M), σ s.1 = s'.1 := by
    intro s s'
    have hh : ∃ r, IsChain Colouring.rungStep (mid'.map Rung.colour) r ∧
        r.head? = s.1.head? ∧ r.getLast? = s.1.getLast? :=
      ⟨s'.1, s'.2.1, s'.2.2.1.trans s.2.2.1.symm, s'.2.2.2.trans s.2.2.2.symm⟩
    simp only [σ, dif_pos hh]
    obtain ⟨h₁, h₂, h₃⟩ := hh.choose_spec
    exact congrArg Subtype.val ((hsub L M hM).elim (⟨hh.choose, h₁, h₂.trans s.2.2.1,
      h₃.trans s.2.2.2⟩ : ColouredPaths mid' L M) s')
  have hval : ∀ (c : K) (t : List (Colouring m)), (c • Finsupp.single t 1) t = c := fun c t => by
    simp
  constructor
  · intro s'
    have : Unique (Fin (circleCount false) → Bool) :=
      ⟨⟨fun i => i.elim0⟩, fun _ => funext (·.elim0)⟩
    set t := (e L M hM).symm (this.default, s') with ht
    obtain ⟨r, hr⟩ := exists_smul_single (x := x) hf hM s' t
    rw [Fintype.sum_unique]
    dsimp only
    rw [hσ _ s', hr]
    exact congrArg (fun c : K => c • Finsupp.single t.1 (1 : K)) (hval r t.1).symm
  · intro s
    obtain ⟨r, hr⟩ := exists_smul_single (x := x) hg hM s (e L M hM s).2
    obtain ⟨r', hr'⟩ := exists_smul_single (x := x) hf hM (e L M hM s).2 s
    dsimp only
    rw [hσ s (e L M hM s).2, hr, hr']
    refine ⟨congrArg₂ HSMul.hSMul (hval r _).symm rfl,
      (congrArg₂ HMul.hMul (hval r' _) (hval r _)).trans ?_⟩
    have hprod := h _ (isPath_of_coloured hM (e L M hM s).2)
    rw [pathOp_mul, LinearMap.comp_apply, hr', map_smul, hr, smul_smul] at hprod
    have := DFunLike.congr_fun hprod (e L M hM s).2.1
    rw [hval, hval] at this
    rw [this]
    have : IsEmpty (Fin (circleCount false)) := Fin.isEmpty
    simp [cupWeight]

namespace Colouring

variable {x : Bool → K} {a : Step m} {l k : Rung m} {L M R : Colouring m}

/-- A rung takes a pigment from its source and puts it on its target, a thick rung both. -/
theorem exists_pigment (h : rungMove l L M) :
    ∃ c, (M c l.step.source = true ∧ M c l.step.target = false ∧
        L c l.step.source = false ∧ L c l.step.target = true) ∧
      (l.label = 2 → ∀ d, M d l.step.source = true ∧ M d l.step.target = false ∧
        L d l.step.source = false ∧ L d l.step.target = true) := by
  cases l with
  | single a =>
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, ⟨hp.1, hp.2, move_source, move_target⟩, fun h => by simp [Rung.label] at h⟩
  | double a =>
    obtain ⟨p, hp, hp', rfl⟩ := h
    have key : ∀ d, M d a.source = true ∧ M d a.target = false ∧
        move a (!p) (move a p M) d a.source = false ∧
        move a (!p) (move a p M) d a.target = true := by
      intro d
      refine ⟨(canMove_both hp hp' d).1, (canMove_both hp hp' d).2, ?_⟩
      rw [move_both (R := M) (q := p) (!d), Bool.not_not]
      exact ⟨move_source, move_target⟩
    exact ⟨p, key p, fun _ => key⟩

/-- A thick rung and an opposite rung at neighbouring nodes have no colouring. -/
theorem not_near_thick (hk : k.step.1 = -1) (hl : l.step.1 = 1)
    (h2 : k.label = 2 ∨ l.label = 2) (hLM : rungMove l L M) (hMR : rungMove k M R) :
    ¬ k.step.Near l.step := by
  obtain ⟨c, ⟨c₁, c₂, -, -⟩, hc⟩ := exists_pigment hLM
  obtain ⟨d, ⟨-, -, d₃, d₄⟩, hd⟩ := exists_pigment hMR
  rintro (h | h)
  · have e : k.step.source = l.step.source := by
      simp [Step.source, Step.left, Step.right, hk, hl,
        show (-1 : ℤˣ) ≠ 1 by decide, h]
    rcases h2 with h2 | h2
    · rw [← e, (hd h2 c).2.2.1] at c₁
      simp at c₁
    · rw [e, (hc h2 d).1] at d₃
      simp at d₃
  · have e : k.step.target = l.step.target := by
      simp [Step.target, Step.left, Step.right, hk, hl,
        show (-1 : ℤˣ) ≠ 1 by decide, h]
    rcases h2 with h2 | h2
    · rw [← e, (hd h2 c).2.2.2] at c₂
      simp at c₂
    · rw [e, (hc h2 d).2.1] at d₄
      simp at d₄

/-- The scalars of the foams of a thick pair, for each pigment. -/
theorem thickPair_coeff (hx : x false ≠ x true) (hls : number R a.source = 0)
    (hlt : number R a.target = 2) (p : Bool) :
    createCoeff x a p R * createCoeff x a (!p) (move a.reverse p R) *
        (mergeCoeff x a (!p) * mergeCoeff x a.reverse p) =
      ((a.1 : ℤ) : K) * (diff x p)⁻¹ ∧
    splitCoeff x a (!p) * splitCoeff x a.reverse p *
        (annihilateCoeff x a (!p) (move a.reverse p R) * annihilateCoeff x a p R) =
      ((a.1 : ℤ) : K) * (diff x p)⁻¹ := by
  have hd := diff_ne_zero hx p
  have hp := (back_of_two hls hlt p).1
  have hs : number (move a.reverse p R) a.source = 1 := by
    have := number_move_target hp
    rwa [Step.target_reverse, hls] at this
  have ht : number (move a.reverse p R) a.target = 1 := by
    have := number_move_source hp
    rw [Step.source_reverse, hlt] at this
    omega
  have w₁ : (a.1 : ℤ) * pigmentWeight R (!p) a.2 = 1 := by
    rw [sign_mul_pigmentWeight, (back_of_two hls hlt p).2]
  have w₂ : (a.1 : ℤ) * pigmentWeight (move a.reverse p R) p a.2 = -1 := by
    rw [sign_mul_pigmentWeight]
    simp [occ, show move a.reverse p R p a.source = true from
      Step.target_reverse a ▸ move_target (a := a.reverse),
      show move a.reverse p R p a.target = false from
      Step.source_reverse a ▸ move_source (a := a.reverse)]
  obtain ⟨e, i⟩ := a
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp only [Step.reverse, neg_neg] at hs ht w₂ ⊢
  · rw [show Step.source ((1 : ℤˣ), i) = Step.right ((1 : ℤˣ), i) by simp [Step.source]] at hs hls
    simp only [Units.val_one, one_mul] at w₁ w₂
    simp [createCoeff, annihilateCoeff, splitCoeff, mergeCoeff, Bool.not_not,
      hs, hls, w₁, w₂, diff_not, inv_neg, show (-1 : ℤˣ) ≠ 1 by decide, hd]
  · rw [show Step.target ((-1 : ℤˣ), i) = Step.right ((-1 : ℤˣ), i) by
      simp [Step.target, show (-1 : ℤˣ) ≠ 1 by decide]] at ht hlt
    have u₁ : pigmentWeight R (!p) i = -1 := by simpa [neg_eq_iff_eq_neg] using w₁
    have u₂ : pigmentWeight (move ((1 : ℤˣ), i) p R) p i = 1 := by
      simpa using w₂
    simp [createCoeff, annihilateCoeff, splitCoeff, mergeCoeff, Bool.not_not,
      ht, hlt, u₁, u₂, diff_not, show (-1 : ℤˣ) ≠ 1 by decide, hd]

/-- A dot against the difference of the variables, over both pigments. -/
theorem sum_var_mul_inv_diff (hx : x false ≠ x true) : ∑ p, x p * (diff x p)⁻¹ = 1 := by
  have hd : x true - x false ≠ 0 := sub_ne_zero.2 hx.symm
  rw [Fintype.sum_bool, show diff x false = -diff x true from diff_not true, inv_neg,
    show diff x true = x true - x false from rfl]
  field_simp
  ring

end Colouring

open Colouring

variable {x : Bool → K} {μ : Labels m}

/-- At the labels `0`, `2` of a step the signed difference of the labels is `2`. -/
theorem gap_of_two {a : Step m} (hs : μ a.source = 0) (ht : μ a.target = 2) :
    (a.1 : ℤ) * a.gap μ = 2 := by
  rw [a.gap_signed, hs, ht]
  rfl

/-- A circle. -/
theorem weighted_circle {a : Step m} (hs : μ a.source = 0) (ht : μ a.target = 2)
    (e : MoveEquiv μ [.single a, .single a.reverse] [] true)
    (he : ∀ L M (h : HasLabels M μ) (s : ColouredPaths [.single a, .single a.reverse] L M),
      s.1.getD 1 M true a.source = (e L M h s).1 ⟨0, Nat.one_pos⟩) :
    IsWeightedMove x e := by
  classical
  refine ⟨foamCell (some μ) [] (.create a) [], foamCell (some μ) [] (.annihilate a) [],
    fun t => createCoeff x a (t.getD 1 (fun _ _ => false) true a.source)
      (t.getD 2 (fun _ _ => false)),
    fun t => annihilateCoeff x a (t.getD 1 (fun _ _ => false) true a.source)
      (t.getD 2 (fun _ _ => false)),
    a.1, foamCell_mem_of_eq (p := .create a) rfl rfl, ?_,
    foamCell_mem_of_eq (p := .annihilate a) rfl rfl, ?_, fun L M hM => ?_⟩
  iterate 2
    refine foamCell_mem fun ℓ hℓ => ?_
    obtain rfl : μ = ℓ := by simpa using hℓ
    show 1 - (a.1 : ℤ) * a.gap μ = _
    rw [gap_of_two hs ht]
    simp
  have hns : number M a.source = 0 := by
    have := congrArg (fun ℓ : Labels m => (ℓ a.source : ℕ)) (labels_eq_iff.2 hM)
    simpa [hs] using this
  have hnt : number M a.target = 2 := by
    have := congrArg (fun ℓ : Labels m => (ℓ a.target : ℕ)) (labels_eq_iff.2 hM)
    simpa [ht] using this
  have hbit : ∀ p, move a.reverse p M true a.source = p := by
    intro p
    cases p
    · rw [move_of_ne (by decide)]
      have : M false a.source = false ∧ M true a.source = false := by
        unfold number at hns
        cases h₁ : M false a.source <;> cases h₂ : M true a.source <;> simp [h₁, h₂] at hns ⊢
      exact this.2
    · exact Step.target_reverse a ▸ move_target (a := a.reverse)
  -- every colouring of the circle is one pigment moved back and forth
  have hform : ∀ s : ColouredPaths [.single a, .single a.reverse] L M,
      L = M ∧ s.1 = [M, move a.reverse ((e L M hM s).1 ⟨0, Nat.one_pos⟩) M, M] := by
    intro s
    have hpath := isPath_of_coloured hM s
    obtain ⟨p, q, R, hq, hp, hse⟩ := isChain_pair_iff.1 hpath.1
    have hlast := s.2.2.2
    rw [hse] at hlast
    obtain rfl : R = M := by simpa using hlast
    obtain rfl : p = q := pigment_eq_of_pair (Or.inr ⟨hns, hnt⟩) hq hp
    rw [move_move_reverse hq] at hse
    have hhead := s.2.2.1
    rw [hse] at hhead
    obtain rfl : R = L := by simpa using hhead
    refine ⟨rfl, ?_⟩
    rw [hse, ← he R R hM s, hse]
    simp [hbit]
  constructor
  · intro s'
    obtain ⟨R, hR⟩ := s'.2.1
    have h₁ := s'.2.2.1
    have h₂ := s'.2.2.2
    rw [hR] at h₁ h₂
    obtain rfl : R = L := by simpa using h₁
    obtain rfl : R = M := by simpa using h₂
    have hpath : IsPath fits rungMove (some μ) ([] ++ (Piece.create a).dom ++ []) [R] :=
      ⟨⟨R, rfl⟩, R, rfl, congrArg some (labels_eq_iff.2 hM).symm⟩
    rw [hR, pathOp_foamCell (x := x) (.create a) hpath,
      show labelOp (pieceOp x) ([] : List (Rung m)).length ([] : List (Rung m)).length (.create a)
          (Finsupp.single [R] 1) = _ from
        labelOp_create (pre := []) (post := []) R rfl rfl]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ fun p => ?_
    set t : Fin (circleCount true) → Bool := (Equiv.funUnique (Fin 1) Bool).symm p with ht'
    have hs'' := (hform ((e R R hM).symm (t, s'))).2
    rw [(e R R hM).apply_symm_apply] at hs''
    have htp : t ⟨0, Nat.one_pos⟩ = p := by simp [ht']
    replace hs'' : ((e R R hM).symm (t, s')).1 = [R, move a.reverse p R, R] :=
      hs''.trans (congrArg (fun q => [R, move a.reverse q R, R]) htp)
    rw [if_pos (back_of_two hns hnt p).1, hs'']
    simp [hbit]
  · intro s
    obtain ⟨rfl, hse⟩ := hform s
    set p := (e L L hM s).1 ⟨0, Nat.one_pos⟩ with hp'
    have hq := (back_of_two hns hnt p).1
    have hpath := isPath_of_coloured hM s
    rw [hse] at hpath
    have hempty : (e L L hM s).2.1 = [L] := by
      obtain ⟨R, hR⟩ := (e L L hM s).2.2.1
      have h := (e L L hM s).2.2.2.1
      rw [hR] at h
      rw [hR]
      simpa using h
    refine ⟨?_, ?_⟩
    · rw [hse, hempty, pathOp_foamCell (x := x) (u := []) (v := []) (.annihilate a) hpath,
        show labelOp (pieceOp x) ([] : List (Rung m)).length ([] : List (Rung m)).length
            (.annihilate a) (Finsupp.single [L, move a.reverse p L, L] 1) = _ from
          labelOp_annihilate (pre := []) (post := []) hq rfl rfl rfl]
      simp [hbit]
    · rw [hse]
      simp only [List.getD_cons_succ, List.getD_cons_zero, hbit]
      rw [create_mul_annihilate_two hns hnt]
      congr 1
      show _ = ∏ i : Fin 1, dotValue (circleWeight x) ((e L L hM s).1 i)
      rw [Fin.prod_univ_one]
      show _ = dotValue (circleWeight x) p
      cases p
      · show (x false - x true)⁻¹ = -(x true - x false)⁻¹
        rw [← inv_neg, neg_sub]
      · rfl

/-- A thin rung after an opposite thick one. -/
theorem weighted_lowerThin (hx : x false ≠ x true) {a : Step m} (hs : μ a.source = 0)
    (ht : μ a.target = 2)
    (e : MoveEquiv μ [.single a, .double a.reverse] [.single a.reverse] false) :
    IsWeightedMove x e := by
  refine isWeightedMove_of_mul e (fun _ _ _ => Between.oneEquiv.subsingleton)
    (f := foamCell (some μ) [] (.create a) [.single a.reverse] *
      foamCell (some μ) [.single a] (.merge a.reverse) [])
    (g := foamCell (some μ) [.single a] (.split a.reverse) [] *
      foamCell (some μ) [] (.annihilate a) [.single a.reverse]) ?_ ?_ ?_ ?_ (-1) fun s hs' => ?_
  · exact mul_mem_cells (foamCell_mem_of_eq (p := .create a)
      (t := [.single a, .single a.reverse, .single a.reverse]) rfl rfl)
      (foamCell_mem_of_eq (p := .merge a.reverse) rfl rfl)
  · refine mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart create_mem (foamCell_mem (d := -1) fun _ _ => rfl)) ?_
    simp only [Step.gapAt, Option.elim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      (Step.gapChange_self a).2.1, add_zero, mul_add, gap_of_two hs ht]
    rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]
  · exact mul_mem_cells (foamCell_mem_of_eq (p := .split a.reverse)
      (t := [.single a, .single a.reverse, .single a.reverse]) rfl rfl)
      (foamCell_mem_of_eq (p := .annihilate a) rfl rfl)
  · refine mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl) annihilate_mem) ?_
    simp only [Step.gapAt, Option.elim, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      (Step.gapChange_self a).2.1, add_zero, mul_add, gap_of_two hs ht]
    rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]
  · have h := pathOp_fold_left (x := x) hx rfl (ℓ := μ) (a := a.reverse)
      (by rw [Step.source_reverse]; exact ht) (by rw [Step.target_reverse]; exact hs) hs'
    rw [Step.reverse_reverse, map_add, LinearMap.add_apply, pathOp_one, LinearMap.id_apply] at h
    simp only [mergeSplit, mul_assoc] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h]
    simp

/-- A thick rung after an opposite thin one. -/
theorem weighted_raiseThin (hx : x false ≠ x true) {a : Step m} (hs : μ a.source = 1)
    (ht : μ a.target = 1) (e : MoveEquiv μ [.double a, .single a.reverse] [.single a] false) :
    IsWeightedMove x e := by
  refine isWeightedMove_of_mul e (fun _ _ _ => Between.oneEquiv.subsingleton)
    (f := foamCell (some μ) [.single a] (.create a) [] *
      foamCell (some μ) [] (.merge a) [.single a.reverse])
    (g := foamCell (some μ) [] (.split a) [.single a.reverse] *
      foamCell (some μ) [.single a] (.annihilate a) []) ?_ ?_ ?_ ?_ (-1) fun s hs' => ?_
  · exact mul_mem_cells (foamCell_mem_of_eq (p := .create a)
      (t := [.single a, .single a, .single a.reverse]) rfl rfl)
      (foamCell_mem_of_eq (p := .merge a) rfl rfl)
  · refine mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart create_mem (foamCell_mem (d := -1) fun _ _ => rfl)) ?_
    simp [Step.gapAt, a.gap_signed, hs, ht]
  · exact mul_mem_cells (foamCell_mem_of_eq (p := .split a)
      (t := [.single a, .single a, .single a.reverse]) rfl rfl)
      (foamCell_mem_of_eq (p := .annihilate a) rfl rfl)
  · refine mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl) annihilate_mem) ?_
    simp [Step.gapAt, a.gap_signed, hs, ht]
  · have h := pathOp_fold_right (x := x) hx rfl (ℓ := μ) hs ht hs'
    rw [map_add, LinearMap.add_apply, pathOp_one, LinearMap.id_apply] at h
    simp only [mergeSplit, mul_assoc] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h]
    simp

/-- A thick pair. -/
theorem weighted_cancelThick (hx : x false ≠ x true) {a : Step m} (hs : μ a.source = 0)
    (ht : μ a.target = 2) (e : MoveEquiv μ [.double a, .double a.reverse] [] false) :
    IsWeightedMove x e := by
  let b : Option (Labels m) := some μ
  let f₁ := foamCell b [] (.create a) []
  let f₂ := foamCell b [] (.rungDot a) [.single a.reverse]
  let f₃ := foamCell b [.single a] (.create a) [.single a.reverse]
  let f₄ := foamCell b [] (.merge a) [.single a.reverse, .single a.reverse]
  let f₅ := foamCell b [.double a] (.merge a.reverse) []
  let g₁ := foamCell b [.double a] (.split a.reverse) []
  let g₂ := foamCell b [] (.split a) [.single a.reverse, .single a.reverse]
  let g₃ := foamCell b [.single a] (.annihilate a) [.single a.reverse]
  let g₄ := foamCell b [] (.annihilate a) []
  let w₂ : List (Rung m) := [.single a, .single a.reverse]
  let w₄ : List (Rung m) := [.single a, .single a, .single a.reverse, .single a.reverse]
  let w₃ : List (Rung m) := [.double a, .single a.reverse, .single a.reverse]
  have hs₁ : f₁ ∈ foamCells b [] w₂ := foamCell_mem_of_eq (p := .create a) rfl rfl
  have hs₂ : f₂ ∈ foamCells b w₂ w₂ := foamCell_mem_of_eq (p := .rungDot a) rfl rfl
  have hs₃ : f₃ ∈ foamCells b w₂ w₄ := foamCell_mem_of_eq (p := .create a) rfl rfl
  have hs₄ : f₄ ∈ foamCells b w₄ w₃ := foamCell_mem_of_eq (p := .merge a) rfl rfl
  have hs₅ : f₅ ∈ foamCells b w₃ [.double a, .double a.reverse] :=
    foamCell_mem_of_eq (p := .merge a.reverse) rfl rfl
  have ht₁ : g₁ ∈ foamCells b [.double a, .double a.reverse] w₃ :=
    foamCell_mem_of_eq (p := .split a.reverse) rfl rfl
  have ht₂ : g₂ ∈ foamCells b w₃ w₄ := foamCell_mem_of_eq (p := .split a) rfl rfl
  have ht₃ : g₃ ∈ foamCells b w₄ w₂ := foamCell_mem_of_eq (p := .annihilate a) rfl rfl
  have ht₄ : g₄ ∈ foamCells b w₂ [] := foamCell_mem_of_eq (p := .annihilate a) rfl rfl
  refine isWeightedMove_of_mul e (fun _ _ _ => Between.nilEquiv.subsingleton)
    (f := f₁ * f₂ * f₃ * f₄ * f₅) (g := g₁ * g₂ * g₃ * f₂ * g₄)
    (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells hs₁ hs₂) hs₃) hs₄) hs₅) ?_
    (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells ht₁ ht₂) ht₃) hs₂) ht₄) ?_
    1 fun s hs' => ?_
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart create_mem rungDot_mem) create_mem)
      (foamCell_mem (d := -1) fun _ _ => rfl)) (foamCell_mem (d := -1) fun _ _ => rfl)) ?_
    simp only [Step.gapAt, b, Option.elim, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, (Step.gapChange_self a).2.1, add_zero, mul_add, gap_of_two hs ht]
    rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl)
        (foamCell_mem (d := -1) fun _ _ => rfl)) annihilate_mem) rungDot_mem) annihilate_mem) ?_
    simp only [Step.gapAt, b, Option.elim, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, (Step.gapChange_self a).2.1, add_zero, mul_add, gap_of_two hs ht]
    rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]
  · obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hs'
    obtain rfl : R = R' := by simpa using hR'
    have h₁ : number R a.source = 0 := number_of_labels hok rfl hs
    have h₂ : number R a.target = 2 := number_of_labels hok rfl ht
    have hb : ∀ p, CanMove a.reverse p R := fun p => (back_of_two h₁ h₂ p).1
    set S := move a.reverse true (move a.reverse false R) with hS
    have hS' : ∀ p, move a.reverse (!p) (move a.reverse p R) = S := fun p =>
      (move_both (R := R) (q := p) false)
    have hSa : ∀ p, move a (!p) (move a.reverse (!p) (move a.reverse p R)) =
        move a.reverse p R := fun p =>
      move_move_reverse ((canMove_move_of_ne (Bool.not_ne_self p)).2 (hb _))
    have hcan : ∀ p, CanMove a (!p) S ∧ CanMove a p S := fun p => by
      rw [← hS' p]
      refine ⟨canMove_move_reverse, ?_⟩
      rw [canMove_move_of_ne (Bool.not_ne_self p).symm]
      exact canMove_move_reverse
    have htop : ∀ p, move a p (move a (!p) S) = R := fun p => by
      rw [← hS' p, hSa, move_move_reverse (hb p)]
    obtain ⟨A₁, A₂⟩ : (∀ p, createCoeff x a p R * createCoeff x a (!p) (move a.reverse p R) *
          (mergeCoeff x a (!p) * mergeCoeff x a.reverse p) = ((a.1 : ℤ) : K) * (diff x p)⁻¹) ∧
        ∀ p, splitCoeff x a (!p) * splitCoeff x a.reverse p *
          (annihilateCoeff x a (!p) (move a.reverse p R) * annihilateCoeff x a p R) =
            ((a.1 : ℤ) : K) * (diff x p)⁻¹ :=
      ⟨fun p => (thickPair_coeff hx h₁ h₂ p).1, fun p => (thickPair_coeff hx h₁ h₂ p).2⟩
    have hsum : ((a.1 : ℤ) : K) = ∑ p, ((a.1 : ℤ) : K) * (x p * (diff x p)⁻¹) := by
      rw [← Finset.mul_sum, sum_var_mul_inv_diff hx, mul_one]
    have act_f : pathOp ℤ (genOp x) (f₁ * f₂ * f₃ * f₄ * f₅) (Finsupp.single [R] 1) =
        ((a.1 : ℤ) : K) • Finsupp.single [R, S, R] 1 := by
      have H : ActsAs x b [] [.double a, .double a.reverse] (f₁ * f₂ * f₃ * f₄ * f₅) _ :=
        ((((ActsAs.foamCell' [] (Piece.create a) [] (w₂ := w₂) rfl rfl).mul
          (ActsAs.foamCell' [] (Piece.rungDot a) [Rung.single a.reverse] (w₂ := w₂) rfl rfl)).mul
          (ActsAs.foamCell' [Rung.single a] (Piece.create a) [Rung.single a.reverse] (w₂ := w₄)
            rfl rfl)).mul
          (ActsAs.foamCell' [] (Piece.merge a) [Rung.single a.reverse, .single a.reverse]
            (w₂ := w₃) rfl rfl)).mul
          (ActsAs.foamCell' [Rung.double a] (Piece.merge a.reverse) [] rfl rfl)
      rw [H.2 _ (Finsupp.single_mem_supported K 1 ⟨⟨R, rfl⟩, R, rfl, hok⟩)]
      simp only [LinearMap.comp_apply, List.length_nil, List.length_cons, zero_add]
      rw [show labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1) = _ from
        labelOp_create (pre := []) (post := []) R rfl rfl]
      simp only [map_sum, if_pos (hb _), map_smul, List.cons_append, List.nil_append]
      conv_rhs => rw [hsum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
            (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
          labelOp_rungDot (pre := []) (post := [R]) canMove_move_reverse
            (move_move_reverse (hb p)).symm rfl rfl]
      simp only [map_smul, List.cons_append, List.nil_append]
      rw [show labelOp (pieceOp x) 1 1 (.create a)
            (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
          labelOp_create (pre := [R]) (post := [R]) (move a.reverse p R) rfl rfl,
        sum_eq_single_pigment (!p) (fun r hr => by
          obtain rfl : r = p := by simpa using Bool.eq_not_of_ne hr
          exact if_neg not_canMove_move_self),
        if_pos ((canMove_move_of_ne (Bool.not_ne_self p)).2 (hb _)), hS' p]
      simp only [map_smul, List.cons_append, List.nil_append]
      rw [show labelOp (pieceOp x) 0 2 (.merge a)
            (Finsupp.single [R, move a.reverse p R, S, move a.reverse p R, R] 1) = _ from
          labelOp_merge (pre := []) (post := [move a.reverse p R, R]) (q := !p) (hcan p).1
            (by rw [Bool.not_not]; exact (hcan p).2) (by rw [← hS' p, hSa])
            (by rw [Bool.not_not, move_move_reverse (hb p)]) rfl rfl]
      simp only [map_smul, List.cons_append, List.nil_append]
      rw [show labelOp (pieceOp x) 1 0 (.merge a.reverse)
            (Finsupp.single [R, S, move a.reverse p R, R] 1) = _ from
          labelOp_merge (pre := [R]) (post := []) (hb p) (hb _) rfl (hS' p).symm rfl rfl]
      simp only [smul_smul, List.cons_append, List.nil_append]
      congr 1
      linear_combination x p * A₁ p
    have act_g : pathOp ℤ (genOp x) (g₁ * g₂ * g₃ * f₂ * g₄)
        (Finsupp.single [R, S, R] 1) = ((a.1 : ℤ) : K) • Finsupp.single [R] 1 := by
      have H : ActsAs x b [.double a, .double a.reverse] [] (g₁ * g₂ * g₃ * f₂ * g₄) _ :=
        ((((ActsAs.foamCell' [Rung.double a] (Piece.split a.reverse) [] (w₂ := w₃) rfl rfl).mul
          (ActsAs.foamCell' [] (Piece.split a) [Rung.single a.reverse, .single a.reverse]
            (w₂ := w₄) rfl rfl)).mul
          (ActsAs.foamCell' [Rung.single a] (Piece.annihilate a) [Rung.single a.reverse]
            (w₂ := w₂) rfl rfl)).mul
          (ActsAs.foamCell' [] (Piece.rungDot a) [Rung.single a.reverse] (w₂ := w₂) rfl rfl)).mul
          (ActsAs.foamCell' [] (Piece.annihilate a) [] rfl rfl)
      have hp₃ : IsPath fits rungMove b [.double a, .double a.reverse] [R, S, R] :=
        ⟨⟨R, S, [R], rfl, ⟨false, (hcan false).2, (hcan false).1, (htop true).symm⟩,
          S, R, [], rfl, ⟨false, hb _, hb _, rfl⟩, R, rfl⟩, R, rfl, hok⟩
      rw [H.2 _ (Finsupp.single_mem_supported K 1 hp₃)]
      simp only [LinearMap.comp_apply, List.length_nil, List.length_cons, zero_add]
      rw [show labelOp (pieceOp x) 1 0 (.split a.reverse) (Finsupp.single [R, S, R] 1) = _ from
        labelOp_split (pre := [R]) (post := []) (q := false) (hb _) (hb _) hS rfl rfl]
      simp only [map_sum, map_smul, List.cons_append, List.nil_append]
      conv_rhs => rw [hsum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show labelOp (pieceOp x) 0 2 (.split a)
            (Finsupp.single [R, S, move a.reverse p R, R] 1) = _ from
          labelOp_split (pre := []) (post := [move a.reverse p R, R]) (q := false) (hcan false).2
            (hcan false).1 (htop true).symm rfl rfl]
      simp only [map_sum, map_smul, List.cons_append, List.nil_append]
      rw [sum_eq_single_pigment (!p)]
      · have hM : move a (!p) S = move a.reverse p R := by rw [← hS' p, hSa]
        rw [hM, show labelOp (pieceOp x) 1 1 (.annihilate a)
              (Finsupp.single [R, move a.reverse p R, S, move a.reverse p R, R] 1) = _ from
            labelOp_annihilate (pre := [R]) (post := [R]) (p := !p)
              ((canMove_move_of_ne (Bool.not_ne_self p)).2 (hb _)) (hS' p).symm rfl rfl]
        simp only [map_smul, List.cons_append, List.nil_append]
        rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
              (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
            labelOp_rungDot (pre := []) (post := [R]) canMove_move_reverse
              (move_move_reverse (hb p)).symm rfl rfl]
        simp only [map_smul, List.cons_append, List.nil_append]
        rw [show labelOp (pieceOp x) 0 0 (.annihilate a)
              (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
            labelOp_annihilate (pre := []) (post := []) (hb p) rfl rfl rfl]
        simp only [smul_smul, List.cons_append, List.nil_append]
        congr 1
        linear_combination x p * A₂ p
      · intro r hr
        obtain rfl : r = p := by simpa using Bool.eq_not_of_ne hr
        have hne : move a r S ≠ move a.reverse r R := by
          intro h
          have h' := congrFun (congrFun h r) a.target
          rw [move_target, show a.target = a.reverse.source from (Step.source_reverse a).symm,
            move_source] at h'
          exact Bool.true_eq_false_eq_False h'
        rw [show labelOp (pieceOp x) 1 1 (.annihilate a)
              (Finsupp.single [R, move a r S, S, move a.reverse r R, R] 1) = 0 from
            labelOp_annihilate_ne (pre := [R]) (post := [R]) hne rfl rfl]
        simp
    rw [pathOp_mul, LinearMap.comp_apply, act_f, map_smul, act_g, smul_smul]
    congr 1
    rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]

/-- Two rungs of opposite directions at different nodes. -/
theorem weighted_exchange (hx : x false ≠ x true) {k l : Rung m} (h : k.step.2 ≠ l.step.2)
    (hk : k.step.1 = -1) (hl : l.step.1 = 1) (e : MoveEquiv μ [k, l] [l, k] false) :
    IsWeightedMove x e := by
  have hsub : ∀ L M, HasLabels M μ → Subsingleton (ColouredPaths [l, k] L M) := fun L M _ => by
    show Subsingleton (Between _ [l.colour, k.colour] L M)
    simpa [Rung.colour, hk, hl, show (-1 : ℤˣ) ≠ 1 by decide] using
      Colouring.subsingleton_exchange (L := L) (R := M) (r := l.label) (s := k.label) h.symm
  by_cases hfar : k.step.Near l.step ∧ (k.label = 2 ∨ l.label = 2)
  · refine isWeightedMove_of_mul e hsub (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _) 1
      fun s hs => ?_
    obtain ⟨⟨c, d, s', rfl, hLM, c', d', s'', e', hMR, -⟩, -⟩ := hs
    simp only [List.cons.injEq] at e'
    obtain ⟨rfl, -⟩ := e'
    exact absurd hfar.1 (not_near_thick hk hl hfar.2 hLM hMR)
  by_cases hthin : k.label = 1 ∧ l.label = 1
  · rcases k with a | a <;> rcases l with a' | a' <;>
      simp [Rung.label] at hthin
    have hadj : ¬ Adjacent a' a := fun h' => by
      have h' : a'.1 = a.1 := h'.1
      simp [Rung.step] at hk hl
      simp [hk, hl] at h'
    refine isWeightedMove_of_mul e hsub (f := foamCell (some μ) [] (.exchange a' a) [])
      (g := foamCell (some μ) [] (.exchange a a') [])
      (foamCell_mem_of_eq (p := .exchange a' a) rfl rfl)
      (mem_homogeneousPart_of_eq exchange_mem (if_neg hadj))
      (foamCell_mem_of_eq (p := .exchange a a') rfl rfl)
      (mem_homogeneousPart_of_eq exchange_mem (if_neg fun h' => hadj ⟨h'.1.symm, h'.2.symm⟩)) 1
      fun s hs => ?_
    have h0 := pathOp_exchange_inverse (x := x) (a := a') (b := a) hx h.symm hadj hs
    rw [map_sub, LinearMap.sub_apply, pathOp_one, LinearMap.id_apply, sub_eq_zero] at h0
    rw [h0]
    simp
  have hnear : ¬ k.step.Near l.step := fun hn => hfar ⟨hn, by
    have : ∀ r : Rung m, r.label = 1 ∨ r.label = 2 := fun r => by
      cases r <;> simp [Rung.label]
    rcases this k with hk' | hk' <;> rcases this l with hl' | hl' <;> simp_all⟩
  obtain ⟨ε, hε⟩ := passes_of_far (x := x) hx l k h.symm fun h' => hnear h'.symm
  obtain ⟨ε', hε'⟩ := passes_of_far (x := x) hx k l h hnear
  obtain ⟨f, hf, hfd, hfop⟩ := hε (some μ)
  obtain ⟨g, hg, hgd, hgop⟩ := hε' (some μ)
  refine isWeightedMove_of_mul e hsub hf hfd hg hgd (ε * ε') fun s hs => ?_
  obtain ⟨L, M, R, rfl⟩ : ∃ L M R, s = [L, M, R] :=
    List.length_eq_three.1 hs.1.length_eq
  have hp := isPath_of_apply_eq hf hs (hfop _ _ _ hs)
  rw [pathOp_mul, LinearMap.comp_apply, hfop _ _ _ hs, map_smul, hgop _ _ _ hp, smul_smul,
    Colouring.xor₃_xor₃, Units.val_mul, Int.cast_mul]

/-- **Every move is weighted.** -/
theorem exists_weighted_moveEquiv (hx : x false ≠ x true) {mid mid' : List (Rung m)} {c : Bool}
    (hm : LadderMove μ mid mid' c) :
    ∃ e : MoveEquiv μ mid mid' c, IsMiddleRead e ∧ IsWeightedMove x e := by
  by_cases hc : c = true
  · subst hc
    cases hm with
    | circle a hs ht =>
      obtain ⟨e, he, hbit⟩ := exists_moveEquiv_circle hs ht
      exact ⟨e, he, weighted_circle hs ht e hbit⟩
  obtain ⟨e, he⟩ := exists_moveEquiv hm
  refine ⟨e, he, ?_⟩
  cases hm with
  | exchange k l h hk hl => exact weighted_exchange hx h hk hl e
  | swap a hs ht =>
    refine isWeightedMove_of_mul e ?_ (f := sideways (some μ) a.reverse)
      (g := sideways (some μ) a) ?_ (sideways_mem _) (sideways_mem_cells a) (sideways_mem _) 1
      fun s hs' => ?_
    · intro L M hM
      show Subsingleton (Between _ [(Rung.single a.reverse).colour, (a.2, decide (a.1 = 1), 1)] L M)
      rw [colour_single_reverse]
      exact subsingleton_pair (x := (!decide (a.1 = 1), 1)) (y := (decide (a.1 = 1), 1))
        (Colouring.local_swap _ _ _ ((localCount_step hM).1.trans (by rw [ht]; rfl))
          ((localCount_step hM).2.trans (by rw [hs]; rfl))).2.2
    · have h := sideways_mem_cells (x := some μ) a.reverse
      rwa [Step.reverse_reverse] at h
    · have hs'' : IsPath fits rungMove (some μ)
          [Rung.single a.reverse, .single a.reverse.reverse] s := by
        rwa [Step.reverse_reverse]
      have h := pathOp_square (x := x) hx rfl (ℓ := μ) (a := a.reverse)
        (by rw [Step.source_reverse]; exact ht) (by rw [Step.target_reverse]; exact hs) hs''
      rw [Step.reverse_reverse, map_sub, LinearMap.sub_apply, pathOp_one, LinearMap.id_apply,
        sub_eq_zero] at h
      rw [h]
      simp
  | cancel a h =>
    refine isWeightedMove_of_mul e (fun _ _ _ => Between.nilEquiv.subsingleton)
      (f := foamCell (some μ) [] (.create a) []) (g := foamCell (some μ) [] (.annihilate a) [])
      (foamCell_mem_of_eq (p := .create a) rfl rfl) ?_
      (foamCell_mem_of_eq (p := .annihilate a) rfl rfl) ?_
      (a.1 * (-1) ^ (μ a.right : ℕ)) fun s hs' => ?_
    iterate 2
      refine foamCell_mem fun ℓ hℓ => ?_
      obtain rfl : μ = ℓ := by simpa using hℓ
      show 1 - (a.1 : ℤ) * a.gap μ = 0
      rw [a.gap_signed]
      omega
    have h0 := pathOp_bubble (x := x) rfl (ℓ := μ) h hs'
    rw [map_sub, LinearMap.sub_apply, map_zsmul, pathOp_one, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at h0
    rw [h0, ← Int.cast_smul_eq_zsmul K]
    simp [digonSign]
  | cancelThick a hs ht => exact weighted_cancelThick hx hs ht e
  | lowerThin a hs ht => exact weighted_lowerThin hx hs ht e
  | raiseThin a hs ht => exact weighted_raiseThin hx hs ht e
  | circle a hs ht => exact absurd rfl hc

/-- **Every closed web over zeros and twos has a cup and a cap.** -/
theorem exists_cube_hasCupCap (hx : x false ≠ x true) {ℓ : Labels m}
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hmono : Monotone ℓ) {w : List (Rung m)}
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (φ : LadderColourings ℓ w ≃ (Fin n → Bool)),
      IsCube ℓ w φ ∧ HasCupCap x ℓ w φ :=
  exists_hasCupCap h02 hmono (fun hm => exists_weighted_moveEquiv hx hm) hw

end FoamCat.Sl2
