/-
Elementary foams between ladders among all sl2 foams.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.PathTranslate
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderExchange
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LocalSteps

/-!
# Elementary foams between ladders among all foams

A ladder is a web, each rung being a row of its own. The elementary foams between ladders are made
of elementary foams between webs. A dot stays a dot. The creation of a rung and the opposite one
repeats the level twice and takes one membrane from the lower row to the upper one, and the opening
of a rung labelled `2` and the exchange of two rungs are made of membranes in the same way.

Both kinds of foams act on coloured levels. The values of an elementary foam between ladders are
those of its foam between webs, up to a factor for every coloured rung, which depends on the parity
of the height on its left.

* `FoamCat.Sl2.AllWebs.pieceCell`: the foam between webs of an elementary foam between ladders.
* `FoamCat.Sl2.AllWebs.pieceCell_mem_cells`: the webs below and above it.
* `FoamCat.Sl2.AllWebs.rungWeight`: the factor of a coloured rung.
* `FoamCat.Sl2.AllWebs.evaluation_pieceCell`: **the two foams have the same values, up to these
  factors.**
-/

open PresentedBicategory GlFoam.Brick
open Finsupp (single)
open FurtherTheory.PresentedBaseChange
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {z : Option Level}

/-! ### The foams -/

/-- The membrane of a step: it changes the height between the two uprights of the step in its
direction. -/
abbrev stepMembrane (r' r : Row) (a : Step m) :
    Piece [r', r] [r' - single (((a.2 : ℕ) : ℤ) + 1) (a.1 : ℤ),
      r + single (((a.2 : ℕ) : ℤ) + 1) (a.1 : ℤ)] :=
  .membrane r' r (((a.2 : ℕ) : ℤ) + 1) a.1

/-- An elementary foam between ladders as a foam between webs. -/
def pieceFoam (z : Option Level) (k : Type) [CommRing k] {s t : List (Rung m)} :
    Sl2.Piece m s t → Cell k
  | .param => foamCell z [] .sphere [] k
  | .dot j => foamCell z [] (.dot (((j : ℕ) : ℤ) + 1)) [] k
  | .rungDot a =>
      foamCell z [] (.rowDot (rungRow (.single a)) (((a.2 : ℕ) : ℤ) + 1) false) [] k
  | .create a => foamCell z [] .stretch [] k * foamCell z [] .stretch [0] k *
      foamCell z [] (stepMembrane 0 0 a.reverse) [] k
  | .annihilate a =>
      foamCell z [] (stepMembrane (rungRow (.single a)) (rungRow (.single a.reverse)) a) [] k *
        foamCell z [] .shrink [0] k * foamCell z [] .shrink [] k
  | .split a => foamCell z [rungRow (.double a)] .stretch [] k *
      foamCell z [] (stepMembrane (rungRow (.double a)) 0 a) [] k
  | .merge a =>
      -(foamCell z [] (stepMembrane (rungRow (.single a)) (rungRow (.single a)) a.reverse) [] k *
        foamCell z [rungRow (.double a)] .shrink [] k)
  | .exchange a b =>
      foamCell z [] (stepMembrane (rungRow (.single a)) (rungRow (.single b)) b.reverse) [] k *
        foamCell z [] (stepMembrane (rungRow (.single a) + rungRow (.single b)) 0 a) [] k

/-- An elementary foam between ladders over its labels as a foam between webs. -/
def pieceCell (g : Sl2.Gen m) (k : Type := ℤ) [CommRing k] : Cell k :=
  pieceFoam (some (labelLevel g.1.1)) k g.1.2.2.2

/-- The foam of an elementary foam over the integers, read over `k`. -/
theorem toRing_pieceCell (g : Sl2.Gen m) (k : Type) [CommRing k] :
    toRing k (pieceCell g) = pieceCell g k := by
  obtain ⟨⟨ℓ, s, t, p⟩, hp⟩ := g
  cases p <;> simp only [pieceCell, pieceFoam, map_mul, map_neg, toRing_foamCell]

/-- The row of a rung labelled `1`. -/
theorem rungRow_single_eq (a : Step m) :
    rungRow (.single a) = single (((a.2 : ℕ) : ℤ) + 1) (a.1 : ℤ) := by
  simp [rungRow, Rung.step, Rung.label]

/-- The row of a rung labelled `2`. -/
theorem rungRow_double_eq (a : Step m) :
    rungRow (.double a) = rungRow (.single a) + rungRow (.single a) := by
  simp [rungRow, Rung.step, Rung.label, ← Finsupp.single_add, mul_two]

/-- The row of the opposite rung. -/
theorem rungRow_single_reverse (a : Step m) :
    rungRow (.single a.reverse) = -rungRow (.single a) := by
  simp [rungRow_single_eq, Step.reverse]

/-- The webs below and above the membrane of a step. -/
theorem stepMembrane_mem_cells {k : Type} [CommRing k] {r' r s' s : Row} {a : Step m}
    (h' : r' - rungRow (.single a) = s') (h : r + rungRow (.single a) = s) :
    foamCell z [] (stepMembrane r' r a) [] k ∈
      cells k Row.act Gen.reg Gen.dom Gen.cod z [r', r] [s', s] := by
  rw [rungRow_single_eq] at h' h
  subst h' h
  exact foamCell_mem_cells [] (stepMembrane r' r a) []

/-- The foam of an elementary foam goes between the webs of its ladders. -/
theorem pieceCell_mem_cells (g : Sl2.Gen m) (k : Type) [CommRing k] : pieceCell g k ∈
    cells k Row.act Gen.reg Gen.dom Gen.cod (some (labelLevel g.1.1)) (g.dom.map rungRow)
      (g.cod.map rungRow) := by
  obtain ⟨⟨ℓ, s, t, p⟩, hp⟩ := g
  have h := fun (u : List Row) {s t : List Row} (p : Piece s t) (v : List Row) =>
    foamCell_mem_cells (k := k) (z := some (labelLevel ℓ)) u p v
  cases p with
  | param => exact h [] .sphere []
  | dot j => exact h [] (.dot _) []
  | rungDot a => exact h [] (.rowDot ..) []
  | create a =>
    exact mul_mem_cells (mul_mem_cells (h [] .stretch []) (h [] .stretch [0]))
      (stepMembrane_mem_cells (by simp [rungRow_single_reverse]) (by simp))
  | annihilate a =>
    exact mul_mem_cells (mul_mem_cells (stepMembrane_mem_cells (by simp)
      (by simp [rungRow_single_reverse])) (h [] .shrink [0])) (h [] .shrink [])
  | split a =>
    exact mul_mem_cells (h [rungRow (.double a)] .stretch [])
      (stepMembrane_mem_cells (by simp [rungRow_double_eq]) (by simp))
  | merge a =>
    exact neg_mem (mul_mem_cells (stepMembrane_mem_cells
      (by simp [rungRow_double_eq, rungRow_single_reverse])
      (by simp [rungRow_single_reverse])) (h [rungRow (.double a)] .shrink []))
  | exchange a b =>
    exact mul_mem_cells (stepMembrane_mem_cells (by simp [rungRow_single_reverse])
      (by simp [rungRow_single_reverse])) (stepMembrane_mem_cells (by simp) (by simp))

/-! ### Their values -/

section Values

variable {K : Type*} [Field K]

/-- The factor of a coloured rung, by which the values of foams between ladders differ from those of
foams between webs. -/
def rungWeight (δ : K) : Rung m → Colouring m → Colouring m → K
  | .single a, _, R => (stepFactor δ a R)⁻¹
  | .double _, _, _ => 1

/-- The value of exponents is not zero. -/
theorem expValue_ne_zero {δ : K} (hδ : δ ≠ 0) (e : ℤ × ℤ) : expValue δ e ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (zpow_ne_zero _ hδ)

/-- The factor of a rung is not zero. -/
theorem rungWeight_ne_zero {δ : K} (hδ : δ ≠ 0) (r : Rung m) (L R : Colouring m) :
    rungWeight δ r L R ≠ 0 := by
  cases r
  exacts [inv_ne_zero (expValue_ne_zero hδ _), one_ne_zero]

/-- The translation of a multiple of a path. -/
theorem pathTranslate_single_smul {L Λ Λ' : Type*} (wt : L → Λ → Λ → K) (e : Λ → Λ') (u : List L)
    (s : List Λ) (r : K) :
    pathTranslate wt e u (single s r) = single (s.map e) (chainWeight wt u s * r) := by
  rw [← Finsupp.smul_single_one, map_smul, pathTranslate_single, smul_smul, Finsupp.smul_single_one,
    mul_comm]

variable (x : Fin 2 → K)

/-- The evaluation of an elementary foam on a colouring of its lower web. -/
theorem evaluation_foamCell_nil {s t : List Row} {p : Piece s t} {c : List Pair}
    (hs : IsPath fits rowStep z s c) (hp : ∀ h, (wordAct Row.act s (some h)).isSome →
      wordAct Row.act s (some h) = wordAct Row.act t (some h) → p.IsFoam h) :
    evaluation x (foamCell z [] p []) (single c 1) = value x p c := by
  have := evaluation_foamCell_of_isPath x (u := []) (v := []) (b := []) (c := c) (d := [])
    (by simpa using hs) rfl rfl hp
  rw [List.nil_append, List.append_nil] at this
  rw [this, embed, Finsupp.lmapDomain_apply]
  exact (congrArg (Finsupp.mapDomain · _) (funext fun t => by simp)).trans Finsupp.mapDomain_id

/-- The evaluation of a membrane on a colouring of its lower web. -/
theorem evaluation_stepMembrane {r' r : Row} {a : Step m} {c : List Pair}
    (hs : IsPath fits rowStep z [r', r] c) :
    evaluation x (foamCell z [] (stepMembrane r' r a) []) (single c 1) =
      value x (stepMembrane r' r a) c :=
  evaluation_foamCell_nil x hs fun _ h₁ h₂ => ⟨h₁, h₂, Or.inl (Int.units_natAbs _)⟩

/-- Above a level it can be repeated. -/
theorem isPath_repeat {u : List Row} {b : Pair} {s : List Pair} (hb : IsColouring b)
    (h : IsPath fits rowStep z u (b :: s)) : IsPath fits rowStep z (0 :: u) (b :: b :: s) :=
  ⟨⟨b, b, s, rfl, rowStep_zero_self hb, h.1⟩, by simpa using h.2⟩

variable {φ : MvPolynomial (Fin 2) ℤ →+* K} {R : Colouring m}

/-- A step changes a height by its sign. -/
theorem neg_dirSign (a : Step m) : -dirSign a.dir = a.reverse.1 := by
  rw [← dirSign_dir, dir_reverse, dirSign_not]

/-- The creation of a rung and the opposite one. -/
theorem evaluation_pieceFoam_create (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m)
    (hR : fits z (pairOf R)) (h : 1 ≤ Colouring.number R a.target) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.create a)) (single [pairOf R] 1) =
      pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf [.single a, .single a.reverse]
        (Colouring.pieceValue (dotVar φ) (.create a) [R]) := by
  have hc := isColouring_pairOf R
  have h₀ : IsPath fits rowStep z [] [pairOf R] := ⟨⟨_, rfl⟩, _, rfl, hR⟩
  have h₁ := isPath_repeat hc h₀
  have h₂ := isPath_repeat hc h₁
  have hn := (rowStep_zero_self hc).2
  have hfit : ∀ q, PairState.Fits a.reverse.1 q (pairAt a.2 R) (pairAt a.2 R) (pairAt a.2 R) ↔
      Colouring.CanMove a.reverse q R := fun q => by
    rw [← neg_dirSign, canMove_iff, dir_reverse, Bool.not_not]
    refine PairState.fits_create a.dir q (pairAt a.2 R) ?_
    rcases Int.units_eq_one_or a.1 with e | e <;>
      simp [Colouring.number, Step.target, Step.left, Step.right, e,
        show (-1 : ℤˣ) ≠ 1 by decide] at h <;>
      simp [PairState.IsLabelled, pairAt, Step.dir, dirSign, Step.left, Step.right, e,
        show (-1 : ℤˣ) ≠ 1 by decide] <;> omega
  rw [pieceFoam, evaluation_mul, evaluation_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    evaluation_foamCell_nil _ h₀ fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩]
  have e : evaluation (fun i => φ (X i)) (foamCell z [] .stretch [0])
      (single [pairOf R, pairOf R] 1) = single [pairOf R, pairOf R, pairOf R] 1 :=
    (evaluation_foamCell_of_isPath _ (b := []) (c := [pairOf R]) (d := [pairOf R]) h₁ rfl rfl
      fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  refine ((congrArg _ e).trans (evaluation_stepMembrane _ h₂)).trans ?_
  refine (value_membrane_step (t := a.reverse) _ 0 0 hn hn (fun _ => rfl) (fun _ => rfl)
    fun q hq => (hfit q).1 hq).trans ?_
  rw [Colouring.pieceValue, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [apply_ite (pathTranslate _ _ _), pathTranslate_single_smul, map_zero]
  refine if_ctx_congr (hfit q) (fun hq => congrArg _ ?_) fun _ => rfl
  have hq' := canMove_iff.1 hq
  rw [dir_reverse, Bool.not_not] at hq'
  have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
  obtain ⟨c, hc⟩ := exists_fin_two (pairOf R 1 (a.2 : ℕ))
  have E := (PairState.stepExp_create c a.dir q (pairAt a.2 R) hq').expValue_eq (φ (X 0) - φ (X 1))
  rw [expValue_add hδ, expValue_add hδ, ite_source] at E
  have hl : pairOf (Colouring.move a.reverse q R) 1 (a.2 : ℕ) = pairOf R 1 (a.2 : ℕ) :=
    pairOf_move_of_ne hq 1 (by rw [Step.reverse_snd]; omega)
  rw [show (if R (!q) a.source = true then Colouring.across (dotVar φ) a q !q else 1) = _ from
    (if_congr Iff.rfl (across_dotVar a q) (expValue_zero _).symm).trans (apply_ite _ _ _ _).symm,
    ← E]
  simp only [chainWeight, rungWeight, stepFactor, hl, pairAt_move_reverse, Step.reverse_snd,
    dir_reverse, hc]
  field_simp [expValue_ne_zero hδ]

/-- The annihilation of a rung and the opposite one. -/
theorem evaluation_pieceFoam_annihilate (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) {L M : Colouring m}
    (hR : fits z (pairOf R)) (hL : Colouring.rungMove (.single a) L M)
    (hM : Colouring.rungMove (.single a.reverse) M R) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.annihilate a)) (pathTranslate
        (rungWeight (φ (X 0) - φ (X 1))) pairOf [.single a, .single a.reverse]
          (single [L, M, R] 1)) =
      pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf []
        (Colouring.pieceValue (dotVar φ) (.annihilate a) [L, M, R]) := by
  have sL := rowStep_rungRow hL
  have sM := rowStep_rungRow hM
  have h₀ : IsPath fits rowStep z [rungRow (.single a), rungRow (.single a.reverse)]
      [pairOf L, pairOf M, pairOf R] := ⟨⟨_, _, _, rfl, sL, _, _, _, rfl, sM, _, rfl⟩, _, rfl, hR⟩
  obtain ⟨p', hp', hL⟩ := hL
  obtain ⟨p, hp, hM⟩ := hM
  have eM : pairAt a.2 M = (pairAt a.2 R).put p (!a.dir) := by rw [hM, pairAt_move_reverse]
  have eL : pairAt a.2 L = ((pairAt a.2 R).put p (!a.dir)).put p' a.dir := by
    rw [hL, pairAt_move, eM]
  have hl : ∀ x, pairOf M x (a.2 : ℕ) = pairOf R x (a.2 : ℕ) := fun x => by
    rw [hM, pairOf_move_of_ne hp x (by rw [Step.reverse_snd]; omega)]
  have hl' : ∀ x, pairOf L x (a.2 : ℕ) = pairOf R x (a.2 : ℕ) := fun x => by
    rw [hL, pairOf_move_of_ne hp' x (by omega), hl]
  have hD : (pairAt a.2 R).pigment p = PairState.only a.dir := by
    have := canMove_iff.1 hp
    rwa [dir_reverse, Bool.not_not] at this
  have hfit : ∀ q, PairState.Fits a.1 q (pairAt a.2 L) (pairAt a.2 M) (pairAt a.2 R) ↔
      L = R ∧ M = Colouring.move a.reverse q R := fun q => by
    have h₂ := canMove_iff.1 hp'
    rw [eM] at h₂
    have hoff : ∀ q p s, s ≠ a.source → s ≠ a.target →
        Colouring.move a.reverse q R p s = R p s := fun q p s h h' =>
      Colouring.move_of_site (by rwa [a.source_reverse]) (by rwa [a.target_reverse])
    rw [eL, eM, ← dirSign_dir, PairState.fits_annihilate _ _ _ _ _ hD h₂, ← eL, ← eM,
      ← pairAt_move_reverse, pairAt_eq_iff fun p s h h' => ?_, pairAt_eq_iff fun p s h h' => ?_]
    · rw [hM, hoff _ _ _ h h', hoff _ _ _ h h']
    · rw [hL, Colouring.move_of_site h h', hM, hoff _ _ _ h h']
  have h₁ : IsPath fits rowStep z [] [pairOf R] := ⟨⟨_, rfl⟩, _, rfl, hR⟩
  have h₂ := isPath_repeat (isColouring_pairOf R) h₁
  have h₃ := isPath_repeat (isColouring_pairOf R) h₂
  have e₃ : evaluation (fun i => φ (X i)) (foamCell z [] .shrink [0])
      (single [pairOf R, pairOf R, pairOf R] 1) = single [pairOf R, pairOf R] 1 :=
    (evaluation_foamCell_of_isPath _ (b := []) (c := [pairOf R, pairOf R]) (d := [pairOf R]) h₃ rfl
      rfl fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  have e₂ : evaluation (fun i => φ (X i)) (foamCell z [] .shrink [])
      (single [pairOf R, pairOf R] 1) = single [pairOf R] 1 :=
    evaluation_foamCell_nil _ h₂ fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩
  rw [pathTranslate_single, map_smul, pieceFoam, evaluation_mul, evaluation_mul,
    LinearMap.comp_apply, LinearMap.comp_apply]
  refine (congrArg (fun v => _ • evaluation _ _ (evaluation _ _ v)) ((evaluation_stepMembrane _
    h₀).trans (value_membrane_step _ _ _ sL.2 sM.2 hl' hl fun q hq =>
      ((hfit q).1 hq).2 ▸ Colouring.canMove_move_reverse))).trans ?_
  rw [map_sum, map_sum, Finset.smul_sum, Colouring.pieceValue, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [apply_ite (pathTranslate _ _ _), pathTranslate_single_smul, map_zero]
  by_cases hq : L = R ∧ M = Colouring.move a.reverse q R
  · rw [if_pos ((hfit q).2 hq), if_pos hq]
    obtain ⟨rfl, hq⟩ := hq
    obtain rfl : p = q := PairState.eq_of_put_eq (pairAt a.2 L) p q a.dir hD (by
      rw [← pairAt_move_reverse, ← pairAt_move_reverse, ← hM, ← hq])
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    obtain ⟨c, hc⟩ := exists_fin_two (pairOf L 1 (a.2 : ℕ))
    have E := (PairState.stepExp_annihilate c a.dir p (pairAt a.2 L) hD).expValue_eq
      (φ (X 0) - φ (X 1))
    rw [expValue_add hδ, expValue_add hδ, ite_target] at E
    have hback : Colouring.move a p M = L := by rw [hq, Colouring.move_move_reverse hp]
    rw [hback, ← Finsupp.smul_single_one, map_smul, e₃, map_smul, e₂, smul_smul,
      Finsupp.smul_single_one]
    refine congrArg _ ?_
    have hA := inv_across_dotVar (φ := φ) a (!p)
    rw [Bool.not_not] at hA
    rw [eM, PairState.put_put _ _ _ hD, hc, E, show (if L (!p) a.target = true then
      (Colouring.across (dotVar φ) a (!p) p)⁻¹ else 1) = _ from
        (if_congr Iff.rfl hA (expValue_zero _).symm).trans (apply_ite _ _ _ _).symm]
    simp only [chainWeight, rungWeight, stepFactor, hl, Step.reverse_snd, dir_reverse, hc, eM]
    field_simp [expValue_ne_zero hδ]
  · rw [if_neg (mt (hfit q).1 hq), if_neg hq, map_zero, map_zero, smul_zero]

/-- The opening of a rung labelled `2`. -/
theorem evaluation_pieceFoam_split (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) {L : Colouring m}
    (hR : fits z (pairOf R)) (hL : Colouring.rungMove (.double a) L R) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.split a)) (pathTranslate
        (rungWeight (φ (X 0) - φ (X 1))) pairOf [.double a] (single [L, R] 1)) =
      pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf [.single a, .single a]
        (Colouring.pieceValue (dotVar φ) (.split a) [L, R]) := by
  have sL := rowStep_rungRow hL
  have s₀ := rowStep_zero_self (isColouring_pairOf R)
  have h₀ : IsPath fits rowStep z [rungRow (.double a)] [pairOf L, pairOf R] :=
    ⟨⟨_, _, _, rfl, sL, _, rfl⟩, _, rfl, hR⟩
  have h₁ : IsPath fits rowStep z [rungRow (.double a), 0] [pairOf L, pairOf R, pairOf R] :=
    ⟨⟨_, _, _, rfl, sL, _, _, _, rfl, s₀, _, rfl⟩, _, rfl, hR⟩
  obtain ⟨p, hp, hp', hL⟩ := hL
  have hD : ∀ q, (pairAt a.2 R).pigment q = PairState.only (!a.dir) := fun q => by
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    exacts [canMove_iff.1 hp, canMove_iff.1 hp']
  have eR : pairAt a.2 R = (PairState.only (!a.dir), PairState.only (!a.dir)) :=
    Prod.ext (hD false) (hD true)
  have eL : pairAt a.2 L = (PairState.only a.dir, PairState.only a.dir) := by
    rw [hL, pairAt_move, pairAt_move]
    cases p <;> rfl
  have hl : ∀ q x, pairOf (Colouring.move a q R) x (a.2 : ℕ) = pairOf R x (a.2 : ℕ) := fun q x =>
    pairOf_move_of_ne (canMove_iff.2 (hD q)) x (by omega)
  have hl' : ∀ x, pairOf L x (a.2 : ℕ) = pairOf R x (a.2 : ℕ) := fun x => by
    rw [hL, pairOf_move_of_ne ((Colouring.canMove_move_of_ne (by simp)).2 hp') x (by omega), hl]
  have e₁ : evaluation (fun i => φ (X i)) (foamCell z [rungRow (.double a)] .stretch [])
      (single [pairOf L, pairOf R] 1) = single [pairOf L, pairOf R, pairOf R] 1 :=
    (evaluation_foamCell_of_isPath _ (b := [pairOf L]) (c := [pairOf R]) (d := []) h₀ rfl rfl
      fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  rw [pathTranslate_single, map_smul, pieceFoam, evaluation_mul, LinearMap.comp_apply]
  refine (congrArg (fun v => _ • evaluation _ _ v) e₁).trans ?_
  rw [evaluation_stepMembrane _ h₁, value_membrane_step _ _ _ sL.2 s₀.2 hl' (fun _ => rfl)
    fun q _ => canMove_iff.2 (hD q), Finset.smul_sum, Colouring.pieceValue, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨c, hc⟩ := exists_fin_two (pairOf R 1 (a.2 : ℕ))
  obtain ⟨hq, E⟩ := PairState.stepExp_split c a.dir q
  have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
  replace E := E.expValue_eq (φ (X 0) - φ (X 1))
  rw [expValue_add hδ, expValue_add hδ, expValue_zero] at E
  rw [dirSign_dir] at hq
  rw [eL, eR, if_pos hq, pathTranslate_single_smul, Finsupp.smul_single]
  refine congrArg _ ?_
  simp only [chainWeight, rungWeight, stepFactor, hl, pairAt_move, hc, eR, mul_one, one_smul]
  rw [← mul_inv]
  exact eq_inv_of_mul_eq_one_left (by rw [← E, mul_assoc])

/-- The closing of two rungs labelled `1`. -/
theorem evaluation_pieceFoam_merge (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) {L M : Colouring m}
    (hR : fits z (pairOf R)) (hL : Colouring.rungMove (.single a) L M)
    (hM : Colouring.rungMove (.single a) M R) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.merge a)) (pathTranslate
        (rungWeight (φ (X 0) - φ (X 1))) pairOf [.single a, .single a] (single [L, M, R] 1)) =
      pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf [.double a]
        (Colouring.pieceValue (dotVar φ) (.merge a) [L, M, R]) := by
  have sL := rowStep_rungRow hL
  have sM := rowStep_rungRow hM
  have h₀ : IsPath fits rowStep z [rungRow (.single a), rungRow (.single a)]
      [pairOf L, pairOf M, pairOf R] := ⟨⟨_, _, _, rfl, sL, _, _, _, rfl, sM, _, rfl⟩, _, rfl, hR⟩
  obtain ⟨p', hp', hL⟩ := hL
  obtain ⟨p, hp, hM⟩ := hM
  have eM : pairAt a.2 M = (pairAt a.2 R).put p a.dir := by rw [hM, pairAt_move]
  have h₁ := canMove_iff.1 hp
  have h₂ := canMove_iff.1 hp'
  obtain rfl : p' = !p := by
    rcases Bool.eq_or_eq_not p' p with rfl | h
    · rw [eM, PairState.pigment_put, if_pos rfl] at h₂
      exact absurd h₂ (PairState.only_ne _)
    · exact h
  have hD : ∀ q, (pairAt a.2 R).pigment q = PairState.only (!a.dir) := fun q => by
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    · exact h₁
    · rw [eM, PairState.pigment_put, if_neg (by simp)] at h₂
      exact h₂
  have eR : pairAt a.2 R = (PairState.only (!a.dir), PairState.only (!a.dir)) :=
    Prod.ext (hD false) (hD true)
  have eL : pairAt a.2 L = (PairState.only a.dir, PairState.only a.dir) := by
    rw [hL, pairAt_move, eM]
    cases p <;> exact Prod.ext rfl rfl
  have hl : ∀ x, pairOf M x (a.2 : ℕ) = pairOf R x (a.2 : ℕ) := fun x => by
    rw [hM, pairOf_move_of_ne hp x (by omega)]
  have hl' : ∀ x, pairOf L x (a.2 : ℕ) = pairOf R x (a.2 : ℕ) := fun x => by
    rw [hL, pairOf_move_of_ne hp' x (by omega), hl]
  have hfit : ∀ q, PairState.Fits a.reverse.1 q (pairAt a.2 L) (pairAt a.2 M) (pairAt a.2 R) ↔
      p = q := fun q => by
    rw [← neg_dirSign, eL, eM, eR]
    exact (PairState.stepExp_merge 0 a.dir p q).1
  have hMq : ∀ q, M = Colouring.move a q R ↔ p = q := fun q =>
    ⟨fun h => Colouring.move_inj_pigment hp (hM.symm.trans h), fun h => h ▸ hM⟩
  have sLR : rowStep (rungRow (.double a)) (pairOf L) (pairOf R) := rowStep_rungRow
    ⟨p, hp, (Colouring.canMove_move_of_ne (by simp)).1 (hM ▸ hp'), by rw [hL, hM]⟩
  have h₃ : IsPath fits rowStep z [rungRow (.double a), 0] [pairOf L, pairOf R, pairOf R] :=
    ⟨⟨_, _, _, rfl, sLR, _, _, _, rfl, rowStep_zero_self (isColouring_pairOf R), _, rfl⟩, _, rfl,
      hR⟩
  have e₃ : evaluation (fun i => φ (X i)) (foamCell z [rungRow (.double a)] .shrink [])
      (single [pairOf L, pairOf R, pairOf R] 1) = single [pairOf L, pairOf R] 1 :=
    (evaluation_foamCell_of_isPath _ (b := [pairOf L]) (c := [pairOf R, pairOf R]) (d := []) h₃ rfl
      rfl fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  rw [pathTranslate_single, map_smul, pieceFoam, evaluation, map_neg, LinearMap.neg_apply,
    ← evaluation, evaluation_mul, LinearMap.comp_apply]
  refine (congrArg (fun v => _ • -evaluation _ _ v) ((evaluation_stepMembrane _ h₀).trans
    (value_membrane_step (t := a.reverse) _ _ _ sL.2 sM.2 hl' hl fun q hq => by
      rw [← (hfit q).1 hq, hM]
      exact Colouring.canMove_reverse_move))).trans ?_
  rw [map_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, Colouring.pieceValue, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [apply_ite (pathTranslate _ _ _), pathTranslate_single_smul, map_zero]
  by_cases hq : p = q
  · refine (congrArg (fun v => _ • -evaluation _ _ v) (if_pos ((hfit q).2 hq))).trans ?_
    rw [if_pos ((hMq q).2 hq)]
    subst hq
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    obtain ⟨c, hc⟩ := exists_fin_two (pairOf R 1 (a.2 : ℕ))
    have E := (PairState.stepExp_merge c a.dir p p).2.expValue_eq (φ (X 0) - φ (X 1))
    rw [expValue_add hδ, expValue_add hδ, ← inv_across_dotVar] at E
    have hback : Colouring.move a.reverse p M = R := by rw [hM, Colouring.move_reverse_move hp]
    have hput := PairState.put_put (pairAt a.2 R) p (!a.dir) h₁
    rw [Bool.not_not] at hput
    rw [hback, ← Finsupp.smul_single_one, map_smul, e₃, smul_neg, smul_smul, ← neg_smul,
      Finsupp.smul_single_one]
    refine congrArg _ ?_
    simp only [chainWeight, rungWeight, stepFactor, hl, Step.reverse_snd, dir_reverse, hc, eM, hput]
    rw [eL, eR, E]
    field_simp [expValue_ne_zero hδ]
  · refine (congrArg (fun v => _ • -evaluation _ _ v) (if_neg (mt (hfit q).1 hq))).trans ?_
    rw [if_neg (mt (hMq q).1 hq), map_zero, neg_zero, smul_zero]

/-- The sphere with three dots. -/
theorem evaluation_pieceFoam_param (hR : fits z (pairOf R)) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.param : Sl2.Piece m [] []))
      (single [pairOf R] 1) = single [pairOf R] (dotVar φ false ^ 2) := by
  have h₀ : IsPath fits rowStep z [] [pairOf R] := ⟨⟨_, rfl⟩, _, rfl, hR⟩
  rw [pieceFoam, evaluation_foamCell_nil _ h₀ fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩]
  exact congrArg (single [pairOf R]) (neg_sq (φ (X 0))).symm

/-- A dot on an upright. -/
theorem evaluation_pieceFoam_dot {j : Fin m} (hR : Colouring.number R j = 1) :
    evaluation (fun i => φ (X i)) (pieceFoam (some (labelLevel (Colouring.labels R))) ℤ (.dot j))
      (single [pairOf R] 1) = single [pairOf R] (dotVar φ (R true j)) := by
  have hp : (Piece.dot (((j : ℕ) : ℤ) + 1)).IsFoam (labelLevel (Colouring.labels R)) := by
    refine ⟨rfl, rfl, ?_⟩
    change (labelLevel _ _ - labelLevel _ (_ + 1 - 1)).natAbs = 1
    rw [add_sub_cancel_right, labelLevel_succ, add_sub_cancel_left, Colouring.labels_val, hR]
    rfl
  have := evaluation_foamCell (fun i => φ (X i)) (u := []) (v := []) (b := []) (c := [pairOf R])
    (d := []) rfl hp rfl rfl
  refine this.trans ((embed_single ..).trans (congrArg (single [pairOf R]) ?_))
  refine congrArg Neg.neg ?_
  rw [Fin.sum_univ_two]
  simp only [add_sub_cancel_right, pairOf_succ, add_eq_left, show finTwoEquiv 0 = false from rfl,
    show finTwoEquiv 1 = true from rfl]
  rw [Colouring.number] at hR
  revert hR
  cases R false j <;> cases R true j <;> simp [finTwoEquiv]

/-- A dot on a rung. -/
theorem evaluation_pieceFoam_rungDot {a : Step m} {p : Bool} (hR : fits z (pairOf R))
    (hp : Colouring.CanMove a p R) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.rungDot a))
      (single [pairOf (Colouring.move a p R), pairOf R] 1) =
        single [pairOf (Colouring.move a p R), pairOf R] (dotVar φ p) := by
  have h₀ : IsPath fits rowStep z [rungRow (.single a)] [pairOf (Colouring.move a p R), pairOf R] :=
    ⟨⟨_, _, _, rfl, rowStep_rungRow (r := .single a) ⟨p, hp, rfl⟩, _, rfl⟩, _, rfl, hR⟩
  have h₁ : (rungRow (.single a) (((a.2 : ℕ) : ℤ) + 1)).natAbs = 1 := by simp [rungRow_single_eq]
  rw [pieceFoam, evaluation_foamCell_nil _ h₀ fun h h₂ h₃ => ⟨h₂, h₃, h₁⟩]
  refine congrArg (single [pairOf (Colouring.move a p R), pairOf R]) (congrArg Neg.neg ?_)
  rw [pairOf_move hp]
  refine (Finset.sum_eq_single (finTwoEquiv.symm p) (fun q _ hq => if_pos ?_)
    fun h => absurd (Finset.mem_univ _) h).trans (if_neg ?_)
  · simp [raise, hq]
  · simp [raise]

/-- The exchange of two rungs. -/
theorem evaluation_pieceFoam_exchange (hφ : φ (X 0) ≠ φ (X 1)) {a b : Step m} (hab : a.2 ≠ b.2)
    {L M : Colouring m} (hR : fits z (pairOf R)) (hL : Colouring.rungMove (.single a) L M)
    (hM : Colouring.rungMove (.single b) M R) {ν : Labels m}
    (ha : (Rung.single a).act (some (Colouring.labels R)) = some ν) :
    evaluation (fun i => φ (X i)) (pieceFoam z ℤ (.exchange a b)) (pathTranslate
        (rungWeight (φ (X 0) - φ (X 1))) pairOf [.single a, .single b] (single [L, M, R] 1)) =
      pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf [.single b, .single a]
        (Colouring.pieceValue (dotVar φ) (.exchange a b) [L, M, R]) := by
  classical
  have sL := rowStep_rungRow hL
  have sM := rowStep_rungRow hM
  have h₀ : IsPath fits rowStep z [rungRow (.single a), rungRow (.single b)]
      [pairOf L, pairOf M, pairOf R] := ⟨⟨_, _, _, rfl, sL, _, _, _, rfl, sM, _, rfl⟩, _, rfl, hR⟩
  obtain ⟨p, hp, rfl⟩ := hL
  obtain ⟨q, hq, rfl⟩ := hM
  rw [pathTranslate_single, map_smul, pieceFoam, evaluation_mul, LinearMap.comp_apply]
  refine (congrArg (fun v => _ • evaluation _ _ v) ((evaluation_stepMembrane _ h₀).trans
    (value_moveBack _ _ _ hq))).trans ?_
  have hv : Colouring.pieceValue (dotVar φ) (.exchange a b)
      [Colouring.move a p (Colouring.move b q R), Colouring.move b q R, R] =
        if Colouring.CanMove a p R then
          single [Colouring.move a p (Colouring.move b q R), Colouring.move a p R, R]
            (if a.target = b.source then Colouring.across (dotVar φ) a q p else 1) else 0 := by
    rw [Colouring.pieceValue, Finset.sum_eq_single p (fun p' _ h => Finset.sum_eq_zero fun q' _ =>
        if_neg fun h' => h (Colouring.move_inj_pigment hp h'.2.1).symm) (by simp),
      Finset.sum_eq_single q (fun q' _ h =>
        if_neg fun h' => h (Colouring.move_inj_pigment hq h'.1).symm) (by simp)]
    exact if_congr (by simp) rfl rfl
  have h₁ : IsNext (pairOf (Colouring.move a p (Colouring.move b q R))) (pairOf R) → ∀ r : K,
      evaluation (fun i => φ (X i))
        (foamCell z [] (stepMembrane (rungRow (.single a) + rungRow (.single b)) 0 a) [])
          (single [pairOf (Colouring.move a p (Colouring.move b q R)), pairOf R, pairOf R] r) =
      r • if Colouring.CanMove a p R then
        single [pairOf (Colouring.move a p (Colouring.move b q R)), pairOf (Colouring.move a p R),
          pairOf R] (weight (fun i => φ (X i)) (pairOf (Colouring.move a p (Colouring.move b q R)))
            (pairOf R) (pairOf (Colouring.move a p R)) (pairOf R) ((a.2 : ℕ) + 1)) else 0 :=
    fun h r => by
      have h₂ : IsPath fits rowStep z [rungRow (.single a) + rungRow (.single b), 0]
          [pairOf (Colouring.move a p (Colouring.move b q R)), pairOf R, pairOf R] :=
        ⟨⟨_, _, _, rfl, ⟨fun i => by rw [sL.1, sM.1, Finsupp.add_apply]; ring, h⟩, _, _, _, rfl,
          rowStep_zero_self (isColouring_pairOf R), _, rfl⟩, _, rfl, hR⟩
      have e := (evaluation_stepMembrane (fun i => φ (X i)) h₂).trans
        (value_moveForth _ _ _ hab hq hp ha rfl)
      rw [← e, ← map_smul, Finsupp.smul_single_one]
  rw [hv]
  by_cases h : Colouring.CanMove a p R
  · have hn := isNext_exchange hab hq hp h
    rw [if_pos hn, if_pos h, pathTranslate_single_smul, h₁ hn, if_pos h, Finsupp.smul_single,
      Finsupp.smul_single]
    refine congrArg (single [_, _, _]) ?_
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    have E := weight_exchange (fun i => φ (X i)) hφ hab hq hp h
    have hA : (if a.target = b.source then Colouring.across (dotVar φ) a q p else 1) =
        if a.target = b.source then expValue (φ (X 0) - φ (X 1)) (acrossExp a.dir q) else 1 := by
      refine if_ctx_congr Iff.rfl (fun hs => ?_) fun _ => rfl
      rw [(Bool.eq_or_eq_not p q).resolve_left fun e => ?_, across_dotVar]
      have := h.2
      rw [hs, e, hq.1] at this
      exact Bool.noConfusion this
    have hne : ∀ (r : Step m) R, stepFactor (φ (X 0) - φ (X 1)) r R ≠ 0 := fun _ _ =>
      expValue_ne_zero hδ _
    simp only [chainWeight, rungWeight, smul_eq_mul, hA]
    field_simp [hne]
    linear_combination E
  · rw [if_neg h, map_zero]
    split_ifs with hn
    · rw [h₁ hn, if_neg h, smul_zero, smul_zero]
    · rw [map_zero, smul_zero]

/-- A rung that does not reach the zero object takes its label from where it starts. -/
theorem label_le_of_act {r : Rung m} {ℓ ν : Labels m} (h : r.act (some ℓ) = some ν) :
    r.label ≤ (ℓ r.step.source : ℕ) := by
  rw [Rung.act] at h
  split_ifs at h with h'
  exact h'.1

/-- **The foam of an elementary foam between ladders** has the same values, up to the factors of the
rungs. -/
theorem evaluation_pieceCell_of_ne (hφ : φ (X 0) ≠ φ (X 1)) (g : Sl2.Gen m)
    {t : List (Colouring m)} (ht : IsPath Colouring.fits Colouring.rungMove g.reg g.dom t) :
    evaluation (fun i => φ (X i)) (pieceCell g)
        (pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf g.dom (single t 1)) =
      pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf g.cod
        (Colouring.pieceValue (dotVar φ) g.1.2.2.2 t) := by
  obtain ⟨⟨ℓ, s, u, P⟩, hP⟩ := g
  obtain ⟨hs, R, hR, hf⟩ := ht
  obtain rfl : ℓ = Colouring.labels R := Option.some.inj hf
  have hz : fits (some (labelLevel (Colouring.labels R))) (pairOf R) :=
    fits_labelLevel_iff.2 ⟨R, rfl, rfl⟩
  have h₀ : ∀ (f : Cell) (c : K), evaluation (fun i => φ (X i)) f (single [pairOf R] 1) =
      single [pairOf R] c → evaluation (fun i => φ (X i)) f
        (pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf [] (single [R] 1)) =
          pathTranslate (rungWeight (φ (X 0) - φ (X 1))) pairOf [] (single [R] c) := fun f c h => by
    rw [pathTranslate_single, pathTranslate_single_smul]
    exact (congrArg _ (one_smul K _)).trans (h.trans (congrArg _ (one_mul c).symm))
  cases P with
  | param =>
    obtain ⟨R', rfl⟩ := hs
    obtain rfl : R' = R := by simpa using hR
    exact h₀ _ _ (evaluation_pieceFoam_param hz)
  | dot j =>
    obtain ⟨R', rfl⟩ := hs
    obtain rfl : R' = R := by simpa using hR
    exact h₀ _ _ (evaluation_pieceFoam_dot (congrArg Fin.val hP.2.2))
  | rungDot a =>
    obtain ⟨L, M, s, rfl, ⟨p, hp, rfl⟩, R', e⟩ := hs
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain rfl : M = R := by simpa using hR
    have hv : Colouring.pieceValue (dotVar φ) (.rungDot a) [Colouring.move a p M, M] =
        single [Colouring.move a p M, M] (dotVar φ p) :=
      (Finset.sum_eq_single p (fun q _ h => if_neg fun h' => h
        (Colouring.move_inj_pigment hp h').symm) (by simp)).trans (if_pos rfl)
    have e := evaluation_pieceFoam_rungDot (φ := φ) hz hp
    refine (congrArg _ (pathTranslate_single ..)).trans ?_
    refine (map_smul ..).trans ((congrArg _ e).trans ?_)
    refine Eq.trans ?_ (congrArg _ hv.symm)
    exact (Finsupp.smul_single ..).trans (pathTranslate_single_smul ..).symm
  | create a =>
    obtain ⟨R', rfl⟩ := hs
    obtain rfl : R' = R := by simpa using hR
    obtain ⟨ν, hν⟩ : ∃ ν, (Rung.single a.reverse).act (some (Colouring.labels R')) = some ν := by
      have := hP.1
      rw [hP.2.1] at this
      refine Option.ne_none_iff_exists'.1 fun h => ?_
      simp [wordAct, h] at this
    refine Eq.trans ?_ (evaluation_pieceFoam_create hφ a hz (a.source_reverse ▸ label_le_of_act hν))
    exact congrArg _ ((pathTranslate_single ..).trans (one_smul ..))
  | annihilate a =>
    obtain ⟨L, M, s, rfl, hL, M', R', s', e, hM, R'', e'⟩ := hs
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e'
    obtain rfl : R' = R := by simpa using hR
    exact evaluation_pieceFoam_annihilate hφ a hz hL hM
  | split a =>
    obtain ⟨L, M, s, rfl, hL, R', e⟩ := hs
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain rfl : M = R := by simpa using hR
    exact evaluation_pieceFoam_split hφ a hz hL
  | merge a =>
    obtain ⟨L, M, s, rfl, hL, M', R', s', e, hM, R'', e'⟩ := hs
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e'
    obtain rfl : R' = R := by simpa using hR
    exact evaluation_pieceFoam_merge hφ a hz hL hM
  | exchange a b =>
    obtain ⟨L, M, s, rfl, hL, M', R', s', e, hM, R'', e'⟩ := hs
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e'
    obtain rfl : R' = R := by simpa using hR
    obtain ⟨ν, hν⟩ : ∃ ν, (Rung.single a).act (some (Colouring.labels R')) = some ν := by
      have := hP.1
      rw [hP.2.1] at this
      refine Option.ne_none_iff_exists'.1 fun h => ?_
      simp [wordAct, h] at this
    exact evaluation_pieceFoam_exchange hφ hP.2.2 hz hL hM hν

end Values

/-- **The foam of an elementary foam between ladders** has the same values for opposite variables,
up to the factors of the rungs. -/
theorem evaluation_pieceCell (g : Sl2.Gen m) {t : List (Colouring m)}
    (ht : IsPath Colouring.fits Colouring.rungMove g.reg g.dom t) :
    evaluation oppositeVars (pieceCell g)
        (pathTranslate (rungWeight (oppositeVars 0 - oppositeVars 1)) pairOf g.dom (single t 1)) =
      pathTranslate (rungWeight (oppositeVars 0 - oppositeVars 1)) pairOf g.cod
        (Colouring.pieceValue Colouring.genericVar g.1.2.2.2 t) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom (RatFunc ℚ)) oppositeVars
  have hX : ∀ i, φ (X i) = oppositeVars i := fun i => MvPolynomial.eval₂Hom_X' ..
  have hv : dotVar φ = Colouring.genericVar := funext fun p => by
    cases p <;> simp [dotVar, hX, oppositeVars, finTwoEquiv, Colouring.genericVar]
  have hφ : φ (X 0) ≠ φ (X 1) := by
    rw [hX, hX]
    exact fun h => RatFunc.X_ne_zero (self_eq_neg.1 h)
  have := evaluation_pieceCell_of_ne hφ g ht
  rwa [hv, funext hX, hX, hX] at this

end FoamCat.Sl2.AllWebs
