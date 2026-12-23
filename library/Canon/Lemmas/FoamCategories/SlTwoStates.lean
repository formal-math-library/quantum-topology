/-
The states of the three-dimensional representation seen from categorified `sl₂` in coordinates.
-/
import Canon.KacMoody.DividedPower.Letter
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.KacMoody.BubbleRescale
import Canon.Lemmas.KacMoody.RankOneThreeU

/-!
# Categorified `sl₂` acts on three weights

Let `α`, `h` be the simple root and coroot of `sl₂` on the weights `Fin 1 → ℤ`, `Q = 0` and `c`
any compatible bubble parameters.  Reading a weight by its coordinate, rescaling to the
parameters `1` and passing to Rouquier's 2-category gives operators on the states of the
three-dimensional representation, which kill the relations of `KacMoody.U`.

* `FoamCat.SlTwoStates.dot_ne_zero`: the dot on `E 1_{-2}` is not zero.
* `FoamCat.SlTwoStates.not_isIdempotentComplete`: the sums of shifted words from `-2` to `2` do
  not split all idempotents: that of the divided square of `E` has trace `1`, and every word has
  an even number of states.
-/

open CategoryTheory Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.SlTwoStates

/-- The index set of the simple roots of `sl₂`. -/
abbrev Ind : Type := Fin (2 - 1)

/-- The weights of `sl₂` by their coordinate. -/
abbrev Wt : Type := Fin (2 - 1) → ℤ

/-- The weight with the coordinate `y`. -/
abbrev wt (y : ℤ) : Wt := fun _ => y

/-- A letter without its index. -/
def letter (l : Letter Ind) : Letter Unit := (l.1, ())

/-- A generator at the weight with the coordinate `y`, without its indices. -/
def relabel (g : Gen Ind Wt (LeftGen Ind Wt)) (y : ℤ) : Gen Unit ℤ (LeftGen Unit ℤ) :=
  Sum.map (fun _ => ((), y)) (Sum.map (fun _ => ((), (), y)) (Sum.map (fun _ => ((), y))
    (Sum.map (fun _ => ((), y)) (Sum.map (fun _ => ((), y)) fun _ => ((), y))))) g

/-- A generator as a diagram. -/
def image (g : Gen Ind Wt (LeftGen Ind Wt)) (y : ℤ) :
    PreCell ℤ (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ)) :=
  FreeAlgebra.ι ℤ (([] : List (Letter Unit)), relabel g y, ([] : List (Letter Unit)))

/-- The translation of diagrams over the weight with the coordinate `y`. -/
def translate (y : ℤ) : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt)) →ₐ[ℤ]
    PreCell ℤ (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ)) :=
  cellTranslate (act RankOne.root) letter image y

local instance : Subsingleton Ind := inferInstanceAs (Subsingleton (Fin 1))

variable (α : Ind → Wt) (h : Ind → Wt →+ ℤ)
  (Q : Ind → Ind → MvPolynomial (Fin 2) ℤ) (c : Wt → Ind → ℤˣ)
  [hc : Fact (IsBubbleCompatible α h Q c)]
  (hα : ∀ i, α i = wt 2) (hh : ∀ i y, h i (wt y) = y) (hQ : ∀ i j, Q i j = 0)

/-- The bubble parameters by coordinates. -/
def param (y : ℤ) (_ : Unit) : ℤˣ := c (wt y) 0

/-- The operator of a combination of diagrams over the weight with the coordinate `y`. -/
def op (y : ℤ) (ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))) :
    (List (Option Bool) →₀ ℤ) →ₗ[ℤ] (List (Option Bool) →₀ ℤ) :=
  stateOp (RankOne.loc ℤ) (subst (imgUA ℤ RankOne.root RankOne.coroot fun _ _ => 1)
    (rescale (bubbleScale (param c) fun _ _ => 1) (translate y ρ)))

include hα

omit hc in
/-- The letters move the coordinates as they move the weights. -/
theorem act_wt (l : Letter Ind) (y : ℤ) :
    act α l (wt y) = wt (act RankOne.root (letter l) y) := by
  funext j
  simp [act, letter, hα, RankOne.root]

omit hc in
/-- The words move the coordinates as they move the weights. -/
theorem wordAct_wt (y : ℤ) : ∀ v : List (Letter Ind),
    wordAct (act α) v (wt y) = wt (wordAct (act RankOne.root) (v.map letter) y)
  | [] => rfl
  | l :: v => by simp [wordAct_cons, wordAct_wt y v, act_wt α hα]

omit hc hα in
/-- A layer goes to the layer without the indices. -/
theorem translate_gen (u v : List (Letter Ind)) (g : Wt → Gen Ind Wt (LeftGen Ind Wt))
    (g' : ℤ → Gen Unit ℤ (LeftGen Unit ℤ)) (hg : ∀ μ y, relabel (g μ) y = g' y) (y : ℤ) :
    translate y (gen ℤ α (wt y) u g v) =
      gen ℤ RankOne.root y (u.map letter) g' (v.map letter) := by
  simp [translate, gen, cellTranslate_ι, image, whisk_ι, hg]

omit hc in
/-- A translated diagram runs between the translated words. -/
theorem translate_mem_cells {y : ℤ} {x x' : List (Letter Ind)}
    {ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))}
    (hρ : ρ ∈ cells ℤ (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (wt y) x x') :
    translate y ρ ∈ cells ℤ (act RankOne.root) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) y (x.map letter) (x'.map letter) := by
  refine cellTranslate_mem_cells (C := fun a y => a = wt y)
    (fun l a y ha => by subst ha; exact act_wt α hα l y) (fun g y _ => ?_) rfl hρ
  refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩ <;>
    rcases g with g | g | g | g | g | g <;>
    simp [relabel, Gen.reg, Gen.dom, Gen.cod, leftReg, leftDom, leftCod, letter, act,
      RankOne.root, wordAct_cons, wordAct_nil, isDiag_nil_iff]

include hh hQ

omit hc hα hQ in
/-- The clockwise bubbles, real or fake, go to those of the coordinate. -/
theorem translate_cwBubble (y : ℤ) (i : Ind) (a : ℕ) :
    translate y (cwBubble ℤ α h c (wt y) i a) =
      cwBubble ℤ RankOne.root RankOne.coroot (param c) y () a := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h₁ : ∀ m, translate y (bubbleCW ℤ α (wt y) (0 : Ind) m) =
      bubbleCW ℤ RankOne.root y () m := fun m => by
    simp [bubbleCW, translate, gen, cellTranslate_ι, image, relabel, whisk_ι, letter, Gen.dot,
      Gen.lunit, Gen.counit, Gen.extra]
  have h₂ : ∀ m, translate y (bubbleCCW ℤ α (wt y) (0 : Ind) m) =
      bubbleCCW ℤ RankOne.root y () m := fun m => by
    simp [bubbleCCW, translate, gen, cellTranslate_ι, image, relabel, whisk_ι, letter, Gen.dot,
      Gen.unit, Gen.lcounit, Gen.extra]
  unfold cwBubble
  rw [show RankOne.coroot () y = h 0 (wt y) by simp [hh, RankOne.coroot]]
  split_ifs
  · exact h₁ _
  · rw [map_invSeries]
    simp only [h₂]
    rfl

omit hc hα hQ in
/-- The counterclockwise bubbles, real or fake, go to those of the coordinate. -/
theorem translate_ccwBubble (y : ℤ) (i : Ind) (a : ℕ) :
    translate y (ccwBubble ℤ α h c (wt y) i a) =
      ccwBubble ℤ RankOne.root RankOne.coroot (param c) y () a := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h₁ : ∀ m, translate y (bubbleCW ℤ α (wt y) (0 : Ind) m) =
      bubbleCW ℤ RankOne.root y () m := fun m => by
    simp [bubbleCW, translate, gen, cellTranslate_ι, image, relabel, whisk_ι, letter, Gen.dot,
      Gen.lunit, Gen.counit, Gen.extra]
  have h₂ : ∀ m, translate y (bubbleCCW ℤ α (wt y) (0 : Ind) m) =
      bubbleCCW ℤ RankOne.root y () m := fun m => by
    simp [bubbleCCW, translate, gen, cellTranslate_ι, image, relabel, whisk_ι, letter, Gen.dot,
      Gen.unit, Gen.lcounit, Gen.extra]
  unfold ccwBubble
  rw [show RankOne.coroot () y = h 0 (wt y) by simp [hh, RankOne.coroot]]
  split_ifs
  · exact h₂ _
  · rw [map_invSeries]
    simp only [h₁]
    rfl

omit hc in
/-- The relations of `U` go to relations of the 2-category with weights in `ℤ`. -/
theorem translate_rel (y : ℤ) (x x' : List (Letter Ind))
    (ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt)))
    (hρ : ρ ∈ coreRel ℤ α Q (wt y) x x' ∪ extendedRel ℤ α h c (wt y) x x') :
    translate y ρ ∈ coreRel ℤ RankOne.root (fun _ _ => 0) y (x.map letter) (x'.map letter) ∪
      extendedRel ℤ RankOne.root RankOne.coroot (param c) y (x.map letter) (x'.map letter) := by
  have eg := fun u v g g' hg => translate_gen α u v g g' hg y
  have hd : ∀ u v i, translate y (gen ℤ α (wt y) u (Gen.dot i) v) =
      gen ℤ RankOne.root y (u.map letter) (Gen.dot ()) (v.map letter) :=
    fun u v i => eg u v _ _ fun _ _ => rfl
  have hx : ∀ u v i j, translate y (gen ℤ α (wt y) u (Gen.cross i j) v) =
      gen ℤ RankOne.root y (u.map letter) (Gen.cross () ()) (v.map letter) :=
    fun u v i j => eg u v _ _ fun _ _ => rfl
  have hu : ∀ u v i, translate y (gen ℤ α (wt y) u (Gen.unit i) v) =
      gen ℤ RankOne.root y (u.map letter) (Gen.unit ()) (v.map letter) :=
    fun u v i => eg u v _ _ fun _ _ => rfl
  have hn : ∀ u v i, translate y (gen ℤ α (wt y) u (Gen.counit i) v) =
      gen ℤ RankOne.root y (u.map letter) (Gen.counit ()) (v.map letter) :=
    fun u v i => eg u v _ _ fun _ _ => rfl
  have hlu : ∀ u v i, translate y (gen ℤ α (wt y) u (Gen.lunit i) v) =
      gen ℤ RankOne.root y (u.map letter) (Gen.lunit ()) (v.map letter) :=
    fun u v i => eg u v _ _ fun _ _ => rfl
  have hln : ∀ u v i, translate y (gen ℤ α (wt y) u (Gen.lcounit i) v) =
      gen ℤ RankOne.root y (u.map letter) (Gen.lcounit ()) (v.map letter) :=
    fun u v i => eg u v _ _ fun _ _ => rfl
  have hs : ∀ i j, translate y (sigma ℤ α (wt y) i j) = sigma ℤ RankOne.root y () () :=
    fun i j => by
    simp [sigma, hx, hu, hn, letter]
  have hs' : ∀ i j, translate y (sigma' ℤ α (wt y) i j) = sigma' ℤ RankOne.root y () () :=
    fun i j => by simp [sigma', hx, hlu, hln, letter]
  have hcw : ∀ i m, translate y (bubbleCW ℤ α (wt y) i m) = bubbleCW ℤ RankOne.root y () m :=
    fun i m => by simp [bubbleCW, hd, hn, hlu, letter]
  have hccw : ∀ i m, translate y (bubbleCCW ℤ α (wt y) i m) = bubbleCCW ℤ RankOne.root y () m :=
    fun i m => by simp [bubbleCCW, hd, hu, hln, letter]
  have hh' : ∀ i, h i (wt y) = RankOne.coroot () y := fun i => by simp [hh, RankOne.coroot]
  have hp : ∀ i, c (wt y) i = param c y () := fun i => by rw [Subsingleton.elim i 0]; rfl
  have hw : ∀ (u v : List (Letter Ind)) m, translate y (whisk ℤ u v m) =
      whisk ℤ (u.map letter) (v.map letter)
        (translate (wordAct (act RankOne.root) (v.map letter) y) m) :=
    fun u v m => cellTranslate_whisk letter image y u v m
  rcases hρ with hρ | hρ
  · left
    rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, -, -, -⟩ | ⟨i, j, hij, -, -, -⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hij, -, -, -⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
    · exact .inl ⟨(), (), rfl, rfl, by simp [hQ, KLRAlgebra.evalTwo, hx]⟩
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij
    · exact .inr (.inr (.inr (.inl ⟨(), rfl, rfl, by simp [hd, hx, letter]⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨(), rfl, rfl, by simp [hd, hx, letter]⟩))))
    · exact absurd (Subsingleton.elim i l) hij
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), (), rfl, rfl, by simp [hQ, KLRAlgebra.divDiff, hx, letter]⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), rfl, rfl, by simp [hu, hn, letter]⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨(), rfl, rfl, by simp [hu, hn, letter]⟩)))))))
  · right
    rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
      ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, -, -, -⟩ |
      ⟨i, j, hij, -, -, -⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩
    · exact .inl ⟨(), rfl, rfl, by simp [hlu, hln, letter]⟩
    · exact .inr (.inl ⟨(), rfl, rfl, by simp [hlu, hln, letter]⟩)
    · exact .inr (.inr (.inl ⟨(), rfl, rfl, by simp [hd, hu, hn, hlu, hln, letter]⟩))
    · exact .inr (.inr (.inr (.inl ⟨(), (), rfl, rfl, by
        simp [hx, hu, hn, hlu, hln, letter]⟩)))
    · exact .inr (.inr (.inr (.inr (.inl
        ⟨(), m, hh' i ▸ hm, rfl, rfl, by simp [hcw]⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), m, hh' i ▸ hm, rfl, rfl, by simp [hcw, hp]⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), m, hh' i ▸ hm, rfl, rfl, by simp [hccw]⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), m, hh' i ▸ hm, rfl, rfl, by simp [hccw, hp]⟩)))))))
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), rfl, rfl, by
          simp [hd, hx, hn, hlu, hw, translate_cwBubble α h c hh, hh', letter]⟩))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), rfl, rfl, by
          simp [hd, hx, hu, hln, hw, act_wt α hα, translate_ccwBubble α h c hh, hh,
            RankOne.coroot, letter]⟩)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(), rfl, rfl, by
          simp [hd, hn, hlu, hs, hs', translate_ccwBubble α h c hh, hh', letter]⟩))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨(), rfl, rfl, by
          simp [hd, hu, hln, hs, hs', translate_cwBubble α h c hh, hh', letter]⟩))))))))))))

/-- The translation of what vanishes in `U` vanishes on the states. -/
theorem op_eq_zero {y : ℤ} {x x' : List (Letter Ind)}
    {ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))}
    (hρ : ρ ∈ ideal ℤ (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam u v => coreRel ℤ α Q lam u v ∪ extendedRel ℤ α h c lam u v) (wt y) x x')
    {s : List (Option Bool)}
    (hs : IsState (act RankOne.root) RankOne.okLabel y (x.map letter) s) :
    op c y ρ (Finsupp.single s 1) = 0 := by
  have hp : IsBubbleCompatible RankOne.root RankOne.coroot (fun _ _ => (0 : MvPolynomial (Fin 2) ℤ))
      (param c) := ⟨fun μ _ => by
        have e := hc.out.1 (wt μ) 0
        rw [hα, show wt μ + wt 2 = wt (μ + 2) from rfl] at e
        exact e, fun _ i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h₁ : translate y ρ ∈ ideal ℤ (act RankOne.root) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (fun lam u v => coreRel ℤ RankOne.root (fun _ _ => 0) lam u v ∪
        extendedRel ℤ RankOne.root RankOne.coroot (param c) lam u v) y (x.map letter)
        (x'.map letter) := by
    refine cellTranslate_mem_ideal (C := fun a z => a = wt z)
      (fun l a z ha => by subst ha; exact act_wt α hα l z) (fun g z hz => ?_) ?_ rfl hρ
    · refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩ <;>
        rcases g with g | g | g | g | g | g <;>
        simp [relabel, Gen.reg, Gen.dom, Gen.cod, leftReg, leftDom, leftCod, letter, act,
          RankOne.root, wordAct_cons, wordAct_nil, isDiag_nil_iff]
    · rintro a z u v r rfl hr hrc
      exact mem_ideal_of_mem (translate_rel α h Q c hα hh hQ z u v r hr)
        (translate_mem_cells α hα hrc)
  have h₂ := (rescaling_bubbleScale hp
    (Fact.out (p := IsBubbleCompatible RankOne.root RankOne.coroot
      (fun _ _ => (0 : MvPolynomial (Fin 2) ℤ)) fun _ _ => 1))).rescale_mem_ideal h₁
  have h₃ := subst_mem_ideal (R' := fun lam u v => coreRel ℤ RankOne.root (fun _ _ => 0) lam u v ∪
      invRel ℤ RankOne.root RankOne.coroot lam u v)
    (imgUA_mem_cells ℤ RankOne.root RankOne.coroot (fun _ _ => 1))
    (subst_imgUA_mem_rel_of_cartanDatum (⟨fun _ _ => 2, fun _ => 1, fun _ => rfl,
        fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => Nat.one_pos, fun _ _ => rfl⟩ :
        QuantumGroup.CartanDatum Unit) RankOne.root RankOne.coroot
      (fun _ _ => by simp [RankOne.root, RankOne.coroot]) ℤ (fun _ _ => 0) (fun _ => rfl)
      (fun _ _ => by simp) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ _ => 1)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => rfl) (fun _ _ => 1)
      (fun _ _ _ => by simp)) h₂
  exact stateOp_eq_zero_of_mem_ideal RankOne.loc_mem_states RankOne.loc_exch RankOne.stateOp_rel h₃
    (Finsupp.single_mem_supported ℤ 1 hs)

omit hc hh hQ in
/-- The operator of a combination of diagrams sends states to states. -/
theorem op_mem {y : ℤ} {x x' : List (Letter Ind)}
    {ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))}
    (hρ : ρ ∈ cells ℤ (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (wt y) x x')
    {s : List (Option Bool)}
    (hs : IsState (act RankOne.root) RankOne.okLabel y (x.map letter) s) :
    op c y ρ (Finsupp.single s 1) ∈ Finsupp.supported ℤ ℤ
      {t | IsState (act RankOne.root) RankOne.okLabel y (x'.map letter) t} :=
  stateOp_mem_states RankOne.loc_mem_states
    (subst_mem_cells (imgUA_mem_cells ℤ RankOne.root RankOne.coroot (fun _ _ => 1))
      (rescale_mem_cells _ (translate_mem_cells α hα hρ))) (Finsupp.single_mem_supported ℤ 1 hs)

/-- The states of the translation of a word from `-2`. -/
def states (x : List (Letter Ind)) : Finset (List (Option Bool)) :=
  statesOfDeg (act RankOne.root) RankOne.okLabel (fun _ => 0) (-2) (x.map letter) 0

omit hc hα hh hQ in
/-- The members of `states` are the states. -/
theorem mem_states {x : List (Letter Ind)} {s : List (Option Bool)} :
    s ∈ states x ↔ IsState (act RankOne.root) RankOne.okLabel (-2) (x.map letter) s := by
  simp [states, labelsDeg]

omit hc hα hh hQ in
/-- The operator, as a linear map of the combination of diagrams. -/
def opLin (y : ℤ) : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt)) →ₗ[ℤ]
    ((List (Option Bool) →₀ ℤ) →ₗ[ℤ] (List (Option Bool) →₀ ℤ)) :=
  stateOp (RankOne.loc ℤ) ∘ₗ ((subst (imgUA ℤ RankOne.root RankOne.coroot fun _ _ => 1)).comp
    ((rescale (bubbleScale (param c) fun _ _ => 1)).comp (translate y))).toLinearMap

omit hc hα hh hQ in
/-- The operator of a product: the first factor acts first. -/
theorem op_mul (y : ℤ) (ρ σ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))) :
    op c y (ρ * σ) = op c y σ ∘ₗ op c y ρ := by
  simp only [op, map_mul, stateOp_mul]

omit hc hα hh hQ in
/-- The operator of the empty diagram. -/
theorem op_one (y : ℤ) :
    op c y (1 : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))) = LinearMap.id := by
  simp only [op, map_one, stateOp_one]

omit hc hα hh hQ in
/-- The sum of the diagonal coefficients on the states of a word, as a linear functional. -/
def diagonal (x : List (Letter Ind)) :
    PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt)) →ₗ[ℤ] ℤ :=
  ∑ s ∈ states x, (Finsupp.lapply s ∘ₗ LinearMap.applyₗ (Finsupp.single s (1 : ℤ))) ∘ₗ
    opLin c (-2)

omit hc hα hh hQ in
/-- The diagonal sum of the operator of a combination of diagrams. -/
theorem diagonal_apply (x : List (Letter Ind))
    (ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))) :
    diagonal c x ρ = ∑ s ∈ states x, op c (-2) ρ (Finsupp.single s 1) s := by
  rw [diagonal, LinearMap.coe_sum, Finset.sum_apply]
  rfl

/-- The diagonal sums vanish on relations. -/
theorem diagonal_eq_zero {x : List (Letter Ind)}
    {ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))}
    (hρ : ρ ∈ ideal ℤ (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam u v => coreRel ℤ α Q lam u v ∪ extendedRel ℤ α h c lam u v) (wt (-2)) x x) :
    diagonal c x ρ = 0 := by
  rw [diagonal_apply]
  exact Finset.sum_eq_zero fun s hs => by
    rw [op_eq_zero α h Q c hα hh hQ hρ (mem_states.1 hs)]; rfl

/-- The trace of a 2-endomorphism on the states of its word. -/
def statesTrace {b : U ℤ α h Q c} (f : U.obj ℤ α h Q c (wt (-2)) ⟶ b) : (f ⟶ f) →ₗ[ℤ] ℤ :=
  Hom₂.liftTo (k := ℤ) (N := ℤ) (act := act α) (a := wt (-2)) (diagonal c f.1) fun _ hρ =>
    diagonal_eq_zero α h Q c hα hh hQ hρ

/-- The trace of the class of a combination of diagrams. -/
theorem statesTrace_cell {b : U ℤ α h Q c} (f : U.obj ℤ α h Q c (wt (-2)) ⟶ b)
    {ρ : PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))}
    (hρ : ρ ∈ cells ℤ (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wt (-2)) f.1 f.1) :
    statesTrace α h Q c hα hh hQ f (cell f f ρ hρ) =
      ∑ s ∈ states f.1, op c (-2) ρ (Finsupp.single s 1) s := by
  exact diagonal_apply c f.1 ρ

/-- The trace of an identity is the number of states. -/
theorem statesTrace_id {b : U ℤ α h Q c} (f : U.obj ℤ α h Q c (wt (-2)) ⟶ b) :
    statesTrace α h Q c hα hh hQ f (𝟙 f) = (states f.1).card := by
  refine (congrArg _ (id_eq_cell f)).trans ((statesTrace_cell α h Q c hα hh hQ f _).trans ?_)
  simp [op_one]

/-- The trace is cyclic. -/
theorem statesTrace_comm {b : U ℤ α h Q c} {f g : U.obj ℤ α h Q c (wt (-2)) ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ f) :
    statesTrace α h Q c hα hh hQ f (η ≫ θ) = statesTrace α h Q c hα hh hQ g (θ ≫ η) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_cell η
  obtain ⟨σ, hσ, rfl⟩ := exists_cell θ
  refine (congrArg _ (cell_comp_cell hρ hσ)).trans
    (((statesTrace_cell α h Q c hα hh hQ f _).trans ?_).trans
      ((congrArg _ (cell_comp_cell hσ hρ)).trans (statesTrace_cell α h Q c hα hh hQ g _)).symm)
  simp only [op_mul, LinearMap.comp_apply]
  refine sum_apply_comp_comm (op c (-2) ρ) (op c (-2) σ) (fun s hs => ?_) (fun s hs => ?_)
  · refine Finsupp.supported_mono ?_ (op_mem α c hα hρ (mem_states.1 hs))
    exact fun t ht => mem_states.2 ht
  · refine Finsupp.supported_mono ?_ (op_mem α c hα hσ (mem_states.1 hs))
    exact fun t ht => mem_states.2 ht

omit hc hα hh hQ in
/-- The first label `1` or `x` exchanged with the other. -/
def flipFirst : List (Option Bool) → List (Option Bool)
  | [] => []
  | some b :: s => some (!b) :: s
  | none :: s => none :: flipFirst s

omit hc hα hh hQ in
/-- Exchanging twice changes nothing. -/
theorem flipFirst_flipFirst : ∀ s, flipFirst (flipFirst s) = s
  | [] => rfl
  | some b :: s => by simp [flipFirst]
  | none :: s => by simp [flipFirst, flipFirst_flipFirst s]

omit hc hα hh hQ in
/-- Exchanging changes every list with a label `1` or `x`. -/
theorem flipFirst_ne {b : Bool} : ∀ {s}, some b ∈ s → flipFirst s ≠ s
  | some b' :: s, _ => by simp [flipFirst]
  | none :: s, hm => by
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm
    simp [flipFirst, flipFirst_ne hm]

omit hc hα hh hQ in
/-- Exchanging keeps the regions that allow the labels. -/
theorem forall₂_flipFirst : ∀ {l : List ℤ} {s}, List.Forall₂ RankOne.okLabel l s →
    List.Forall₂ RankOne.okLabel l (flipFirst s)
  | _, [], .nil => .nil
  | _, none :: _, .cons h₁ h₂ => .cons h₁ (forall₂_flipFirst h₂)
  | _, some _ :: _, .cons h₁ h₂ => .cons h₁ h₂

omit hc hα hh hQ in
/-- A word from `-2` to `2` has an even number of states. -/
theorem even_card_states {x : List (Letter Ind)}
    (hx : wordAct (act RankOne.root) (x.map letter) (-2) = 2) : Even (states x).card := by
  have key : ∀ s ∈ states x, ∃ b, some b ∈ s := by
    intro s hs
    by_contra hne
    have hs := mem_states.1 hs
    rcases List.eq_nil_or_concat (x.map letter) with hn | ⟨u, l, hu⟩
    · rw [hn] at hx
      simp at hx
    · have hm : act RankOne.root l (-2) ∈
          regions (act RankOne.root) (-2) (x.map letter) := by
        simp [hu, regions, regionsLeft_append, regionsLeft]
      obtain ⟨n, hn, hget⟩ := List.getElem_of_mem hm
      have hn' : n < s.length := hs.length_eq ▸ (by simpa using hn)
      have hok := List.Forall₂.get hs hn hn'
      simp only [List.get_eq_getElem, hget] at hok
      rcases hlab : s[n] with _ | b
      · rw [hlab] at hok
        rcases Int.units_eq_one_or l.1 with h1 | h1 <;>
          simp [RankOne.okLabel, act, RankOne.root, h1] at hok
      · exact hne ⟨b, hlab ▸ List.getElem_mem hn'⟩
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun s _ => flipFirst s) (fun _ _ => by decide)
    (fun s hs _ => ?_) (fun s hs => mem_states.2 (forall₂_flipFirst (mem_states.1 hs)))
    (fun s _ => flipFirst_flipFirst s)
  obtain ⟨b, hb⟩ := key s hs
  exact flipFirst_ne hb

omit hc hα hh hQ in
/-- The states of `E E` at `-2`. -/
theorem states_square :
    states (plainWord [((1 : ℤˣ), (0 : Ind), 2)]) =
      {[none, some false, none], [none, some true, none]} := by
  ext s
  rw [mem_states, show (plainWord [((1 : ℤˣ), (0 : Ind), 2)]).map letter = [(1, ()), (1, ())]
    from rfl, RankOne.isState_EE_iff]
  constructor
  · rintro ⟨-, b, rfl⟩
    cases b <;> simp
  · intro hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> exact ⟨rfl, _, rfl⟩

omit hc hh hQ in
/-- The weight of `E E 1_{-2}`. -/
theorem wt_square :
    wt (-2) + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), (0 : Ind), 2)] = wt 2 := by
  funext j
  simp only [QuantumGroup.Udot.wtDiv, Pi.add_apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hα]
  norm_num [wt]

omit hc hα hh hQ in
/-- The operator of a dot. -/
theorem op_dot (y : ℤ) (u v : List (Letter Ind)) (i : Ind) :
    op c y (gen ℤ α (wt y) u (Gen.dot i) v) = labelOp (RankOne.loc ℤ) u.length v.length
      (Gen.dot () (wordAct (act RankOne.root) (v.map letter) y)) := by
  unfold op
  rw [translate_gen α u v (Gen.dot i) (Gen.dot ()) (fun _ _ => rfl) y, rescale_bubbleScale_dot]
  simp [gen, Gen.dot, imgUA, subst_ι, whisk_ι]

omit hc hα hh hQ in
/-- The operator of a crossing. -/
theorem op_cross (y : ℤ) (u v : List (Letter Ind)) (i j : Ind) :
    op c y (gen ℤ α (wt y) u (Gen.cross i j) v) = labelOp (RankOne.loc ℤ) u.length v.length
      (Gen.cross () () (wordAct (act RankOne.root) (v.map letter) y)) := by
  unfold op
  rw [translate_gen α u v (Gen.cross i j) (Gen.cross () ()) (fun _ _ => rfl) y,
    rescale_bubbleScale_cross]
  simp [gen, Gen.cross, imgUA, subst_ι, whisk_ι]

omit hc hα hh hQ in
/-- The idempotent of the divided square: a crossing, then a dot on the left strand. -/
theorem seqIdem_square :
    (seqIdem ℤ α (wt (-2)) [((1 : ℤˣ), (0 : Ind), 2)] [] :
      PreCell ℤ (Letter Ind) (Gen Ind Wt (LeftGen Ind Wt))) =
      gen ℤ α (wt (-2)) [] (Gen.cross 0 0) [] * gen ℤ α (wt (-2)) [] (Gen.dot 0) [(1, 0)] := by
  simp [seqIdem, blockIdem, longCross, stairDots, strandCross, strandDot, plainWord,
    List.range_succ]
  exact one_smul ℤ _

/-- The idempotent of the divided square of `E` has trace `1`. -/
theorem statesTrace_divIdem :
    statesTrace α h Q c hα hh hQ _
      (U.divIdem ℤ α h Q c [((1 : ℤˣ), (0 : Ind), 2)] (wt (-2)) (wt 2) (wt_square α hα)) = 1 := by
  refine (statesTrace_cell α h Q c hα hh hQ _ _).trans ?_
  show ∑ s ∈ states (plainWord [((1 : ℤˣ), (0 : Ind), 2)]),
    op c (-2) (seqIdem ℤ α (wt (-2)) [((1 : ℤˣ), (0 : Ind), 2)] []) (Finsupp.single s 1) s = 1
  rw [states_square, Finset.sum_pair (by decide), seqIdem_square, op_mul, op_dot α c,
    op_cross α c]
  simp [labelOp_single, Gen.dot, Gen.cross, RankOne.loc, RankOne.locDot, RankOne.locCross,
    letter]

/-- The dot on `E 1_{-2}` is not zero. -/
theorem dot_ne_zero : U.dot ℤ α h Q c (0 : Ind) (wt (-2)) ≠ 0 := by
  intro e
  have e' := cell_eq_zero_iff.1 ((U.dot_eq_cell ℤ α h Q c (0 : Ind) (wt (-2))).symm.trans e)
  have h₁ := op_eq_zero α h Q c hα hh hQ (y := -2) e' (s := [some false, none])
    (RankOne.isState_E_iff.2 (Or.inl ⟨rfl, false, rfl⟩))
  rw [op_dot α c] at h₁
  simp [labelOp_single, Gen.dot, RankOne.loc, RankOne.locDot] at h₁

variable (C : QuantumGroup.CartanDatum Ind) (hC : ∀ i j, h i (α j) = C.cartan i j)
  (hQ₀ : ∀ i, Q i i = 0)
  (hQ' : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The formal sums of shifted words from `-2` to `2` do not split all idempotents: the image of
the idempotent of the divided square of `E` would have an odd number of states. -/
theorem not_isIdempotentComplete :
    letI := U.grading ℤ α h Q c C hC hQ₀ hQ'
    ¬ IsIdempotentComplete (Mat_
      ((Shifted.mk (U.obj ℤ α h Q c (wt (-2))) : Shifted (U ℤ α h Q c)) ⟶
        Shifted.mk (U.obj ℤ α h Q c (wt 2)))) := by
  let _ := U.grading ℤ α h Q c C hC hQ₀ hQ'
  intro H
  let w := U.word ℤ α h Q c [((1 : ℤˣ), (0 : Ind), 2)] (wt (-2)) (wt 2) (wt_square α hα)
  let x : (Shifted.mk (U.obj ℤ α h Q c (wt (-2))) : Shifted (U ℤ α h Q c)) ⟶
      Shifted.mk (U.obj ℤ α h Q c (wt 2)) := Shifted.shift w 0
  let e₀ : x ⟶ x :=
    ⟨U.divIdem ℤ α h Q c [((1 : ℤˣ), (0 : Ind), 2)] (wt (-2)) (wt 2) (wt_square α hα),
      Grading.mem_of_eq (sub_self _).symm (U.divIdem_mem_deg ℤ α h Q c C hC hQ₀ hQ'
        [((1 : ℤˣ), (0 : Ind), 2)] (wt (-2)) (wt 2) (wt_square α hα))⟩
  have he₀ : e₀ ≫ e₀ = e₀ := Subtype.ext (U.divIdem_comp_self ℤ α h Q c hQ₀ _ _ _ _)
  obtain ⟨Y, i, r, hir, hri⟩ := H.idempotents_split ((Mat_.embedding _).obj x)
    ((Mat_.embedding _).map e₀) (by rw [← Functor.map_comp, he₀])
  let T : ∀ z : (Shifted.mk (U.obj ℤ α h Q c (wt (-2))) : Shifted (U ℤ α h Q c)) ⟶
      Shifted.mk (U.obj ℤ α h Q c (wt 2)), (z ⟶ z) →+ ℤ := fun z =>
    AddMonoidHom.mk' (fun η => statesTrace α h Q c hα hh hQ z.hom η.1)
      fun η θ => map_add (statesTrace α h Q c hα hh hQ z.hom) η.1 θ.1
  have h₁ : T x e₀ = ∑ j, T x (r PUnit.unit j ≫ i j PUnit.unit) := by
    rw [← map_sum]
    refine congrArg (T x) ?_
    exact ((congrFun (congrFun hri PUnit.unit) PUnit.unit).symm.trans (Mat_.comp_apply _ _ _ _))
  have h₂ : ∀ j, T x (r PUnit.unit j ≫ i j PUnit.unit) = ((states (Y.X j).hom.1).card : ℤ) := by
    intro j
    have h₃ : i j PUnit.unit ≫ r PUnit.unit j = 𝟙 (Y.X j) :=
      (Fintype.sum_unique (fun q : PUnit => i j q ≫ r q j)).symm.trans
        (((Mat_.comp_apply _ _ _ _).symm.trans (congrFun (congrFun hir j) j)).trans
          (Mat_.id_apply_self Y j))
    refine (statesTrace_comm α h Q c hα hh hQ (r PUnit.unit j).1 (i j PUnit.unit).1).trans ?_
    exact (congrArg (fun η => statesTrace α h Q c hα hh hQ (Y.X j).hom η)
      (congrArg Subtype.val h₃)).trans (statesTrace_id α h Q c hα hh hQ _)
  have h₄ : T x e₀ = 1 := statesTrace_divIdem α h Q c hα hh hQ
  rw [h₄, Finset.sum_congr rfl fun j _ => h₂ j] at h₁
  have hev : ∀ j, (2 : ℤ) ∣ ((states (Y.X j).hom.1).card : ℤ) := fun j => by
    obtain ⟨n, hn⟩ := even_card_states (x := (Y.X j).hom.1) (by
      have := (Y.X j).hom.2
      have e := (wordAct_wt α hα (-2) (Y.X j).hom.1).symm.trans this
      exact congrFun e 0)
    exact ⟨n, by rw [hn]; push_cast; ring⟩
  have h5 : (2 : ℤ) ∣ 1 := h₁ ▸ Finset.dvd_sum fun j _ => hev j
  norm_num at h5

end FoamCat.SlTwoStates

end
