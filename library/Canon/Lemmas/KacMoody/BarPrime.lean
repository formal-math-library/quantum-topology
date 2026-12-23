/-
Typing of the diagrams behind Rouquier's 2-category `Ā′`.
-/
import Canon.KacMoody.BarPrime
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.KLR.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Diagrams of Rouquier's 2-category `Ā′`

The relations are written with diagrams of generators; a relation that is not a span of diagrams
between its two words would be ignored. This file shows that all the diagrams of
`Canon/KacMoody/BarPrime.lean` are spans of diagrams between the right words:

* renaming the further generators (`KacMoody.mapEx`) keeps spans of diagrams, when the
  renaming respects regions, sources and targets (`KacMoody.mapEx_mem_cells`);
* the candidate unit and counit (`KacMoody.unitHat_mem_cells`,
  `KacMoody.counitTilde_mem_cells`);
* the units and counits of the words (`KacMoody.unitCell_mem_cells`,
  `KacMoody.counitCell_mem_cells`), the mate (`KacMoody.dualCell_mem_cells`) and the double
  mate (`KacMoody.doubleDual_mem_cells`).

It also computes the values of the rank-one characters
(`Canon/Lemmas/Bicategory/PresentedCharacter.lean`) on these diagrams, and records that a
substitution functor between presented 2-categories preserves zero, opposites, scalar multiples
and finite sums of 2-morphisms (`PresentedBicategory.substFunctor_map₂_sum`).
-/

universe u v w w' w''

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section MapEx

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {Ex' : Type w''} (f : Ex → Ex')

omit [AddCommGroup X] in
/-- Renaming the further generators on a layer. -/
@[simp]
theorem mapEx_ι (l : Layer (Letter I) (Gen I X Ex)) :
    mapEx k f (FreeAlgebra.ι k l) = FreeAlgebra.ι k (l.1, Gen.mapEx f l.2.1, l.2.2) := by
  simp [mapEx]

/-- Renaming the further generators keeps dots. -/
@[simp]
theorem mapEx_gen_dot (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    mapEx k f (gen k α lam u (Gen.dot i) v) = gen k α lam u (Gen.dot i) v := by
  simp [gen, Gen.dot, Gen.mapEx]

/-- Renaming the further generators keeps crossings. -/
@[simp]
theorem mapEx_gen_cross (lam : X) (u : List (Letter I)) (i j : I) (v : List (Letter I)) :
    mapEx k f (gen k α lam u (Gen.cross i j) v) = gen k α lam u (Gen.cross i j) v := by
  simp [gen, Gen.cross, Gen.mapEx]

/-- Renaming the further generators keeps units. -/
@[simp]
theorem mapEx_gen_unit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    mapEx k f (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.unit i) v := by
  simp [gen, Gen.unit, Gen.mapEx]

/-- Renaming the further generators keeps counits. -/
@[simp]
theorem mapEx_gen_counit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    mapEx k f (gen k α lam u (Gen.counit i) v) = gen k α lam u (Gen.counit i) v := by
  simp [gen, Gen.counit, Gen.mapEx]

/-- Renaming the further generators keeps the sideways crossing `σ_ij`. -/
@[simp]
theorem mapEx_sigma (lam : X) (i j : I) :
    mapEx k f (sigma k α lam i j) = sigma k α lam i j := by
  simp [sigma]

omit [AddCommGroup X] in
/-- Renaming the further generators commutes with writing words on both sides. -/
theorem mapEx_whisk (u v : List (Letter I)) (m : PreCell k (Letter I) (Gen I X Ex)) :
    mapEx k f (whisk k u v m) = whisk k u v (mapEx k f m) := by
  have e : (mapEx (X := X) k f).comp (whisk k u v) = (whisk k u v).comp (mapEx k f) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp
  exact DFunLike.congr_fun e m

variable {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {regEx' : Ex' → X} {domEx' codEx' : Ex' → List (Letter I)}

omit [AddCommGroup X] in
/-- A renaming that respects the regions of the further generators respects those of all
generators. -/
theorem reg_mapEx (hreg : ∀ e, regEx' (f e) = regEx e) (g : Gen I X Ex) :
    Gen.reg regEx' (Gen.mapEx f g) = Gen.reg regEx g := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hreg e

omit [AddCommGroup X] in
/-- A renaming that respects the sources of the further generators respects those of all
generators. -/
theorem dom_mapEx (hdom : ∀ e, domEx' (f e) = domEx e) (g : Gen I X Ex) :
    Gen.dom domEx' (Gen.mapEx f g) = Gen.dom domEx g := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hdom e

omit [AddCommGroup X] in
/-- A renaming that respects the targets of the further generators respects those of all
generators. -/
theorem cod_mapEx (hcod : ∀ e, codEx' (f e) = codEx e) (g : Gen I X Ex) :
    Gen.cod codEx' (Gen.mapEx f g) = Gen.cod codEx g := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hcod e

/-- Renaming the further generators in a diagram gives a diagram between the same words, when
the renaming respects regions, sources and targets. -/
theorem isDiag_map_mapEx (hreg : ∀ e, regEx' (f e) = regEx e)
    (hdom : ∀ e, domEx' (f e) = domEx e) (hcod : ∀ e, codEx' (f e) = codEx e) {a : X}
    {x y : List (Letter I)} {d : List (Layer (Letter I) (Gen I X Ex))}
    (hd : IsDiag (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y d) :
    IsDiag (act α) (Gen.reg regEx') (Gen.dom domEx') (Gen.cod codEx') a x y
      (d.map fun l => (l.1, Gen.mapEx f l.2.1, l.2.2)) := by
  induction d generalizing x with
  | nil => exact hd
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [reg_mapEx f hreg] using h1
    · simpa only [reg_mapEx f hreg, dom_mapEx f hdom, cod_mapEx f hcod] using h2
    · simpa only [dom_mapEx f hdom] using h3
    · simpa only [cod_mapEx f hcod] using ih h4

/-- Renaming the further generators maps spans of diagrams to spans of diagrams between the
same words, when the renaming respects regions, sources and targets. -/
theorem mapEx_mem_cells (hreg : ∀ e, regEx' (f e) = regEx e)
    (hdom : ∀ e, domEx' (f e) = domEx e) (hcod : ∀ e, codEx' (f e) = codEx e) {a : X}
    {x y : List (Letter I)} {m : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y) :
    mapEx k f m ∈ cells k (act α) (Gen.reg regEx') (Gen.dom domEx') (Gen.cod codEx') a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have e : mapEx k f (d.map (FreeAlgebra.ι k)).prod =
        ((d.map fun l => (l.1, Gen.mapEx f l.2.1, l.2.2)).map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro l _
      simp
    rw [e]
    exact prod_mem_cells (isDiag_map_mapEx f hreg hdom hcod hd)
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end MapEx

section Typing

variable {k : Type w} [CommRing k] {α : I → X} (h : I → X →+ ℤ)

/-- A span of diagrams of Rouquier's 2-category `A` is a span of diagrams of `Ā′` between the
same words, once its generators are read as generators of `Ā′`. -/
theorem mapEx_inl_mem_cells {a : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      a x y) :
    mapEx k (Sum.inl : InvGen h → BarGen h) m ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) a x y :=
  mapEx_mem_cells _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm

/-- A unit `η^l` of `Ā′` between the words `u` and `v` is a diagram. -/
theorem gen_unitL_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.unitL h i) v ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam
        (u ++ v) (u ++ [(1, i), (-1, i)] ++ v) := by
  have e : gen k α lam u (Gen.unitL h i) v =
      mapEx k (Sum.inr : LeftGen I X → BarGen h) (gen k α lam u (Gen.lunit i) v) := by
    simp [gen, Gen.unitL]
  rw [e]
  exact mapEx_mem_cells _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (gen_lunit_mem_cells lam u i v)

/-- A counit `ε^l` of `Ā′` between the words `u` and `v` is a diagram. -/
theorem gen_counitL_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.counitL h i) v ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam
        (u ++ [(-1, i), (1, i)] ++ v) (u ++ v) := by
  have e : gen k α lam u (Gen.counitL h i) v =
      mapEx k (Sum.inr : LeftGen I X → BarGen h) (gen k α lam u (Gen.lcounit i) v) := by
    simp [gen, Gen.counitL]
  rw [e]
  exact mapEx_mem_cells _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (gen_lcounit_mem_cells lam u i v)

/-- The diagram of the candidate unit `η̂_{s,λ}` is a span of diagrams of Rouquier's 2-category
`A` from the empty word to `E_s F_s`. -/
theorem unitHat_mem_cells (lam : X) (s : I) :
    unitHat k α h lam s ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam [] [(1, s), (-1, s)] := by
  unfold unitHat
  split_ifs with hn
  · exact Submodule.smul_mem _ _ (phi_mem_cells h lam s _)
  · exact Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] s [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, s)] s []) _)) (psi_mem_cells h lam s s))

/-- The diagram of the candidate counit `ε̃_{s,λ}` is a span of diagrams of Rouquier's
2-category `A` from `F_s E_s` to the empty word. -/
theorem counitTilde_mem_cells (lam : X) (s : I) :
    counitTilde k α h lam s ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam [(-1, s), (1, s)] [] := by
  unfold counitTilde
  split_ifs with hn
  · exact Submodule.smul_mem _ _ (chi_mem_cells h lam s _)
  · exact Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (psi_mem_cells h lam s s)
      (pow_mem_cells (gen_dot_mem_cells lam [] s [(-1, s)]) _)) (gen_counit_mem_cells lam [] s []))

end Typing

section Duals

/-- The opposite of the opposite letter is the letter. -/
@[simp]
theorem dualLetter_dualLetter (l : Letter I) : dualLetter (dualLetter l) = l := by
  simp [dualLetter]

/-- The right adjoint of the empty word is the empty word. -/
@[simp]
theorem dualWord_nil : dualWord ([] : List (Letter I)) = [] := rfl

/-- The right adjoint of `l b` is the right adjoint of `b` followed by the opposite of `l`. -/
theorem dualWord_cons (l : Letter I) (w : List (Letter I)) :
    dualWord (l :: w) = dualWord w ++ [dualLetter l] := by
  simp [dualWord]

/-- The right adjoint of a composite: `(b' b'')^∨ = b''^∨ b'^∨`. -/
theorem dualWord_append (u v : List (Letter I)) :
    dualWord (u ++ v) = dualWord v ++ dualWord u := by
  simp [dualWord]

/-- The right adjoint of the right adjoint of a word is the word: `(b^∨)^∨ = b`. -/
@[simp]
theorem dualWord_dualWord (w : List (Letter I)) : dualWord (dualWord w) = w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [dualWord_cons, dualWord_append, ih]
    simp [dualWord]

variable (α : I → X)

/-- The opposite letter undoes the action of a letter on the weights. -/
@[simp]
theorem act_dualLetter_act (l : Letter I) (a : X) : act α (dualLetter l) (act α l a) = a := by
  simp [act, dualLetter]

/-- A letter undoes the action of the opposite letter on the weights. -/
@[simp]
theorem act_act_dualLetter (l : Letter I) (a : X) : act α l (act α (dualLetter l) a) = a := by
  simp [act, dualLetter]

/-- The right adjoint of a word goes back from the target of the word to its source. -/
@[simp]
theorem wordAct_dualWord (w : List (Letter I)) (a : X) :
    wordAct (act α) (dualWord w) (wordAct (act α) w a) = a := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [dualWord_cons, wordAct_append, wordAct_cons, wordAct_cons, wordAct_nil,
      act_dualLetter_act, ih]

/-- A word goes back from the target of its right adjoint to its source. -/
theorem wordAct_wordAct_dualWord (w : List (Letter I)) (a : X) :
    wordAct (act α) w (wordAct (act α) (dualWord w) a) = a := by
  have e := wordAct_dualWord α (dualWord w) a
  rwa [dualWord_dualWord] at e

end Duals

section DualCells

variable {k : Type w} [CommRing k] {α : I → X} (h : I → X →+ ℤ)

/-- The unit of the adjunction between a letter `l` and the opposite letter, between the words
`u` and `v`, is a diagram. -/
theorem gen_unitOf_mem_cells (lam : X) (u : List (Letter I)) (l : Letter I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.unitOf h l) v ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam
        (u ++ v) (u ++ [dualLetter l, l] ++ v) := by
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact gen_unit_mem_cells lam u i v
  · exact gen_unitL_mem_cells h lam u i v

/-- The counit of the adjunction between a letter `l` and the opposite letter, between the
words `u` and `v`, is a diagram. -/
theorem gen_counitOf_mem_cells (mu : X) (u : List (Letter I)) (l : Letter I)
    (v : List (Letter I)) :
    gen k α mu u (Gen.counitOf h l) v ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) mu
        (u ++ [l, dualLetter l] ++ v) (u ++ v) := by
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact gen_counit_mem_cells mu u i v
  · exact gen_counitL_mem_cells h mu u i v

/-- The unit `η_b` of a word `b` is a span of diagrams from the empty word to `b^∨ b`. -/
theorem unitCell_mem_cells (lam : X) (w : List (Letter I)) :
    unitCell h k α lam w ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam
        [] (dualWord w ++ w) := by
  induction w with
  | nil => exact one_mem_cells lam []
  | cons l w ih =>
    have e := gen_unitOf_mem_cells (k := k) (α := α) h lam (dualWord w) l w
    rw [unitCell, dualWord_cons]
    simpa using mul_mem_cells ih e

/-- The counit `ε_b` of a word `b` is a span of diagrams from `b b^∨` to the empty word. -/
theorem counitCell_mem_cells (mu : X) (w : List (Letter I)) :
    counitCell h k α mu w ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) mu
        (w ++ dualWord w) [] := by
  induction w generalizing mu with
  | nil => exact one_mem_cells mu []
  | cons l w ih =>
    have e1 := whisk_mem_cells (a := mu) [l] [dualLetter l] (ih (act α (dualLetter l) mu))
    have e2 := gen_counitOf_mem_cells (k := k) (α := α) h mu [] l []
    rw [counitCell, dualWord_cons]
    simpa using mul_mem_cells e1 e2

/-- The mate `f^∨` of a span `f` of diagrams from `x` to `y`, two words from `λ` to `μ`, is a
span of diagrams from `y^∨` to `x^∨`. -/
theorem dualCell_mem_cells {lam mu : X} {x y : List (Letter I)}
    {f : PreCell k (Letter I) (Gen I X (BarGen h))} (hy : wordAct (act α) y lam = mu)
    (hf : f ∈ cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h))
      lam x y) :
    dualCell h k α lam mu x y f ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) mu
        (dualWord y) (dualWord x) := by
  have hb : wordAct (act α) (dualWord y) mu = lam := by
    rw [← hy, wordAct_dualWord]
  have e1 := whisk_right_mem_cells (dualWord y) hb (unitCell_mem_cells (k := k) (α := α) h lam x)
  have e2 : whisk k (dualWord x) (dualWord y) f ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) mu
        (dualWord x ++ x ++ dualWord y) (dualWord x ++ y ++ dualWord y) :=
    whisk_mem_cells (dualWord x) (dualWord y) (by rw [hb]; exact hf)
  have e3 := whisk_left_mem_cells (dualWord x) (counitCell_mem_cells (k := k) (α := α) h mu y)
  simp only [List.nil_append, List.append_nil, List.append_assoc] at e1 e2 e3
  exact mul_mem_cells (mul_mem_cells e1 e2) e3

/-- The double mate `(f^∨)^∨` of a span `f` of diagrams between two words with the same target
is again a span of diagrams between these words. -/
theorem doubleDual_mem_cells {lam : X} {x y : List (Letter I)}
    {f : PreCell k (Letter I) (Gen I X (BarGen h))}
    (hxy : wordAct (act α) x lam = wordAct (act α) y lam)
    (hf : f ∈ cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h))
      lam x y) :
    doubleDual h k α lam x y f ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam x y := by
  have e := dualCell_mem_cells h (wordAct_dualWord α x lam) (dualCell_mem_cells h hxy.symm hf)
  simpa [doubleDual] using e

omit [AddCommGroup X] in
/-- A span of diagrams between two words with different targets is zero. -/
theorem eq_zero_of_mem_cells_of_ne {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X}
    {dom cod : G → List L} {a : X} {x y : List L} {f : PreCell k L G}
    (hf : f ∈ cells k act reg dom cod a x y) (hxy : wordAct act x a ≠ wordAct act y a) :
    f = 0 := by
  induction hf using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact absurd hd.wordAct_eq hxy
  | zero => rfl
  | add m m' _ _ ih ih' => rw [ih, ih', add_zero]
  | smul c m _ ih => rw [ih, smul_zero]

/-- The double-mate relation `(f^∨)^∨ - f` of a span `f` of diagrams between two words is a
span of diagrams between these words, so none of these relations is ignored. -/
theorem doubleDual_sub_mem_cells {lam : X} {x y : List (Letter I)}
    {f : PreCell k (Letter I) (Gen I X (BarGen h))}
    (hf : f ∈ cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h))
      lam x y) :
    doubleDual h k α lam x y f - f ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam x y := by
  by_cases hxy : wordAct (act α) x lam = wordAct (act α) y lam
  · exact sub_mem (doubleDual_mem_cells h hxy hf) hf
  · rw [eq_zero_of_mem_cells_of_ne hf hxy]
    simp [doubleDual, dualCell]

end DualCells

section Relations

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {Ex' : Type w''} (f : Ex → Ex')

omit [AddCommGroup X] in
/-- Renaming the further generators is the substitution of every generator by the renamed
generator. -/
theorem mapEx_eq_subst (m : PreCell k (Letter I) (Gen I X Ex)) :
    mapEx k f m = subst (fun g => FreeAlgebra.ι k
      (([] : List (Letter I)), Gen.mapEx f g, ([] : List (Letter I)))) m := by
  have e : mapEx (X := X) k f = subst (fun g => FreeAlgebra.ι k
      (([] : List (Letter I)), Gen.mapEx f g, ([] : List (Letter I)))) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp
  rw [e]

/-- Renaming the further generators sends every common relation to the common relation of the
same shape. -/
theorem mapEx_mem_coreRel (Q : I → I → MvPolynomial (Fin 2) k) {lam : X}
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ coreRel k α Q lam x y) : mapEx k f ρ ∈ coreRel k α Q lam x y := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact Or.inl ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_evalTwo]⟩
  · exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, by simp⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_divDiff]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, by simp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, rfl, rfl, by simp⟩)))))))

variable (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- Every generator of Rouquier's 2-category `A` is a diagram between its two words. -/
theorem ι_mem_cells_invGen (g : Gen I X (InvGen h)) :
    FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (Gen.reg (invReg h) g) (Gen.dom (invDom h) g) (Gen.cod (invCod h) g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · exact gen_dot_mem_cells lam [] i []
  · exact gen_cross_mem_cells lam [] i j []
  · exact gen_unit_mem_cells lam [] i []
  · exact gen_counit_mem_cells lam [] i []
  · exact psi_mem_cells h lam i j
  · exact phi_mem_cells h lam i n
  · exact chi_mem_cells h lam i n

/-- Every generator of Rouquier's 2-category `A`, read as a generator of `Ā′`, is a diagram
between its two words. -/
theorem ι_mapEx_inl_mem_cells (g : Gen I X (InvGen h)) :
    FreeAlgebra.ι k (([] : List (Letter I)), Gen.mapEx (Sum.inl : InvGen h → BarGen h) g,
        ([] : List (Letter I))) ∈
      cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h))
        (Gen.reg (invReg h) g) (Gen.dom (invDom h) g) (Gen.cod (invCod h) g) := by
  have e := mapEx_inl_mem_cells h (ι_mem_cells_invGen (k := k) (α := α) h g)
  simpa using e

end Relations

section Augmentation

open CategoryTheory

variable {k : Type w} [CommRing k] {α : I → X} (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- When no simple root is zero, the only word supported in the set `{0}` of weights is the
empty word at the weight `0`. -/
theorem eq_zero_and_eq_nil_of_supported (hα : ∀ i, α i ≠ 0) {b : X} {x : List (Letter I)}
    (hx : Supported (act α) {0} b x) : b = 0 ∧ x = [] := by
  induction x with
  | nil => exact ⟨hx, rfl⟩
  | cons l w ih =>
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨rfl, rfl⟩ := ih h2
    obtain ⟨e, i⟩ := l
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact absurd (by simpa [wordAct, act] using h1) (hα i)
    · exact absurd (by simpa [wordAct, act] using h1) (hα i)

end Augmentation

end KacMoody

namespace PresentedBicategory

open CategoryTheory

section SubstLinear

universe u₁ u₂ u₃ u₃' u₄

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {G' : Type u₃'}
variable {k : Type u₄} [CommRing k]
variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {reg' : G' → X} {dom' cod' : G' → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}
variable {R' : X → List L → List L → Set (PreCell k L G')}
variable (θ : G → PreCell k L G')
  (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y)

/-- The substitution functor preserves the zero 2-morphism. -/
theorem substFunctor_map₂_zero {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b) :
    (substFunctor θ hθ hR).map₂ (0 : f ⟶ g) = 0 :=
  (Hom₂.substMap θ hθ hR a.as f.1 g.1).map_zero

/-- The substitution functor preserves the opposite of a 2-morphism. -/
theorem substFunctor_map₂_neg {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    (η : f ⟶ g) : (substFunctor θ hθ hR).map₂ (-η) = -(substFunctor θ hθ hR).map₂ η :=
  (Hom₂.substMap θ hθ hR a.as f.1 g.1).map_neg η

/-- The substitution functor preserves scalar multiples of 2-morphisms. -/
theorem substFunctor_map₂_smul {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    (r : k) (η : f ⟶ g) :
    (substFunctor θ hθ hR).map₂ (r • η) = r • (substFunctor θ hθ hR).map₂ η :=
  (Hom₂.substMap θ hθ hR a.as f.1 g.1).map_smul r η

/-- The substitution functor preserves finite sums of 2-morphisms. -/
theorem substFunctor_map₂_sum {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    {ι : Type*} (s : Finset ι) (φ : ι → (f ⟶ g)) :
    (substFunctor θ hθ hR).map₂ (∑ j ∈ s, φ j) = ∑ j ∈ s, (substFunctor θ hθ hR).map₂ (φ j) :=
  map_sum (Hom₂.substMap θ hθ hR a.as f.1 g.1) φ s

end SubstLinear

end PresentedBicategory
