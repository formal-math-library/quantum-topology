/-
The quantum Serre relations among the classes of the divided powers of the `F_i` in the
2-categories with weights, by duality.
-/
import Canon.Lemmas.Bicategory.ContractibleComplexMate
import Canon.Lemmas.KacMoody.AdjunctionDegree
import Canon.Lemmas.KacMoody.BlockMate
import Canon.Lemmas.KacMoody.SerreLift

/-!
# The quantum Serre relations for the `F_i`, by duality

Let `s ≠ t` be two colours with `a_st = -m`, under the hypotheses of
`Canon.Lemmas.KacMoody.SerreLift` on the matrix `Q`. The lifts to a 2-category with weights of
the objects `E_s^{(i)} E_t E_s^{(m + 1 - i)}` of Rouquier's category `B` are the terms of a
contractible complex, and the 1-morphism `F_s^{m + 1 - i} F_t F_s^i` is right dual to the lift
of `E_s^i E_t E_s^{m + 1 - i}`. Taking mates turns the complex into a contractible complex of
images of idempotents of the `F_s^{m + 1 - i} F_t F_s^i`
(`CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem_conjugate`),
and these images are the divided-power 1-morphisms `F_s^{(m + 1 - i)} F_t F_s^{(i)}`.

The duality is first built on the words given block by block (`KacMoody.serreUp`,
`KacMoody.serreDown`, `KacMoody.adjSerre`): there the lift of the idempotent of `B` and the
idempotent of the divided powers of the `F_s` are horizontal composites of 2-endomorphisms of
the blocks (`KacMoody.toEnd_serreUp_halfUp`, `KacMoody.toEnd_serreDown_seqIdem`), the mate of a
horizontal composite is the horizontal composite of the mates
(`CategoryTheory.Bicategory.conjugateEquiv_whiskerRight_comp_whiskerLeft`), and on one block
the mate of the lift of `b_n` and the idempotent of `F_s^{(n)}` absorb each other
(`KacMoody.conjugateEquiv_halfUp_comp_blockIdem`). It is then carried to the lift of the object
of `B` and to the 1-morphism of the sequence `F_s^b F_t F_s^a`
(`KacMoody.exists_adjunction_upHom_power_E_power`).

* `KacMoody.sum_neg_one_pow_smul_seqClass_down`: the alternating sum of the classes of the
  `F_s^{(m + 1 - l)} F_t F_s^{(l)} 1_λ` vanishes.
* `KacMoody.U.sum_neg_one_pow_smul_divClass_F`, `KacMoody.U.sum_neg_one_pow_smul_divClass`: the
  quantum Serre relations among the classes of the divided-power 1-morphisms of the `F_i`, and
  of both signs, in the 2-category of Khovanov and Lauda.
* `KacMoody.A.sum_neg_one_pow_smul_gradedDivClass_F`,
  `KacMoody.A.sum_neg_one_pow_smul_gradedDivClass`: the same in Rouquier's 2-category `A`.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace CategoryTheory.Bicategory

/-- The mate of a horizontal composite of two endomorphisms of left adjoints, for the composite
adjunction, is the horizontal composite of the mates in the opposite order. -/
theorem conjugateEquiv_whiskerRight_comp_whiskerLeft {B : Type*} [Bicategory B] {a b c : B}
    {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (x : l₁ ⟶ l₁) (y : l₂ ⟶ l₂) :
    conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂) (x ▷ l₂ ≫ l₁ ◁ y) =
      conjugateEquiv adj₂ adj₂ y ▷ r₁ ≫ r₂ ◁ conjugateEquiv adj₁ adj₁ x := by
  rw [← conjugateEquiv_comp (adj₁.comp adj₂) (adj₁.comp adj₂) (adj₁.comp adj₂),
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight]

/-- The interchange of two horizontal composites of endomorphisms. -/
theorem whiskerRight_comp_whiskerLeft_comp {B : Type*} [Bicategory B] {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} (x x' : f ⟶ f) (y y' : g ⟶ g) :
    (x ▷ g ≫ f ◁ y) ≫ x' ▷ g ≫ f ◁ y' = (x ≫ x') ▷ g ≫ f ◁ (y ≫ y') := by
  rw [Category.assoc, ← Category.assoc (f ◁ y), whisker_exchange, Category.assoc,
    ← whiskerLeft_comp, ← Category.assoc, ← comp_whiskerRight]

/-- An adjunction with a property is carried along equalities of the two 1-morphisms. -/
theorem exists_adjunction_of_eq {B : Type*} [Bicategory B] {a b : B} {f f' : a ⟶ b}
    {g g' : b ⟶ a} (hf : f = f') (hg : g = g') (adj : f ⊣ g)
    (P : ∀ (f : a ⟶ b) (g : b ⟶ a), (f ⊣ g) → Prop) (h : P f g adj) :
    ∃ adj' : f' ⊣ g', P f' g' adj' := by
  subst hf hg
  exact ⟨adj, h⟩

end CategoryTheory.Bicategory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  {a b c : PresentedBicategory k act reg dom cod R}

/-- Whiskering a span of diagrams from the word of `f` to itself with a word on the left gives
a span of diagrams from the word of the composite to itself. -/
theorem whisk_mem_cells_comp_right (f : a ⟶ b) (g : b ⟶ c) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1) :
    whisk k g.1 [] m ∈ cells k act reg dom cod a.as (f ≫ g).1 (f ≫ g).1 :=
  Hom₂.whisk_mem_cells_of_eq g.1 [] rfl (List.append_nil _) (List.append_nil _) hm

/-- Whiskering a span of diagrams from the word of `g` to itself with the word of `f` on the
right gives a span of diagrams from the word of the composite to itself. -/
theorem whisk_mem_cells_comp_left (f : a ⟶ b) (g : b ⟶ c) {n : PreCell k L G}
    (hn : n ∈ cells k act reg dom cod b.as g.1 g.1) :
    whisk k [] f.1 n ∈ cells k act reg dom cod a.as (f ≫ g).1 (f ≫ g).1 :=
  Hom₂.whisk_mem_cells_of_eq [] f.1 f.2 rfl rfl hn

/-- Right whiskering of the 2-endomorphism given by a span of diagrams. -/
theorem toEnd_whiskerRight (f : a ⟶ b) (g : b ⟶ c) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1) :
    (toEnd f m : f ⟶ f) ▷ g = toEnd (f ≫ g) (whisk k g.1 [] m) := by
  rw [toEnd_of_mem f hm, toEnd_of_mem (f ≫ g) (whisk_mem_cells_comp_right f g hm)]
  rfl

/-- Left whiskering of the 2-endomorphism given by a span of diagrams. -/
theorem whiskerLeft_toEnd (f : a ⟶ b) (g : b ⟶ c) {n : PreCell k L G}
    (hn : n ∈ cells k act reg dom cod b.as g.1 g.1) :
    f ◁ (toEnd g n : g ⟶ g) = toEnd (f ≫ g) (whisk k [] f.1 n) := by
  rw [toEnd_of_mem g hn, toEnd_of_mem (f ≫ g) (whisk_mem_cells_comp_left f g hn)]
  rfl

/-- The composite of the 2-endomorphisms given by two spans of diagrams is given by their
product. -/
theorem toEnd_comp_toEnd (f : a ⟶ b) {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1)
    (hn : n ∈ cells k act reg dom cod a.as f.1 f.1) :
    (toEnd f m : f ⟶ f) ≫ (toEnd f n : f ⟶ f) = toEnd f (m * n) :=
  (toEnd_mul f hm hn).symm

end PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Model

variable (Q) (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

variable (k) in
/-- The diagram of the idempotent of `E_s^a E_t E_s^b` of `B` whose image is
`E_s^{(a)} E_t E_s^{(b)}`. -/
def serreDiagram (s t : I) (a b : ℕ) : PreCell k I (HalfGen I) :=
  whisk k (List.replicate a s ++ [t]) [] (halfStair k s b * halfLong k s b) *
    whisk k [] (List.replicate b s) (whisk k [] [t] (halfStair k s a * halfLong k s a))

variable (α regEx domEx codEx R) in
/-- The word `E_s^a E_t E_s^b 1_λ`, built from its three blocks. -/
abbrev serreUp (s t : I) (a b : ℕ) (lam : X) :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (wtUp α s (wtUp α s lam b + α t) a) :=
  Eb α regEx domEx codEx R s lam b ≫
    (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a)

variable (α regEx domEx codEx R) in
/-- The word `F_s^b F_t F_s^a`, built from its three blocks. -/
abbrev serreDown (s t : I) (a b : ℕ) (lam : X) :
    (PresentedBicategory.mk (wtUp α s (wtUp α s lam b + α t) a) : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam :=
  (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫ Presented.F t (wtUp α s lam b)) ≫
    Fb α regEx domEx codEx R s lam b

/-- The duality of `E_s^a E_t E_s^b 1_λ` with `F_s^b F_t F_s^a`. -/
noncomputable def adjSerre (s t : I) (a b : ℕ) (lam : X) :
    Bicategory.Adjunction (serreUp α regEx domEx codEx R s t a b lam)
      (serreDown α regEx domEx codEx R s t a b lam) :=
  (adjB Q hR s lam b).comp ((adjEF Q hR t (wtUp α s lam b)).comp
    (adjB Q hR s (wtUp α s lam b + α t) a))

/-- The word of `KacMoody.serreUp`. -/
theorem serreUp_val (s t : I) (a b : ℕ) (lam : X) :
    (serreUp α regEx domEx codEx R s t a b lam).1 =
      List.replicate a (1, s) ++ [(1, t)] ++ List.replicate b (1, s) := by
  change ((Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1 ++ [(1, t)]) ++
    (Eb α regEx domEx codEx R s lam b).1 = _
  rw [Eb_val, Eb_val]

/-- The word of `KacMoody.serreDown`. -/
theorem serreDown_val (s t : I) (a b : ℕ) (lam : X) :
    (serreDown α regEx domEx codEx R s t a b lam).1 =
      List.replicate b (-1, s) ++ ([(-1, t)] ++ List.replicate a (-1, s)) := by
  change (Fb α regEx domEx codEx R s lam b).1 ++ ([(-1, t)] ++
    (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1) = _
  rw [Fb_val, Fb_val]

variable (α) in
/-- The word of `n` letters `E_s` takes `lam` to the weight `wtUp α s lam n`. -/
theorem wordAct_replicate_up (s : I) (lam : X) (n : ℕ) :
    wordAct (act α) (List.replicate n ((1 : ℤˣ), s)) lam = wtUp α s lam n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, act, wtUp, ih]

/-- The lift of the idempotent of `E_s^a E_t E_s^b`, on the word built from the three blocks. -/
theorem toEnd_serreUp_halfUp (s t : I) (a b : ℕ) (lam : X) :
    toEnd (serreUp α regEx domEx codEx R s t a b lam) (halfUp k α lam (serreDiagram k s t a b)) =
      toEnd (Eb α regEx domEx codEx R s lam b)
          (halfUp k α lam (halfStair k s b * halfLong k s b)) ▷
          (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) ≫
        Eb α regEx domEx codEx R s lam b ◁ (Presented.E t (wtUp α s lam b) ◁
          toEnd (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a)
            (halfUp k α (wtUp α s lam b + α t) (halfStair k s a * halfLong k s a))) := by
  have hb : halfUp (Ex := Ex) k α lam (halfStair k s b * halfLong k s b) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (Eb α regEx domEx codEx R s lam b).1 (Eb α regEx domEx codEx R s lam b).1 := by
    have h := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (mul_mem_cells (halfStair_mem_cells (k := k) s b)
        (halfLong_mem_cells s b))
    rwa [upWord_replicate, ← Eb_val (k := k) α regEx domEx codEx R s lam b] at h
  have ha : halfUp (Ex := Ex) k α (wtUp α s lam b + α t) (halfStair k s a * halfLong k s a) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α s lam b + α t)
        (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1
        (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1 := by
    have h := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) (wtUp α s lam b + α t) (mul_mem_cells (halfStair_mem_cells (k := k) s a)
        (halfLong_mem_cells s a))
    rwa [upWord_replicate,
      ← Eb_val (k := k) α regEx domEx codEx R s (wtUp α s lam b + α t) a] at h
  have e1 : (Presented.E t (wtUp α s lam b) ≫
      Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1 =
      upWord (List.replicate a s ++ [t]) := by
    change (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1 ++ [(1, t)] = _
    rw [Eb_val]
    simp
  have e2 : (Eb α regEx domEx codEx R s lam b).1 = upWord (List.replicate b s) := by
    rw [Eb_val, upWord_replicate]
  have e3 : wordAct (act α) (upWord [t]) (wordAct (act α) (upWord (List.replicate b s)) lam) =
      wtUp α s lam b + α t := by
    rw [upWord_replicate, wordAct_replicate_up α]
    simp [act]
  have ha' := whisk_mem_cells_comp_left (Presented.E t (wtUp α s lam b))
    (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) ha
  have step1 := toEnd_whiskerRight (Eb α regEx domEx codEx R s lam b)
    (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) hb
  have step2 := whiskerLeft_toEnd (Presented.E t (wtUp α s lam b))
    (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) ha
  have step3 := whiskerLeft_toEnd (Eb α regEx domEx codEx R s lam b)
    (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) ha'
  have step4 := toEnd_comp_toEnd (Eb α regEx domEx codEx R s lam b ≫
    (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a))
    (whisk_mem_cells_comp_right (Eb α regEx domEx codEx R s lam b)
      (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) hb)
    (whisk_mem_cells_comp_left (Eb α regEx domEx codEx R s lam b)
      (Presented.E t (wtUp α s lam b) ≫ Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a) ha')
  rw [step1, step2, step3, step4]
  unfold serreDiagram
  rw [map_mul, halfUp_whisk, halfUp_whisk, halfUp_whisk, e1, e2, e3]
  rfl

/-- The idempotent of `F_s^{(b)} F_t F_s^{(a)}`, on the word built from the three blocks. -/
theorem toEnd_serreDown_seqIdem (s t : I) (a b : ℕ) (lam : X) :
    toEnd (serreDown α regEx domEx codEx R s t a b lam)
        (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a) [(-1, s, b), (-1, t, 1), (-1, s, a)] []) =
      (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫ Presented.F t (wtUp α s lam b)) ◁
          toEnd (Fb α regEx domEx codEx R s lam b)
            (blockIdem k α (wtUp α s lam b) (-1) s b [] []) ≫
        (toEnd (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a)
          (blockIdem k α (wtUp α s (wtUp α s lam b + α t) a) (-1) s a [] []) ▷
          Presented.F t (wtUp α s lam b)) ▷ Fb α regEx domEx codEx R s lam b := by
  have hb : blockIdem (Ex := Ex) k α (wtUp α s lam b) (-1) s b [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α s lam b)
        (Fb α regEx domEx codEx R s lam b).1 (Fb α regEx domEx codEx R s lam b).1 :=
    blockIdem_mem_of_eq (Fb α regEx domEx codEx R s lam b) (-1) s [] [] b
      (by rw [Fb_val]; simp)
  have ha : blockIdem (Ex := Ex) k α (wtUp α s (wtUp α s lam b + α t) a) (-1) s a [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
        (wtUp α s (wtUp α s lam b + α t) a)
        (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1
        (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1 :=
    blockIdem_mem_of_eq (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a) (-1) s [] [] a
      (by rw [Fb_val]; simp)
  have e1 : (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
      Presented.F t (wtUp α s lam b)).1 = [(-1, t)] ++ List.replicate a (-1, s) := by
    change [(-1, t)] ++ (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a).1 = _
    rw [Fb_val]
  have e2 : wordAct (act α) ([(-1, t)] ++ List.replicate a (-1, s))
      (wtUp α s (wtUp α s lam b + α t) a) = wtUp α s lam b := by
    have h := (Fb (k := k) α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
      Presented.F t (wtUp α s lam b)).2
    rwa [e1] at h
  have e3 : (Presented.F t (wtUp α s lam b) : (PresentedBicategory.mk (wtUp α s lam b + α t) :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk (wtUp α s lam b)).1 = [(-1, t)] := rfl
  have ha' := whisk_mem_cells_comp_right
    (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a) (Presented.F t (wtUp α s lam b)) ha
  have step1 := whiskerLeft_toEnd (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
    Presented.F t (wtUp α s lam b)) (Fb α regEx domEx codEx R s lam b) hb
  have step2 := toEnd_whiskerRight (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a)
    (Presented.F t (wtUp α s lam b)) ha
  have step3 := toEnd_whiskerRight (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
    Presented.F t (wtUp α s lam b)) (Fb α regEx domEx codEx R s lam b) ha'
  have step4 := toEnd_comp_toEnd ((Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
    Presented.F t (wtUp α s lam b)) ≫ Fb α regEx domEx codEx R s lam b)
    (whisk_mem_cells_comp_left (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
      Presented.F t (wtUp α s lam b)) (Fb α regEx domEx codEx R s lam b) hb)
    (whisk_mem_cells_comp_right (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫
      Presented.F t (wtUp α s lam b)) (Fb α regEx domEx codEx R s lam b) ha')
  rw [step1, step2, step3, step4]
  rw [e1, e3, Fb_val, whisk_blockIdem (-1) s b [] _ [] [] e2,
    whisk_blockIdem (lam := wtUp α s (wtUp α s lam b + α t) a)
      (mu := wtUp α s (wtUp α s lam b + α t) a) (-1) s a [(-1, t)] [] [] [] rfl,
    whisk_blockIdem (lam := wtUp α s (wtUp α s lam b + α t) a)
      (mu := wtUp α s (wtUp α s lam b + α t) a) (-1) s a _ [] _ _ rfl]
  congr 1
  simp [seqIdem, plainWord, blockIdem, longCross, stairDots]

/-- The mate of the lift of the idempotent of `E_s^a E_t E_s^b`, on the word built from the
three blocks, is the horizontal composite of the mates of the lifts of the idempotents of the two
blocks. -/
theorem conjugateEquiv_adjSerre_toEnd (s t : I) (a b : ℕ) (lam : X) :
    conjugateEquiv (adjSerre (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s t a b lam)
        (adjSerre Q hR s t a b lam)
        (toEnd (serreUp α regEx domEx codEx R s t a b lam)
          (halfUp k α lam (serreDiagram k s t a b))) =
      (conjugateEquiv (adjB Q hR s (wtUp α s lam b + α t) a)
          (adjB Q hR s (wtUp α s lam b + α t) a)
          (toEnd (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a)
            (halfUp k α (wtUp α s lam b + α t) (halfStair k s a * halfLong k s a))) ▷
          Presented.F t (wtUp α s lam b)) ▷ Fb α regEx domEx codEx R s lam b ≫
        (Fb α regEx domEx codEx R s (wtUp α s lam b + α t) a ≫ Presented.F t (wtUp α s lam b)) ◁
          conjugateEquiv (adjB Q hR s lam b) (adjB Q hR s lam b)
            (toEnd (Eb α regEx domEx codEx R s lam b)
              (halfUp k α lam (halfStair k s b * halfLong k s b))) := by
  rw [toEnd_serreUp_halfUp]
  have h1 := conjugateEquiv_whiskerRight_comp_whiskerLeft
    (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s lam b)
    ((adjEF Q hR t (wtUp α s lam b)).comp (adjB Q hR s (wtUp α s lam b + α t) a))
    (toEnd (Eb α regEx domEx codEx R s lam b) (halfUp k α lam (halfStair k s b * halfLong k s b)))
    (Presented.E t (wtUp α s lam b) ◁
      toEnd (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a)
        (halfUp k α (wtUp α s lam b + α t) (halfStair k s a * halfLong k s a)))
  have h2 := conjugateEquiv_whiskerLeft
    (adjEF (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR t (wtUp α s lam b))
    (adjB Q hR s (wtUp α s lam b + α t) a) (adjB Q hR s (wtUp α s lam b + α t) a)
    (toEnd (Eb α regEx domEx codEx R s (wtUp α s lam b + α t) a)
      (halfUp k α (wtUp α s lam b + α t) (halfStair k s a * halfLong k s a)))
  rw [h2] at h1
  exact h1

/-- The mate of the lift of the idempotent of `E_s^a E_t E_s^b` followed by the idempotent of
`F_s^{(b)} F_t F_s^{(a)}` is the latter, on the words built from the three blocks. -/
theorem conjugateEquiv_adjSerre_comp_seqIdem (s t : I) (hQ0 : Q s s = 0) (a b : ℕ) (lam : X) :
    conjugateEquiv (adjSerre (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s t a b lam)
          (adjSerre Q hR s t a b lam)
          (toEnd (serreUp α regEx domEx codEx R s t a b lam)
            (halfUp k α lam (serreDiagram k s t a b))) ≫
        toEnd (serreDown α regEx domEx codEx R s t a b lam)
          (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a)
            [(-1, s, b), (-1, t, 1), (-1, s, a)] []) =
      toEnd (serreDown α regEx domEx codEx R s t a b lam)
        (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a)
          [(-1, s, b), (-1, t, 1), (-1, s, a)] []) := by
  rw [conjugateEquiv_adjSerre_toEnd, toEnd_serreDown_seqIdem, whisker_exchange,
    whiskerRight_comp_whiskerLeft_comp, ← comp_whiskerRight,
    conjugateEquiv_halfUp_comp_blockIdem hR s hQ0, conjugateEquiv_halfUp_comp_blockIdem hR s hQ0]

/-- The idempotent of `F_s^{(b)} F_t F_s^{(a)}` followed by the mate of the lift of the
idempotent of `E_s^a E_t E_s^b` is the latter, on the words built from the three blocks. -/
theorem seqIdem_comp_conjugateEquiv_adjSerre (s t : I) (hQ0 : Q s s = 0) (a b : ℕ) (lam : X) :
    toEnd (serreDown α regEx domEx codEx R s t a b lam)
          (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a)
            [(-1, s, b), (-1, t, 1), (-1, s, a)] []) ≫
        conjugateEquiv
          (adjSerre (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s t a b lam)
          (adjSerre Q hR s t a b lam)
          (toEnd (serreUp α regEx domEx codEx R s t a b lam)
            (halfUp k α lam (serreDiagram k s t a b))) =
      conjugateEquiv (adjSerre (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s t a b lam)
        (adjSerre Q hR s t a b lam)
        (toEnd (serreUp α regEx domEx codEx R s t a b lam)
          (halfUp k α lam (serreDiagram k s t a b))) := by
  rw [conjugateEquiv_adjSerre_toEnd, toEnd_serreDown_seqIdem, whisker_exchange,
    whiskerRight_comp_whiskerLeft_comp, ← comp_whiskerRight,
    blockIdem_comp_conjugateEquiv_halfUp hR s hQ0, blockIdem_comp_conjugateEquiv_halfUp hR s hQ0]

end Model

section Transport

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The diagram of the idempotent of `E_s^a E_t E_s^b` is a span of diagrams from its word to
itself. -/
theorem serreDiagram_mem_cells (s t : I) (a b : ℕ) :
    serreDiagram k s t a b ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a).1
      (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a).1 :=
  mul_mem_cells
    (Hom₂.whisk_mem_cells_of_eq (B.E k Q t ≫ B.power k Q s a).1 [] rfl (List.append_nil _)
      (List.append_nil _) (mul_mem_cells (halfStair_mem_cells s b) (halfLong_mem_cells s b)))
    (Hom₂.whisk_mem_cells_of_eq [] (B.power k Q s b).1 (B.power k Q s b).2 rfl rfl
      (Hom₂.whisk_mem_cells_of_eq [] (B.E k Q t).1 (B.E k Q t).2 rfl rfl
        (mul_mem_cells (halfStair_mem_cells s a) (halfLong_mem_cells s a))))

/-- The lift of the idempotent of `E_s^a E_t E_s^b` of `B` is the 2-endomorphism given by the
lift of its diagram. -/
theorem up_serreIdem_eq_toEnd (s t : I) (a b : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a).1) lam = mu) :
    B.up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (B.divIdem k Q s b ▷ (B.E k Q t ≫ B.power k Q s a) ≫
          B.power k Q s b ◁ B.E k Q t ◁ B.divIdem k Q s a) =
      toEnd (B.upHom R (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a) lam mu hf)
        (halfUp k α lam (serreDiagram k s t a b)) := by
  exact Eq.trans (b := cell (B.upHom R (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a) lam mu hf)
    (B.upHom R (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a) lam mu hf)
    (halfUp k α lam (serreDiagram k s t a b))
    (halfUp_mem_cells lam (serreDiagram_mem_cells (Q := Q) s t a b))) rfl
    (toEnd_of_mem (B.upHom R (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a) lam mu hf)
      (halfUp_mem_cells lam (serreDiagram_mem_cells (Q := Q) s t a b))).symm

/-- The 1-morphism `F_s^b F_t F_s^a` is right dual to the lift of the object `E_s^a E_t E_s^b`
of `B`, by a duality for which the mate of the lift of the idempotent of
`E_s^{(a)} E_t E_s^{(b)}` and the idempotent of `F_s^{(b)} F_t F_s^{(a)}` absorb each other:
they have isomorphic images. Whenever the relations are homogeneous for a Cartan datum whose
matrix is given by the coroots, the unit and the counit of the duality are homogeneous, of
opposite degrees that depend on `a + b` only. -/
theorem exists_adjunction_upHom_power_E_power (s t : I) (a b : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a).1) lam = mu)
    (hw : mu + QuantumGroup.Udot.wtDiv α [((-1 : ℤˣ), s, b), (-1, t, 1), (-1, s, a)] = lam) :
    ∃ adj : Bicategory.Adjunction
        (B.upHom (regEx := regEx) (domEx := domEx) (codEx := codEx) R
          (B.power k Q s b ≫ B.E k Q t ≫ B.power k Q s a) lam mu hf)
        (divHom [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw),
      conjugateEquiv adj adj (B.up hQ0 hQs hR lam mu hf hf
          (B.divIdem k Q s b ▷ (B.E k Q t ≫ B.power k Q s a) ≫
            B.power k Q s b ◁ B.E k Q t ◁ B.divIdem k Q s a)) ≫
          divIdem [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw =
        divIdem [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw ∧
      divIdem [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw ≫
          conjugateEquiv adj adj (B.up hQ0 hQs hR lam mu hf hf
            (B.divIdem k Q s b ▷ (B.E k Q t ≫ B.power k Q s a) ≫
              B.power k Q s b ◁ B.E k Q t ◁ B.divIdem k Q s a)) =
        conjugateEquiv adj adj (B.up hQ0 hQs hR lam mu hf hf
          (B.divIdem k Q s b ▷ (B.E k Q t ≫ B.power k Q s a) ≫
            B.power k Q s b ◁ B.E k Q t ◁ B.divIdem k Q s a)) ∧
      ∀ (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (exDeg : Ex → ℤ)
        (_ : ∀ i j, h i (α j) = C.cartan i j)
        (hRh : ∀ a x y ρ, ρ ∈ R a x y →
          ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
          ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n),
        adj.unit ∈ (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
            (serreUnitDeg C h s t (a + b) lam) ∧
          adj.counit ∈ (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
            (-serreUnitDeg C h s t (a + b) lam) := by
  have hdiv : (divIdem [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw :
      (divHom [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw : (PresentedBicategory.mk mu :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk lam) ⟶ _) =
      toEnd (divHom [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw)
        (seqIdem k α mu [(-1, s, b), (-1, t, 1), (-1, s, a)] []) :=
    (toEnd_of_mem (divHom [(-1, s, b), (-1, t, 1), (-1, s, a)] mu lam hw)
      (seqIdem_mem_cells mu [(-1, s, b), (-1, t, 1), (-1, s, a)] [])).symm
  rw [up_serreIdem_eq_toEnd, hdiv]
  have hmu : wtUp α s (wtUp α s lam b + α t) a = mu := by
    have h2 : wordAct (act α) (List.replicate a (1, s) ++ [(1, t)] ++ List.replicate b (1, s))
        lam = wtUp α s (wtUp α s lam b + α t) a := by
      have h3 := (serreUp (k := k) α regEx domEx codEx R s t a b lam).2
      rwa [serreUp_val] at h3
    rw [← hf, ← h2]
    change _ = wordAct (act α) (upWord (List.replicate a s ++ [t] ++ List.replicate b s)) lam
    simp
  subst hmu
  refine exists_adjunction_of_eq (f := serreUp α regEx domEx codEx R s t a b lam)
    (g := serreDown α regEx domEx codEx R s t a b lam) (Subtype.ext ?_) (Subtype.ext ?_)
    (adjSerre Q hR s t a b lam)
    (fun F G adj =>
      conjugateEquiv adj adj (toEnd F (halfUp k α lam (serreDiagram k s t a b))) ≫
          toEnd G (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a)
            [(-1, s, b), (-1, t, 1), (-1, s, a)] []) =
        toEnd G (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a)
          [(-1, s, b), (-1, t, 1), (-1, s, a)] []) ∧
      toEnd G (seqIdem k α (wtUp α s (wtUp α s lam b + α t) a)
            [(-1, s, b), (-1, t, 1), (-1, s, a)] []) ≫
          conjugateEquiv adj adj (toEnd F (halfUp k α lam (serreDiagram k s t a b))) =
        conjugateEquiv adj adj (toEnd F (halfUp k α lam (serreDiagram k s t a b))) ∧
      ∀ (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (exDeg : Ex → ℤ)
        (_ : ∀ i j, h i (α j) = C.cartan i j)
        (hRh : ∀ a x y ρ, ρ ∈ R a x y →
          ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
          ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n),
        adj.unit ∈ (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
            (serreUnitDeg C h s t (a + b) lam) ∧
          adj.counit ∈ (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
            (-serreUnitDeg C h s t (a + b) lam))
    ⟨conjugateEquiv_adjSerre_comp_seqIdem Q hR s t (hQ0 s) a b lam,
      seqIdem_comp_conjugateEquiv_adjSerre Q hR s t (hQ0 s) a b lam,
      fun C _ exDeg hα hRh => ⟨adjSerre_unit_mem hR C exDeg hα hRh s t a b lam,
        adjSerre_counit_mem hR C exDeg hα hRh s t a b lam⟩⟩
  · rw [serreUp_val]
    change _ = upWord (List.replicate a s ++ [t] ++ List.replicate b s)
    simp
  · rw [serreDown_val]
    change _ = plainWord [(-1, s, b), (-1, t, 1), (-1, s, a)]
    simp [plainWord]

end Transport

section Down

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  {h : I → X →+ ℤ} (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

include hQs hQ in
/-- The quantum Serre relation among the classes of the divided powers of the `F_s` in a
2-category with weights whose relations contain the common ones and are homogeneous: if the
diagonal of `Q` is zero, `Q_ts(u, v) = Q_st(v, u)`, `s ≠ t`, `a_st = -m` and `Q_st(u, v)` is
`c u^m`, with `c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{m + 1} (-1)^l [F_s^{(m + 1 - l)} F_t F_s^{(l)} 1_λ] = 0` in the split Grothendieck
category of the shifted 1-morphisms, at every weight `λ`. The 1-morphisms
`F_s^{(m + 1 - l)} F_t F_s^{(l)}` are right dual to the terms of the contractible complex of
the `E_s^{(l)} E_t E_s^{(m + 1 - l)}`, by dualities whose units have one degree and whose
counits have the opposite degree. -/
theorem sum_neg_one_pow_smul_seqClass_down {s t : I} (hst : s ≠ t) (m : ℕ)
    (hcart : C.cartan s t = -(m : ℤ)) (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) (lam mu : X)
    (hw : ∀ l : Fin (m + 2), lam + QuantumGroup.Udot.wtDiv α
      [((-1 : ℤˣ), s, m + 1 - l), (-1, t, 1), (-1, s, (l : ℕ))] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∑ l : Fin (m + 2), (-1 : ℤ) ^ (l : ℕ) • seqClass hQ0 hR C exDeg hα hRh
      [(-1, s, m + 1 - l), (-1, t, 1), (-1, s, (l : ℕ))] lam mu (hw l) = 0 := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  obtain ⟨d, σ, hc, hdeg⟩ := B.exists_isContraction_serre (k := k) (Q := Q) hst m (hQs s t) hu hm
  obtain ⟨hd, hσ⟩ := hdeg C hQ hcart
  have hw' : ∀ i : ℕ, lam + QuantumGroup.Udot.wtDiv α
      [((-1 : ℤˣ), s, m + 1 - i), (-1, t, 1), (-1, s, min i (m + 1))] = mu := by
    intro i
    have h0 := hw 0
    rw [← h0]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have e : ((m + 1 - i : ℕ) : ℤ) + ((min i (m + 1) : ℕ) : ℤ) =
        ((m + 1 - ((0 : Fin (m + 2)) : ℕ) : ℕ) : ℤ) + (((0 : Fin (m + 2)) : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      congr 1
      simp only [Fin.val_zero]
      omega
    linear_combination (norm := module) (-e) • α s
  have hf : ∀ i, wordAct (act α) (upWord (B.serreWord k Q s t (m + 1) i).1) mu = lam := by
    intro i
    have h0 := hw' i
    rw [show B.serreWord k Q s t (m + 1) i = B.power k Q s (m + 1 - i) ≫ B.E k Q t ≫
      B.power k Q s (min i (m + 1)) from rfl, B.upWord_power_E_power, wordAct_plainWord, ← h0]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    module
  have hadj := fun i => exists_adjunction_upHom_power_E_power (regEx := regEx) (domEx := domEx)
    (codEx := codEx) hQ0 hQs hR s t (min i (m + 1)) (m + 1 - i) mu lam (hf i) (hw' i)
  choose adj h₁ h₂ hdeg using hadj
  have hunit := fun i => (hdeg i C h exDeg hα hRh).1
  have hcounit := fun i => (hdeg i C h exDeg hα hRh).2
  have hp : ∀ i, serreUnitDeg C h s t (min i (m + 1) + (m + 1 - i)) mu =
      serreUnitDeg C h s t (m + 1) mu := fun i => by
    rw [show min i (m + 1) + (m + 1 - i) = m + 1 by omega]
  have hc' := hc.map
    (fun i j => (B.up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR mu lam (hf i)
      (hf j)).toAddMonoidHom)
    (fun i j l η θ => B.up_comp hQ0 hQs hR η θ mu lam (hf i) (hf j) (hf l))
  have key := hc'.sum_neg_one_pow_smul_classOfShiftedIdem_conjugate adj
    (fun i => B.up_comp_self hQ0 hQs hR (B.serreIdem_comp_self k Q s t (m + 1) i) mu lam (hf i))
    (B.serreShift C s (m + 1)) (fun _ => serreUnitDeg C h s t (m + 1) mu)
    (fun i => -B.serreShift C s (m + 1) i)
    (fun i => B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu lam (hf i) (hf i)
      (B.serreIdem_mem_grading k Q C hQ s t (m + 1) i))
    (fun i => B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu lam (hf i) (hf (i + 1)) (hd i))
    (fun i => B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu lam (hf (i + 1)) (hf i) (hσ i))
    (fun i => Grading.mem_of_eq (hp i) (hunit i))
    (fun i => Grading.mem_of_eq (congrArg Neg.neg (hp i)) (hcounit i))
    (fun i => by ring)
  rw [Finset.sum_range] at key
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hi : min (i : ℕ) (m + 1) = i := min_eq_left (by omega)
  refine (seqClass_congr hQ0 hR C exDeg hα hRh (by rw [hi]) lam mu (hw i) (hw' i)).trans ?_
  have ht : KacMoody.divShift C
      [((-1 : ℤˣ), s, m + 1 - (i : ℕ)), (-1, t, 1), (-1, s, min (i : ℕ) (m + 1))] =
      -B.serreShift C s (m + 1) i := by
    simp [KacMoody.divShift, B.serreShift, B.divShift]
  have hedeg := B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh mu lam (hf i) (hf i)
    (B.serreIdem_mem_grading k Q C hQ s t (m + 1) i)
  have hcdeg := Grading.conjugateEquiv_self_mem (adj i) (Grading.mem_of_eq (hp i) (hunit i))
    (Grading.mem_of_eq (congrArg Neg.neg (hp i)) (hcounit i)) hedeg
  have hddeg := divIdem_mem_grading_deg C exDeg hα hRh
    [((-1 : ℤˣ), s, m + 1 - (i : ℕ)), (-1, t, 1), (-1, s, min (i : ℕ) (m + 1))] lam mu (hw' i)
  exact classOfShiftedIdem_eq_of_comp_eq _ _
    (divIdem_comp_self Q hR hQ0 _ lam mu (hw' i)) hddeg _ _
    (conjugateEquiv (adj i) (adj i) (B.up hQ0 hQs hR mu lam (hf i) (hf i)
      (B.serreIdem k Q s t (m + 1) i)))
    (divIdem _ lam mu (hw' i))
    (Grading.mem_of_eq (by rw [ht]; ring) hcdeg) (Grading.mem_of_eq (by rw [ht]; ring) hddeg)
    (h₁ i) (h₂ i)

end Down

namespace U

variable (k) (α) (h : I → X →+ ℤ) (Q) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The quantum Serre relation among the classes of the divided-power 1-morphisms
`F_i^{(a)} F_j F_i^{(b)} 1_λ` of the 2-category `U` of Khovanov and Lauda, for all `i ≠ j` and
at every weight: if the diagonal of `Q` is zero, `Q_ji(u, v) = Q_ij(v, u)`, and each `Q_ij(u, v)`
with `i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{1 - a_ij} (-1)^l [F_i^{(1 - a_ij - l)} F_j F_i^{(l)} 1_λ] = 0`. -/
theorem sum_neg_one_pow_smul_divClass_F (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [((-1 : ℤˣ), i, C.serreExp i j - l), (-1, j, 1), (-1, i, (l : ℕ))] = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • divClass k α h Q c C hα hQ0 hQ
      [(-1, i, C.serreExp i j - l), (-1, j, 1), (-1, i, (l : ℕ))] lam mu (hw l) = 0 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have hle := C.cartan_nonpos i j hij
  have hN : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    unfold QuantumGroup.CartanDatum.serreExp
    omega
  generalize C.serreExp i j = N at hN hw
  subst hN
  exact sum_neg_one_pow_smul_seqClass_down hQ0 hQs (fun _ _ _ => Set.subset_union_left) C hQ
    (leftDeg C h) hα _ hij (-C.cartan i j).toNat (by omega) (hu i j hij) (hm i j hij) lam mu hw

/-- The quantum Serre relations among the classes of the divided-power 1-morphisms of the
2-category `U` of Khovanov and Lauda, for the `E_i` (`e = 1`) and for the `F_i` (`e = -1`), for
all `i ≠ j` and at every weight: if the diagonal of `Q` is zero, `Q_ji(u, v) = Q_ij(v, u)`, and
each `Q_ij(u, v)` with `i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower degree
in `u`, then `∑_{l = 0}^{1 - a_ij} (-1)^l [E_{e i}^{(1 - a_ij - l)} E_{e j} E_{e i}^{(l)} 1_λ] = 0`
in the split Grothendieck category of the shifted 1-morphisms. -/
theorem sum_neg_one_pow_smul_divClass (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • divClass k α h Q c C hα hQ0 hQ
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact sum_neg_one_pow_smul_divClass_E k α Q h c C hα hQ0 hQ hQs hu hm i j hij lam mu hw
  · exact sum_neg_one_pow_smul_divClass_F k α Q h c C hα hQ0 hQ hQs hu hm i j hij lam mu hw

end U

namespace A

variable (k) (α) (h : I → X →+ ℤ) (Q)

/-- The quantum Serre relation among the classes of the graded divided powers
`F_i^{(a)} F_j F_i^{(b)} 1_λ` of Rouquier's 2-category `A`, for all `i ≠ j` and at every
weight: if the diagonal of `Q` is zero, `Q_ji(u, v) = Q_ij(v, u)`, and each `Q_ij(u, v)` with
`i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{1 - a_ij} (-1)^l [F_i^{(1 - a_ij - l)} F_j F_i^{(l)} 1_λ] = 0`. -/
theorem sum_neg_one_pow_smul_gradedDivClass_F (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [((-1 : ℤˣ), i, C.serreExp i j - l), (-1, j, 1), (-1, i, (l : ℕ))] = mu) :
    letI := grading k α h Q C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • gradedDivClass k α h Q C hα hQ0 hQ
      [(-1, i, C.serreExp i j - l), (-1, j, 1), (-1, i, (l : ℕ))] lam mu (hw l) = 0 := by
  let _ := grading k α h Q C hα hQ0 hQ
  have hle := C.cartan_nonpos i j hij
  have hN : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    unfold QuantumGroup.CartanDatum.serreExp
    omega
  generalize C.serreExp i j = N at hN hw
  subst hN
  simp only [gradedDivClass_eq_classOfShiftedIdem]
  exact sum_neg_one_pow_smul_seqClass_down hQ0 hQs (fun _ _ _ => Set.subset_union_left) C hQ
    (invDeg C h) hα _ hij (-C.cartan i j).toNat (by omega) (hu i j hij) (hm i j hij) lam mu hw

/-- The quantum Serre relations among the classes of the graded divided powers of Rouquier's
2-category `A`, for the `E_i` (`e = 1`) and for the `F_i` (`e = -1`), for all `i ≠ j` and at
every weight. -/
theorem sum_neg_one_pow_smul_gradedDivClass (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    letI := grading k α h Q C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • gradedDivClass k α h Q C hα hQ0 hQ
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact sum_neg_one_pow_smul_gradedDivClass_E k α Q h C hα hQ0 hQ hQs hu hm i j hij lam mu hw
  · exact sum_neg_one_pow_smul_gradedDivClass_F k α Q h C hα hQ0 hQ hQs hu hm i j hij lam mu hw

end A

end KacMoody
