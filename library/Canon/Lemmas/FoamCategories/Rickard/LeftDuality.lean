/-
The left dual of every 1-morphism of the Kac–Moody 2-category.
-/
import Canon.Lemmas.FoamCategories.Rickard.Diagrams
import Canon.Lemmas.KacMoody.BarPrime
import Canon.Lemmas.KacMoody.CalcU
import Canon.Lemmas.KacMoody.Canonical.Reflection
import Canon.Lemmas.KacMoody.DividedPowerIdempotent

/-!
# Left duals of words

In the Kac–Moody 2-category `KacMoody.U` the 1-morphism of the dual word is left adjoint to the
1-morphism of a word, with nested cups as unit and nested caps as counit. The cups and caps have the
normalisation of Cautis and Lauda: `η'_i` is divided by the bubble parameter and `ε'_i` is
multiplied by it.

* `FoamCat.nestCup`, `FoamCat.nestCap`: the nested cups and caps.
* `FoamCat.leftAdj`: the adjunction.
* `FoamCat.leftAdj_comp`: the adjunction of a composite is the composite of the adjunctions.
-/

universe u v w

open CategoryTheory Bicategory PresentedBicategory KacMoody

section General

/-- The unit of a composite adjunction, written with associators and unitors. -/
theorem CategoryTheory.Bicategory.Adjunction.comp_unit_eq {B : Type*} [Bicategory B] {a b d : B}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ d} {g₂ : d ⟶ b} (adj₁ : Bicategory.Adjunction f₁ g₁)
    (adj₂ : Bicategory.Adjunction f₂ g₂) : (adj₁.comp adj₂).unit =
      adj₁.unit ≫ f₁ ◁ ((λ_ _).inv ≫ adj₂.unit ▷ g₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit]
  bicategory

/-- The counit of a composite adjunction, written with associators and unitors. -/
theorem CategoryTheory.Bicategory.Adjunction.comp_counit_eq {B : Type*} [Bicategory B] {a b d : B}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ d} {g₂ : d ⟶ b} (adj₁ : Bicategory.Adjunction f₁ g₁)
    (adj₂ : Bicategory.Adjunction f₂ g₂) : (adj₁.comp adj₂).counit =
      (α_ _ _ _).hom ≫ g₂ ◁ ((α_ _ _ _).inv ≫ adj₁.counit ▷ f₂ ≫ (λ_ _).hom) ≫ adj₂.counit := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit]
  bicategory

namespace PresentedBicategory

variable {X L G k : Type*} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a b d : PresentedBicategory k act reg dom cod R}
  {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ d} {g₂ : d ⟶ b} (adj₁ : Bicategory.Adjunction f₁ g₁)
  (adj₂ : Bicategory.Adjunction f₂ g₂) {m₁ m₂ : PreCell k L G}

/-- The unit of a composite adjunction of words. -/
theorem comp_unit_eq_cell {h₁ h₂} (e₁ : adj₁.unit = cell _ _ m₁ h₁)
    (e₂ : adj₂.unit = cell _ _ m₂ h₂) (h₃) :
    (adj₁.comp adj₂).unit = cell _ _ (m₁ * whisk k g₁.1 f₁.1 m₂) h₃ := by
  rw [Adjunction.comp_unit_eq, e₁, e₂]
  simp only [associator_inv_eq_cell, associator_hom_eq_cell, leftUnitor_inv_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  simp [whisk_whisk]

/-- The counit of a composite adjunction of words. -/
theorem comp_counit_eq_cell {h₁ h₂} (e₁ : adj₁.counit = cell _ _ m₁ h₁)
    (e₂ : adj₂.counit = cell _ _ m₂ h₂) (h₃) :
    (adj₁.comp adj₂).counit = cell _ _ (whisk k f₂.1 g₂.1 m₁ * m₂) h₃ := by
  rw [Adjunction.comp_counit_eq, e₁, e₂]
  simp only [associator_inv_eq_cell, associator_hom_eq_cell, leftUnitor_hom_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  simp [whisk_whisk]

end PresentedBicategory

end General

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Diagrams

variable {k : Type w} [CommRing k] (α : I → X) (c : X → I → kˣ)

/-- The cup from the empty word to the letter `l` and its dual letter in the region `μ`, in the
normalisation of Cautis and Lauda. -/
def letterCup (μ : X) (l : Letter I) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (cupScale c l.1 l.2 μ : k) • gen k α μ [] (cupGen l.1 l.2) []

/-- The cap from the dual letter of `l` and the letter `l` to the empty word in the region `μ`, in
the normalisation of Cautis and Lauda. -/
def letterCap (μ : X) (l : Letter I) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (capScale c (-l.1) l.2 μ : k) • gen k α μ [] (capGen (-l.1) l.2) []

/-- The nested cups from the empty word to the word `w` and its dual word in the region `μ`. -/
def nestCup : X → List (Letter I) → PreCell k (Letter I) (Gen I X (LeftGen I X))
  | _, [] => 1
  | μ, l :: w => letterCup α c μ l * whisk k [l] [dualLetter l] (nestCup (act α (dualLetter l) μ) w)

/-- The nested caps from the dual word of `w` and the word `w` to the empty word, in the region
`μ`. -/
def nestCap (μ : X) : List (Letter I) → PreCell k (Letter I) (Gen I X (LeftGen I X))
  | [] => 1
  | l :: w => whisk k (dualWord w) w (letterCap α c (wordAct (act α) w μ) l) * nestCap μ w

variable {α c}

theorem letterCup_mem_cells (μ : X) (l : Letter I) :
    letterCup α c μ l ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ []
      [l, dualLetter l] := by
  have h := gen_cupGen_mem_cells (k := k) (α := α) μ l.1 l.2 [] []
  simp only [List.nil_append, List.append_nil] at h
  exact Submodule.smul_mem _ _ h

theorem letterCap_mem_cells (μ : X) (l : Letter I) :
    letterCap α c μ l ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      [dualLetter l, l] [] := by
  have h := gen_capGen_mem_cells (k := k) (α := α) μ (-l.1) l.2 [] []
  simp only [List.nil_append, List.append_nil, neg_neg] at h
  exact Submodule.smul_mem _ _ h

theorem nestCup_mem_cells (μ : X) (w : List (Letter I)) :
    nestCup α c μ w ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ []
      (w ++ dualWord w) := by
  induction w generalizing μ with
  | nil => exact one_mem_cells μ []
  | cons l w ih =>
    have h := whisk_mem_cells (a := μ) [l] [dualLetter l] (ih (act α (dualLetter l) μ))
    rw [dualWord_cons, ← List.append_assoc, List.cons_append]
    exact mul_mem_cells (letterCup_mem_cells μ l) h

theorem nestCap_mem_cells (μ : X) (w : List (Letter I)) :
    nestCap α c μ w ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ
      (dualWord w ++ w) [] := by
  induction w with
  | nil => exact one_mem_cells μ []
  | cons l w ih =>
    have h := whisk_mem_cells (a := μ) (dualWord w) w
      (letterCap_mem_cells (c := c) (k := k) (α := α) _ l)
    rw [List.append_nil] at h
    rw [nestCap, dualWord_cons]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using mul_mem_cells h ih

variable (α c) in
/-- The nested cups of two words next to each other. -/
theorem nestCup_append (μ : X) (v w : List (Letter I)) : nestCup α c μ (v ++ w) =
    nestCup α c μ v * whisk k v (dualWord v) (nestCup α c (wordAct (act α) (dualWord v) μ) w) := by
  induction v generalizing μ with
  | nil => simp [nestCup]
  | cons l v ih =>
    rw [List.cons_append, nestCup, nestCup, ih, map_mul, dualWord_cons, wordAct_append,
      whisk_whisk, mul_assoc]
    simp

variable (α c) in
/-- The nested caps of two words next to each other. -/
theorem nestCap_append (μ : X) (v w : List (Letter I)) : nestCap α c μ (v ++ w) =
    whisk k (dualWord w) w (nestCap α c (wordAct (act α) w μ) v) * nestCap α c μ w := by
  induction v with
  | nil => simp [nestCap]
  | cons l v ih =>
    rw [List.cons_append, nestCap, nestCap, ih, map_mul, whisk_whisk, dualWord_append,
      wordAct_append, mul_assoc]

end Diagrams

section Adjunctions

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [hU : Fact (IsBubbleCompatible α h Q c)]

include hU

/-- The cup and the cap of a letter straighten on the dual letter. -/
theorem zigzag_dualLetter_mem_ideal (l : Letter I) (a : X) :
    whisk k [dualLetter l] [] (letterCup α c (act α l a) l) *
        whisk k [] [dualLetter l] (letterCap α c a l) - 1 ∈
      idealU α h Q c (act α l a) [dualLetter l] [dualLetter l] := by
  obtain ⟨ε, i⟩ := l
  have hc := hU.out.1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h1 := mem_ideal_of_mem (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (act := act α) (reg := Gen.reg leftReg) (R := relU α h Q c) (a := a + α i) (x := [(-1, i)])
      (y := [(-1, i)]) (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
      (extendedRel_subset_cells h c _ _ _ (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h2 : a + α i + -α i = a := by abel
    simpa [letterCup, letterCap, dualLetter, cupGen, capGen, cupScale, capScale, act, gen, hc,
      smul_smul, h2] using h1
  · have h1 := zigzag_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := relU α h Q c) Q (fun _ _ _ => Set.subset_union_left) i (a + -α i) [] []
    have h2 : a + -α i + α i = a := by abel
    simpa [letterCup, letterCap, dualLetter, cupGen, capGen, cupScale, capScale, act, gen,
      smul_smul, h2] using h1

/-- The cup and the cap of a letter straighten on the letter. -/
theorem zigzag_letter_mem_ideal (l : Letter I) (a : X) :
    whisk k [] [l] (letterCup α c (act α l a) l) * whisk k [l] [] (letterCap α c a l) - 1 ∈
      idealU α h Q c a [l] [l] := by
  obtain ⟨ε, i⟩ := l
  have hc := hU.out.1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h1 := mem_ideal_of_mem (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (act := act α) (reg := Gen.reg leftReg) (R := relU α h Q c) (a := a) (x := [(1, i)])
      (y := [(1, i)]) (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
      (extendedRel_subset_cells h c _ _ _ (Or.inl ⟨i, rfl, rfl, rfl⟩))
    simpa [letterCup, letterCap, dualLetter, cupGen, capGen, cupScale, capScale, act, gen, hc,
      smul_smul] using h1
  · have h1 := zigzag_mem_ideal' (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := relU α h Q c) Q (fun _ _ _ => Set.subset_union_left) i a [] []
    simpa [letterCup, letterCap, dualLetter, cupGen, capGen, cupScale, capScale, act, gen,
      smul_smul] using h1

/-- The dual letter is left adjoint to a letter. -/
def letterAdj (l : Letter I) (x : X) :
    Bicategory.Adjunction
      (homMk [dualLetter l] (act_dualLetter_act α l x) : (PresentedBicategory.mk (act α l x) :
        PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (relU α h Q c)) ⟶ PresentedBicategory.mk x)
      (homMk [l] rfl) where
  unit := cell _ _ (letterCup α c (act α l x) l) (id (letterCup_mem_cells _ l))
  counit := cell _ _ (letterCap α c x l) (id (letterCap_mem_cells _ l))
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
    simp only [associator_hom_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell,
      whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, cell_eq_cell_iff]
    simp only [one_mul, mul_one]
    exact zigzag_dualLetter_mem_ideal l x
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
    simp only [associator_inv_eq_cell, leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell,
      whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, cell_eq_cell_iff]
    simp only [one_mul, mul_one]
    exact zigzag_letter_mem_ideal l x

/-- The 1-morphism of the dual word is left adjoint to the 1-morphism of a word, with the nested
cups as unit and the nested caps as counit. -/
theorem exists_leftAdj (w : List (Letter I)) :
    ∀ {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (relU α h Q c)} (f : b ⟶ a) (g : a ⟶ b), g.1 = w → f.1 = dualWord w →
    ∃ adj : Bicategory.Adjunction f g,
      (∀ h1, adj.unit = cell _ _ (nestCup α c b.as w) h1) ∧
        ∀ h2, adj.counit = cell _ _ (nestCap α c a.as w) h2 := by
  induction w with
  | nil =>
    intro a b f g hg hf
    obtain rfl : a = b := congrArg PresentedBicategory.mk (by have := g.2; rwa [hg] at this)
    obtain rfl : g = 𝟙 a := Subtype.ext hg
    obtain rfl : f = 𝟙 a := Subtype.ext hf
    exact ⟨Adjunction.id a, fun _ => rightUnitor_inv_eq_cell (𝟙 a),
      fun _ => rightUnitor_hom_eq_cell (𝟙 a)⟩
  | cons l w ih =>
    intro a b f g hg hf
    obtain rfl : PresentedBicategory.mk (act α l (wordAct (act α) w a.as)) = b :=
      congrArg PresentedBicategory.mk (by have := g.2; rwa [hg] at this)
    obtain ⟨adj, h1, h2⟩ := ih
      (homMk (dualWord w) (wordAct_dualWord α w a.as) :
        PresentedBicategory.mk (wordAct (act α) w a.as) ⟶ a) (homMk w rfl) rfl rfl
    have h1 := h1 (id (nestCup_mem_cells _ w))
    have h2 := h2 (id (nestCap_mem_cells _ w))
    obtain rfl : g = (homMk w rfl : a ⟶ PresentedBicategory.mk (wordAct (act α) w a.as)) ≫
      homMk [l] rfl := Subtype.ext hg
    obtain rfl : f = (homMk [dualLetter l] (show wordAct (act α) [dualLetter l] _ = _ from
        act_dualLetter_act α l (wordAct (act α) w a.as)) :
      PresentedBicategory.mk (act α l (wordAct (act α) w a.as)) ⟶
        PresentedBicategory.mk (wordAct (act α) w a.as)) ≫
      (homMk (dualWord w) (wordAct_dualWord α w a.as) :
        PresentedBicategory.mk (wordAct (act α) w a.as) ⟶ a) :=
      Subtype.ext (hf.trans (dualWord_cons l w))
    refine ⟨(letterAdj l (wordAct (act α) w a.as)).comp adj, fun h3 => ?_,
      fun h4 => comp_counit_eq_cell _ _ rfl h2 h4⟩
    have e : nestCup α c (act α l (wordAct (act α) w a.as)) (l :: w) =
        letterCup α c (act α l (wordAct (act α) w a.as)) l *
          whisk k [l] [dualLetter l] (nestCup α c (wordAct (act α) w a.as) w) := by
      rw [nestCup, act_dualLetter_act]
    exact (comp_unit_eq_cell _ _ rfl h1 (e ▸ h3)).trans (cell_congr e.symm)

variable {a b d : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) (relU α h Q c)}

/-- The 1-morphism of the dual word is left adjoint to the 1-morphism of a word. -/
def leftAdj (f : b ⟶ a) (g : a ⟶ b) (hfg : f.1 = dualWord g.1) : Bicategory.Adjunction f g where
  unit := cell _ _ (nestCup α c b.as g.1)
    (id (by rw [comp_val, hfg]; exact nestCup_mem_cells _ _))
  counit := cell _ _ (nestCap α c a.as g.1)
    (id (by rw [comp_val, hfg]; exact nestCap_mem_cells _ _))
  left_triangle := by
    obtain ⟨adj, h1, h2⟩ := exists_leftAdj g.1 f g rfl hfg
    rw [← h1, ← h2, adj.left_triangle]
  right_triangle := by
    obtain ⟨adj, h1, h2⟩ := exists_leftAdj g.1 f g rfl hfg
    rw [← h1, ← h2, adj.right_triangle]

/-- The adjunction of a composite is the composite of the adjunctions. -/
theorem leftAdj_comp (f₁ : d ⟶ b) (g₁ : b ⟶ d) (f₂ : b ⟶ a) (g₂ : a ⟶ b)
    (h₁ : f₁.1 = dualWord g₁.1) (h₂ : f₂.1 = dualWord g₂.1)
    (h₁₂ : (f₁ ≫ f₂).1 = dualWord (g₂ ≫ g₁).1) :
    (leftAdj f₁ g₁ h₁).comp (leftAdj f₂ g₂ h₂) = leftAdj (f₁ ≫ f₂) (g₂ ≫ g₁) h₁₂ := by
  refine Bicategory.Adjunction.ext ?_ ?_
  · have e : nestCup α c d.as (g₂ ≫ g₁).1 =
        nestCup α c d.as g₁.1 * whisk k g₁.1 f₁.1 (nestCup α c b.as g₂.1) := by
      rw [comp_val, nestCup_append, ← h₁, f₁.2]
    refine (comp_unit_eq_cell _ _ rfl rfl (e ▸ ?_)).trans (cell_congr e.symm)
    exact id (by rw [comp_val, h₁₂]; exact nestCup_mem_cells _ _)
  · have e : nestCap α c a.as (g₂ ≫ g₁).1 =
        whisk k f₂.1 g₂.1 (nestCap α c b.as g₁.1) * nestCap α c a.as g₂.1 := by
      rw [comp_val, nestCap_append, ← h₂, g₂.2]
    refine (comp_counit_eq_cell _ _ rfl rfl (e ▸ ?_)).trans (cell_congr e.symm)
    exact id (by rw [comp_val, h₁₂]; exact nestCap_mem_cells _ _)

/-- The mate of a diagram between the words `u` and `v` is the mate of the diagram between the dual
words. -/
theorem conjugateEquiv_whisk (u v : List (Letter I)) {F₁ F₂ : b ⟶ a} {G₁ G₂ : a ⟶ b}
    (H₁ : F₁.1 = dualWord G₁.1) (H₂ : F₂.1 = dualWord G₂.1)
    {a' b' : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (relU α h Q c)} {f₁ f₂ : b' ⟶ a'} {g₁ g₂ : a' ⟶ b'} (h₁ : f₁.1 = dualWord g₁.1)
    (h₂ : f₂.1 = dualWord g₂.1) (ha : a'.as = wordAct (act α) v a.as)
    (hG₁ : G₁.1 = u ++ g₁.1 ++ v) (hG₂ : G₂.1 = u ++ g₂.1 ++ v)
    {m n : PreCell k (Letter I) (Gen I X (LeftGen I X))} {hm hn}
    (e : Bicategory.conjugateEquiv (leftAdj f₁ g₁ h₁) (leftAdj f₂ g₂ h₂) (cell f₂ f₁ m hm) =
      cell g₁ g₂ n hn) (hm' hn') :
    Bicategory.conjugateEquiv (leftAdj F₁ G₁ H₁) (leftAdj F₂ G₂ H₂)
        (cell F₂ F₁ (whisk k (dualWord v) (dualWord u) m) hm') =
      cell G₁ G₂ (whisk k u v n) hn' := by
  obtain rfl : PresentedBicategory.mk (wordAct (act α) v a.as) = a' :=
    congrArg PresentedBicategory.mk ha.symm
  have hb : wordAct (act α) u b'.as = b.as := by
    have := G₁.2
    rw [hG₁, List.append_assoc, wordAct_append, wordAct_append] at this
    rw [← this]
    exact congrArg _ g₁.2.symm
  let V : a ⟶ PresentedBicategory.mk (wordAct (act α) v a.as) := homMk v rfl
  let V' : PresentedBicategory.mk (wordAct (act α) v a.as) ⟶ a :=
    homMk (dualWord v) (wordAct_dualWord α v a.as)
  let U : b' ⟶ b := homMk u hb
  let U' : b ⟶ b' := homMk (dualWord u) (by rw [← hb]; exact wordAct_dualWord α u b'.as)
  obtain rfl : G₁ = (V ≫ g₁) ≫ U := Subtype.ext (hG₁.trans (List.append_assoc _ _ _))
  obtain rfl : G₂ = (V ≫ g₂) ≫ U := Subtype.ext (hG₂.trans (List.append_assoc _ _ _))
  obtain rfl : F₁ = U' ≫ f₁ ≫ V' := Subtype.ext (by
    rw [H₁, comp_val, comp_val, comp_val, comp_val, dualWord_append, dualWord_append, h₁]; rfl)
  obtain rfl : F₂ = U' ≫ f₂ ≫ V' := Subtype.ext (by
    rw [H₂, comp_val, comp_val, comp_val, comp_val, dualWord_append, dualWord_append, h₂]; rfl)
  have e₁ := leftAdj_comp U' U (f₁ ≫ V') (V ≫ g₁) rfl
    (by rw [comp_val, comp_val, dualWord_append, h₁]; rfl) H₁
  have e₂ := leftAdj_comp U' U (f₂ ≫ V') (V ≫ g₂) rfl
    (by rw [comp_val, comp_val, dualWord_append, h₂]; rfl) H₂
  have e₃ := leftAdj_comp f₁ g₁ V' V h₁ rfl (by rw [comp_val, comp_val, dualWord_append, h₁]; rfl)
  have e₄ := leftAdj_comp f₂ g₂ V' V h₂ rfl (by rw [comp_val, comp_val, dualWord_append, h₂]; rfl)
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  have key := Bicategory.conjugateEquiv_whiskerLeft (leftAdj U' U rfl)
    ((leftAdj f₁ g₁ h₁).comp (leftAdj V' V rfl)) ((leftAdj f₂ g₂ h₂).comp (leftAdj V' V rfl))
    (cell f₂ f₁ m hm ▷ V')
  rw [Bicategory.conjugateEquiv_whiskerRight, e] at key
  refine Eq.trans (congrArg _ ?_) (key.trans ?_)
  · simp only [whiskerLeft_cell, cell_whiskerRight]
    exact cell_congr (by rw [whisk_whisk]; simp [U', V'])
  · simp only [whiskerLeft_cell, cell_whiskerRight]
    exact cell_congr (by rw [whisk_whisk]; simp [U, V])

/-- The mate of a cap is the cup on the dual letters. -/
theorem conjugateEquiv_letterCap {f g : a ⟶ a} (l : Letter I) (hg : g.1 = [l, dualLetter l])
    (hf : f.1 = dualWord g.1) (hm hn) :
    Bicategory.conjugateEquiv (leftAdj (𝟙 a) (𝟙 a) rfl) (leftAdj f g hf)
        (cell f (𝟙 a) (letterCap α c a.as (dualLetter l)) hm) =
      cell (𝟙 a) g (letterCup α c a.as l) hn := by
  have h1 := zigzag_letter_mem_ideal (α := α) (h := h) (Q := Q) (c := c) (dualLetter l) a.as
  have h2 := whisk_mem_ideal (a := a.as) [l] [] h1
  have h3 := mul_mem_ideal_of_mem_cells' (letterCup_mem_cells (α := α) (c := c) (k := k) a.as l) h2
  rw [Bicategory.conjugateEquiv_apply']
  simp only [leftAdj, associator_inv_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, cell_eq_cell_iff]
  rw [hg]
  simpa [nestCup, nestCap, mul_sub, mul_assoc, whisk_whisk, dualLetter_dualLetter] using h3

/-- The mate of the crossing of two strands of one letter is the crossing of the two strands of the
dual letter. -/
theorem conjugateEquiv_strandCross_pair {f : b ⟶ a} {g : a ⟶ b} (ε : ℤˣ) (i : I)
    (hg : g.1 = [(ε, i), (ε, i)]) (hf : f.1 = dualWord g.1) (hm hn) :
    Bicategory.conjugateEquiv (leftAdj f g hf) (leftAdj f g hf)
        (cell f f (strandCross k α b.as (-ε) i [] []) hm) =
      cell g g (strandCross k α a.as ε i [] []) hn := by
  have hc := hU.out.1
  have hb : b.as = wordAct (act α) [(ε, i), (ε, i)] a.as := by rw [← hg]; exact g.2.symm
  have hf' : f.1 = [(-ε, i), (-ε, i)] := by rw [hf, hg]; rfl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · symm
    rw [← Equiv.symm_apply_eq, Bicategory.conjugateEquiv_symm_apply']
    simp only [leftAdj, associator_hom_eq_cell, leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell,
      whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, cell_eq_cell_iff]
    have h1 := mem_ideal_of_mem (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (act := act α) (reg := Gen.reg leftReg) (R := relU α h Q c) (a := b.as)
      (x := [(-1, i), (-1, i)]) (y := [(-1, i), (-1, i)])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i, rfl, rfl, rfl⟩)))))
      (extendedRel_subset_cells h c _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i, rfl, rfl, rfl⟩)))))
    rw [hg, hf', ← neg_sub, neg_mem_iff]
    have h2 : a.as + α i + α i + -α i = a.as + α i := by abel
    simpa [nestCup, nestCap, letterCup, letterCap, dualLetter, dualWord, cupGen, capGen, cupScale,
      capScale, gen, strandCross, act, wordAct, hb, hc, smul_smul, mul_assoc, whisk_ι, h2] using h1
  · rw [Bicategory.conjugateEquiv_apply']
    simp only [leftAdj, associator_inv_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell,
      whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
    refine cell_congr ?_
    have h2 : a.as + -α i + -α i + α i = a.as + -α i := by abel
    rw [hg, hb]
    simp [nestCup, nestCap, letterCup, letterCap, dualLetter, dualWord, cupGen, capGen, cupScale,
      capScale, gen, strandCross, act, wordAct, mul_assoc, whisk_ι, h2]

/-- The mate of the crossing of two strands between the words `u` and `v` is the crossing of the two
strands between the dual words. -/
theorem conjugateEquiv_strandCross {f : b ⟶ a} {g : a ⟶ b} (ε : ℤˣ) (i : I) (u v : List (Letter I))
    (hg : g.1 = u ++ [(ε, i), (ε, i)] ++ v) (hf : f.1 = dualWord g.1) (hm hn) :
    Bicategory.conjugateEquiv (leftAdj f g hf) (leftAdj f g hf)
        (cell f f (strandCross k α b.as (-ε) i (dualWord v) (dualWord u)) hm) =
      cell g g (strandCross k α a.as ε i u v) hn := by
  let a' : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (relU α h Q c) := PresentedBicategory.mk (wordAct (act α) v a.as)
  let b' : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (relU α h Q c) := PresentedBicategory.mk (wordAct (act α) [(ε, i), (ε, i)] a'.as)
  have hb : b.as = wordAct (act α) u b'.as := by
    have := g.2
    rw [hg, List.append_assoc, wordAct_append, wordAct_append] at this
    exact this.symm
  let g' : a' ⟶ b' := homMk [(ε, i), (ε, i)] rfl
  let f' : b' ⟶ a' := homMk (dualWord [(ε, i), (ε, i)]) (wordAct_dualWord α _ _)
  have key := conjugateEquiv_strandCross_pair (f := f') (g := g') ε i rfl rfl
    (id (strandCross_mem_cells b'.as (-ε) i [] [])) (id (strandCross_mem_cells a'.as ε i [] []))
  have e1 : whisk k (dualWord v) (dualWord u) (strandCross k α b'.as (-ε) i [] []) =
      (strandCross k α b.as (-ε) i (dualWord v) (dualWord u) :
        PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
    (whisk_strandCross_of_eq (lam := b.as) _ _ _ _ _ _
      (by rw [hb]; exact wordAct_dualWord α u b'.as)).trans (by simp)
  have e2 : whisk k u v (strandCross k α a'.as ε i [] []) =
      (strandCross k α a.as ε i u v : PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
    (whisk_strandCross_of_eq (lam := a.as) _ _ _ _ _ _ rfl).trans (by simp)
  have := conjugateEquiv_whisk u v hf hf rfl rfl rfl hg hg key (e1 ▸ hm) (e2 ▸ hn)
  simpa only [e1, e2] using this

/-- The mate of a cap between words is the cup on the dual letters between the dual words. -/
theorem conjugateEquiv_cap {f₁ f₂ : b ⟶ a} {g₁ g₂ : a ⟶ b} (ε : ℤˣ) (i : I) (u v : List (Letter I))
    (hg₁ : g₁.1 = u ++ v) (hg₂ : g₂.1 = u ++ [(ε, i), (-ε, i)] ++ v) (h₁ : f₁.1 = dualWord g₁.1)
    (h₂ : f₂.1 = dualWord g₂.1) (hm hn) :
    Bicategory.conjugateEquiv (leftAdj f₁ g₁ h₁) (leftAdj f₂ g₂ h₂)
        (cell f₂ f₁ ((capScale c ε i (wordAct (act α) (dualWord u) b.as) : k) •
          gen k α b.as (dualWord v) (capGen ε i) (dualWord u)) hm) =
      cell g₁ g₂ ((cupScale c ε i (wordAct (act α) v a.as) : k) •
        gen k α a.as u (cupGen ε i) v) hn := by
  let a' : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (relU α h Q c) := PresentedBicategory.mk (wordAct (act α) v a.as)
  have hb : b.as = wordAct (act α) u a'.as := by
    have := g₁.2
    rw [hg₁, wordAct_append] at this
    exact this.symm
  have ha : wordAct (act α) (dualWord u) b.as = a'.as := by
    rw [hb]
    exact wordAct_dualWord α u a'.as
  let g' : a' ⟶ a' := homMk [(ε, i), dualLetter (ε, i)] (act_act_dualLetter α (ε, i) a'.as)
  let f' : a' ⟶ a' := homMk (dualWord g'.1)
    ((congrArg (wordAct (act α) (dualWord g'.1)) g'.2.symm).trans (wordAct_dualWord α _ _))
  have key := conjugateEquiv_letterCap (f := f') (g := g') (ε, i) rfl rfl
    (id (letterCap_mem_cells (c := c) (k := k) a'.as (dualLetter (ε, i))))
    (id (letterCup_mem_cells (c := c) (k := k) a'.as (ε, i)))
  have e1 : whisk k (dualWord v) (dualWord u) (letterCap α c a'.as (dualLetter (ε, i))) =
      (capScale c ε i (wordAct (act α) (dualWord u) b.as) : k) •
          gen k α b.as (dualWord v) (capGen ε i) (dualWord u) := by
    rw [← ha, letterCap, map_smul, whisk_gen]
    simp [dualLetter]
  have e2 : whisk k u v (letterCup α c a'.as (ε, i)) =
      (cupScale c ε i (wordAct (act α) v a.as) : k) • gen k α a.as u (cupGen ε i) v := by
    rw [show a'.as = wordAct (act α) v a.as from rfl, letterCup, map_smul, whisk_gen]
    simp
  have := conjugateEquiv_whisk u v h₁ h₂ rfl rfl rfl (by rw [hg₁]; simp) hg₂ key (e1 ▸ hm) (e2 ▸ hn)
  simpa only [e1, e2] using this

end Adjunctions

end FoamCat

end
