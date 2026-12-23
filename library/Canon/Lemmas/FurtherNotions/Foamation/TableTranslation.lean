/-
The translation of the diagrams of categorified quantum sl_m into the foams of the foamation.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.NodeReversalValues

/-!
# The foams of the diagrams of categorified quantum `sl_m`

The foamation gives every generating diagram a foam. A diagram is translated layer by layer, with
nodes and uprights numbered from the front or from the back. Up to relations and a sign for every
ladder, the foam of a diagram is its image through Rouquier's 2-category, so relations go to
relations and degrees are kept.

* `FurtherNotions.Foamation.diagramFoam_gen`, `FurtherNotions.Foamation.diagramFoam_whisk`: the foams of
  generating diagrams and of diagrams beside words.
* `FurtherNotions.Foamation.diagramFoam_sub_mem`: the comparison with Rouquier's 2-category.
* `FurtherNotions.Foamation.diagramFoam_mem_foamIdeal`: relations go to relations.
* `FurtherNotions.Foamation.diagramFoam_mem_deg`: degrees are kept.
* `FurtherNotions.Foamation.translation`: the translation with its words and labels.
* `FurtherNotions.Foamation.hasFoamationValues_imageLift`: it has the values of the foamation.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2 FurtherTheory
  FurtherTheory.NodeReversal

noncomputable section

namespace FurtherNotions.Foamation

variable {m : ℕ}

section Numbering

variable (front : Bool)

/-- A letter with its node counted from the front or from the back. -/
abbrev letterFrom (l : KacMoody.Letter (Fin (m - 1))) : KacMoody.Letter (Fin (m - 1)) :=
  (l.1, nodeFrom front l.2)

/-- The rung labelled `1` of a letter. -/
abbrev rung (l : KacMoody.Letter (Fin (m - 1))) : Rung m := .single (l.1, nodeFrom front l.2)

/-- The ladder of a word. -/
theorem ladderOf_eq (w : List (KacMoody.Letter (Fin (m - 1)))) :
    ladderOf front w = singles (w.map (letterFrom front)) :=
  List.map_map.symm

/-- Words act on weights whose nodes are counted from the front or from the back. -/
theorem wordAct_letterFrom (w : List (KacMoody.Letter (Fin (m - 1)))) (lam : Fin (m - 1) → ℤ) :
    wordAct (KacMoody.act (slRoot m)) (w.map (letterFrom front)) (weightFrom front lam) =
      weightFrom front (wordAct (KacMoody.act (slRoot m)) w lam) := by
  cases front
  · exact congrArg (wordAct _ · lam) (List.map_id w)
  · exact wordAct_letter w lam

variable (N : ℕ)

/-- The labels of a region with the weight `λ`, or the zero object. -/
abbrev region (lam : Fin (m - 1) → ℤ) : Option (Labels m) := ofWeight N (weightFrom front lam)

/-- A ladder that does not meet the zero object leads to the labels of its weight. -/
theorem wordAct_region {w : List (KacMoody.Letter (Fin (m - 1)))} {lam : Fin (m - 1) → ℤ}
    (h : wordAct Rung.act (ladderOf front w) (region front N lam) ≠ none) :
    wordAct Rung.act (ladderOf front w) (region front N lam) =
      region front N (wordAct (KacMoody.act (slRoot m)) w lam) := by
  rw [ladderOf_eq] at h ⊢
  exact (IsGood.wordAct_eq h).trans (congrArg (ofWeight N) (wordAct_letterFrom front w lam))

/-- The ladder of a composite avoids the zero object when those of both parts do. -/
theorem wordAct_append_ne_none (lam : Fin (m - 1) → ℤ)
    (u v : List (KacMoody.Letter (Fin (m - 1)))) :
    wordAct Rung.act (ladderOf front (u ++ v)) (region front N lam) ≠ none ↔
      wordAct Rung.act (ladderOf front v) (region front N lam) ≠ none ∧
        wordAct Rung.act (ladderOf front u)
          (region front N (wordAct (KacMoody.act (slRoot m)) v lam)) ≠ none := by
  rw [ladderOf, List.map_append, wordAct_append]
  refine ⟨fun h => ?_, fun h => wordAct_region front N h.1 ▸ h.2⟩
  have hv : wordAct Rung.act (ladderOf front v) (region front N lam) ≠ none := fun e =>
    h ((congrArg _ e).trans (wordAct_none _))
  exact ⟨hv, wordAct_region front N hv ▸ h⟩

/-- The identity of a ladder that meets the zero object is a relation. -/
theorem one_mem_foamIdeal {x : Option (Labels m)} {w : List (Rung m)}
    (h : ¬wordAct Rung.act w x ≠ none) : (1 : Cell m) ∈ foamIdeal x w w :=
  mem_foamIdeal_of_none (.inl (not_not.1 h)) (one_mem_cells _ _)

/-- The labels `y` are those of the weight `λ`, or stand for the zero object. -/
def Compatible (lam : Fin (m - 1) → ℤ) (y : Option (Labels m)) : Prop :=
  y = none ∨ y = region front N lam

variable {front N}

/-- Compatible labels stay compatible under a rung. -/
theorem Compatible.act (l : KacMoody.Letter (Fin (m - 1))) (lam : Fin (m - 1) → ℤ)
    (y : Option (Labels m)) (h : Compatible front N lam y) :
    Compatible front N (KacMoody.act (slRoot m) l lam) ((rung front l).act y) := by
  rcases h with rfl | rfl
  · exact .inl (Rung.act_none _)
  · exact or_iff_not_imp_left.2 fun h => wordAct_region front N (w := [l]) h

/-- Compatible labels have the differences of the weight. -/
theorem Compatible.isOver {lam : Fin (m - 1) → ℤ} {y : Option (Labels m)}
    (h : Compatible front N lam y) : IsOver y (weightFrom front lam) := by
  rcases h with rfl | rfl
  · exact fun _ h => by cases h
  · exact isOver_ofWeight N _

end Numbering

section Reference

variable (front : Bool) (y : Option (Labels m))

/-- The image of a combination of diagrams through Rouquier's 2-category, its nodes being counted
from the front or from the back. -/
def reference : UCell m →ₐ[ℤ] Cell m :=
  bif front then (uFoamImage y).comp uReverse else uFoamImage y

/-- Words on the two sides of a diagram. -/
theorem reference_whisk (u v : List (KacMoody.Letter (Fin (m - 1)))) (c : UCell m) :
    reference front y (whisk ℤ u v c) = whisk ℤ (ladderOf front u) (ladderOf front v)
      (reference front (wordAct Rung.act (ladderOf front v) y) c) := by
  have key : ∀ (u v : List (KacMoody.Letter (Fin (m - 1)))) (c : UCell m),
      uFoamImage y (whisk ℤ u v c) =
        whisk ℤ (singles u) (singles v) (uFoamImage (wordAct Rung.act (singles v) y) c) :=
    fun u v c => by simp only [uFoamImage, AlgHom.comp_apply, subst_whisk, foamImage_whisk]
  cases front
  · exact key u v c
  · change uFoamImage y (uReverse (whisk ℤ u v c)) = _
    rw [uReverse, cellTranslate_whisk, key, ladderOf_eq, ladderOf_eq]
    rfl

variable {lam : Fin (m - 1) → ℤ} {u v : List (KacMoody.Letter (Fin (m - 1)))} {c : UCell m}

/-- Diagrams go to foams. -/
theorem reference_mem_cells (h : c ∈ uCells lam u v) :
    reference front y c ∈ foamCells y (ladderOf front u) (ladderOf front v) := by
  cases front
  · exact uFoamImage_mem_cells h
  · rw [ladderOf_eq, ladderOf_eq]
    exact uFoamImage_mem_cells (uReverse_mem_cells h)

variable {y}

/-- Relations go to relations. -/
theorem reference_mem_foamIdeal (hy : IsOver y (weightFrom front lam)) (h : c ∈ uRel lam u v) :
    reference front y c ∈ foamIdeal y (ladderOf front u) (ladderOf front v) := by
  cases front
  · exact uFoamImage_mem_foamIdeal hy h
  · rw [ladderOf_eq, ladderOf_eq]
    exact uFoamImage_mem_foamIdeal hy (uReverse_mem_rel h)

/-- Degrees are kept. -/
theorem reference_mem_degreePart {n : ℤ} (hy : IsOver y (weightFrom front lam))
    (h : c ∈ uCells lam u v) (hn : c ∈ PreCell.homogeneousPart ℤ uDegree n) :
    reference front y c ∈ degreePart n := by
  cases front
  · have := uFoamImage_proj_mem hy h n
    rwa [proj_of_mem hn, if_pos rfl] at this
  · have := uFoamImage_proj_mem hy (uReverse_mem_cells h) n
    rwa [proj_of_mem (uReverse_mem_homogeneousPart hn), if_pos rfl] at this

/-- A generating diagram goes between its words. -/
theorem ι_mem_uCells (g : SlGen m) : (FreeAlgebra.ι ℤ ([], g, []) : UCell m) ∈
    uCells (g.reg KacMoody.leftReg) (g.dom KacMoody.leftDom) (g.cod KacMoody.leftCod) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact KacMoody.gen_dot_mem_cells lam [] i []
  · exact KacMoody.gen_cross_mem_cells lam [] i j []
  · exact KacMoody.gen_unit_mem_cells lam [] i []
  · exact KacMoody.gen_counit_mem_cells lam [] i []
  · exact KacMoody.gen_lunit_mem_cells lam [] i []
  · exact KacMoody.gen_lcounit_mem_cells lam [] i []

end Reference

section Signs

variable (front : Bool) (N : ℕ)

/-- The signs by which the ladders are rescaled: that of `F_i` is that of the label of the upright
to the right of its rung. -/
def signs (l : KacMoody.Letter (Fin (m - 1))) (lam : Fin (m - 1) → ℤ) : ℤˣ :=
  letterSign N (letterFrom front l) (weightFrom front lam)

/-- The sign of a word whose nodes are counted from the front or from the back. -/
theorem wordSign_signs (w : List (KacMoody.Letter (Fin (m - 1)))) (lam : Fin (m - 1) → ℤ) :
    wordSign (signs front N) w lam =
      wordSign (letterSign N) (w.map (letterFrom front)) (weightFrom front lam) := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [List.map_cons, wordSign, wordSign, ih, wordAct_letterFrom, signs]

/-- **The foam of a generating diagram is its image through Rouquier's 2-category**, up to its
sign and relations. -/
theorem genSign_smul_reference_sub_mem (g : SlGen m) :
    (genSign (signs front N) g : ℤ) •
        reference front (region front N (g.reg KacMoody.leftReg)) (FreeAlgebra.ι ℤ ([], g, [])) -
        sourceFoam front g (region front N (g.reg KacMoody.leftReg)) ∈
      foamIdeal (region front N (g.reg KacMoody.leftReg))
        (ladderOf front (g.dom KacMoody.leftDom)) (ladderOf front (g.cod KacMoody.leftCod)) := by
  have hval (g : SlGen m) (y : Option (Labels m)) :
      uFoamImage y (FreeAlgebra.ι ℤ ([], g, [])) = uGenImage g y := by
    rw [← cellTranslate_uGenImage, cellTranslate_ι]
    simp only [List.map_nil, PresentedBicategory.wordAct_nil, whisk_nil]
  rw [genSign, wordSign_signs, wordSign_signs]
  cases front
  · change ((wordSign (letterSign N) ((g.dom KacMoody.leftDom).map id) _ *
        wordSign (letterSign N) ((g.cod KacMoody.leftCod).map id) _ : ℤˣ) : ℤ) •
      uFoamImage _ _ - _ ∈ _
    rw [List.map_id, List.map_id, hval]
    exact genSign_smul_uGenImage_sub_mem N g
  · have h := Submodule.smul_mem _ (uSign g : ℤ) (genSign_smul_uGenImage_sub_mem N
      (uReverseGen g))
    rw [smul_sub, uSign_smul_sourceFoam, smul_comm, ← hval, ← map_smul, ← uReverse_gen, genSign,
      reg_uReverseGen, dom_reverse, cod_reverse] at h
    rw [ladderOf_eq, ladderOf_eq]
    exact h

/-- The sign of a layer of a diagram is that of its generator. -/
theorem wordSign_layer (σ : KacMoody.Letter (Fin (m - 1)) → (Fin (m - 1) → ℤ) → ℤˣ)
    {l : Layer (KacMoody.Letter (Fin (m - 1))) (SlGen m)} {lam : Fin (m - 1) → ℤ}
    (hl : l.2.1.reg KacMoody.leftReg = wordAct (KacMoody.act (slRoot m)) l.2.2 lam)
    (hg : wordAct (KacMoody.act (slRoot m)) (l.2.1.dom KacMoody.leftDom)
        (l.2.1.reg KacMoody.leftReg) =
      wordAct (KacMoody.act (slRoot m)) (l.2.1.cod KacMoody.leftCod)
        (l.2.1.reg KacMoody.leftReg)) :
    wordSign σ (l.1 ++ l.2.1.dom KacMoody.leftDom ++ l.2.2) lam *
        wordSign σ (l.1 ++ l.2.1.cod KacMoody.leftCod ++ l.2.2) lam = genSign σ l.2.1 := by
  have key (a b c d : ℤˣ) : a * b * c * (a * d * c) = b * d := by
    rw [mul_mul_mul_comm, Int.units_mul_self, mul_one, mul_mul_mul_comm, Int.units_mul_self,
      one_mul]
  simp only [wordSign_append, ← hl, hg, genSign, key]

end Signs

section Translate

variable (front : Bool)

/-- The foam of a diagram translates it layer by layer. -/
theorem diagramFoam_eq (y : Option (Labels m)) :
    diagramFoam front y = cellTranslate Rung.act (rung front) (sourceFoam front) y :=
  congrArg (FreeAlgebra.lift ℤ) (funext fun _ => (map_smul _ _ _).symm)

/-- The foam of a generating diagram. -/
theorem diagramFoam_gen (g : SlGen m) (y : Option (Labels m)) :
    diagramFoam front y (FreeAlgebra.ι ℤ ([], g, [])) = sourceFoam front g y := by
  rw [diagramFoam_eq, cellTranslate_ι]
  simp only [List.map_nil, PresentedBicategory.wordAct_nil, whisk_nil]

/-- The foam of a diagram with words on its two sides. -/
theorem diagramFoam_whisk (u v : List (KacMoody.Letter (Fin (m - 1)))) (c : SlCell m)
    (y : Option (Labels m)) :
    diagramFoam front y (whisk ℤ u v c) = whisk ℤ (ladderOf front u) (ladderOf front v)
      (diagramFoam front (wordAct Rung.act (ladderOf front v) y) c) := by
  rw [diagramFoam_eq, cellTranslate_whisk, diagramFoam_eq]

variable {front} {N : ℕ} {lam : Fin (m - 1) → ℤ} {y : Option (Labels m)}
  {u v : List (KacMoody.Letter (Fin (m - 1)))} {c : UCell m}

/-- Diagrams go to foams. -/
theorem diagramFoam_mem_cells (hc : c ∈ uCells lam u v) :
    diagramFoam front y c ∈ foamCells y (ladderOf front u) (ladderOf front v) := by
  rw [diagramFoam_eq]
  exact cellTranslate_mem_cells (C := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun g y _ => sourceFoam_mem_cells front g y) trivial hc

/-- One layer of a diagram goes to its image through Rouquier's 2-category, up to its sign and
relations. -/
theorem diagramFoam_layer_sub_mem (hy : Compatible front N lam y)
    {l : Layer (KacMoody.Letter (Fin (m - 1))) (SlGen m)}
    (hl : l.2.1.reg KacMoody.leftReg = wordAct (KacMoody.act (slRoot m)) l.2.2 lam) :
    (genSign (signs front N) l.2.1 : ℤ) • reference front y (FreeAlgebra.ι ℤ l) -
        diagramFoam front y (FreeAlgebra.ι ℤ l) ∈
      foamIdeal y (ladderOf front (l.1 ++ l.2.1.dom KacMoody.leftDom ++ l.2.2))
        (ladderOf front (l.1 ++ l.2.1.cod KacMoody.leftCod ++ l.2.2)) := by
  have hw : (FreeAlgebra.ι ℤ l : UCell m) =
      whisk ℤ l.1 l.2.2 (FreeAlgebra.ι ℤ ([], l.2.1, [])) := by
    rw [whisk_ι, List.append_nil, List.nil_append]
  have hq : Compatible front N (l.2.1.reg KacMoody.leftReg)
      (wordAct Rung.act (ladderOf front l.2.2) y) :=
    hl ▸ compatible_wordAct (C := Compatible front N) Compatible.act hy l.2.2
  rw [diagramFoam_eq, cellTranslate_ι, hw, reference_whisk, ← map_smul, ← map_sub]
  simp only [List.map_append]
  refine whisk_mem_ideal _ _ ?_
  have hc := sub_mem (Submodule.smul_mem _ (genSign (signs front N) l.2.1 : ℤ)
    (reference_mem_cells front (wordAct Rung.act (ladderOf front l.2.2) y) (ι_mem_uCells l.2.1)))
    (sourceFoam_mem_cells front l.2.1 (wordAct Rung.act (ladderOf front l.2.2) y))
  rcases hq with hq | hq
  · exact mem_foamIdeal_of_none (.inl (by rw [hq, wordAct_none])) hc
  · rw [hq]
    exact genSign_smul_reference_sub_mem front N l.2.1

/-- **A diagram goes to its image through Rouquier's 2-category**, up to the signs of its ladders
and relations. -/
theorem diagramFoam_sub_mem (hy : Compatible front N lam y) (hc : c ∈ uCells lam u v) :
    ((wordSign (signs front N) u lam * wordSign (signs front N) v lam : ℤˣ) : ℤ) •
        reference front y c - diagramFoam front y c ∈
      foamIdeal y (ladderOf front u) (ladderOf front v) := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add c c' _ _ h h' =>
    rw [map_add, map_add, smul_add, add_sub_add_comm]
    exact add_mem h h'
  | smul r c _ h =>
    rw [map_smul, map_smul, smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r h
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    induction d generalizing u with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp
    | cons l d ih =>
      obtain ⟨hl, hg, hu, hd'⟩ := isDiag_cons_iff.1 hd
      subst hu
      have h₁ := diagramFoam_layer_sub_mem hy hl
      rw [← wordSign_layer (signs front N) hl hg] at h₁
      have h₂ := ih hd'
      have hA := diagramFoam_mem_cells (front := front) (y := y) (prod_mem_cells (k := ℤ) hd')
      have hB : reference front y (FreeAlgebra.ι ℤ l) ∈
          foamCells y (ladderOf front (l.1 ++ l.2.1.dom KacMoody.leftDom ++ l.2.2))
            (ladderOf front (l.1 ++ l.2.1.cod KacMoody.leftCod ++ l.2.2)) :=
        reference_mem_cells front y (lam := lam) (ι_mem_cells ⟨hl, hg, rfl, rfl⟩)
      have key : ∀ (s t r : ℤˣ) (a b a' b' : Cell m), ((s * r : ℤˣ) : ℤ) • (b * b') - a * a' =
          (((s * t : ℤˣ) : ℤ) • b - a) * a' +
            ((s * t : ℤˣ) : ℤ) • (b * (((t * r : ℤˣ) : ℤ) • b' - a')) := by
        intro s t r a b a' b'
        have e : ((s * r : ℤˣ) : ℤ) = ((s * t : ℤˣ) : ℤ) * ((t * r : ℤˣ) : ℤ) := by
          rcases Int.units_eq_one_or t with rfl | rfl <;> simp
        rw [e, sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, mul_smul]
        abel
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, key _
        (wordSign (signs front N) (l.1 ++ l.2.1.cod KacMoody.leftCod ++ l.2.2) lam)]
      exact add_mem (mul_mem_ideal_of_mem_cells h₁ hA)
        (Submodule.smul_mem _ _ (mul_mem_ideal_of_mem_cells' hB h₂))

/-- **Relations go to relations.** -/
theorem diagramFoam_mem_foamIdeal (hy : Compatible front N lam y) (hc : c ∈ uRel lam u v) :
    diagramFoam front y c ∈ foamIdeal y (ladderOf front u) (ladderOf front v) := by
  have h := sub_mem (Submodule.smul_mem _
      ((wordSign (signs front N) u lam * wordSign (signs front N) v lam : ℤˣ) : ℤ)
    (reference_mem_foamIdeal front hy.isOver hc))
    (diagramFoam_sub_mem hy (ideal_le_cells _ _ _ hc))
  rwa [sub_sub_cancel] at h

/-- **Degrees are kept.** -/
theorem diagramFoam_mem_deg {a b : UDiagrams m} {f g : a ⟶ b} {n : ℤ} (hc : c ∈ uCells a.as f.1 g.1)
    (h : cell f g c hc ∈ Grading.deg f g n) {y' : Option (Labels m)}
    (hy : Compatible front N a.as y) (hu : wordAct Rung.act (ladderOf front f.1) y = y')
    (hv : wordAct Rung.act (ladderOf front g.1) y = y') :
    cell (homMk (ladderOf front f.1) hu : (PresentedBicategory.mk y : FoamDiagrams m) ⟶ .mk y')
      (homMk (ladderOf front g.1) hv) (diagramFoam front y c) (diagramFoam_mem_cells hc) ∈
        Grading.deg _ _ n := by
  obtain ⟨c', hc', hn, e⟩ := exists_homogeneous h
  have h₁ := diagramFoam_mem_foamIdeal hy (cell_eq_cell_iff.1 e)
  rw [map_sub] at h₁
  have h₂ := add_mem (diagramFoam_sub_mem hy hc') h₁
  rw [sub_add_sub_cancel] at h₂
  let F : (PresentedBicategory.mk y : FoamDiagrams m) ⟶ .mk y' := homMk (ladderOf front f.1) hu
  let G : (PresentedBicategory.mk y : FoamDiagrams m) ⟶ .mk y' := homMk (ladderOf front g.1) hv
  have hr := Submodule.smul_mem _
    ((wordSign (signs front N) f.1 a.as * wordSign (signs front N) g.1 a.as : ℤˣ) : ℤ)
    (reference_mem_cells front y hc')
  have e' : cell F G _ hr = cell F G _ (diagramFoam_mem_cells hc) := cell_eq_cell_iff.2 h₂
  show cell F G _ (diagramFoam_mem_cells hc) ∈ Grading.deg F G n
  rw [← e']
  exact mk_mem_grading_deg (k := ℤ) (act := Rung.act) (reg := Gen.reg) (dom := Gen.dom)
    (cod := Gen.cod) (R := relations) Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h) (f := F) (g := G) hr
    (Submodule.smul_mem _ _ (reference_mem_degreePart front hy.isOver hc' hn))

end Translate

section Translation

variable (front : Bool) (N : ℕ)

/-- **The translation of the diagrams of categorified quantum `sl_m` into foams.** -/
def translation : FoamTranslation m where
  obj := region front N
  letter := rung front
  Good lam w := wordAct Rung.act (ladderOf front w) (region front N lam) ≠ none
  good_append := wordAct_append_ne_none front N
  wordAct_map _ _ h := wordAct_region front N h
  one_mem _ _ h := one_mem_foamIdeal h
  diag lam := diagramFoam front (region front N lam)
  diag_whisk lam u v c h := by
    rw [diagramFoam_whisk, wordAct_region front N h, ladderOf, ladderOf]
  diag_mem h := diagramFoam_mem_cells h
  diag_ideal _ _ h := diagramFoam_mem_foamIdeal (.inr rfl) h
  diag_deg _ _ _ _ hc h := diagramFoam_mem_deg hc h (.inr rfl) _ _

/-- The words that are translated are those whose ladders do not reach the zero object. -/
theorem translation_avoidsZero : (translation (m := m) front N).AvoidsZero := fun _ _ => Iff.rfl

/-- The generating diagrams go to their foams. -/
theorem translation_hasGenerators : FoamTranslation.HasGenerators (translation (m := m) front N)
    fun g => sourceFoam front g (region front N (g.reg KacMoody.leftReg)) where
  mem_cells g := sourceFoam_mem_cells front g _
  sub_mem g := by
    change diagramFoam front _ _ - _ ∈ _
    rw [diagramFoam_gen, sub_self]
    exact zero_mem _

/-- **The extensions of the translation by images of idempotents have the values of the
foamation.** -/
theorem hasFoamationValues_imageLift {F : Pseudofunctor (CategorifiedSl ℤ m) (Foam m)}
    (h : F = (translation front N).toPseudofunctor)
    (S : ∀ {a b : UdotSl ℤ m} (P : a ⟶ b), IdempotentImage F P.p) :
    HasFoamationValues front N (imageLift F S) := by
  subst h
  exact hasFoamationValues_iff.2 ⟨fun _ => rfl,
    fun η θ => imageLift_map₂_add _ (translation front N).toPseudofunctor_map₂_add S η θ (η + θ)
      rfl,
    FoamTranslation.hasImages S (translation_avoidsZero front N)
      (translation_hasGenerators front N)⟩

end Translation

end FurtherNotions.Foamation
