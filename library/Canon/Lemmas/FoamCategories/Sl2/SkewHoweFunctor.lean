/-
The pseudofunctor from categorified quantum sl_m to foams of a given sum of labels.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FoamCategories.PresentedFunctor.PartialTranslation
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweValues
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweZero

/-!
# The skew Howe pseudofunctor before completion

For a sum of labels `N` a weight goes to its sequence of labels, a word whose ladder stays among
the labels `0`, `1`, `2` to that ladder and any other word to zero.  The images of diagrams keep
the relations and the degrees, so this is a pseudofunctor from `U_Q(sl_m)` to foams.

* `FoamCat.Sl2.IsGood.wordAct_eq`: ladders of good words go to the labels of their weights.
* `FoamCat.Sl2.uTranslation`: the translation.
* `FoamCat.Sl2.skewHowePre`: the pseudofunctor `U_Q(sl_m) ⥤ Foam m`.
-/

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} (N : ℕ)

/-- The labels of a weight have its differences. -/
theorem isOver_ofWeight (lam : Fin (m - 1) → ℤ) : IsOver (ofWeight N lam) lam :=
  fun _ h => (ofWeight_eq_some_iff.1 h).2

/-- A word is good if its ladder does not reach the zero object. -/
def IsGood (lam : Fin (m - 1) → ℤ) (u : List (Step m)) : Prop :=
  wordAct Rung.act (singles u) (ofWeight N lam) ≠ none

variable {N} in
/-- The ladder of a good word goes to the labels of its weight. -/
theorem IsGood.wordAct_eq {lam : Fin (m - 1) → ℤ} {u : List (Step m)} (h : IsGood N lam u) :
    wordAct Rung.act (singles u) (ofWeight N lam) =
      ofWeight N (wordAct (KacMoody.act (slRoot m)) u lam) := by
  obtain ⟨ℓ', hℓ'⟩ := Option.ne_none_iff_exists'.1 h
  rcases hℓ : ofWeight N lam with _ | ℓ
  · exact absurd ((congrArg _ hℓ).trans (wordAct_none _)) h
  · rw [hℓ] at hℓ'
    rw [hℓ', ofWeight_wordAct hℓ hℓ']

/-- A concatenation is good when both parts are. -/
theorem isGood_append (lam : Fin (m - 1) → ℤ) (u v : List (Step m)) :
    IsGood N lam (u ++ v) ↔
      IsGood N lam v ∧ IsGood N (wordAct (KacMoody.act (slRoot m)) v lam) u := by
  constructor
  · intro h
    have hv : IsGood N lam v := fun e => h (by rw [singles_append, wordAct_append, e, wordAct_none])
    refine ⟨hv, ?_⟩
    unfold IsGood at h
    rwa [singles_append, wordAct_append, hv.wordAct_eq] at h
  · rintro ⟨hv, hu⟩
    unfold IsGood
    rwa [singles_append, wordAct_append, hv.wordAct_eq]

variable (m) in
/-- The relations of the 2-category of Khovanov and Lauda for `sl_m`. -/
abbrev uRelations (lam : Fin (m - 1) → ℤ) (u v : List (Step m)) : Set (UCell m) :=
  KacMoody.coreRel ℤ (slRoot m) (slQ ℤ m) lam u v ∪
    KacMoody.extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam u v

variable (m) in
/-- The presentation of `SlDiagrams m`. -/
abbrev UDiagrams : Type :=
  PresentedBicategory ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
    (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) (uRelations m)

/-- Its grading, that of `SlDiagrams m`. -/
instance UDiagrams.grading : Bicategory.Grading (UDiagrams m) := SlDiagrams.grading

/-- The image of a combination of diagrams keeps the degree, component by component. -/
theorem uFoamImage_proj_mem {x : Option (Labels m)} {lam : Fin (m - 1) → ℤ} (hx : IsOver x lam)
    {u v : List (Step m)} {c : UCell m}
    (hc : c ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam u v) (n : ℤ) :
    uFoamImage x (proj ℤ (KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
      (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m))) n c) ∈ degreePart n := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add c c' _ _ h h' => rw [map_add, map_add]; exact add_mem h h'
  | smul r c _ h => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r h
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    rw [proj_of_mem (prod_mem_homogeneousPart d)]
    split_ifs with hn
    swap
    · simp
    subst hn
    induction d generalizing u with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one]
      exact one_mem_homogeneousPart
    | cons l d ih =>
      obtain ⟨hreg, -, -, hd'⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, map_mul]
      refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ?_ (ih hd'))
        (layersDeg_cons _ l d).symm
      rw [← cellTranslate_uGenImage, cellTranslate_ι]
      refine whisk_mem_homogeneousPart _ _ (uGenImage_mem_degreePart _ ?_)
      rw [hreg]
      exact hx.wordAct l.2.2

/-- A 2-morphism of degree `n` is the class of a homogeneous combination of diagrams. -/
theorem exists_homogeneous {a b : UDiagrams m} {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ}
    (h : η ∈ Grading.deg f g n) :
    ∃ (c : UCell m) (hc : c ∈ cells ℤ (KacMoody.act (slRoot m))
        (KacMoody.Gen.reg KacMoody.leftReg) (KacMoody.Gen.dom KacMoody.leftDom)
        (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1),
      c ∈ PreCell.homogeneousPart ℤ (KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
        (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m))) n ∧ cell f g c hc = η :=
  Hom₂.mem_degree_iff.1 h

/-- The class of the image of a combination of diagrams of degree `n` has degree `n`. -/
theorem uFoamImage_mem_deg {a b : UDiagrams m} {f g : a ⟶ b} {n : ℤ} {c : UCell m}
    (hc : c ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1)
    (h : cell f g c hc ∈ Grading.deg f g n) {y : Option (Labels m)}
    (hu : wordAct Rung.act (singles f.1) (ofWeight N a.as) = y)
    (hv : wordAct Rung.act (singles g.1) (ofWeight N a.as) = y) :
    cell (homMk (singles f.1) hu :
        (PresentedBicategory.mk (ofWeight N a.as) : FoamDiagrams m) ⟶ .mk y)
      (homMk (singles g.1) hv) (uFoamImage (ofWeight N a.as) c) (uFoamImage_mem_cells hc) ∈
        Grading.deg _ _ n := by
  obtain ⟨c', hc', hn, e⟩ := exists_homogeneous h
  have hi := uFoamImage_mem_foamIdeal (isOver_ofWeight N a.as) (cell_eq_cell_iff.1 e)
  rw [map_sub] at hi
  have hhom := uFoamImage_proj_mem (isOver_ofWeight N a.as) hc' n
  rw [proj_of_mem hn, if_pos rfl] at hhom
  let F : (PresentedBicategory.mk (ofWeight N a.as) : FoamDiagrams m) ⟶ .mk y :=
    homMk (singles f.1) hu
  let G : (PresentedBicategory.mk (ofWeight N a.as) : FoamDiagrams m) ⟶ .mk y :=
    homMk (singles g.1) hv
  have e' : cell F G (uFoamImage (ofWeight N a.as) c') (uFoamImage_mem_cells hc') =
      cell F G (uFoamImage (ofWeight N a.as) c) (uFoamImage_mem_cells hc) :=
    cell_eq_cell_iff.2 hi
  show cell F G (uFoamImage (ofWeight N a.as) c) (uFoamImage_mem_cells hc) ∈ Grading.deg F G n
  rw [← e']
  exact mk_mem_grading_deg (k := ℤ) (act := Rung.act) (reg := Gen.reg) (dom := Gen.dom)
    (cod := Gen.cod) (R := relations) Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h)
    (f := F) (g := G) (uFoamImage_mem_cells hc') hhom

/-- The translation of the diagrams of categorified quantum `sl_m` into foams with sum of
labels `N`. -/
def uTranslation : PartialTranslation (k := ℤ) (KacMoody.act (slRoot m))
    (KacMoody.Gen.reg KacMoody.leftReg) (KacMoody.Gen.dom KacMoody.leftDom)
    (KacMoody.Gen.cod KacMoody.leftCod) (uRelations m) (Rung.act (m := m)) Gen.reg Gen.dom
    Gen.cod relations where
  obj := ofWeight N
  letter := Rung.single
  Good := IsGood N
  good_append := isGood_append N
  wordAct_map _ _ h := h.wordAct_eq
  one_mem a u h := mem_foamIdeal_of_none (Or.inl (not_not.1 h)) (one_mem_cells _ _)
  diag a := uFoamImage (ofWeight N a)
  diag_whisk a u v c hv := by
    simp only [uFoamImage, AlgHom.comp_apply, subst_whisk, foamImage_whisk]
    rw [hv.wordAct_eq]
  diag_mem h := uFoamImage_mem_cells h
  diag_ideal _ _ h := uFoamImage_mem_foamIdeal (isOver_ofWeight N _) h
  diag_deg {a b f g} hf hg {n c} hc h := uFoamImage_mem_deg N hc h _ _

/-- The pseudofunctor from `U_Q(sl_m)` to foams with sum of labels `N`. -/
def skewHowePre : Pseudofunctor (CategorifiedSl ℤ m) (Foam m) := (uTranslation N).toPseudofunctor

/-- It is additive on 2-morphisms. -/
theorem skewHowePre_map₂_add {a b : CategorifiedSl ℤ m} {M M' : a ⟶ b} (φ ψ : M ⟶ M') :
    (skewHowePre N).map₂ (φ + ψ) = (skewHowePre N).map₂ φ + (skewHowePre N).map₂ ψ :=
  (uTranslation N).toPseudofunctor_map₂_add φ ψ

end FoamCat.Sl2
