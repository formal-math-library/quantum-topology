/-
Values on words and generating diagrams of 2-functors from categorified quantum sl_m to foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.WordImages
import Canon.Lemmas.FoamCategories.PresentedFunctor.ImageValues
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweFunctor
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Words and generators under translations of diagrams into foams

The pseudofunctor of a translation of diagrams into foams and its extension to the idempotents send
a word in `E_i` and `F_i` to the sum of its ladder, compatibly with composition, and each generating
diagram to its translation. Up to the signs of the ladders the foams of the foamation are the images
of the generating diagrams through Rouquier's 2-category.

* `FoamCat.Sl2.wordLadderIso`: the image of a word is the sum of its ladder.
* `FoamCat.Sl2.sumMap₂_eq_matrix`: every combination of diagrams of a 2-morphism gives its image.
* `FoamCat.Sl2.genSign_smul_uGenImage_sub_mem`: the images of the generators.
* `FoamCat.Sl2.FoamTranslation.areImages`: the values of the extension of a translation.
-/

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

section Matrices

/-- A sum of a ladder has at most one summand, of that ladder and shift. -/
theorem ladderSum_spec {a b : Foam m} (w : List (Rung m)) (t : ℤ) :
    Subsingleton (Foam.ladderSum a b w t).ι ∧
      (∀ q, ((Foam.ladderSum a b w t).X q).1.1 = w ∧ ((Foam.ladderSum a b w t).X q).2 = t ∧
        wordAct Rung.act w (Foam.labelsOf a) = Foam.labelsOf b ∧ Foam.labelsOf b ≠ none) ∧
      (wordAct Rung.act w (Foam.labelsOf a) = Foam.labelsOf b ∧ Foam.labelsOf b ≠ none →
        Nonempty (Foam.ladderSum a b w t).ι) := by
  by_cases h : wordAct Rung.act w (Foam.labelsOf a) = Foam.labelsOf b ∧ Foam.labelsOf b ≠ none
  · rw [Foam.ladderSum, dif_pos h]
    exact ⟨inferInstanceAs (Subsingleton PUnit), fun _ => ⟨rfl, rfl, h⟩, fun _ => ⟨PUnit.unit⟩⟩
  · rw [Foam.ladderSum, dif_neg h]
    exact ⟨inferInstanceAs (Subsingleton PEmpty), fun q => q.elim, fun h' => absurd h' h⟩

/-- A sum of a ladder has at most one summand. -/
instance subsingleton_ladderSum {a b : Foam m} (w : List (Rung m)) (t : ℤ) :
    Subsingleton (Foam.ladderSum a b w t).ι :=
  (ladderSum_spec w t).1

/-- The entries of a constant matrix of foams are the foam, where it has the degree. -/
theorem matrix_apply {a b : Foam m} {F G : a ⟶ b} {ρ : Cell m} {p : F.ι} {q : G.ι}
    (hc : ρ ∈ foamCells (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1)
    (hd : cell (F.X p).1 (G.X q).1 ρ hc ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)) :
    Foam.matrix ρ F G p q = ⟨_, hd⟩ := by
  have ef : FoamDiagrams.foam (F.X p).1 (G.X q).1 ρ = cell (F.X p).1 (G.X q).1 ρ hc := dif_pos hc
  have hd' : FoamDiagrams.foam (F.X p).1 (G.X q).1 ρ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) := ef.symm ▸ hd
  exact (dif_pos hd').trans (Subtype.ext ef)

/-- A representative of a constant matrix of foams: the foam, where it has the degree. -/
theorem rep_matrix {a b : Foam m} {F G : a ⟶ b} {ρ : Cell m}
    (h : ∀ p q, ∃ hc : ρ ∈ foamCells (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1,
      cell (F.X p).1 (G.X q).1 ρ hc ∈
        Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)) :
    Rep (Foam.matrix ρ F G) fun _ _ => ρ := fun p q =>
  ⟨(h p q).choose, congrArg Subtype.val (matrix_apply _ (h p q).choose_spec)⟩

/-- The unit foam between sums of equal ladders with equal shifts is all ones. -/
theorem rep_matrix_one {a b : Foam m} {F G : a ⟶ b}
    (h : ∀ p q, (F.X p).1.1 = (G.X q).1.1 ∧ (F.X p).2 = (G.X q).2) :
    Rep (Foam.matrix 1 F G) fun _ _ => (1 : Cell m) := rep_matrix fun p q =>
  ⟨one_mem_cells_of_eq _ (h p q).1,
    (sub_eq_zero.2 (h p q).2).symm ▸ Hom₂.mk_mem_degree _ one_mem_homogeneousPart⟩

/-- A representative of a constant matrix of diagrams: the diagram, where its class has the
degree. -/
theorem rep_slMatrix_of_mem {a b : FormalSums (Shifted (SlDiagrams ℤ m))} {F G : a ⟶ b}
    {γ : SlCell m}
    (h : ∀ p q, γ ∈ cells ℤ (KacMoody.act (slRoot m))
        (KacMoody.Gen.reg KacMoody.leftReg) (KacMoody.Gen.dom KacMoody.leftDom)
        (KacMoody.Gen.cod KacMoody.leftCod) a.as.as.as (F.X p).1.1 (G.X q).1.1 ∧
      SlDiagrams.diagram (F.X p).1 (G.X q).1 γ ∈
        Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)) :
    Rep (SlDiagrams.matrix γ F G) fun _ _ => γ := fun p q => by
  obtain ⟨hc, hd⟩ := h p q
  exact ⟨hc, (congrArg Subtype.val (dif_pos hd)).trans (KacMoody.Presented.cellOf_eq_cell hc)⟩

/-- A representative of a constant matrix of diagrams: the diagram, where it has the degree. -/
theorem rep_slMatrix {a b : FormalSums (Shifted (SlDiagrams ℤ m))} {F G : a ⟶ b} {γ : SlCell m}
    (h : ∀ p q, ∃ _ : γ ∈ cells ℤ (KacMoody.act (slRoot m))
        (KacMoody.Gen.reg KacMoody.leftReg) (KacMoody.Gen.dom KacMoody.leftDom)
        (KacMoody.Gen.cod KacMoody.leftCod) a.as.as.as (F.X p).1.1 (G.X q).1.1,
      γ ∈ PreCell.homogeneousPart ℤ (KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
        (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m)))
          ((F.X p).2 - (G.X q).2)) :
    Rep (SlDiagrams.matrix γ F G) fun _ _ => γ := rep_slMatrix_of_mem fun p q => by
  obtain ⟨hc, hd⟩ := h p q
  refine ⟨hc, ?_⟩
  rw [show SlDiagrams.diagram (F.X p).1 (G.X q).1 γ = cell (F.X p).1 (G.X q).1 γ hc from
    KacMoody.Presented.cellOf_eq_cell hc]
  exact Hom₂.mk_mem_degree hc hd

open KacMoody in
/-- The layer of one generator is a diagram between its two words. -/
theorem gen_mem_cells (g : KacMoody.Gen (Fin (m - 1)) (Fin (m - 1) → ℤ)
      (LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ)))
    (h : wordAct (KacMoody.act (slRoot m)) (g.dom leftDom) (g.reg leftReg) =
      wordAct (KacMoody.act (slRoot m)) (g.cod leftCod) (g.reg leftReg)) :
    (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ∈ cells ℤ (KacMoody.act (slRoot m))
      (KacMoody.Gen.reg leftReg) (KacMoody.Gen.dom leftDom) (KacMoody.Gen.cod leftCod)
      (g.reg leftReg) (g.dom leftDom) (g.cod leftCod) :=
  ι_mem_cells ⟨rfl, h, by simp, (by simp : _ = _)⟩

open KacMoody in
/-- The representative of a matrix of one diagram between two words. -/
theorem rep_slMatrix_word {x y : List (Letter (Fin (m - 1)))} {lam mu : Fin (m - 1) → ℤ}
    {hd : wordAct (KacMoody.act (slRoot m)) x lam = mu}
    {hc : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ} {γ : SlCell m}
    (hγ : γ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg leftReg)
      (KacMoody.Gen.dom leftDom) (KacMoody.Gen.cod leftCod) lam x y)
    (hdeg : γ ∈ PreCell.homogeneousPart ℤ (KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
      (leftDeg (QuantumGroup.glCartan m) (slCoroot m))) (s - t)) :
    Rep (SlDiagrams.matrix γ
      (Shifted.oneSum (Shifted.Hom.mk (homMk x hd) s) :
        FormalSums.of (SlDiagrams.weightObj m lam) ⟶ FormalSums.of (SlDiagrams.weightObj m mu))
      (Shifted.oneSum (Shifted.Hom.mk (homMk y hc) t))) fun _ _ => γ :=
  rep_slMatrix fun _ _ => ⟨hγ, hdeg⟩

/-- Constant representatives compose through one summand. -/
theorem rep_comp_const {a b : Foam m} {M N N' : a ⟶ b} {A : M ⟶ N} {B : N ⟶ N'} {x y : Cell m}
    (hA : Rep A fun _ _ => x) (hB : Rep B fun _ _ => y) (hs : Subsingleton N.ι)
    (hne : M.ι → N'.ι → Nonempty N.ι) : Rep (A ≫ B) fun _ _ => x * y := fun i j => by
  obtain ⟨l⟩ := hne i j
  obtain ⟨h, e⟩ := (hA.comp hB) i j
  exact ⟨mul_mem_cells (hA.mem_cells i l) (hB.mem_cells l j),
    e.trans (cell_congr (Fintype.sum_subsingleton _ l))⟩

/-- A bijection between sums of at most one summand is represented by ones. -/
theorem rep_shuffleIso_one {a b : Foam m} {M M' : a ⟶ b} (e : M.ι ≃ M'.ι)
    (h : ∀ i, (M.X i).1.1 = (M'.X (e i)).1.1 ∧ (M.X i).2 = (M'.X (e i)).2)
    [Subsingleton M.ι] [Subsingleton M'.ι] :
    Rep (PartialTranslation.shuffleIso e h).hom (fun _ _ => (1 : Cell m)) ∧
      Rep (PartialTranslation.shuffleIso e h).inv fun _ _ => (1 : Cell m) := by
  classical
  refine ⟨fun p q => ?_, fun q p => ?_⟩
  · obtain ⟨hm, he⟩ := PartialTranslation.rep_shuffle e h p q
    have e1 : oneMat (A := Cell m) e p q = 1 := if_pos (Subsingleton.elim _ _)
    exact ⟨e1 ▸ hm, he.trans (cell_congr e1)⟩
  · obtain ⟨hm, he⟩ := PartialTranslation.rep_shuffle (M := M') (N := M) e.symm
      (fun j => by
        have := h (e.symm j)
        rw [e.apply_symm_apply] at this
        exact ⟨this.1.symm, this.2.symm⟩) q p
    have e1 : oneMat (A := Cell m) e.symm q p = 1 := if_pos (Subsingleton.elim _ _)
    exact ⟨e1 ▸ hm, he.trans (cell_congr e1)⟩

/-- The horizontal composite of matrices of ones is one of ones. -/
theorem rep_one_matCompMap {a b c : Foam m} {M M' : a ⟶ b} {K K' : b ⟶ c} {A : M ⟶ M'}
    {B : K ⟶ K'} (hA : Rep A fun _ _ => (1 : Cell m)) (hB : Rep B fun _ _ => (1 : Cell m)) :
    Rep (a := a) (b := c) (M := M ≫ K) (N := M' ≫ K') (matCompMap A B)
      fun _ _ => (1 : Cell m) := fun p q => by
  obtain ⟨h, e⟩ := hA.matCompMap hB p q
  refine ⟨?_, e.trans (cell_congr ((congrArg₂ (· * ·) (map_one _) (map_one _)).trans (mul_one 1)))⟩
  exact (congrArg (· ∈ _) ((congrArg₂ (· * ·) (map_one _) (map_one _)).trans (mul_one 1))).mp h

/-- Ones between sums of at most one summand. -/
theorem rep_const_of_subsingleton {a b : Foam m} {M M' : a ⟶ b} {A : M ⟶ M'}
    {e : M.ι → M'.ι} (h : Rep A (oneMat (A := Cell m) e)) [Subsingleton M'.ι] :
    Rep A fun _ _ => (1 : Cell m) := fun p q => by
  classical
  obtain ⟨hm, he⟩ := h p q
  have e1 : oneMat (A := Cell m) e p q = 1 := if_pos (Subsingleton.elim _ _)
  exact ⟨e1 ▸ hm, he.trans (cell_congr e1)⟩

/-- A matrix whose constant representative differs from a foam by relations is the matrix of
that foam. -/
theorem rep_const_ext_matrix {a b : Foam m} {F G : a ⟶ b} {A : F ⟶ G} {r ρ : Cell m}
    (h : Rep A fun _ _ => r)
    (hr : ∀ p q, r - ρ ∈ foamIdeal (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1)
    (hc : ∀ p q, ρ ∈ foamCells (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1) :
    A = Foam.matrix ρ F G := by
  have h' := h.of_sub_mem (ρ' := fun _ _ => ρ) hr hc
  refine h'.ext (rep_matrix fun p q => ?_) fun _ _ => rfl
  obtain ⟨hm, e⟩ := h' p q
  exact ⟨hm, e ▸ (A p q).2⟩

end Matrices

section Words

variable (m) in
/-- The translations of the diagrams of categorified quantum `sl_m` into foams. -/
abbrev FoamTranslation : Type :=
  PartialTranslation (k := ℤ) (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
    (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) (uRelations m)
    (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod relations

/-- The words that are translated are those whose ladders do not reach the zero object. -/
def FoamTranslation.AvoidsZero (T : FoamTranslation m) : Prop :=
  ∀ lam w, T.Good lam w ↔ wordAct Rung.act (w.map T.letter) (T.obj lam) ≠ none

variable {T : FoamTranslation m} (hT : T.AvoidsZero)
  {w : List (KacMoody.Letter (Fin (m - 1)))} {lam mu : Fin (m - 1) → ℤ}

include hT in
/-- A word is translated exactly when its ladder leads between the labels of its ends. -/
theorem FoamTranslation.AvoidsZero.good_iff
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) :
    T.Good lam w ↔ wordAct Rung.act (w.map T.letter) (T.obj lam) = T.obj mu ∧ T.obj mu ≠ none :=
  ⟨fun h => ⟨hw ▸ T.wordAct_map lam w h, hw ▸ T.wordAct_map lam w h ▸ (hT lam w).1 h⟩,
    fun h => (hT lam w).2 fun e => h.2 (h.1.symm.trans e)⟩

variable (T w lam mu)

/-- The sum of one word before the idempotents. -/
abbrev wordSum (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ) :
    FormalSums.of (SlDiagrams.weightObj m lam) ⟶ FormalSums.of (SlDiagrams.weightObj m mu) :=
  Shifted.oneSum (Shifted.Hom.mk (homMk w hw) t)

variable (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ)

/-- The ladder of a word between the labels of its ends. -/
abbrev endLadder : Foam.obj m (T.obj lam) ⟶ Foam.obj m (T.obj mu) :=
  Foam.ladderSum _ _ (w.map T.letter) t

/-- The image of a word has at most one summand. -/
instance subsingleton_sumMap_wordSum : Subsingleton (T.sumMap (wordSum w lam mu hw t)).ι :=
  ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit) x.1 y.1)⟩

variable {T w lam mu hw t}

include hT in
/-- The image of a word has a summand exactly when the ladder has. -/
theorem nonempty_sumMap_wordSum (p : (endLadder T w lam mu t).ι) :
    Nonempty (T.sumMap (wordSum w lam mu hw t)).ι :=
  ⟨⟨PUnit.unit, (hT.good_iff hw).2 ((ladderSum_spec _ _).2.1 p).2.2⟩⟩

include hT in
/-- The ladder has a summand when the image of the word has. -/
theorem nonempty_endLadder (p : (T.sumMap (wordSum w lam mu hw t)).ι) :
    Nonempty (endLadder T w lam mu t).ι :=
  (ladderSum_spec _ _).2.2 ((hT.good_iff hw).1 p.2)

variable (w lam mu hw t)

open scoped Classical in
/-- The image of a word is the sum of its ladder. -/
def wordLadderIso : T.sumMap (wordSum w lam mu hw t) ≅ endLadder T w lam mu t :=
  PartialTranslation.shuffleIso
    { toFun := fun p => (nonempty_endLadder hT p).some
      invFun := fun p => (nonempty_sumMap_wordSum hT p).some
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    fun _ => ⟨((ladderSum_spec _ _).2.1 _).1.symm, ((ladderSum_spec _ _).2.1 _).2.1.symm⟩

/-- The matrices of the isomorphism are all ones. -/
theorem rep_wordLadderIso :
    Rep (wordLadderIso hT w lam mu hw t).hom (fun _ _ => (1 : Cell m)) ∧
      Rep (wordLadderIso hT w lam mu hw t).inv fun _ _ => (1 : Cell m) :=
  rep_shuffleIso_one _ _

end Words

section Values

variable (T : FoamTranslation m)

/-- The image of a matrix of diagrams is the matrix of the translations of its representatives. -/
theorem sumMap₂_eq_matrix {a b : FormalSums (Shifted (SlDiagrams ℤ m))} {F G : a ⟶ b} {φ : F ⟶ G}
    {ρ : F.ι → G.ι → SlCell m} (h : Rep φ ρ) :
    T.sumMap₂ φ = fun p q =>
      Foam.matrix (T.diag a.as.as.as (ρ p.1 q.1)) (T.sumMap F) (T.sumMap G) p q := by
  funext p q
  obtain ⟨hc, e⟩ := T.rep_sumMap₂ h p q
  exact (Subtype.ext e).trans (matrix_apply hc (e ▸ (T.sumMap₂ φ p q).2)).symm

/-- The ladder of the empty word and the identity, compared by the unit foam. -/
theorem matrix_one_eq (a : FormalSums (Shifted (SlDiagrams ℤ m))) :
    Foam.matrix 1 (T.sumMap (𝟙 a)) (𝟙 (T.sumObj a)) = (T.sumMapId a).hom ∧
      Foam.matrix 1 (𝟙 (T.sumObj a)) (T.sumMap (𝟙 a)) = (T.sumMapId a).inv := by
  have : Subsingleton (𝟙 (T.sumObj a) : T.sumObj a ⟶ T.sumObj a).ι :=
    inferInstanceAs (Subsingleton PUnit)
  exact ⟨(rep_matrix_one fun _ _ => ⟨rfl, rfl⟩).ext
      (rep_const_of_subsingleton (T.rep_counitShuffle a)) fun _ _ => rfl,
    (rep_matrix_one fun _ _ => ⟨rfl, rfl⟩).ext (T.rep_unitShuffle a) fun _ _ => rfl⟩

/-- The combination of a diagram with its unit representative goes to the unit. -/
theorem rep_sumMap₂_one {a b : FormalSums (Shifted (SlDiagrams ℤ m))} {F G : a ⟶ b}
    (h : ∀ p q, (F.X p).1.1 = (G.X q).1.1 ∧ (F.X p).2 = (G.X q).2) :
    Rep (T.sumMap₂ (SlDiagrams.matrix 1 F G)) fun _ _ => (1 : Cell m) :=
  fun i j => by
    obtain ⟨hm, e⟩ := T.rep_sumMap₂ (rep_slMatrix (F := F) (G := G) (γ := 1)
      fun p q => ⟨one_mem_cells_of_eq _ (h p q).1,
        (sub_eq_zero.2 (h p q).2).symm ▸ one_mem_homogeneousPart⟩) i j
    exact ⟨one_mem_cells_of_eq _ (congrArg (List.map T.letter) (h i.1 j.1).1),
      e.trans (cell_congr (map_one _))⟩

variable {T} (hT : T.AvoidsZero)

/-- **A word of the empty word goes to the identity.** -/
theorem wordLadderIso_unit (lam : Fin (m - 1) → ℤ) :
    (wordLadderIso hT [] lam lam rfl 0).inv ≫
        T.sumMap₂ (SlDiagrams.matrix 1 (wordSum [] lam lam rfl 0)
          (𝟙 (FormalSums.of (SlDiagrams.weightObj m lam)))) ≫
        (T.sumMapId (FormalSums.of (SlDiagrams.weightObj m lam))).hom =
      Foam.matrix 1 (endLadder T [] lam lam 0) (𝟙 (Foam.obj m (T.obj lam))) := by
  have h₁ := rep_sumMap₂_one T (F := wordSum [] lam lam rfl 0)
    (G := 𝟙 (FormalSums.of (SlDiagrams.weightObj m lam))) fun _ _ => ⟨rfl, rfl⟩
  have : Subsingleton (𝟙 (Foam.obj m (T.obj lam)) : _ ⟶ _).ι :=
    inferInstanceAs (Subsingleton PUnit)
  have h₂ := rep_const_of_subsingleton (T.rep_counitShuffle
    (FormalSums.of (SlDiagrams.weightObj m lam)))
  exact (rep_comp_const (rep_wordLadderIso hT [] lam lam rfl 0).2
    (rep_comp_const h₁ h₂ (T.subsingleton_sumMap_id _) fun p _ => ⟨⟨PUnit.unit, p.2⟩⟩)
    (subsingleton_sumMap_wordSum ..) fun p _ => nonempty_sumMap_wordSum hT p).ext
    (rep_matrix_one fun p q =>
      ⟨((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 p).2.1⟩)
    fun _ _ => by rw [one_mul, one_mul]

variable {w v : List (KacMoody.Letter (Fin (m - 1)))} {lam mu nu : Fin (m - 1) → ℤ}

-- The composites of sums are compared by unfolding their words.
set_option maxHeartbeats 1000000 in
/-- **The images of words are compatible with composition.** -/
theorem wordLadderIso_comp (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
    (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ) :
    (wordLadderIso hT (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
        T.sumMap₂ (SlDiagrams.matrix 1
          (wordSum (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
          (wordSum w lam mu hw s ≫ wordSum v mu nu hv t)) ≫
        (T.sumMapComp (wordSum w lam mu hw s) (wordSum v mu nu hv t)).hom ≫
          hcomp₂ (wordLadderIso hT w lam mu hw s).hom (wordLadderIso hT v mu nu hv t).hom =
      Foam.matrix 1 (endLadder T (v ++ w) lam nu (s + t))
        (endLadder T w lam mu s ≫ endLadder T v mu nu t) := by
  have h₁ := rep_sumMap₂_one T
    (F := wordSum (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
    (G := wordSum w lam mu hw s ≫ wordSum v mu nu hv t) fun _ _ => ⟨rfl, rfl⟩
  have i₂ : Subsingleton
      (T.sumMap (wordSum w lam mu hw s) ≫ T.sumMap (wordSum v mu nu hv t)).ι :=
    ⟨fun x y => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have i₃ : Subsingleton (endLadder T w lam mu s ≫ endLadder T v mu nu t).ι :=
    inferInstanceAs (Subsingleton (_ × _))
  have i₁ : Subsingleton (T.sumMap (wordSum w lam mu hw s ≫ wordSum v mu nu hv t)).ι :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit × PUnit) x.1 y.1)⟩
  have h₂ := rep_const_of_subsingleton
    (T.rep_sumMapComp_hom (wordSum w lam mu hw s) (wordSum v mu nu hv t))
  have hw₂ : Subsingleton (endLadder T w lam mu s ≫ T.sumMap (wordSum v mu nu hv t)).ι :=
    ⟨fun x y => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h₃ : Rep ((wordLadderIso hT w lam mu hw s).hom ▷ T.sumMap (wordSum v mu nu hv t))
      fun _ _ => (1 : Cell m) :=
    rep_one_matCompMap (rep_wordLadderIso hT w lam mu hw s).1
      (rep_const_of_subsingleton (rep_id _))
  have h₄ : Rep (endLadder T w lam mu s ◁ (wordLadderIso hT v mu nu hv t).hom)
      fun _ _ => (1 : Cell m) :=
    rep_one_matCompMap (rep_const_of_subsingleton (rep_id _)) (rep_wordLadderIso hT v mu nu hv t).1
  have h₃₄ : Rep (hcomp₂ (wordLadderIso hT w lam mu hw s).hom (wordLadderIso hT v mu nu hv t).hom)
      fun _ _ => (1 : Cell m) * 1 :=
    rep_comp_const h₃ h₄ hw₂ fun p _ => ⟨((nonempty_endLadder hT p.1).some, p.2)⟩
  exact (rep_comp_const
    (rep_wordLadderIso hT (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).2
    (rep_comp_const h₁
      (rep_comp_const h₂ h₃₄ i₂
        fun p _ => ⟨T.compEquiv _ _ p⟩) i₁
      fun p _ => ⟨⟨(PUnit.unit, PUnit.unit), p.2⟩⟩)
    (subsingleton_sumMap_wordSum ..) fun p _ => nonempty_sumMap_wordSum hT p).ext
    (rep_matrix_one fun p q =>
      ⟨((ladderSum_spec _ _).2.1 p).1.trans ((List.map_append ..).trans
        (congrArg₂ (· ++ ·) ((ladderSum_spec _ _).2.1 q.2).1
          ((ladderSum_spec _ _).2.1 q.1).1).symm),
       ((ladderSum_spec _ _).2.1 p).2.1.trans
        (congrArg₂ (· + ·) ((ladderSum_spec _ _).2.1 q.1).2.1
          ((ladderSum_spec _ _).2.1 q.2).2.1).symm⟩)
    fun _ _ => by rw [one_mul, one_mul, one_mul, one_mul]

variable (T) in
open KacMoody in
/-- The foams `φ` are the translations of the generating diagrams, modulo the relations. -/
structure FoamTranslation.HasGenerators (φ : UGen m → Cell m) : Prop where
  /-- They go between the ladders of the words. -/
  mem_cells : ∀ g, φ g ∈ foamCells (T.obj (g.reg leftReg)) ((g.dom leftDom).map T.letter)
    ((g.cod leftCod).map T.letter)
  /-- The translations differ from them by relations. -/
  sub_mem : ∀ g, T.diag (g.reg leftReg) (FreeAlgebra.ι ℤ ([], g, [])) - φ g ∈
    foamIdeal (T.obj (g.reg leftReg)) ((g.dom leftDom).map T.letter) ((g.cod leftCod).map T.letter)

/-- **A diagram between two words goes to its translation.** -/
theorem rep_wordLadderIso_diagram {x y : List (KacMoody.Letter (Fin (m - 1)))} {γ : SlCell m}
    {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
    {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ}
    {φ : wordSum x lam mu hx s ⟶ wordSum y lam mu hy t} (h : Rep φ fun _ _ => γ) :
    Rep ((wordLadderIso hT x lam mu hx s).inv ≫ T.sumMap₂ φ ≫
      (wordLadderIso hT y lam mu hy t).hom) fun _ _ => T.diag lam γ := by
  have hM : Rep (T.sumMap₂ φ) fun _ _ => T.diag lam γ := T.rep_sumMap₂ h
  have h₁ := rep_comp_const hM (rep_wordLadderIso hT _ _ mu hy t).1
    (subsingleton_sumMap_wordSum ..) fun _ q => nonempty_sumMap_wordSum hT q
  have h₂ := rep_comp_const (rep_wordLadderIso hT _ _ mu hx s).2 h₁
    (subsingleton_sumMap_wordSum ..) fun p _ => nonempty_sumMap_wordSum hT p
  have hval : (1 : Cell m) * (T.diag lam γ * 1) = T.diag lam γ := (one_mul _).trans (mul_one _)
  rwa [hval] at h₂

open KacMoody in
/-- **A generating diagram goes to its foam.** -/
theorem wordLadderIso_generator {φ : UGen m → Cell m} (hφ : T.HasGenerators φ) (g : UGen m)
    (mu : Fin (m - 1) → ℤ)
    (hd : wordAct (KacMoody.act (slRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (KacMoody.act (slRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ)
    (hst : s - t = g.deg (QuantumGroup.glCartan m) (slCoroot m)
      (leftDeg (QuantumGroup.glCartan m) (slCoroot m))) :
    (wordLadderIso hT (g.dom leftDom) (g.reg leftReg) mu hd s).inv ≫
        T.sumMap₂ (SlDiagrams.matrix (FreeAlgebra.ι ℤ ([], g, []))
          (wordSum _ _ mu hd s) (wordSum _ _ mu hc t)) ≫
        (wordLadderIso hT (g.cod leftCod) (g.reg leftReg) mu hc t).hom =
      Foam.matrix (φ g) (endLadder T (g.dom leftDom) (g.reg leftReg) mu s)
        (endLadder T (g.cod leftCod) (g.reg leftReg) mu t) :=
  rep_const_ext_matrix (rep_wordLadderIso_diagram hT (rep_slMatrix_word
      (gen_mem_cells g (hd.trans hc.symm))
      (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) hst.symm)))
    (fun p q => by
      rw [((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 q).1]
      exact hφ.sub_mem g) fun p q => by
      rw [((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 q).1]
      exact hφ.mem_cells g

end Values

section Signs

open KacMoody FurtherTheory

/-- The foam of a generating diagram goes between the ladders of its words. -/
theorem sourceFoam_mem_cells (front : Bool) (g : UGen m) (y : Option (Labels m)) :
    sourceFoam front g y ∈
      foamCells y (ladderOf front (g.dom leftDom)) (ladderOf front (g.cod leftCod)) := by
  refine Submodule.smul_mem _ _ ?_
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact foamCell_mem_cells [] (.rungDot (1, nodeFrom front i)) []
  · refine Submodule.smul_mem _ _ ?_
    unfold pass
    split_ifs with h
    · obtain rfl : i = j := by
        cases front
        exacts [congrArg Prod.snd h, Fin.rev_injective (congrArg Prod.snd h)]
      exact mergeSplit_mem_cells [] (1, nodeFrom front i) []
    · exact foamCell_mem_cells [] (.exchange (1, nodeFrom front i) (1, nodeFrom front j)) []
  · exact Submodule.smul_mem _ _ (foamCell_mem_cells [] (.create (-1, nodeFrom front i)) [])
  · exact Submodule.smul_mem _ _ (foamCell_mem_cells [] (.annihilate (1, nodeFrom front i)) [])
  · exact foamCell_mem_cells [] (.create (1, nodeFrom front i)) []
  · exact foamCell_mem_cells [] (.annihilate (-1, nodeFrom front i)) []

variable (N : ℕ)

/-- The sign of `F_i` is that of the label of the right one of its uprights. -/
def letterSign (l : Letter (Fin (m - 1))) (lam : Fin (m - 1) → ℤ) : ℤˣ :=
  if l.1 = 1 then 1 else
    (-1) ^ (ofWeight N lam).elim 0 fun ℓ => (ℓ (Step.right ((1, l.2) : Step m)) : ℕ)

variable {N} in
/-- Over labels the right upright of a pair `F_i E_i` loses one. -/
theorem letterSign_act {i : Fin (m - 1)} {lam : Fin (m - 1) → ℤ} {ℓ : Labels m}
    (hℓ : ofWeight N lam = some ℓ)
    (h : wordAct Rung.act (singles [(-1, i), (1, i)]) (some ℓ) ≠ none) :
    letterSign N (-1, i) (KacMoody.act (slRoot m) (1, i) lam) =
      (-1) ^ ((ℓ (Step.right ((1, i) : Step m)) : ℕ) + 1) := by
  have h' : (Rung.single ((1, i) : Step m)).act (some ℓ) ≠ none := fun e => h (congrArg _ e)
  obtain ⟨ℓ', hℓ'⟩ := Option.ne_none_iff_exists'.1 h'
  have hw := ofWeight_eq_some_iff.2 ((ofWeight_eq_some_iff.1 hℓ).single (l := (1, i)) hℓ')
  have hr : (ℓ (Step.right ((1, i) : Step m)) : ℕ) = ℓ' (Step.right ((1, i) : Step m)) + 1 := by
    have hne := Step.source_ne_target ((1, i) : Step m)
    simp only [Rung.act] at hℓ'
    split_ifs at hℓ' with hl
    obtain rfl := Option.some.inj hℓ'
    have hs : Step.source ((1, i) : Step m) = Step.right ((1, i) : Step m) := if_pos rfl
    simp only [Rung.step, Rung.label, hs] at hl hne ⊢
    rw [Function.update_of_ne hne, Function.update_self]
    dsimp only
    omega
  rw [letterSign, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), hw, hr]
  simp [pow_add]

/-- **The foam of a generating diagram is its image through Rouquier's 2-category**, up to its
sign and relations. -/
theorem genSign_smul_uGenImage_sub_mem (g : UGen m) :
    (genSign (letterSign N) g : ℤ) • uGenImage g (ofWeight N (g.reg leftReg)) -
        sourceFoam false g (ofWeight N (g.reg leftReg)) ∈
      foamIdeal (ofWeight N (g.reg leftReg)) (singles (g.dom leftDom))
        (singles (g.cod leftCod)) := by
  have hcells := sub_mem (Submodule.smul_mem _ (genSign (letterSign N) g : ℤ)
    (uGenImage_mem_cells g)) (sourceFoam_mem_cells false g (ofWeight N (g.reg leftReg)))
  by_cases hd : wordAct Rung.act (singles (g.dom leftDom)) (ofWeight N (g.reg leftReg)) = none
  · exact mem_foamIdeal_of_none (.inl hd) hcells
  by_cases hc : wordAct Rung.act (singles (g.cod leftCod)) (ofWeight N (g.reg leftReg)) = none
  · exact mem_foamIdeal_of_none (.inr hc) hcells
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 fun e => hd ((congrArg _ e).trans (wordAct_none _))
  rw [hℓ] at hd hc ⊢
  have key (r : ℤ) (c : Cell m)
      (h : uGenImage g (some ℓ) - r • c ∈
        foamIdeal (some ℓ) (singles (g.dom leftDom)) (singles (g.cod leftCod)))
      (e : sourceFoam false g (some ℓ) = ((genSign (letterSign N) g : ℤ) * r) • c) :
      (genSign (letterSign N) g : ℤ) • uGenImage g (some ℓ) - sourceFoam false g (some ℓ) ∈
        foamIdeal (some ℓ) (singles (g.dom leftDom)) (singles (g.cod leftCod)) := by
    rw [e, mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ h
  have hy := isOver_ofWeight N (g.reg leftReg)
  rw [hℓ] at hy
  have hpow (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (h : ofWeight N lam = some ℓ) :
      (((-1 : ℤˣ) ^ (lam i + 1) : ℤˣ) : ℤ) = (-1) ^ ((ℓ (Step.right ((1, i) : Step m)) : ℕ) +
        (ℓ (Step.left ((1, i) : Step m)) : ℕ) + 1) := by
    have e : (-1 : ℤˣ) ^ (lam i + 1) = (-1) ^ ((ℓ (Step.right ((1, i) : Step m)) +
        ℓ (Step.left ((1, i) : Step m)) + 1 : ℕ) : ℤ) := by
      refine (Int.negOnePow_eq_iff _ _).2 ⟨-(ℓ (Step.right ((1, i) : Step m)) : ℕ), ?_⟩
      rw [← (ofWeight_eq_some_iff.1 h).2 i, Step.gap]
      push_cast
      ring
    rw [e, zpow_natCast]
    simp
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · refine key (-1) (foamCell (some ℓ) [] (.rungDot (1, i)) []) ?_ ?_
    · show foamImage _ (gen ℤ (slRoot m) lam [] (Gen.dot i) []) - _ ∈ _
      rw [foamImage_dot]
      simp
    · simp [sourceFoam, sourceSign, drawnFoam, nodeFrom, genSign, KacMoody.Gen.dom,
        KacMoody.Gen.cod, wordSign, letterSign]
  · refine key 1 (pass (some ℓ) [] (1, i) (1, j) []) ?_ ?_
    · show foamImage _ (gen ℤ (slRoot m) lam [] (Gen.cross i j) []) - _ ∈ _
      rw [foamImage_cross]
      simp
    · simp [sourceFoam, sourceSign, drawnFoam, nodeFrom, genSign, KacMoody.Gen.dom,
        KacMoody.Gen.cod, wordSign, letterSign]
      split_ifs <;> simp
  · refine key 1 (foamCell (some ℓ) [] (.create (-1, i)) []) ?_ ?_
    · show foamImage _ (gen ℤ (slRoot m) lam [] (Gen.unit i) []) - _ ∈ _
      rw [foamImage_unit]
      simp
    · have e : genSign (letterSign N) (Sum.inr (Sum.inr (Sum.inl (i, lam)))) =
          (-1) ^ ((ℓ (Step.right ((1, i) : Step m)) : ℕ) + 1) := by
        rw [← letterSign_act hℓ hc]
        simp [genSign, KacMoody.Gen.dom, KacMoody.Gen.cod, wordSign, letterSign, KacMoody.Gen.reg]
      rw [e]
      simp [sourceFoam, sourceSign, drawnFoam, nodeFrom]
  · refine key 1 (foamCell (some ℓ) [] (.annihilate (1, i)) []) ?_ ?_
    · show foamImage _ (gen ℤ (slRoot m) lam [] (Gen.counit i) []) - _ ∈ _
      rw [foamImage_counit]
      simp
    · have e : genSign (letterSign N) (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) =
          (-1) ^ (ℓ (Step.right ((1, i) : Step m)) : ℕ) := by
        have hℓ' : ofWeight N lam = some ℓ := hℓ
        simp [genSign, KacMoody.Gen.dom, KacMoody.Gen.cod, wordSign, letterSign, KacMoody.Gen.reg,
          hℓ']
      rw [e]
      simp [sourceFoam, sourceSign, drawnFoam, nodeFrom]
  · refine key _ (foamCell (some ℓ) [] (.create (1, i)) []) (uGenImage_lunit_sub_mem i hy) ?_
    have e : genSign (letterSign N) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))))) =
        (-1) ^ (ℓ (Step.right ((1, i) : Step m)) : ℕ) := by
      have hℓ' : ofWeight N lam = some ℓ := hℓ
      simp [genSign, KacMoody.Gen.dom, KacMoody.Gen.cod, leftDom, leftCod, leftReg, wordSign,
        letterSign, KacMoody.Gen.reg, hℓ']
    have hS : sourceFoam false (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))))) (some ℓ) =
        (((-1) ^ (lam i + 1) * slBubble ℤ m lam i : ℤˣ) : ℤ) •
          foamCell (some ℓ) [] (.create (1, i)) [] := by
      simp [sourceFoam, sourceSign, drawnFoam, nodeFrom]
    rw [hS, e, Units.val_mul, hpow i lam hℓ]
    refine congrArg (· • _) ?_
    simp
    ring
  · refine key _ (foamCell (some ℓ) [] (.annihilate (-1, i)) []) (uGenImage_lcounit_sub_mem i hy) ?_
    have e : genSign (letterSign N) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam)))))) =
        (-1) ^ ((ℓ (Step.right ((1, i) : Step m)) : ℕ) + 1) := by
      rw [← letterSign_act hℓ hd]
      simp [genSign, KacMoody.Gen.dom, KacMoody.Gen.cod, leftDom, leftCod, leftReg, wordSign,
        letterSign, KacMoody.Gen.reg]
    have hS : sourceFoam false (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam)))))) (some ℓ) =
        (((-1) ^ (lam i + 1) * slBubble ℤ m lam i : ℤˣ) : ℤ) •
          foamCell (some ℓ) [] (.annihilate (-1, i)) [] := by
      simp [sourceFoam, sourceSign, drawnFoam, nodeFrom]
    rw [hS, e, Units.val_mul, hpow i lam hℓ]
    refine congrArg (· • _) ?_
    simp
    ring

end Signs

section Lift

variable {T : FoamTranslation m}
  (S : ∀ {a b : UdotSl ℤ m} (P : a ⟶ b), IdempotentImage T.toPseudofunctor P.p)

/-- The image in the extension of a word is the sum of its ladder. -/
def liftWordIso (hT : T.AvoidsZero) (w : List (KacMoody.Letter (Fin (m - 1))))
    (lam mu : Fin (m - 1) → ℤ) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ) :
    (imageLift T.toPseudofunctor S).map (UdotSl.word w lam mu hw t) ≅ endLadder T w lam mu t :=
  (S (UdotSl.word w lam mu hw t)).isoMap (T.toPseudofunctor.map₂_id _) ≪≫
    wordLadderIso hT w lam mu hw t

/-- A diagram between two 1-morphisms with identities as idempotents is its matrix. -/
theorem diagram_f {a b : UdotSl ℤ m} (γ : SlCell m) {F G : a ⟶ b} (hF : F.p = 𝟙 F.X)
    (hG : G.p = 𝟙 G.X) : (UdotSl.diagram γ F G).f = SlDiagrams.matrix γ F.X G.X := by
  change F.p ≫ SlDiagrams.matrix γ F.X G.X ≫ G.p = _
  rw [hF, hG]
  erw [Category.id_comp, Category.comp_id]

/-- **A pseudofunctor extended to idempotents between images of identities.** -/
theorem isoMap_conj {B D : Type*} [Bicategory B] [Bicategory D] {F : Pseudofunctor B D} {a b : B}
    {f g : a ⟶ b} {p : f ⟶ f} {q : g ⟶ g} (S : IdempotentImage F p) (T : IdempotentImage F q)
    (hp : F.map₂ p = 𝟙 (F.map f)) (hq : F.map₂ q = 𝟙 (F.map g)) {Z Z' : F.obj a ⟶ F.obj b}
    (L : F.map f ≅ Z) (L' : F.map g ≅ Z') (φ : f ⟶ g) :
    (S.isoMap hp ≪≫ L).inv ≫ S.mapHom T φ ≫ (T.isoMap hq ≪≫ L').hom =
      L.inv ≫ F.map₂ φ ≫ L'.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc,
    reassoc_of% IdempotentImage.mapHom_comp_isoMap S T φ hp hq, Iso.inv_hom_id_assoc]

/-- The same into the image of an identity 1-morphism. -/
theorem isoMap_unit {B D : Type*} [Bicategory B] [Bicategory D] {F : Pseudofunctor B D} {a : B}
    {f : a ⟶ a} {p : f ⟶ f} (S : IdempotentImage F p) (E : IdempotentImage F (𝟙 (𝟙 a)))
    (hp : F.map₂ p = 𝟙 (F.map f)) {Z : F.obj a ⟶ F.obj a} (L : F.map f ≅ Z) (φ : f ⟶ 𝟙 a) :
    (S.isoMap hp ≪≫ L).inv ≫ S.mapHom E φ ≫ E.unitIso.hom =
      L.inv ≫ F.map₂ φ ≫ (F.mapId a).hom := by
  simp [IdempotentImage.mapHom, IdempotentImage.unitIso, IdempotentImage.isoMap,
    reassoc_of% E.proj_incl, reassoc_of% S.proj_incl, hp]

/-- The same into the image of a composite. -/
theorem isoMap_comp {B D : Type*} [Bicategory B] [Bicategory D] {F : Pseudofunctor B D}
    {a b c : B} {e : a ⟶ c} {f : a ⟶ b} {g : b ⟶ c} {r : e ⟶ e} {p : f ⟶ f} {q : g ⟶ g}
    (R : IdempotentImage F r) (S : IdempotentImage F p) (T : IdempotentImage F q)
    (U : IdempotentImage F (hcomp₂ p q)) (hr : F.map₂ r = 𝟙 (F.map e))
    (hp : F.map₂ p = 𝟙 (F.map f)) (hq : F.map₂ q = 𝟙 (F.map g))
    {Z : F.obj a ⟶ F.obj c} {X : F.obj a ⟶ F.obj b} {Y : F.obj b ⟶ F.obj c}
    (L : F.map e ≅ Z) (Lf : F.map f ≅ X) (Lg : F.map g ≅ Y) (φ : e ⟶ f ≫ g) :
    (R.isoMap hr ≪≫ L).inv ≫ R.mapHom U φ ≫ (IdempotentImage.compIso S T U).hom ≫
        (S.isoMap hp ≪≫ Lf).hom ▷ T.obj ≫ X ◁ (T.isoMap hq ≪≫ Lg).hom =
      L.inv ≫ F.map₂ φ ≫ (F.mapComp f g).hom ≫ hcomp₂ Lf.hom Lg.hom := by
  have hU : F.map₂ (hcomp₂ p q) = 𝟙 (F.map (f ≫ g)) := by
    rw [map₂_hcomp₂, hp, hq, hcomp₂_id, Category.id_comp, Iso.hom_inv_id]
  show _ ≫ _ ≫ _ ≫ hcomp₂ (S.isoMap hp ≪≫ Lf).hom (T.isoMap hq ≪≫ Lg).hom = _
  simp only [IdempotentImage.mapHom, IdempotentImage.compIso, IdempotentImage.isoMap,
    Iso.trans_inv, Iso.trans_hom, Category.assoc, hcomp₂_comp_hcomp₂,
    reassoc_of% S.proj_incl, reassoc_of% T.proj_incl, reassoc_of% R.proj_incl,
    reassoc_of% U.proj_incl, hp, hq, hr, hU, Category.id_comp]

-- The values are compared by unfolding the extension.
set_option maxHeartbeats 1000000 in
/-- **The extension has the values of the translation on words and generators.** -/
theorem FoamTranslation.areImages (hT : T.AvoidsZero) {φ : UGen m → Cell m}
    (hφ : T.HasGenerators φ) : FurtherTheory.AreImages (imageLift T.toPseudofunctor S)
      (fun w => w.map T.letter) φ (liftWordIso S hT) := by
  refine ⟨fun lam => ?_, ?_, ?_⟩
  · refine (isoMap_unit (S (UdotSl.word [] lam lam rfl 0)) (S (𝟙 (UdotSl.obj m lam)))
      (T.toPseudofunctor.map₂_id _) (wordLadderIso hT [] lam lam rfl 0) _).trans ?_
    rw [diagram_f _ rfl rfl]
    exact wordLadderIso_unit hT lam
  · intro w v lam mu nu hw hv s t
    refine (isoMap_comp (S (UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)))
      (S (UdotSl.word w lam mu hw s)) (S (UdotSl.word v mu nu hv t))
      (S (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t))
      (T.toPseudofunctor.map₂_id _) (T.toPseudofunctor.map₂_id _) (T.toPseudofunctor.map₂_id _)
      (wordLadderIso hT (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
      (wordLadderIso hT w lam mu hw s) (wordLadderIso hT v mu nu hv t) _).trans ?_
    rw [diagram_f _ rfl (hcomp₂_id _ _)]
    exact wordLadderIso_comp hT hw hv s t
  · intro g mu hd hc s t hst
    refine (isoMap_conj (S (UdotSl.word _ _ mu hd s)) (S (UdotSl.word _ _ mu hc t))
      (T.toPseudofunctor.map₂_id _) (T.toPseudofunctor.map₂_id _)
      (wordLadderIso hT _ _ mu hd s) (wordLadderIso hT _ _ mu hc t) _).trans ?_
    rw [diagram_f _ rfl rfl]
    exact wordLadderIso_generator hT hφ g mu hd hc s t hst

/-- The extension has values on words and generators. -/
theorem FoamTranslation.hasImages (hT : T.AvoidsZero) {φ : UGen m → Cell m}
    (hφ : T.HasGenerators φ) : FurtherTheory.HasImages (imageLift T.toPseudofunctor S)
      (fun w => w.map T.letter) φ :=
  ⟨_, areImages S hT hφ⟩

end Lift

end FoamCat.Sl2
