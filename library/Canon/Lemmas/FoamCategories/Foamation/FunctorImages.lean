/-
The values on words and generators of the 2-functor of the foams of diagrams.
-/
import Canon.Lemmas.FoamCategories.Foamation.Functor
import Canon.Lemmas.FoamCategories.Foamation.Images

/-!
# The values of the 2-functor of the foams of diagrams

* `FoamCat.ladderIso`: the image of a word is the sum of its ladder.
* `FoamCat.RespectsRelations.respectsUnit`, `FoamCat.RespectsRelations.respectsComposition`: these
  isomorphisms respect identities and composition.
* `FoamCat.RespectsRelations.map₂_generator`: a generating diagram goes to its foam.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

attribute [local instance] glPresentedGrading

/-- A word leads between the objects of its ends exactly when all its weights are bounded. -/
theorem leadsTo_rungWord_iff {w : List (Letter (Fin (m - 1)))} {lam mu : Fin m → ℤ}
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    LeadsTo (foamObj k n lam) (foamObj k n mu) (rungWord n w lam) ↔ WordBounded n w lam := by
  rw [LeadsTo, eraseObject_foamObj, eraseObject_foamObj]
  constructor
  · intro h
    by_contra hb
    exact h.2 (h.1.symm.trans (wordAct_rungWord_of_not hb))
  · intro h
    refine ⟨(wordAct_rungWord_of_bounded h).trans (congrArg (weightLabels n) hw), ?_⟩
    have := h.target
    rw [hw] at this
    simp [this]

/-- The only summand of the sum of a web. -/
theorem webSum_spec {a b : NFoam k n} (w : List WebStep) (t : ℤ) :
    Subsingleton (webSum a b w t).ι ∧
      (∀ q, FoamTwoCategory.word ((webSum a b w t).X q).1 = w ∧ ((webSum a b w t).X q).2 = t) ∧
      (LeadsTo a b w → Nonempty (webSum a b w t).ι) := by
  by_cases h : LeadsTo a b w
  · rw [webSum_of_leadsTo t h]
    exact ⟨inferInstanceAs (Subsingleton PUnit), fun _ => ⟨rfl, rfl⟩, fun _ => ⟨PUnit.unit⟩⟩
  · rw [webSum_of_not_leadsTo t h]
    exact ⟨inferInstanceAs (Subsingleton PEmpty), fun q => q.elim, fun h' => absurd h' h⟩

/-- A web as a sum has at most one summand. -/
instance subsingleton_webSum {a b : NFoam k n} (w : List WebStep) (t : ℤ) :
    Subsingleton (webSum a b w t).ι :=
  (webSum_spec w t).1

/-- The web of a word does not leave the labels. -/
theorem allLead_webSum {a b : NFoam k n} (w : List WebStep) (t : ℤ) : AllLead (webSum a b w t) := by
  by_cases h : LeadsTo a b w
  · rw [webSum_of_leadsTo t h]
    exact fun _ => h.1
  · rw [webSum_of_not_leadsTo t h]
    exact fun q => q.elim

variable (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
  (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ)

/-- The image of a word has at most one summand. -/
instance subsingleton_sumFoam_glWord : Subsingleton (sumFoam n (glWord k w lam mu hw t)).ι :=
  ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit) x.1 y.1)⟩

variable {w lam mu hw t}

/-- The image of a word has a summand when all its weights are bounded. -/
theorem nonempty_sumFoam_glWord (h : WordBounded n w lam) :
    Nonempty (sumFoam n (glWord k w lam mu hw t)).ι :=
  ⟨⟨PUnit.unit, h⟩⟩

/-- The foam `1` between sums of equal webs with equal shifts is all ones. -/
theorem foamRep_foamMatrix_one {a b : NFoam k n} {F G : a ⟶ b}
    (h : ∀ p q, FoamTwoCategory.word (F.X p).1 = FoamTwoCategory.word (G.X q).1 ∧
      (F.X p).2 = (G.X q).2) :
    FoamRep (foamMatrix 1 F G) fun _ _ => (1 : FoamCell k) := fun p q =>
  ⟨one_mem_cells_of_eq _ (h p q).1,
    foamMatrix_apply p q ((sub_eq_zero.2 (h p q).2).symm ▸ one_mem_homogeneousPart)⟩

/-- A product through one summand of two matrices of ones. -/
theorem sum_one_mul_one {ι : Type*} [Fintype ι] [Subsingleton ι] (h : Nonempty ι) :
    ∑ _l : ι, (1 : FoamCell k) * 1 = 1 := by
  obtain ⟨l⟩ := h
  rw [Fintype.sum_subsingleton _ l, one_mul]

variable (n) in
/-- The image of a word is the sum of its ladder. -/
def ladderIso (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    sumFoam n (glWord k w lam mu hw t) ≅
      webSum (foamObj k n lam) (foamObj k n mu) (rungWord n w lam) t where
  hom := foamMatrix 1 (sumFoam n (glWord k w lam mu hw t))
    (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n w lam) t)
  inv := foamMatrix 1 (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n w lam) t)
    (sumFoam n (glWord k w lam mu hw t))
  hom_inv_id := by
    classical
    refine ((foamRep_foamMatrix_one (fun _ q => ?_)).comp
      (foamRep_foamMatrix_one (fun p _ => ?_))).ext' (foamRep_id _) fun i j => ?_
    · exact ⟨((webSum_spec _ _).2.1 q).1.symm, ((webSum_spec _ _).2.1 q).2.symm⟩
    · exact (webSum_spec _ _).2.1 p
    · rw [sum_one_mul_one ((webSum_spec _ _).2.2 ((leadsTo_rungWord_iff hw).2 i.2))]
      exact (if_pos (Subsingleton.elim i j)).symm
  inv_hom_id := by
    classical
    refine ((foamRep_foamMatrix_one (fun p _ => ?_)).comp
      (foamRep_foamMatrix_one (fun _ q => ?_))).ext' (foamRep_id _) fun i j => ?_
    · exact (webSum_spec _ _).2.1 p
    · exact ⟨((webSum_spec _ _).2.1 q).1.symm, ((webSum_spec _ _).2.1 q).2.symm⟩
    · rw [sum_one_mul_one (nonempty_sumFoam_glWord
        ((leadsTo_rungWord_iff hw).1 (leadsTo_of_index i)))]
      exact (if_pos (Subsingleton.elim i j)).symm

variable (w lam mu hw t)

/-- The matrices of the isomorphism are all ones. -/
theorem foamRep_ladderIso :
    FoamRep (ladderIso n w lam mu hw t : _ ≅ _).hom (fun _ _ => (1 : FoamCell k)) ∧
      FoamRep (ladderIso n w lam mu hw t : _ ≅ _).inv fun _ _ => (1 : FoamCell k) :=
  ⟨foamRep_foamMatrix_one fun _ q =>
      ⟨((webSum_spec _ _).2.1 q).1.symm, ((webSum_spec _ _).2.1 q).2.symm⟩,
    foamRep_foamMatrix_one fun p _ => (webSum_spec _ _).2.1 p⟩

variable {w lam mu hw t}

/-- A representative may be replaced by an equal one. -/
theorem FoamRep.congr {a b : NFoam k n} {M N : a ⟶ b} {A : M ⟶ N}
    {ρ ρ' : M.ι → N.ι → FoamCell k} (h : FoamRep A ρ) (e : ∀ i j, ρ i j = ρ' i j) :
    FoamRep A ρ' := fun i j => e i j ▸ h i j

/-- Constant representatives compose through one summand. -/
theorem FoamRep.comp_const {a b : NFoam k n} {M N N' : a ⟶ b} {A : M ⟶ N}
    {B : N ⟶ N'} {x y : FoamCell k} (hA : FoamRep A fun _ _ => x) (hB : FoamRep B fun _ _ => y)
    (hs : Subsingleton N.ι) (hne : M.ι → Nonempty N.ι) : FoamRep (A ≫ B) fun _ _ => x * y :=
  (hA.comp hB).congr fun i _ => by
    obtain ⟨l⟩ := hne i
    exact Fintype.sum_subsingleton _ l

/-- The diagram `1` between sums of equal words with equal shifts is all ones. -/
theorem rep_glMatrix_one {a b : FormalSums (Shifted (CategorifiedGl.Diagrams k m))} {F G : a ⟶ b}
    (h : ∀ p q, (F.X p).1.1 = (G.X q).1.1 ∧ (F.X p).2 = (G.X q).2) :
    Rep (glMatrix 1 F G) fun _ _ => (1 : GlCell k m) := fun p q => by
  have h₁ : (1 : GlCell k m) ∈ glCells k a.as.as.as (F.X p).1.1 (G.X q).1.1 :=
    one_mem_cells_of_eq _ (h p q).1
  have h₂ : (1 : GlCell k m) ∈ PreCell.homogeneousPart k (glDegree m) ((F.X p).2 - (G.X q).2) :=
    (sub_eq_zero.2 (h p q).2).symm ▸ one_mem_homogeneousPart
  exact ⟨h₁, (congrArg Subtype.val (dif_pos (glDiagram_spec h₁ h₂).2)).trans
    (glDiagram_spec h₁ h₂).1⟩

/-- The composite of two sums with at most one summand has at most one summand. -/
instance subsingleton_comp {a b c : NFoam k n} (F : a ⟶ b) (G : b ⟶ c) [Subsingleton F.ι]
    [Subsingleton G.ι] : Subsingleton (F ≫ G).ι :=
  inferInstanceAs (Subsingleton (F.ι × G.ι))

/-- Linear combinations of matrices of diagrams have the combined representatives. -/
theorem rep_smul_add {a b : CategorifiedGl k m} {F G : a ⟶ b} {η θ ψ : F ⟶ G}
    {ρ σ : F.ι → G.ι → GlCell k m} (r : k) (h : Rep η ρ) (h' : Rep θ σ)
    (e : ∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) :
    Rep ψ fun p q => r • ρ p q + σ p q := fun p q => by
  obtain ⟨h₁, e₁⟩ := h p q
  obtain ⟨h₂, e₂⟩ := h' p q
  refine ⟨add_mem (Submodule.smul_mem _ r h₁) h₂, ?_⟩
  rw [e p q, e₁, e₂]
  exact ((cell_add (Submodule.smul_mem _ r h₁) h₂).trans
    (congrArg (· + _) (cell_smul r h₁))).symm

variable (hR : RespectsRelations k n m)
include hR

/-- The maps on 2-morphisms are linear. -/
theorem RespectsRelations.map₂_linear {a b : CategorifiedGl k m} {F G : a ⟶ b} (r : k)
    (η θ ψ : F ⟶ G) (e : ∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) (p q) :
    (hR.toPseudofunctor.map₂ ψ p q).1 =
      r • (hR.toPseudofunctor.map₂ η p q).1 + (hR.toPseudofunctor.map₂ θ p q).1 := by
  obtain ⟨ρ, hρ⟩ := exists_rep η
  obtain ⟨σ, hσ⟩ := exists_rep θ
  obtain ⟨h₀, e₀⟩ := hR.foamRep_map₂ (rep_smul_add r hρ hσ e) p q
  obtain ⟨h₁, e₁⟩ := hR.foamRep_map₂ hρ p q
  obtain ⟨h₂, e₂⟩ := hR.foamRep_map₂ hσ p q
  refine e₀.trans (Eq.trans ?_
    (congrArg₂ (fun (x y : ((sumFoam n F).X p).1 ⟶ ((sumFoam n G).X q).1) => r • x + y) e₁ e₂).symm)
  simp only [map_add, map_smul]
  exact (FoamTwoCategory.foam_add (Submodule.smul_mem _ r h₁) h₂).trans
    (congrArg (· + _) (FoamTwoCategory.foam_smul r h₁))

/-- The middle matrix of a generating diagram between two words, moved to their ladders, has the
constant representative of its foam. -/
theorem RespectsRelations.foamRep_conj
    {x y : List (Letter (Fin (m - 1)))} {lam mu : Fin m → ℤ}
    (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu) (s t : ℤ)
    {A : glWord k x lam mu hx s ⟶ glWord k y lam mu hy t} {γ : GlCell k m} {r : FoamCell k}
    (hA : Rep A fun _ _ => γ)
    (hr : WordBounded n x lam → WordBounded n y lam → diagramFoam n k lam γ = r) (p q) :
    ((ladderIso n x lam mu hx s).inv ≫ hR.toPseudofunctor.map₂ A ≫
        (ladderIso n y lam mu hy t).hom) p q =
      (foamMatrix r (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n x lam) s)
        (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n y lam) t)) p q := by
  have hbx := (leadsTo_rungWord_iff hx).1 (leadsTo_of_index p)
  have hby := (leadsTo_rungWord_iff hy).1 (leadsTo_of_index q)
  have h := (foamRep_ladderIso x lam mu hx s).2.comp_const
    (((hR.foamRep_map₂ hA).congr fun _ _ => hr hbx hby).comp_const
      (foamRep_ladderIso y lam mu hy t).1 (subsingleton_sumFoam_glWord _ _ _ hy _)
      fun _ => nonempty_sumFoam_glWord hby)
    (subsingleton_sumFoam_glWord _ _ _ hx _) fun _ => nonempty_sumFoam_glWord hbx
  have e := (h p q).2
  simp only [one_mul, mul_one] at e
  refine Subtype.ext (e.trans ?_)
  classical
  rw [foamMatrix]
  have hdeg : FoamTwoCategory.foam
      ((webSum (foamObj k n lam) (foamObj k n mu) (rungWord n x lam) s).X p).1
      ((webSum (foamObj k n lam) (foamObj k n mu) (rungWord n y lam) t).X q).1 r ∈
      Grading.deg _ _ _ := e ▸ (((ladderIso n x lam mu hx s).inv ≫ hR.toPseudofunctor.map₂ A ≫
    (ladderIso n y lam mu hy t).hom) p q).2
  rw [dif_pos hdeg]

omit hR in
/-- A matrix of foams of another degree than the one required is zero. -/
theorem foamMatrix_eq_foamMatrix_zero {a b : NFoam k n} {F G : a ⟶ b} {r : FoamCell k} {d : ℤ}
    (p : F.ι) (q : G.ι) (hd : r ∈ PreCell.homogeneousPart k FoamGen.degree d)
    (hne : d ≠ (F.X p).2 - (G.X q).2) : foamMatrix r F G p q = foamMatrix 0 F G p q := by
  classical
  have h₀ : (foamMatrix (0 : FoamCell k) F G p q).1 = 0 :=
    (foamMatrix_apply p q (zero_mem _)).trans (FoamTwoCategory.foam_zero _ _)
  refine Subtype.ext (Eq.trans ?_ h₀.symm)
  rw [foamMatrix]
  split_ifs with hd'
  · change FoamTwoCategory.foam _ _ _ = 0
    by_cases hρ : r ∈ FoamTwoCategory.cellsBetween (F.X p).1 (G.X q).1
    swap; · exact FoamTwoCategory.foam_eq_zero_of_notMem hρ
    have key := sub_proj_mem_ideal_of_mem_deg hρ hd'
    rw [proj_of_mem hd, if_neg (Ne.symm hne), sub_zero] at key
    rw [← FoamTwoCategory.foam_zero, FoamTwoCategory.foam_eq_foam_iff hρ (zero_mem _), sub_zero]
    exact key
  · rfl

/-- A generating diagram between the ladders of its words goes to its foam. -/
theorem RespectsRelations.map₂_generator
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) (mu : Fin m → ℤ)
    (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ) :
    (ladderIso n (g.dom leftDom) (g.reg leftReg) mu hd s).inv ≫
        hR.toPseudofunctor.map₂ (glMatrix (FreeAlgebra.ι k ([], g, []))
          (glWord k _ _ mu hd s) (glWord k _ _ mu hc t)) ≫
        (ladderIso n (g.cod leftCod) (g.reg leftReg) mu hc t).hom =
      foamMatrix (generatorFoam k g)
        (webSum (foamObj k n (g.reg leftReg)) (foamObj k n mu)
          (rungWord n (g.dom leftDom) (g.reg leftReg)) s)
        (webSum (foamObj k n (g.reg leftReg)) (foamObj k n mu)
          (rungWord n (g.cod leftCod) (g.reg leftReg)) t) := by
  classical
  have hγ : (FreeAlgebra.ι k ([], g, []) : GlCell k m) ∈
      glCells k (g.reg leftReg) (g.dom leftDom) (g.cod leftCod) :=
    ι_mem_cells ⟨rfl, hd.trans hc.symm, by simp, (by simp : _ = _)⟩
  have hs := glDiagram_spec (f := glHom k _ _ mu hd) (g := glHom k _ _ mu hc) hγ
    (ι_mem_homogeneousPart (gdeg := glDegree m) _)
  refine funext fun p => funext fun q => ?_
  by_cases hdeg : glDiagram (glHom k _ _ mu hd) (glHom k _ _ mu hc)
      (FreeAlgebra.ι k ([], g, [])) ∈
      Grading.deg (glHom k _ _ mu hd) (glHom k _ _ mu hc) (s - t)
  · refine hR.foamRep_conj hd hc s t (γ := FreeAlgebra.ι k ([], g, []))
      (fun i j => ⟨hγ, (congrArg Subtype.val (dif_pos hdeg)).trans hs.1⟩) (fun hx hy => ?_) p q
    rw [diagramFoam_ι, if_pos ⟨by simpa using hx, by simpa using hy⟩]
    simp [rungWord]
  · refine (hR.foamRep_conj hd hc s t (γ := 0) (r := 0)
      (fun i j => ⟨zero_mem _, (congrArg Subtype.val (dif_neg hdeg)).trans (cell_zero _ _).symm⟩)
      (fun _ _ => map_zero _) p q).trans (foamMatrix_eq_foamMatrix_zero p q
        (isDeg_foamationImage g ((leadsTo_rungWord_iff hd).1 (leadsTo_of_index p))
          ((leadsTo_rungWord_iff hc).1 (leadsTo_of_index q))).mem fun he => hdeg ?_).symm
    rw [((webSum_spec _ _).2.1 p).2, ((webSum_spec _ _).2.1 q).2] at he
    exact he ▸ hs.2

/-- The functors between the categories of 1-morphisms are additive. -/
theorem RespectsRelations.additive (a b : CategorifiedGl k m) :
    (hR.toPseudofunctor.mapFunctor a b).Additive :=
  ⟨fun {_ _ η θ} => funext fun p => funext fun q => Subtype.ext
    ((hR.map₂_linear 1 η θ (η + θ) (fun _ _ => (congrArg (· + _) (one_smul k _)).symm) p q).trans
      (congrArg (· + _) (one_smul k _)))⟩

/-- The isomorphisms of the images of words with their ladders respect identities. -/
theorem RespectsRelations.respectsUnit :
    FurtherTheory.Foamation.RespectsUnit (Φ := hR.toPseudofunctor)
      fun w lam mu hw t => ladderIso n w lam mu hw t := by
  intro lam
  have h₁ := hR.foamRep_map₂ (rep_glMatrix_one (k := k)
    (F := glWord k [] lam lam rfl 0) (G := 𝟙 (glWeight k lam)) fun _ _ => ⟨rfl, rfl⟩)
  have h₂ : FoamRep (hR.toPseudofunctor.mapId (glWeight k lam)).hom
      fun _ _ => (1 : FoamCell k) :=
    (foamRep_counitFoam _).congr fun _ _ => if_pos (Subsingleton.elim (α := PUnit) _ _)
  refine (((foamRep_ladderIso [] lam lam rfl 0).2.comp_const
    ((h₁.congr fun _ _ => map_one _).comp_const h₂ (subsingleton_sumFoam_id _)
      fun p => ⟨⟨PUnit.unit, p.2⟩⟩)
    (subsingleton_sumFoam_glWord [] lam lam rfl 0) fun p => ?_).ext'
    (foamRep_foamMatrix_one fun p q => ?_) fun _ _ => by simp)
  · exact nonempty_sumFoam_glWord ((leadsTo_rungWord_iff rfl).1 (leadsTo_of_index p))
  · exact ⟨((webSum_spec _ _).2.1 p).1, ((webSum_spec _ _).2.1 p).2⟩

/-- The isomorphisms of the images of words with their ladders respect composition. -/
theorem RespectsRelations.respectsComposition :
    FurtherTheory.Foamation.RespectsComposition (Φ := hR.toPseudofunctor)
      fun w lam mu hw t => ladderIso n w lam mu hw t := by
  intro w v lam mu nu hw hv s t
  have hvw := wordAct_append_of_eq hw hv
  have h₁ := (hR.foamRep_map₂ (rep_glMatrix_one (k := k)
    (F := glWord k (v ++ w) lam nu hvw (s + t))
    (G := glWord k w lam mu hw s ≫ glWord k v mu nu hv t) fun _ _ => ⟨rfl, rfl⟩)).congr
      (ρ' := fun _ _ => (1 : FoamCell k)) fun _ _ => map_one _
  have hi : Subsingleton (sumFoam n (glWord k w lam mu hw s ≫ glWord k v mu nu hv t)).ι :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit × PUnit) x.1 y.1)⟩
  have h₂ : FoamRep
      (hR.toPseudofunctor.mapComp (glWord k w lam mu hw s) (glWord k v mu nu hv t)).hom
      fun _ _ => (1 : FoamCell k) :=
    (foamRep_sumFoamComp_hom _ _).congr fun p _ => if_pos (Subsingleton.elim _ _)
  have h₃ : FoamRep ((ladderIso n w lam mu hw s).hom ▷ sumFoam n (glWord k v mu nu hv t))
      fun _ _ => (1 : FoamCell k) :=
    ((foamRep_ladderIso w lam mu hw s).1.matCompMap (allLead_webSum _ _) (foamRep_id _)).congr
      fun p q => by simp [oneMat, Subsingleton.elim p.2 q.2]
  have h₄ : FoamRep (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n w lam) s ◁
      (ladderIso n v mu nu hv t).hom) fun _ _ => (1 : FoamCell k) :=
    ((foamRep_id _).matCompMap (allLead_webSum _ _) (foamRep_ladderIso v mu nu hv t).1).congr
      fun p q => by simp [oneMat, Subsingleton.elim p.1 q.1]
  have hw₁ : Subsingleton
      (sumFoam n (glWord k w lam mu hw s) ≫ sumFoam n (glWord k v mu nu hv t)).ι :=
    subsingleton_comp _ _
  have hw₂ : Subsingleton (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n w lam) s ≫
      sumFoam n (glWord k v mu nu hv t)).ι := subsingleton_comp _ _
  have h₃₄ := h₃.comp_const h₄ hw₂ fun p =>
    ⟨(((webSum_spec _ _).2.2 ((leadsTo_rungWord_iff hw).2 p.1.2)).some, p.2)⟩
  have h₂₄ := h₂.comp_const h₃₄ hw₁ fun p =>
    ⟨(⟨PUnit.unit, ((Translation.good_append _ _).1 p.2).1⟩,
      ⟨PUnit.unit, hw ▸ ((Translation.good_append _ _).1 p.2).2⟩)⟩
  have h₁₄ := h₁.comp_const h₂₄ hi fun p => ⟨⟨(PUnit.unit, PUnit.unit), p.2⟩⟩
  refine (((foamRep_ladderIso (v ++ w) lam nu hvw (s + t)).2.comp_const h₁₄
    (subsingleton_sumFoam_glWord _ _ _ hvw _) fun p => ?_).ext'
    (foamRep_foamMatrix_one fun p q => ?_) fun _ _ => by simp)
  · exact nonempty_sumFoam_glWord ((leadsTo_rungWord_iff hvw).1 (leadsTo_of_index p))
  · exact ⟨((webSum_spec _ _).2.1 p).1.trans ((rungWord_append_of_eq n hw).trans
        (congrArg₂ (· ++ ·) ((webSum_spec _ _).2.1 q.2).1 ((webSum_spec _ _).2.1 q.1).1).symm),
      ((webSum_spec _ _).2.1 p).2.trans
        (congrArg₂ (· + ·) ((webSum_spec _ _).2.1 q.1).2 ((webSum_spec _ _).2.1 q.2).2).symm⟩

end FoamCat
