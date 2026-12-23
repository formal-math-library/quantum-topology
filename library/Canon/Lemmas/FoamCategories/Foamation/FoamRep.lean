/-
Matrices of foams given by families of combinations of foams.
-/
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.PresentedFunctor.PartialTranslation
import Canon.Lemmas.Bicategory.ShiftedFormalSums

/-!
# Representatives of matrices of foams

A 2-morphism of `nFoam` is a matrix of classes of combinations of foams. A family of combinations
with these classes is a representative; composites, horizontal composites and the structure
2-morphisms have the obvious ones.

* `FoamCat.FoamRep`: a representative of a matrix.
* `FoamCat.FoamRep.ext`: representatives that agree modulo relations give equal matrices.
* `FoamCat.FoamRep.comp`, `FoamCat.FoamRep.matCompMap`: composites.
* `FoamCat.webShuffleIso`: the invertible matrix of a bijection between equal summands.
-/

universe u

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat

open FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ} {a b c d : NFoam k n}

/-- A family of combinations of foams whose classes are the entries of a matrix. -/
def FoamRep {M N : a ⟶ b} (A : M ⟶ N) (ρ : M.ι → N.ι → FoamCell k) : Prop :=
  ∀ i j, ρ i j ∈ cellsBetween (M.X i).1 (N.X j).1 ∧ (A i j).1 = foam (M.X i).1 (N.X j).1 (ρ i j)

variable {M N N' : a ⟶ b} {A : M ⟶ N} {ρ ρ' : M.ι → N.ι → FoamCell k}

/-- Representatives that agree modulo relations give equal matrices. -/
theorem FoamRep.ext {A' : M ⟶ N} (h : FoamRep A ρ) (h' : FoamRep A' ρ')
    (e : ∀ i j, ρ i j - ρ' i j ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (eraseObject (label (underObj a))) (word (M.X i).1) (word (N.X j).1)) :
    A = A' :=
  Mat_.hom_ext _ _ fun i j => Subtype.ext <| ((h i j).2.trans
    ((foam_eq_foam_iff (h i j).1 (h' i j).1).2 (e i j))).trans (h' i j).2.symm

/-- Equal representatives give equal matrices. -/
theorem FoamRep.ext' {A' : M ⟶ N} (h : FoamRep A ρ) (h' : FoamRep A' ρ')
    (e : ∀ i j, ρ i j = ρ' i j) : A = A' :=
  h.ext h' fun i j => by rw [e i j, sub_self]; exact zero_mem _

/-- A representative of a composite is the product. -/
theorem FoamRep.comp {B : N ⟶ N'} {σ : N.ι → N'.ι → FoamCell k} (h : FoamRep A ρ)
    (h' : FoamRep B σ) : FoamRep (A ≫ B) fun i j => ∑ l, ρ i l * σ l j := fun i j => by
  classical
  have key : ∀ s : Finset N.ι, ∑ l ∈ s, ρ i l * σ l j ∈ cellsBetween (M.X i).1 (N'.X j).1 ∧
      ∑ l ∈ s, (A i l).1 ≫ (B l j).1 = foam (M.X i).1 (N'.X j).1 (∑ l ∈ s, ρ i l * σ l j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp [foam_zero]⟩
    | insert l s hl ih =>
      have hm := mul_mem_cells (h i l).1 (h' l j).1
      simp only [Finset.sum_insert hl]
      exact ⟨add_mem hm ih.1, by
        rw [ih.2, (h i l).2, (h' l j).2, foam_comp (h i l).1 (h' l j).1,
          ← foam_add (f := (M.X i).1) (g := (N'.X j).1) hm ih.1]⟩
  refine ⟨(key Finset.univ).1, ?_⟩
  rw [← (key Finset.univ).2]
  erw [Mat_.comp_apply, AddSubgroup.val_finsetSum]
  rfl

/-- The identity matrix is represented by ones on the diagonal. -/
theorem foamRep_id (M : a ⟶ b) : FoamRep (𝟙 M) (oneMat (A := FoamCell k) id) := fun i j => by
  classical
  rcases eq_or_ne i j with rfl | h
  · simp only [oneMat, id, if_pos]
    exact ⟨one_mem_cells _ _, by erw [Mat_.id_apply_self]; exact (foam_one _).symm⟩
  · simp only [oneMat, id, if_neg h]
    exact ⟨zero_mem _, by erw [Mat_.id_apply_of_ne _ _ _ h]; exact (foam_zero _ _).symm⟩

/-- No web of the sum leaves the labels on its way. -/
abbrev AllLead (M : a ⟶ b) : Prop :=
  ∀ i, wordAct (webAct n) (word (M.X i).1) (eraseObject (label (underObj a))) =
    eraseObject (label (underObj b))

/-- A composite of such sums is one. -/
theorem AllLead.comp {K : b ⟶ c} (hM : AllLead M) (hK : AllLead K) : AllLead (M ≫ K) := fun i =>
  wordAct_append_of_eq (hM i.1) (hK i.2)

/-- A representative of a horizontal composite, when no web of the first target leaves the
labels. -/
theorem FoamRep.matCompMap {K K' : b ⟶ c} {B : K ⟶ K'} {σ : K.ι → K'.ι → FoamCell k}
    (hN : AllLead N) (h : FoamRep A ρ) (h' : FoamRep B σ) :
    FoamRep (a := a) (b := c) (M := M ≫ K) (N := N ≫ K') (matCompMap A B) fun p q =>
      PresentedBicategory.whisk k (word (K.X p.2).1) [] (ρ p.1 q.1) *
        PresentedBicategory.whisk k [] (word (N.X q.1).1) (σ p.2 q.2) := fun p q => by
  obtain ⟨h₁, e₁⟩ := h p.1 q.1
  obtain ⟨h₂, e₂⟩ := h' p.2 q.2
  have hl : PresentedBicategory.whisk k (word (K.X p.2).1) [] (ρ p.1 q.1) ∈
      cellsBetween ((M.X p.1).1 ≫ (K.X p.2).1) ((N.X q.1).1 ≫ (K.X p.2).1) :=
    Hom₂.whisk_mem_cells_of_eq _ [] rfl (List.append_nil _) (List.append_nil _) h₁
  have hr : PresentedBicategory.whisk k [] (word (N.X q.1).1) (σ p.2 q.2) ∈
      cellsBetween ((N.X q.1).1 ≫ (K.X p.2).1) ((N.X q.1).1 ≫ (K'.X q.2).1) :=
    Hom₂.whisk_mem_cells_of_eq [] _ (hN q.1) rfl rfl h₂
  refine ⟨mul_mem_cells hl hr,
    (congrArg₂ (fun η θ => η ▷ (K.X p.2).1 ≫ (N.X q.1).1 ◁ θ) e₁ e₂).trans ?_⟩
  rw [foam_whiskerRight _ h₁, whiskerLeft_foam _ h₂]
  exact foam_comp hl hr

open scoped Classical in
/-- The matrix of zeros and ones of a map between summands with equal words and shifts. -/
def webShuffle {M N : a ⟶ b} (e : M.ι → N.ι)
    (h : ∀ i, word (M.X i).1 = word (N.X (e i)).1 ∧ (M.X i).2 = (N.X (e i)).2) : M ⟶ N :=
  fun i j =>
    if he : e i = j then
      ⟨foam (M.X i).1 (N.X j).1 1, Grading.mem_of_eq
        (sub_eq_zero.2 (he ▸ (h i).2)).symm (NFoamDiagrams.foam_mem_deg one_mem_homogeneousPart)⟩
    else 0

/-- A shuffle is represented by its zeros and ones. -/
theorem foamRep_webShuffle {M N : a ⟶ b} (e : M.ι → N.ι)
    (h : ∀ i, word (M.X i).1 = word (N.X (e i)).1 ∧ (M.X i).2 = (N.X (e i)).2) :
    FoamRep (webShuffle e h) (oneMat (A := FoamCell k) e) := fun i j => by
  classical
  rw [oneMat, webShuffle]
  by_cases he : e i = j
  · rw [if_pos he, dif_pos he]
    exact ⟨one_mem_cells_of_eq _ (he ▸ (h i).1), rfl⟩
  · rw [if_neg he, dif_neg he]
    exact ⟨zero_mem _, (foam_zero _ _).symm⟩

/-- The invertible matrix of a bijection between equal summands. -/
def webShuffleIso {M N : a ⟶ b} (e : M.ι ≃ N.ι)
    (h : ∀ i, word (M.X i).1 = word (N.X (e i)).1 ∧ (M.X i).2 = (N.X (e i)).2) : M ≅ N where
  hom := webShuffle e h
  inv := webShuffle e.symm fun j => by
    have := h (e.symm j)
    rw [e.apply_symm_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩
  hom_inv_id := ((foamRep_webShuffle _ _).comp (foamRep_webShuffle _ _)).ext' (foamRep_id M)
    fun i j => by
      rw [oneMat_mul]
      exact oneMat_congr (by simp)
  inv_hom_id := ((foamRep_webShuffle _ _).comp (foamRep_webShuffle _ _)).ext' (foamRep_id N)
    fun i j => by
      rw [oneMat_mul]
      exact oneMat_congr (by simp)

/-- An equality of webs is the empty foam. -/
theorem FoamTwoCategory.eqToHom_eq_foam {v : Bool} {x y : FoamTwoCategory k n v}
    {f g : x ⟶ y} (h : f = g) : eqToHom h = foam f g 1 := by
  subst h
  exact (foam_one f).symm

/-- An associator is represented by the ones of the reassociation. -/
theorem foamRep_associator {M : a ⟶ b} {N : b ⟶ c} (hM : AllLead M) (hN : AllLead N)
    (K : c ⟶ d) :
    FoamRep (α_ M N K).hom
      (oneMat (A := FoamCell k) fun x : (M.ι × N.ι) × K.ι => (x.1.1, x.1.2, x.2)) :=
  fun x y => by
    classical
    obtain ⟨h₁, e₁⟩ := (.matCompMap (hM.comp hN) (.matCompMap hM (foamRep_id M) (foamRep_id N))
      (foamRep_id K) : FoamRep _ _) x ((y.1, y.2.1), y.2.2)
    have e : ((α_ M N K).hom x y).1 =
        (Bicategory.matCompMap (Bicategory.matCompMap (𝟙 M) (𝟙 N)) (𝟙 K) x
          ((y.1, y.2.1), y.2.2)).1 ≫ (α_ (M.X y.1).1 (N.X y.2.1).1 (K.X y.2.2).1).hom := rfl
    have hw : word (((M.X y.1).1 ≫ (N.X y.2.1).1) ≫ (K.X y.2.2).1) =
        word ((M.X y.1).1 ≫ (N.X y.2.1).1 ≫ (K.X y.2.2).1) := by simp
    have h₂ : (1 : FoamCell k) ∈ cellsBetween (((M.X y.1).1 ≫ (N.X y.2.1).1) ≫ (K.X y.2.2).1)
        ((M.X y.1).1 ≫ (N.X y.2.1).1 ≫ (K.X y.2.2).1) := one_mem_cells_of_eq _ hw
    refine ⟨?_, e.trans ?_⟩
    rotate_left
    · rw [e₁, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToHom_eq_foam]
      refine (foam_comp h₁ h₂).trans ?_
      refine congrArg (foam _ _) ?_
      obtain ⟨⟨i, j⟩, l⟩ := x
      obtain ⟨i', j', l'⟩ := y
      by_cases h : i = i' ∧ j = j' ∧ l = l'
      · obtain ⟨rfl, rfl, rfl⟩ := h
        simp [oneMat]
      · have hne : ((i, j, l) : M.ι × N.ι × K.ι) ≠ (i', j', l') := by simpa using h
        simp only [oneMat, id, mul_one]
        erw [if_neg hne]
        split_ifs <;> simp_all
    · rcases Classical.em ((x.1.1, x.1.2, x.2) = y) with h | h
      · subst h
        simp only [oneMat, if_pos]
        exact one_mem_cells_of_eq _ (by erw [word_comp, word_comp, word_comp, word_comp]; simp)
      · simp only [oneMat, if_neg h]
        exact zero_mem _

/-- A left unitor is represented by the ones of the second projection. -/
theorem foamRep_leftUnitor (M : a ⟶ b) :
    FoamRep (λ_ M).hom (oneMat (A := FoamCell k) fun x : (𝟙 a : a ⟶ a).ι × M.ι => x.2) :=
  fun x y => by
    classical
    obtain ⟨u, i⟩ := x
    obtain ⟨h₁, e₁⟩ := foamRep_id M i y
    have e : ((λ_ M).hom (u, i) y).1 = (λ_ (M.X i).1).hom ≫ ((𝟙 M : M ⟶ M) i y).1 := rfl
    have h₂ : (1 : FoamCell k) ∈ cellsBetween (𝟙 (underObj a) ≫ (M.X i).1) (M.X i).1 :=
      one_mem_cells_of_eq _ (by simp)
    refine ⟨?_, e.trans ?_⟩
    rotate_left
    · rw [e₁, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToHom_eq_foam]
      refine (foam_comp h₂ h₁).trans ?_
      refine congrArg (foam _ _) ?_
      simp [oneMat]
    · rcases eq_or_ne i y with rfl | h
      · simp only [oneMat, if_pos]
        exact h₂
      · simp only [oneMat, if_neg h]
        exact zero_mem _

/-- A right unitor is represented by the ones of the first projection. -/
theorem foamRep_rightUnitor (M : a ⟶ b) :
    FoamRep (ρ_ M).hom (oneMat (A := FoamCell k) fun x : M.ι × (𝟙 b : b ⟶ b).ι => x.1) :=
  fun x y => by
    classical
    obtain ⟨i, u⟩ := x
    obtain ⟨h₁, e₁⟩ := foamRep_id M i y
    have e : ((ρ_ M).hom (i, u) y).1 = (ρ_ (M.X i).1).hom ≫ ((𝟙 M : M ⟶ M) i y).1 := rfl
    have h₂ : (1 : FoamCell k) ∈ cellsBetween ((M.X i).1 ≫ 𝟙 (underObj b)) (M.X i).1 :=
      one_mem_cells_of_eq _ (by simp)
    refine ⟨?_, e.trans ?_⟩
    rotate_left
    · rw [e₁, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_eq_foam]
      refine (foam_comp h₂ h₁).trans ?_
      refine congrArg (foam _ _) ?_
      simp [oneMat]
    · rcases eq_or_ne i y with rfl | h
      · simp only [oneMat, if_pos]
        exact h₂
      · simp only [oneMat, if_neg h]
        exact zero_mem _

end FoamCat
