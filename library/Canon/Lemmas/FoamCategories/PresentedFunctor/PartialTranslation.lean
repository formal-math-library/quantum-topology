/-
Pseudofunctors from partial translations of presentations.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.Representatives
import Mathlib.Logic.Equiv.Prod

/-!
# Partial translations

A partial translation of a first presented 2-category into a second one sends objects and
letters to objects and letters and diagrams to combinations of diagrams. Only the good words are
translated; the others stand for zero 1-morphisms, and the translation of such a word, where
there is one, has a vanishing identity. If the translation keeps the relations and the degrees,
it gives a pseudofunctor between the 2-categories of formal sums of shifted 1-morphisms: a sum
goes to the sum of the translations of its good summands.

* `FoamCat.PartialTranslation`: the data.
* `FoamCat.PartialTranslation.toPseudofunctor`: the pseudofunctor.
* `FoamCat.PartialTranslation.toPseudofunctor_map₂_add`: it is additive.
-/

universe u₁ u₂ u₃ v₁ v₂ v₃ u₄

noncomputable section

open CategoryTheory Bicategory PresentedBicategory

namespace FoamCat

section OneMat

variable {ι κ μ A : Type*} [Semiring A]

/-- The zeros and ones of two maps compose. -/
theorem oneMat_mul [Fintype κ] (e : ι → κ) (e' : κ → μ) (i : ι) (l : μ) :
    ∑ j, oneMat (A := A) e i j * oneMat e' j l = oneMat (fun i => e' (e i)) i l := by
  rw [sum_oneMat_mul]
  rfl

/-- An algebra map fixes zeros and ones. -/
theorem map_oneMat {B : Type*} [Semiring B] {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (e : ι → κ) (i : ι) (j : κ) : φ (oneMat e i j) = oneMat e i j := by
  simp [oneMat, apply_ite φ]

/-- The zeros and ones of a pair of maps. -/
theorem oneMat_mul_oneMat {ι' κ' : Type*} (e : ι → κ) (e' : ι' → κ') (p : ι × ι') (q : κ × κ') :
    oneMat e p.1 q.1 * oneMat e' p.2 q.2 = oneMat (A := A) (Prod.map e e') p q := by
  classical
  obtain ⟨i, i'⟩ := p
  obtain ⟨j, j'⟩ := q
  by_cases h : e i = j <;> by_cases h' : e' i' = j' <;> simp [oneMat, h, h']

/-- Zeros and ones only depend on whether indices agree. -/
theorem oneMat_congr {ι' κ' : Type*} {e : ι → κ} {e' : ι' → κ'} {i : ι} {j : κ} {i' : ι'}
    {j' : κ'} (h : e i = j ↔ e' i' = j') : oneMat (A := A) e i j = oneMat e' i' j' := by
  classical
  by_cases h' : e i = j
  · simp [oneMat, h', h.1 h']
  · simp [oneMat, h', mt h.2 h']

end OneMat

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  [Grading (PresentedBicategory k act reg dom cod R)]
  {X' : Type v₁} {L' : Type v₂} {G' : Type v₃} {act' : L' → X' → X'} {reg' : G' → X'}
  {dom' cod' : G' → List L'} {R' : X' → List L' → List L' → Set (PreCell k L' G')}
  [Grading (PresentedBicategory k act' reg' dom' cod' R')]

variable (act reg dom cod R act' reg' dom' cod' R') in
/-- A translation of the good words of one graded presented 2-category into another. -/
structure PartialTranslation where
  /-- The translation of objects. -/
  obj : X → X'
  /-- The translation of letters. -/
  letter : L → L'
  /-- The words from an object that are translated. -/
  Good : X → List L → Prop
  /-- A composite is good when both factors are. -/
  good_append : ∀ a u v, Good a (u ++ v) ↔ Good a v ∧ Good (wordAct act v a) u
  /-- A good word goes to the translation of its end. -/
  wordAct_map : ∀ a u, Good a u → wordAct act' (u.map letter) (obj a) = obj (wordAct act u a)
  /-- The identity of the translation of a word that is not good is a relation. -/
  one_mem : ∀ a u, ¬ Good a u →
    (1 : PreCell k L' G') ∈ ideal k act' reg' dom' cod' R' (obj a) (u.map letter) (u.map letter)
  /-- The translation of diagrams over an object. -/
  diag : X → PreCell k L G →ₐ[k] PreCell k L' G'
  /-- Writing words on the two sides commutes with translating, over a good word. -/
  diag_whisk : ∀ a u v m, Good a v →
    diag a (whisk k u v m) =
      whisk k (u.map letter) (v.map letter) (diag (wordAct act v a) m)
  /-- The translation of a combination of diagrams is one between the translated words. -/
  diag_mem : ∀ {a u v m}, m ∈ cells k act reg dom cod a u v →
    diag a m ∈ cells k act' reg' dom' cod' (obj a) (u.map letter) (v.map letter)
  /-- Relations between good words go to relations. -/
  diag_ideal : ∀ {a u v m}, Good a u → Good a v → m ∈ ideal k act reg dom cod R a u v →
    diag a m ∈ ideal k act' reg' dom' cod' R' (obj a) (u.map letter) (v.map letter)
  /-- Degrees are kept. -/
  diag_deg : ∀ {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    (hf : Good a.as f.1) (hg : Good a.as g.1) {n : ℤ}
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 g.1),
    cell f g m hm ∈ Grading.deg f g n →
      cell (homMk (f.1.map letter) ((wordAct_map _ _ hf).trans (congrArg obj f.2)) :
          (PresentedBicategory.mk (obj a.as) : PresentedBicategory k act' reg' dom' cod' R') ⟶
            .mk (obj b.as))
        (homMk (g.1.map letter) ((wordAct_map _ _ hg).trans (congrArg obj g.2)))
        (diag a.as m) (diag_mem hm) ∈ Grading.deg _ _ n

namespace PartialTranslation

variable (T : PartialTranslation act reg dom cod R act' reg' dom' cod' R')
  {a b c d : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))}

/-- The image of an object. -/
abbrev sumObj (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    FormalSums (Shifted (PresentedBicategory k act' reg' dom' cod' R')) :=
  (⟨PresentedBicategory.mk (T.obj a.as.as.as)⟩ :
    Shifted (PresentedBicategory k act' reg' dom' cod' R'))

/-- The image of a sum: the translations of its good summands. -/
def sumMap (M : a ⟶ b) : T.sumObj a ⟶ T.sumObj b :=
  haveI : Fintype {i : M.ι // T.Good a.as.as.as (M.X i).1.1} := Fintype.ofFinite _
  { ι := {i : M.ι // T.Good a.as.as.as (M.X i).1.1}
    X := fun i => Shifted.Hom.mk
      (homMk ((M.X i.1).1.1.map T.letter)
        ((T.wordAct_map _ _ i.2).trans (congrArg T.obj (M.X i.1).1.2)))
      (M.X i.1).2 }

variable {M N : a ⟶ b}

/-- The image of a matrix, computed on a chosen representative. -/
def sumMap₂ (φ : M ⟶ N) : T.sumMap M ⟶ T.sumMap N := fun i j =>
  ⟨cell _ _ (T.diag a.as.as.as ((exists_rep φ).choose i.1 j.1))
      (T.diag_mem ((exists_rep φ).choose_spec.mem_cells i.1 j.1)),
    by
      obtain ⟨h₀, h⟩ := (exists_rep φ).choose_spec i.1 j.1
      have e := (φ i.1 j.1).2
      rw [h] at e
      exact T.diag_deg i.2 j.2 h₀ e⟩

/-- The image of a matrix is represented by the translation of any representative. -/
theorem rep_sumMap₂ {φ : M ⟶ N} {ρ : M.ι → N.ι → PreCell k L G} (h : Rep φ ρ) :
    Rep (T.sumMap₂ φ) fun i j => T.diag a.as.as.as (ρ i.1 j.1) := fun i j => by
  obtain ⟨h₁, e₁⟩ := h i.1 j.1
  obtain ⟨h₂, e₂⟩ := (exists_rep φ).choose_spec i.1 j.1
  refine ⟨T.diag_mem h₁, ?_⟩
  change cell _ _ _ _ = cell _ _ _ _
  refine cell_eq_cell_iff.2 ?_
  have := T.diag_ideal i.2 j.2 (cell_eq_cell_iff.1 (e₂.symm.trans e₁))
  rwa [map_sub] at this

/-- The identities of summands that are not good are relations, so their terms vanish. -/
theorem mul_mem_ideal_of_not_good {a : X} {u v w : List L} {m m' : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a u v) (hm' : m' ∈ cells k act reg dom cod a v w)
    (hv : ¬ T.Good a v) :
    T.diag a m * T.diag a m' ∈
      ideal k act' reg' dom' cod' R' (T.obj a) (u.map T.letter) (w.map T.letter) := by
  have := mul_mem_ideal_of_mem_cells
    (mul_mem_ideal_of_mem_cells' (T.diag_mem hm) (T.one_mem a v hv)) (T.diag_mem hm')
  rwa [mul_one] at this

/-- The image of an identity matrix. -/
theorem sumMap₂_id (M : a ⟶ b) : T.sumMap₂ (𝟙 M) = 𝟙 (T.sumMap M) :=
  (T.rep_sumMap₂ (rep_id M)).ext (rep_id _) fun i j => by
    rw [map_oneMat]
    exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The image of a composite of matrices. -/
theorem sumMap₂_comp {N' : a ⟶ b} (φ : M ⟶ N) (ψ : N ⟶ N') :
    T.sumMap₂ (φ ≫ ψ) = T.sumMap₂ φ ≫ T.sumMap₂ ψ := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rep φ
  obtain ⟨σ, hσ⟩ := exists_rep ψ
  have h := (T.rep_sumMap₂ hρ).comp (T.rep_sumMap₂ hσ)
  refine (T.rep_sumMap₂ (hρ.comp hσ)).of_sub_mem (fun i j => ?_)
    (fun i j => h.mem_cells i j) |>.ext h fun _ _ => rfl
  simp only [map_sum, map_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => T.Good a.as.as.as (N.X l).1.1)
    fun l => T.diag a.as.as.as (ρ i.1 l) * T.diag a.as.as.as (σ l j.1)]
  have hs := Submodule.sum_mem _
    (t := (Finset.univ : Finset {l // ¬ T.Good a.as.as.as (N.X l).1.1}))
    (fun l _ => T.mul_mem_ideal_of_not_good (hρ.mem_cells i.1 l.1) (hσ.mem_cells l.1 j.1) l.2)
  rw [add_sub_right_comm]
  refine Submodule.add_mem _ ?_ hs
  refine (congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  exact iff_of_true (@Finset.mem_univ _ (_) _) (@Finset.mem_univ _ (_) _)

/-- A matrix of zeros and ones between equal words of the same shift. -/
def shuffle {x y : FormalSums (Shifted (PresentedBicategory k act' reg' dom' cod' R'))}
    {M N : x ⟶ y} (e : M.ι → N.ι)
    (h : ∀ i, (M.X i).1.1 = (N.X (e i)).1.1 ∧ (M.X i).2 = (N.X (e i)).2) : M ⟶ N :=
  fun i j => open Classical in
    if he : e i = j then
      ⟨cell (M.X i).1 (N.X j).1 1 (one_mem_cells_of_eq _ (he ▸ (h i).1)), by
        subst he
        have key : ∀ (f g : x.as.as ⟶ y.as.as) (hfg : f.1 = g.1),
            cell f g 1 (one_mem_cells_of_eq _ hfg) ∈ Grading.deg f g 0 := by
          intro f g hfg
          obtain rfl : f = g := Subtype.ext hfg
          rw [← id_eq_cell]
          exact Grading.id_mem _
        exact Grading.mem_of_eq (sub_eq_zero.2 (h i).2).symm (key _ _ (h i).1)⟩
    else 0

/-- A shuffle is represented by its zeros and ones. -/
theorem rep_shuffle {x y : FormalSums (Shifted (PresentedBicategory k act' reg' dom' cod' R'))}
    {M N : x ⟶ y} (e : M.ι → N.ι)
    (h : ∀ i, (M.X i).1.1 = (N.X (e i)).1.1 ∧ (M.X i).2 = (N.X (e i)).2) :
    Rep (shuffle e h) (oneMat (A := PreCell k L' G') e) := fun i j => by
  classical
  rw [oneMat, shuffle]
  by_cases he : e i = j
  · refine ⟨?_, ?_⟩
    · rw [if_pos he]
      exact one_mem_cells_of_eq _ (he ▸ (h i).1)
    · rw [dif_pos he]
      exact cell_congr (if_pos he).symm
  · refine ⟨?_, ?_⟩
    · rw [if_neg he]
      exact zero_mem _
    · rw [dif_neg he]
      exact ((cell_congr (if_neg he)).trans (cell_zero _ _)).symm

open Classical in
/-- The ones are the identities of the summands. -/
theorem shuffle_eq {x y : FormalSums (Shifted (PresentedBicategory k act' reg' dom' cod' R'))}
    {M N : x ⟶ y} (e : M.ι → N.ι)
    (h : ∀ i, (M.X i).1.1 = (N.X (e i)).1.1 ∧ (M.X i).2 = (N.X (e i)).2)
    (h' : ∀ i, M.X i = N.X (e i)) :
    shuffle e h = fun i j => if he : e i = j then eqToHom (he ▸ h' i) else 0 := by
  have key (f g : x.as ⟶ y.as) (hfg : f = g) (h : f.1.1 = g.1.1) :
      cell f.1 g.1 1 (one_mem_cells_of_eq _ h) = (eqToHom hfg).1 := by
    subst hfg
    exact (id_eq_cell _).symm
  funext i j
  rw [shuffle]
  split_ifs with he
  · exact Subtype.ext (key _ _ (he ▸ h' i) (he ▸ (h i).1))
  · rfl

/-- The invertible matrix of a bijection between equal summands. -/
def shuffleIso {x y : FormalSums (Shifted (PresentedBicategory k act' reg' dom' cod' R'))}
    {M N : x ⟶ y} (e : M.ι ≃ N.ι)
    (h : ∀ i, (M.X i).1.1 = (N.X (e i)).1.1 ∧ (M.X i).2 = (N.X (e i)).2) : M ≅ N where
  hom := shuffle e h
  inv := shuffle e.symm fun j => by
    have := h (e.symm j)
    rw [e.apply_symm_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩
  hom_inv_id := ((rep_shuffle _ _).comp (rep_shuffle _ _)).ext (rep_id M) fun i j => by
    rw [oneMat_mul]
    exact oneMat_congr (by simp)
  inv_hom_id := ((rep_shuffle _ _).comp (rep_shuffle _ _)).ext (rep_id N) fun i j => by
    rw [oneMat_mul]
    exact oneMat_congr (by simp)

/-- The ones from the identity to the good summand of the image of an identity. -/
def unitShuffle (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    𝟙 (T.sumObj a) ⟶ T.sumMap (𝟙 a) := fun _ _ =>
  ⟨cell _ _ 1 (one_mem_cells_of_eq _ rfl), Grading.mem_of_eq (sub_self _).symm (by
    have h := Grading.id_mem (f := (𝟙 (PresentedBicategory.mk (T.obj a.as.as.as) :
      (PresentedBicategory k act' reg' dom' cod' R'))))
    rw [id_eq_cell] at h
    exact h)⟩

/-- Its entries are ones. -/
theorem rep_unitShuffle (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    Rep (T.unitShuffle a) fun _ _ => (1 : PreCell k L' G') :=
  fun _ _ => ⟨one_mem_cells_of_eq _ rfl, rfl⟩

/-- The ones from the good summand of the image of an identity to the identity. -/
def counitShuffle (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    T.sumMap (𝟙 a) ⟶ 𝟙 (T.sumObj a) :=
  shuffle (fun _ => PUnit.unit) fun _ => ⟨rfl, rfl⟩

/-- Its entries are ones. -/
theorem rep_counitShuffle (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    Rep (T.counitShuffle a) (oneMat (A := PreCell k L' G') fun _ => PUnit.unit) :=
  rep_shuffle _ _

/-- The image of an identity has at most one summand. -/
instance subsingleton_sumMap_id
    (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    Subsingleton (T.sumMap (𝟙 a)).ι :=
  ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit) x.1 y.1)⟩

/-- The ones between the identity and itself through the good summand are an identity. -/
theorem sum_unitShuffle_sub_mem (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R)))
    (f : (T.sumMap (𝟙 a)).ι → PreCell k L' G') (hf : ∀ l, f l = 1) :
    ∑ l, f l - 1 ∈ ideal k act' reg' dom' cod' R' (T.obj a.as.as.as) [] [] := by
  by_cases hg : T.Good a.as.as.as []
  · rw [Fintype.sum_subsingleton f ⟨PUnit.unit, hg⟩,
      show f ⟨PUnit.unit, hg⟩ = 1 from hf _, sub_self]
    exact zero_mem _
  · have : IsEmpty (T.sumMap (𝟙 a)).ι := ⟨fun l => hg l.2⟩
    rw [Fintype.sum_empty, zero_sub]
    exact neg_mem (T.one_mem _ [] hg)

/-- The image of an identity 1-morphism is an identity. -/
def sumMapId (a : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))) :
    T.sumMap (𝟙 a) ≅ 𝟙 (T.sumObj a) where
  hom := T.counitShuffle a
  inv := T.unitShuffle a
  hom_inv_id := by
    classical
    refine ((T.rep_counitShuffle a).comp (T.rep_unitShuffle a)).ext (rep_id _) fun i j => ?_
    rw [sum_oneMat_mul]
    exact (if_pos (Subsingleton.elim i j)).symm
  inv_hom_id := by
    classical
    have h := (T.rep_unitShuffle a).comp (T.rep_counitShuffle a)
    refine (h.of_sub_mem (ρ' := fun _ _ => 1) (fun i j => ?_) fun i j => ?_).ext (rep_id _)
      fun i j => ?_
    · refine T.sum_unitShuffle_sub_mem a _ fun l => ?_
      rw [one_mul]
      exact if_pos (Subsingleton.elim (α := PUnit) _ _)
    · exact one_mem_cells _ _
    · exact (if_pos (Subsingleton.elim (α := PUnit) i j)).symm

/-- The index types of the image of a composite and the composite of the images. -/
def compEquiv (M : a ⟶ b) (N : b ⟶ c) :
    (T.sumMap (M ≫ N)).ι ≃ (T.sumMap M ≫ T.sumMap N).ι where
  toFun p :=
    have h := (T.good_append _ _ _).1 p.2
    (⟨p.1.1, h.1⟩, ⟨p.1.2, Eq.mp (congrArg (T.Good · _) (M.X p.1.1).1.2) h.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), (T.good_append _ _ _).2
    ⟨q.1.2, Eq.mp (congrArg (T.Good · _) (M.X q.1.1).1.2.symm) q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The image of a composite is the composite of the images. -/
def sumMapComp (M : a ⟶ b) (N : b ⟶ c) : T.sumMap (M ≫ N) ≅ T.sumMap M ≫ T.sumMap N :=
  shuffleIso (T.compEquiv M N) fun _ => ⟨List.map_append .., rfl⟩

/-- The zeros and ones of the image of a composite. -/
theorem rep_sumMapComp_hom (M : a ⟶ b) (N : b ⟶ c) :
    Rep (T.sumMapComp M N).hom (oneMat (A := PreCell k L' G') (T.compEquiv M N)) :=
  rep_shuffle (T.compEquiv M N) fun _ => ⟨List.map_append .., rfl⟩

/-- The zeros and ones of the inverse. -/
theorem rep_sumMapComp_inv (M : a ⟶ b) (N : b ⟶ c) :
    Rep (T.sumMapComp M N).inv (oneMat (A := PreCell k L' G') (T.compEquiv M N).symm) :=
  rep_shuffle (T.compEquiv M N).symm fun _ => ⟨(List.map_append ..).symm, rfl⟩

/-- Whiskering on the left is kept. -/
theorem sumMap₂_whiskerLeft (M : a ⟶ b) {N N' : b ⟶ c} (ψ : N ⟶ N') :
    T.sumMap₂ (M ◁ ψ) =
      (T.sumMapComp M N).hom ≫ T.sumMap M ◁ T.sumMap₂ ψ ≫ (T.sumMapComp M N').inv := by
  obtain ⟨σ, hσ⟩ := exists_rep ψ
  have h := (T.rep_sumMapComp_hom M N).comp
    (((rep_id (T.sumMap M)).matCompMap (T.rep_sumMap₂ hσ)).comp (T.rep_sumMapComp_inv M N'))
  refine (T.rep_sumMap₂ (φ := M ◁ ψ) ((rep_id M).matCompMap hσ)).ext h fun p q => ?_
  simp only [sum_oneMat_mul, sum_mul_oneMat, Equiv.symm_symm]
  have hv := ((T.good_append _ _ _).1 q.2).1
  simp only [map_mul]
  rw [T.diag_whisk _ _ _ _ ((T.good_append _ _ []).1 (by rw [List.append_nil]; exact hv)).1,
    T.diag_whisk _ _ _ _ hv]
  simp only [map_oneMat]
  rw [(M.X q.1.1).1.2]
  congr 1
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Whiskering on the right is kept. -/
theorem sumMap₂_whiskerRight {M M' : a ⟶ b} (φ : M ⟶ M') (N : b ⟶ c) :
    T.sumMap₂ (φ ▷ N) =
      (T.sumMapComp M N).hom ≫ T.sumMap₂ φ ▷ T.sumMap N ≫ (T.sumMapComp M' N).inv := by
  obtain ⟨ρ, hρ⟩ := exists_rep φ
  have h := (T.rep_sumMapComp_hom M N).comp
    (((T.rep_sumMap₂ hρ).matCompMap (rep_id (T.sumMap N))).comp (T.rep_sumMapComp_inv M' N))
  refine (T.rep_sumMap₂ (φ := φ ▷ N) (hρ.matCompMap (rep_id N))).ext h fun p q => ?_
  simp only [sum_oneMat_mul, sum_mul_oneMat, Equiv.symm_symm]
  have hv := ((T.good_append _ _ _).1 q.2).1
  simp only [map_mul]
  rw [T.diag_whisk _ _ _ _ ((T.good_append _ _ []).1 (by rw [List.append_nil]; exact hv)).1,
    T.diag_whisk _ _ _ _ hv]
  simp only [map_oneMat, wordAct_nil]
  congr 1
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The associators are kept. -/
theorem sumMap₂_associator (M : a ⟶ b) (N : b ⟶ c) (K : c ⟶ d) :
    T.sumMap₂ (α_ M N K).hom =
      (T.sumMapComp (M ≫ N) K).hom ≫ (T.sumMapComp M N).hom ▷ T.sumMap K ≫
        (α_ (T.sumMap M) (T.sumMap N) (T.sumMap K)).hom ≫
          T.sumMap M ◁ (T.sumMapComp N K).inv ≫ (T.sumMapComp M (N ≫ K)).inv := by
  have h := (T.rep_sumMapComp_hom (M ≫ N) K).comp
    (((T.rep_sumMapComp_hom M N).matCompMap (rep_id (T.sumMap K))).comp
      ((rep_associator (T.sumMap M) (T.sumMap N) (T.sumMap K)).comp
        (((rep_id (T.sumMap M)).matCompMap (T.rep_sumMapComp_inv N K)).comp
          (T.rep_sumMapComp_inv M (N ≫ K)))))
  refine (T.rep_sumMap₂ (rep_associator M N K)).ext h fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The left unitors are kept. -/
theorem sumMap₂_leftUnitor (M : a ⟶ b) :
    T.sumMap₂ (λ_ M).hom =
      (T.sumMapComp (𝟙 a) M).hom ≫ (T.sumMapId a).hom ▷ T.sumMap M ≫ (λ_ (T.sumMap M)).hom := by
  have h := (T.rep_sumMapComp_hom (𝟙 a) M).comp
    (((T.rep_counitShuffle a).matCompMap (rep_id (T.sumMap M))).comp
      (rep_leftUnitor (T.sumMap M)))
  refine (T.rep_sumMap₂ (rep_leftUnitor M)).ext h fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The right unitors are kept. -/
theorem sumMap₂_rightUnitor (M : a ⟶ b) :
    T.sumMap₂ (ρ_ M).hom =
      (T.sumMapComp M (𝟙 b)).hom ≫ T.sumMap M ◁ (T.sumMapId b).hom ≫ (ρ_ (T.sumMap M)).hom := by
  have h := (T.rep_sumMapComp_hom M (𝟙 b)).comp
    (((rep_id (T.sumMap M)).matCompMap (T.rep_counitShuffle b)).comp
      (rep_rightUnitor (T.sumMap M)))
  refine (T.rep_sumMap₂ (rep_rightUnitor M)).ext h fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  exact oneMat_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The pseudofunctor of a partial translation. -/
def toPseudofunctor : Pseudofunctor (FormalSums (Shifted (PresentedBicategory k act reg dom cod R)))
    (FormalSums (Shifted (PresentedBicategory k act' reg' dom' cod' R'))) where
  obj := T.sumObj
  map := T.sumMap
  map₂ := T.sumMap₂
  map₂_id := T.sumMap₂_id
  map₂_comp φ ψ := T.sumMap₂_comp φ ψ
  mapId := T.sumMapId
  mapComp := T.sumMapComp
  map₂_whisker_left {_ _ _} M {_ _} ψ := T.sumMap₂_whiskerLeft M ψ
  map₂_whisker_right φ N := T.sumMap₂_whiskerRight φ N
  map₂_associator M N K := T.sumMap₂_associator M N K
  map₂_left_unitor M := T.sumMap₂_leftUnitor M
  map₂_right_unitor M := T.sumMap₂_rightUnitor M

/-- The pseudofunctor is additive on 2-morphisms. -/
theorem toPseudofunctor_map₂_add {M N : a ⟶ b} (φ ψ : M ⟶ N) :
    T.toPseudofunctor.map₂ (φ + ψ) = T.toPseudofunctor.map₂ φ + T.toPseudofunctor.map₂ ψ := by
  obtain ⟨ρ, hρ⟩ := exists_rep φ
  obtain ⟨σ, hσ⟩ := exists_rep ψ
  refine (T.rep_sumMap₂ (hρ.add hσ)).ext ((T.rep_sumMap₂ hρ).add (T.rep_sumMap₂ hσ))
    fun i j => ?_
  simp only [map_add]

end PartialTranslation

end FoamCat
