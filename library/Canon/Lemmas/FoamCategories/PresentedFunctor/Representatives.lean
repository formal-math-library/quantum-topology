/-
Matrices of classes of diagrams.
-/
import Canon.Bicategory.Presented
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.ShiftedFormalSums

/-!
# Representatives of matrices of 2-morphisms

A 2-morphism between formal sums of shifted 1-morphisms of a graded presented 2-category is a
matrix of classes of combinations of diagrams. A family of combinations whose classes are the
entries is a representative of it; composites and horizontal composites have the obvious
representatives, and identities, associators and unitors are represented by matrices of zeros and
ones.

* `FoamCat.Rep`: a representative of a matrix.
* `FoamCat.oneMat`: the zeros and ones of a map of indices.
* `FoamCat.Rep.ext`: a representative determines the matrix.
* `FoamCat.Rep.comp`, `FoamCat.Rep.matCompMap`: representatives of composites.
* `FoamCat.rep_id`, `FoamCat.rep_associator`, `FoamCat.rep_leftUnitor`,
  `FoamCat.rep_rightUnitor`: representatives of the structure 2-morphisms.
-/

universe u₁ u₂ u₃ u₄

noncomputable section

open CategoryTheory Bicategory PresentedBicategory

namespace FoamCat

open Classical in
/-- The matrix with `1` at the places `(i, e i)` and `0` elsewhere. -/
def oneMat {ι κ : Type*} {A : Type*} [One A] [Zero A] (e : ι → κ) (i : ι) (j : κ) : A :=
  if e i = j then 1 else 0

/-- Multiplying by a matrix of zeros and ones on the left picks a row. -/
theorem sum_oneMat_mul {ι κ A : Type*} [Fintype κ] [Semiring A] (e : ι → κ) (σ : κ → A)
    (i : ι) : ∑ j, oneMat e i j * σ j = σ (e i) := by
  classical
  rw [Finset.sum_eq_single (e i)] <;> simp +contextual [oneMat, eq_comm]

/-- Multiplying by the matrix of zeros and ones of a bijection on the right picks a column. -/
theorem sum_mul_oneMat {ι κ A : Type*} [Fintype ι] [Semiring A] (e : ι ≃ κ) (σ : ι → A)
    (j : κ) : ∑ i, σ i * oneMat e i j = σ (e.symm j) := by
  classical
  rw [Finset.sum_eq_single (e.symm j)] <;> simp +contextual [oneMat, Equiv.eq_symm_apply]

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  [Grading (PresentedBicategory k act reg dom cod R)]

variable {a b c d : FormalSums (Shifted (PresentedBicategory k act reg dom cod R))}

/-- A family of combinations of diagrams whose classes are the entries of a matrix. -/
def Rep {M N : a ⟶ b} (A : M ⟶ N) (ρ : M.ι → N.ι → PreCell k L G) : Prop :=
  ∀ i j, ∃ h, (A i j).1 = cell (M.X i).1 (N.X j).1 (ρ i j) h

variable {M N N' : a ⟶ b} {A : M ⟶ N} {ρ ρ' : M.ι → N.ι → PreCell k L G}

/-- Every matrix has a representative. -/
theorem exists_rep (A : M ⟶ N) : ∃ ρ, Rep A ρ :=
  ⟨fun i j => (exists_cell (A i j).1).choose, fun i j => (exists_cell (A i j).1).choose_spec⟩

/-- A representative determines the matrix. -/
theorem Rep.ext {A' : M ⟶ N} (h : Rep A ρ) (h' : Rep A' ρ') (e : ∀ i j, ρ i j = ρ' i j) :
    A = A' := by
  refine Mat_.hom_ext _ _ fun i j => Subtype.ext ?_
  obtain ⟨_, h⟩ := h i j
  obtain ⟨_, h'⟩ := h' i j
  exact h.trans ((cell_congr (e i j)).trans h'.symm)

/-- Changing a representative by relations. -/
theorem Rep.of_sub_mem (h : Rep A ρ)
    (e : ∀ i j, ρ i j - ρ' i j ∈ ideal k act reg dom cod R a.as.as.as (M.X i).1.1 (N.X j).1.1)
    (hc : ∀ i j, ρ' i j ∈ cells k act reg dom cod a.as.as.as (M.X i).1.1 (N.X j).1.1) :
    Rep A ρ' := fun i j => by
  obtain ⟨_, h⟩ := h i j
  exact ⟨hc i j, h.trans (cell_eq_cell_iff.2 (e i j))⟩

/-- The entries of a representative are combinations of diagrams. -/
theorem Rep.mem_cells (h : Rep A ρ) (i : M.ι) (j : N.ι) :
    ρ i j ∈ cells k act reg dom cod a.as.as.as (M.X i).1.1 (N.X j).1.1 :=
  (h i j).1

omit [Grading (PresentedBicategory k act reg dom cod R)] in
/-- The class of a finite sum. -/
theorem exists_cell_sum {x y : PresentedBicategory k act reg dom cod R} {f g : x ⟶ y} {κ : Type*}
    (s : Finset κ)
    (φ : κ → (f ⟶ g)) (σ : κ → PreCell k L G) (h : ∀ l, ∃ h, φ l = cell f g (σ l) h) :
    ∃ h, ∑ l ∈ s, φ l = cell f g (∑ l ∈ s, σ l) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [cell_zero]⟩
  | insert l s hl ih =>
    obtain ⟨_, ih⟩ := ih
    obtain ⟨_, hl'⟩ := h l
    simp only [Finset.sum_insert hl, ih, hl']
    exact ⟨add_mem ‹_› ‹_›, (cell_add _ _).symm⟩

/-- The entries of a composite. -/
theorem val_comp_apply (A : M ⟶ N) (B : N ⟶ N') (i : M.ι) (j : N'.ι) :
    ((A ≫ B) i j).1 = ∑ l, (A i l).1 ≫ (B l j).1 := by
  erw [Mat_.comp_apply, AddSubgroup.val_finsetSum]
  rfl

/-- A representative of a composite is the product. -/
theorem Rep.comp {B : N ⟶ N'} {σ : N.ι → N'.ι → PreCell k L G} (h : Rep A ρ) (h' : Rep B σ) :
    Rep (A ≫ B) fun i j => ∑ l, ρ i l * σ l j := fun i j => by
  rw [val_comp_apply]
  refine exists_cell_sum _ _ _ fun l => ?_
  obtain ⟨h₁, e₁⟩ := h i l
  obtain ⟨h₂, e₂⟩ := h' l j
  exact ⟨_, by rw [e₁, e₂, cell_comp_cell h₁ h₂]⟩

/-- A representative of a sum is the sum. -/
theorem Rep.add {A' : M ⟶ N} (h : Rep A ρ) (h' : Rep A' ρ') :
    Rep (A + A') fun i j => ρ i j + ρ' i j := fun i j => by
  obtain ⟨h₁, e₁⟩ := h i j
  obtain ⟨h₂, e₂⟩ := h' i j
  exact ⟨add_mem h₁ h₂, (congrArg₂ (· + ·) e₁ e₂).trans (cell_add h₁ h₂).symm⟩

/-- The identity matrix is represented by ones on the diagonal. -/
theorem rep_id (M : a ⟶ b) : Rep (𝟙 M) (oneMat (A := PreCell k L G) id) := fun i j => by
  classical
  rcases eq_or_ne i j with rfl | h
  · simp only [oneMat, id, if_pos]
    exact ⟨one_mem_cells _ _, by erw [Mat_.id_apply_self]; rfl⟩
  · simp only [oneMat, id, if_neg h]
    exact ⟨zero_mem _, by erw [Mat_.id_apply_of_ne _ _ _ h]; rfl⟩

/-- A representative of a horizontal composite. -/
theorem Rep.matCompMap {K K' : b ⟶ c} {B : K ⟶ K'} {σ : K.ι → K'.ι → PreCell k L G}
    (h : Rep A ρ) (h' : Rep B σ) :
    Rep (a := a) (b := c) (M := M ≫ K) (N := N ≫ K') (matCompMap A B) fun p q =>
      whisk k (K.X p.2).1.1 [] (ρ p.1 q.1) * whisk k [] (N.X q.1).1.1 (σ p.2 q.2) := fun p q => by
  obtain ⟨h₁, e₁⟩ := h p.1 q.1
  obtain ⟨h₂, e₂⟩ := h' p.2 q.2
  refine ⟨?_, (congrArg₂ (fun η θ => η ▷ (K.X p.2).1 ≫ (N.X q.1).1 ◁ θ) e₁ e₂).trans ?_⟩
  · exact mul_mem_cells
      (Hom₂.whisk_mem_cells_of_eq _ [] rfl (List.append_nil _) (List.append_nil _) h₁)
      (Hom₂.whisk_mem_cells_of_eq [] _ (N.X q.1).1.2 rfl rfl h₂)
  · rfl

/-- An associator is represented by the ones of the reassociation. -/
theorem rep_associator (M : a ⟶ b) (N : b ⟶ c) (K : c ⟶ d) :
    Rep (α_ M N K).hom
      (oneMat (A := PreCell k L G) fun x : (M.ι × N.ι) × K.ι => (x.1.1, x.1.2, x.2)) :=
  fun x y => by
    classical
    have h := (((rep_id M).matCompMap (rep_id N)).matCompMap (rep_id K)) x ((y.1, y.2.1), y.2.2)
    obtain ⟨h₁, e₁⟩ := h
    have e : ((α_ M N K).hom x y).1 =
        (Bicategory.matCompMap (Bicategory.matCompMap (𝟙 M) (𝟙 N)) (𝟙 K) x
          ((y.1, y.2.1), y.2.2)).1 ≫ (α_ (M.X y.1).1 (N.X y.2.1).1 (K.X y.2.2).1).hom := rfl
    refine ⟨?_, e.trans ?_⟩
    rotate_left
    · rw [e₁, associator_hom_eq_cell]
      refine (cell_comp_cell h₁ _).trans (cell_congr ?_)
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
        exact one_mem_cells_of_eq _ (List.append_assoc _ _ _).symm
      · simp only [oneMat, if_neg h]
        exact zero_mem _

/-- A left unitor is represented by the ones of the second projection. -/
theorem rep_leftUnitor (M : a ⟶ b) :
    Rep (λ_ M).hom (oneMat (A := PreCell k L G) fun x : (𝟙 a : a ⟶ a).ι × M.ι => x.2) :=
  fun x y => by
    classical
    obtain ⟨u, i⟩ := x
    obtain ⟨_, e₁⟩ := rep_id M i y
    have e : ((λ_ M).hom (u, i) y).1 = (λ_ (M.X i).1).hom ≫ ((𝟙 M : M ⟶ M) i y).1 := rfl
    refine ⟨?_, e.trans ?_⟩
    rotate_left
    · rw [e₁, leftUnitor_hom_eq_cell]
      refine (cell_comp_cell _ _).trans (cell_congr ?_)
      simp [oneMat]
    · rcases eq_or_ne i y with rfl | h
      · simp only [oneMat, if_pos]
        exact one_mem_cells_of_eq _ (List.append_nil _)
      · simp only [oneMat, if_neg h]
        exact zero_mem _

/-- A right unitor is represented by the ones of the first projection. -/
theorem rep_rightUnitor (M : a ⟶ b) :
    Rep (ρ_ M).hom (oneMat (A := PreCell k L G) fun x : M.ι × (𝟙 b : b ⟶ b).ι => x.1) :=
  fun x y => by
    classical
    obtain ⟨i, u⟩ := x
    obtain ⟨_, e₁⟩ := rep_id M i y
    have e : ((ρ_ M).hom (i, u) y).1 = (ρ_ (M.X i).1).hom ≫ ((𝟙 M : M ⟶ M) i y).1 := rfl
    refine ⟨?_, e.trans ?_⟩
    rotate_left
    · rw [e₁, rightUnitor_hom_eq_cell]
      refine (cell_comp_cell _ _).trans (cell_congr ?_)
      simp [oneMat]
    · rcases eq_or_ne i y with rfl | h
      · simp only [oneMat, if_pos]
        exact one_mem_cells_of_eq _ (List.nil_append _)
      · simp only [oneMat, if_neg h]
        exact zero_mem _

end FoamCat
