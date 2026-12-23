/-
The categories of 1-morphisms of graded 2-vector spaces are finite semisimple.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.HomCategory
import Canon.Lemmas.Semisimple.FiniteSemisimpleOfFamily
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Grading-preserving functors form a finite semisimple category

A functor between graded 2-vector spaces is the direct sum of the functors with one basis vector,
one for each of its basis vectors; these are the simple objects of the category of functors, one
for each pair of summands of one degree.

## Main results

* `HigherFusion.GradedTwoVect.single`: the functor with one basis vector between two summands.
* `HigherFusion.GradedTwoVect.isFiniteSemisimple_hom`: the categories of functors are finite
  semisimple.
* `HigherFusion.GradedTwoVect.isLocallyAdditive`: the 2-category is locally additive.
-/

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y : GradedTwoVect k G}

/-- The pairs of summands of one degree, the places of the basis vectors of a functor. -/
abbrev Place (X Y : GradedTwoVect k G) : Type :=
  {p : X.ι × Y.ι // Y.deg p.2 = X.deg p.1}

/-- The functor with one basis vector, at the place `p`. -/
@[implicit_reducible]
def single (p : Place X Y) : X ⟶ Y :=
  ⟨Unit, fun _ => p.1.1, fun _ => p.1.2, fun _ => p.2⟩

/-- The place of a basis vector. -/
def place (f : X ⟶ Y) (b : f.basis) : Place X Y :=
  ⟨(f.src b, f.tgt b), f.deg_tgt b⟩

/-- The inclusion of the line of a basis vector. -/
def vectorι (f : X ⟶ Y) (b : f.basis) : single (place f b) ⟶ f :=
  ⟨fun _ c => if b = c then 1 else 0,
    fun _ c h => if_neg fun e : b = c => h (by subst e; exact ⟨rfl, rfl⟩)⟩

/-- The projection on the line of a basis vector. -/
def vectorπ (f : X ⟶ Y) (b : f.basis) : f ⟶ single (place f b) :=
  ⟨fun c _ => if c = b then 1 else 0,
    fun c _ h => if_neg fun e : c = b => h (by subst e; exact ⟨rfl, rfl⟩)⟩

theorem vectorι_π (f : X ⟶ Y) (b : f.basis) : vectorι f b ≫ vectorπ f b = 𝟙 _ := by
  ext u u'
  rw [comp_mat, id_mat, if_pos (Subsingleton.elim (α := Unit) u u')]
  simp [vectorι, vectorπ, Hom₂.mat]

theorem vectorι_π_ne (f : X ⟶ Y) {b b' : f.basis} (h : b ≠ b') :
    vectorι f b ≫ vectorπ f b' = 0 := by
  ext u u'
  rw [comp_mat, zero_mat]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [vectorι, vectorπ, Hom₂.mat]
  split_ifs with h₁ h₂
  · exact absurd (h₁.trans h₂) h
  all_goals simp

theorem sum_mat {f g : X ⟶ Y} {T : Type*} (s : Finset T) (η : T → (f ⟶ g)) (b : f.basis)
    (c : g.basis) : (∑ t ∈ s, η t).mat b c = ∑ t ∈ s, (η t).mat b c := by
  induction s using Finset.induction with
  | empty => simp
  | insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, add_mat, ih]

theorem sum_vectorπ_ι (f : X ⟶ Y) : ∑ b, vectorπ f b ≫ vectorι f b = 𝟙 f := by
  ext c d
  rw [sum_mat, id_mat, Finset.sum_eq_single c]
  · refine (comp_mat _ _ c d).trans ((Finset.sum_eq_single ()
      (fun u _ hu => absurd (Subsingleton.elim (α := Unit) u ()) hu)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    simp [vectorι, vectorπ, Hom₂.mat]
  · intro b _ hb
    simp [comp_mat, vectorι, vectorπ, Hom₂.mat, Ne.symm hb]
  · simp

/-- The functors with one basis vector at different places have no natural transformation
between them. -/
theorem homOrthogonal_single : HomOrthogonal (single (X := X) (Y := Y)) := fun p q hpq =>
  ⟨fun η θ => hom₂_ext fun b c => by
    have h : ¬((single p).src b = (single q).src c ∧ (single p).tgt b = (single q).tgt c) :=
      fun h => hpq (Subtype.ext (Prod.ext h.1 h.2))
    rw [η.mat_eq_zero b c h, θ.mat_eq_zero b c h]⟩

theorem single_id_ne_zero (p : Place X Y) : 𝟙 (single p) ≠ 0 := fun h => by
  have h' := congrArg (fun t => t.mat () ()) h
  simp [id_mat] at h'

theorem single_scalar (p : Place X Y) (η : single p ⟶ single p) :
    ∃ c : k, η = c • 𝟙 (single p) := by
  refine ⟨η.mat () (), hom₂_ext fun b c => ?_⟩
  rw [smul_mat, id_mat, if_pos (Subsingleton.elim (α := Unit) b c), mul_one]
  exact congrArg₂ η.mat (Subsingleton.elim (α := Unit) b ()) (Subsingleton.elim (α := Unit) c ())

/-- A functor is the direct sum of the lines of its basis vectors. -/
theorem nonempty_decomposition (f : X ⟶ Y) : Nonempty (Decomposition single f) :=
  Decomposition.nonempty_of_orthonormal (place f) (vectorι f) (vectorπ f) (vectorι_π f)
    (fun _ _ h => vectorι_π_ne f h) (sum_vectorπ_ι f)

/-- The direct sum of finitely many functors: the disjoint union of their bases. -/
@[implicit_reducible]
def sumHom {n : ℕ} (f : Fin n → (X ⟶ Y)) : X ⟶ Y :=
  ⟨Σ j, (f j).basis, fun p => (f p.1).src p.2, fun p => (f p.1).tgt p.2,
    fun p => (f p.1).deg_tgt p.2⟩

/-- The inclusion of a summand. -/
def sumι {n : ℕ} (f : Fin n → (X ⟶ Y)) (j : Fin n) : f j ⟶ sumHom f :=
  ⟨fun b q => if (⟨j, b⟩ : Σ j, (f j).basis) = q then 1 else 0,
    fun b q h => if_neg fun e => h (by subst e; exact ⟨rfl, rfl⟩)⟩

/-- The projection on a summand. -/
def sumπ {n : ℕ} (f : Fin n → (X ⟶ Y)) (j : Fin n) : sumHom f ⟶ f j :=
  ⟨fun q b => if q = (⟨j, b⟩ : Σ j, (f j).basis) then 1 else 0,
    fun q b h => if_neg fun e => h (by subst e; exact ⟨rfl, rfl⟩)⟩

theorem sumι_π {n : ℕ} (f : Fin n → (X ⟶ Y)) (i j : Fin n) :
    sumι f i ≫ sumπ f j = if h : i = j then eqToHom (congrArg f h) else 0 := by
  ext b c
  refine (comp_mat _ _ b c).trans ((Finset.sum_eq_single (⟨i, b⟩ : Σ j, (f j).basis)
    (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
  · simp [sumι, Hom₂.mat, Ne.symm hq]
  · by_cases h : i = j
    · subst h
      simp only [sumι, sumπ, Hom₂.mat, if_true, one_mul]
      rw [dif_pos trivial]
      by_cases hbc : b = c
      · subst hbc
        simp [id_mat]
      · rw [if_neg (by intro e; cases e; exact hbc rfl)]
        simp [id_mat, hbc]
    · simp only [sumι, sumπ, Hom₂.mat, if_true, one_mul]
      rw [dif_neg h, if_neg (by intro e; cases e; exact h rfl)]
      rfl

instance instHasFiniteBiproducts : HasFiniteBiproducts (X ⟶ Y) where
  out n :=
    { has_biproduct := fun f => HasBiproduct.mk
        { bicone :=
            { pt := sumHom f
              π := sumπ f
              ι := sumι f
              ι_π := fun i j => (sumι_π f i j).trans (by congr) }
          isBilimit := isBilimitOfTotal _ (hom₂_ext fun p q => by
            obtain ⟨j, b⟩ := p
            rw [sum_mat, id_mat, Finset.sum_eq_single j]
            · rw [comp_mat, Finset.sum_eq_single b]
              · simp [sumι, sumπ, Hom₂.mat]
              · intro c _ hc
                simp only [sumπ, Hom₂.mat]
                rw [if_neg (by intro e; cases e; exact hc rfl), zero_mul]
              · simp
            · intro i _ hi
              rw [comp_mat]
              refine Finset.sum_eq_zero fun c _ => ?_
              simp only [sumπ, Hom₂.mat]
              rw [if_neg (by intro e; cases e; exact hi rfl), zero_mul]
            · simp) } }

/-- The category of functors between two graded 2-vector spaces is finite semisimple. -/
theorem isFiniteSemisimple_hom (X Y : GradedTwoVect k G) :
    Linear.IsFiniteSemisimple k (X ⟶ Y) := by
  have : IsFiniteSemisimpleCategory (X ⟶ Y) k :=
    isFiniteSemisimpleCategory_of_family
        (fun f g => (LocallyLinear.homFinite X Y).finiteDimensional_hom f g)
      homOrthogonal_single single_id_ne_zero single_scalar nonempty_decomposition
  exact FinSemisimpleLinCat.linearIsFiniteSemisimple_of_isFiniteSemisimpleCategory (X ⟶ Y)

/-- The 2-category of graded 2-vector spaces is locally additive. -/
theorem isLocallyAdditive : IsLocallyAdditive (GradedTwoVect k G) where
  homBiproducts _ _ := instHasFiniteBiproducts
  whiskerLeft_add f _ _ η θ := LocallyLinear.whiskerLeft_add (k := k) f η θ
  add_whiskerRight η θ h := LocallyLinear.add_whiskerRight (k := k) η θ h

end HigherFusion.GradedTwoVect

end
