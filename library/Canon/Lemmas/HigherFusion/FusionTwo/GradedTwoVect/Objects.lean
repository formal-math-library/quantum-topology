/-
Direct sums and simple objects of graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Adjoints
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Direct sums and simple objects of graded 2-vector spaces

The disjoint union of the summands is a direct sum, and the simple objects are the graded
2-vector spaces with one summand, one for each degree up to equivalence.

## Main results

* `HigherFusion.GradedTwoVect.hasFiniteDirectSums`: direct sums and a zero object.
* `HigherFusion.GradedTwoVect.simple_id_of_unique`: one summand gives a simple object.
* `HigherFusion.GradedTwoVect.card_of_simple_id`: a simple object has one summand.
* `HigherFusion.GradedTwoVect.finite_equivalenceClasses`: finitely many simple objects when the
  set of degrees is finite.
-/

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y : GradedTwoVect k G}

/-- A functor without basis vectors is zero. -/
theorem isZero_of_isEmpty {f : X ⟶ Y} (h : IsEmpty f.basis) : IsZero f := by
  rw [IsZero.iff_id_eq_zero]
  ext b c
  exact h.elim b

/-- The disjoint union of the summands. -/
@[implicit_reducible]
def sumObj (X Y : GradedTwoVect k G) : GradedTwoVect k G :=
  ⟨X.ι ⊕ Y.ι, Sum.elim X.deg Y.deg⟩

variable (X Y) in
/-- The inclusion of the first summands. -/
@[implicit_reducible]
def sumInl : X ⟶ sumObj X Y := ⟨X.ι, id, Sum.inl, fun _ => rfl⟩

variable (X Y) in
/-- The inclusion of the second summands. -/
@[implicit_reducible]
def sumInr : Y ⟶ sumObj X Y := ⟨Y.ι, id, Sum.inr, fun _ => rfl⟩

/-- An injective inclusion followed by its transpose is the identity. -/
theorem nonempty_comp_transpose_iso {f : X ⟶ Y} (e : f.basis ≃ X.ι) (hs : ∀ b, f.src b = e b)
    (ht : Function.Injective f.tgt) : Nonempty (f ≫ transpose f ≅ 𝟙 X) :=
  ⟨relabel
    { toFun := fun p => e p.fst
      invFun := fun x => Meet.mk (e.symm x) (e.symm x) rfl
      left_inv := fun p =>
        Meet.ext (e.symm_apply_apply _) ((e.symm_apply_apply _).trans (ht p.meet))
      right_inv := fun x => e.apply_symm_apply x }
    (fun p => (hs p.fst).symm)
    (fun p => ((hs p.fst).symm.trans (congrArg f.src (ht p.meet))))⟩

variable (X Y) in
/-- The identity of a disjoint union is the sum of the two idempotents. -/
def sumBicone :
    BinaryBicone (transpose (sumInl X Y) ≫ sumInl X Y) (transpose (sumInr X Y) ≫ sumInr X Y) where
  pt := 𝟙 (sumObj X Y)
  fst := ⟨fun z p => if Sum.inl p.fst = z then 1 else 0, fun z p h => if_neg fun e =>
    h ⟨e.symm, e.symm.trans (congrArg Sum.inl p.meet)⟩⟩
  snd := ⟨fun z p => if Sum.inr p.fst = z then 1 else 0, fun z p h => if_neg fun e =>
    h ⟨e.symm, e.symm.trans (congrArg Sum.inr p.meet)⟩⟩
  inl := ⟨fun p z => if Sum.inl p.fst = z then 1 else 0, fun p z h => if_neg fun e =>
    h ⟨e, (congrArg Sum.inl p.meet).symm.trans e⟩⟩
  inr := ⟨fun p z => if Sum.inr p.fst = z then 1 else 0, fun p z h => if_neg fun e =>
    h ⟨e, (congrArg Sum.inr p.meet).symm.trans e⟩⟩
  inl_fst := by
    ext p q
    refine (comp_mat _ _ p q).trans ((Finset.sum_eq_single (Sum.inl p.fst : X.ι ⊕ Y.ι)
      (fun c _ hc => by simp [Hom₂.mat, Ne.symm hc])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    simp only [Hom₂.mat, if_true, one_mul]
    by_cases h : p = q
    · subst h
      simp [id_mat]
    · have h' : ¬(Sum.inl q.fst : X.ι ⊕ Y.ι) = Sum.inl p.fst := fun e =>
        h (Meet.ext (Sum.inl_injective e).symm
          (p.meet.symm.trans ((Sum.inl_injective e).symm.trans q.meet)))
      simp [id_mat, h, h']
  inl_snd := by
    ext p q
    refine (comp_mat _ _ p q).trans ((Finset.sum_eq_single (Sum.inl p.fst : X.ι ⊕ Y.ι)
      (fun c _ hc => by simp [Hom₂.mat, Ne.symm hc])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    simp [Hom₂.mat]
  inr_fst := by
    ext p q
    refine (comp_mat _ _ p q).trans ((Finset.sum_eq_single (Sum.inr p.fst : X.ι ⊕ Y.ι)
      (fun c _ hc => by simp [Hom₂.mat, Ne.symm hc])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    simp [Hom₂.mat]
  inr_snd := by
    ext p q
    refine (comp_mat _ _ p q).trans ((Finset.sum_eq_single (Sum.inr p.fst : X.ι ⊕ Y.ι)
      (fun c _ hc => by simp [Hom₂.mat, Ne.symm hc])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    simp only [Hom₂.mat, if_true, one_mul]
    by_cases h : p = q
    · subst h
      simp [id_mat]
    · have h' : ¬(Sum.inr q.fst : X.ι ⊕ Y.ι) = Sum.inr p.fst := fun e =>
        h (Meet.ext (Sum.inr_injective e).symm
          (p.meet.symm.trans ((Sum.inr_injective e).symm.trans q.meet)))
      simp [id_mat, h, h']

variable (X Y) in
/-- The disjoint union is a direct sum. -/
theorem exists_binaryDirectSum_pt : ∃ S : BinaryDirectSum X Y, S.pt = sumObj X Y := by
  obtain ⟨e₁⟩ := nonempty_comp_transpose_iso (f := sumInl X Y) (Equiv.refl _) (fun _ => rfl)
    Sum.inl_injective
  obtain ⟨e₂⟩ := nonempty_comp_transpose_iso (f := sumInr X Y) (Equiv.refl _) (fun _ => rfl)
    Sum.inr_injective
  refine ⟨⟨sumObj X Y, sumInl X Y, sumInr X Y, transpose (sumInl X Y), transpose (sumInr X Y),
    e₁, e₂, isZero_of_isEmpty ⟨fun p => Sum.inl_ne_inr p.meet⟩,
    isZero_of_isEmpty ⟨fun p => Sum.inr_ne_inl p.meet⟩, sumBicone X Y,
    isBinaryBilimitOfTotal _ (hom₂_ext fun z w => ?_), Iso.refl _⟩, rfl⟩
  rw [add_mat]
  rcases z with x | y
  · refine (congrArg₂ (· + ·) ((comp_mat _ _ _ w).trans (Finset.sum_eq_single
      (Meet.mk x x rfl) (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ _) h)))
      ((comp_mat _ _ _ w).trans (Finset.sum_eq_zero fun c _ => ?_))).trans ?_
    · have : ¬(Sum.inl c.fst : X.ι ⊕ Y.ι) = Sum.inl x := fun e =>
        hc (Meet.ext (Sum.inl_injective e) (c.meet.symm.trans (Sum.inl_injective e)))
      simp [sumBicone, Hom₂.mat, this]
    · simp [sumBicone, Hom₂.mat]
    · refine Eq.trans ?_ (id_mat _ _ w).symm
      simp [sumBicone, Hom₂.mat]
      congr
  · refine (congrArg₂ (· + ·) ((comp_mat _ _ _ w).trans (Finset.sum_eq_zero fun c _ => ?_))
      ((comp_mat _ _ _ w).trans (Finset.sum_eq_single (Meet.mk y y rfl) (fun c _ hc => ?_)
        (fun h => absurd (Finset.mem_univ _) h)))).trans ?_
    · simp [sumBicone, Hom₂.mat]
    · have : ¬(Sum.inr c.fst : X.ι ⊕ Y.ι) = Sum.inr y := fun e =>
        hc (Meet.ext (Sum.inr_injective e) (c.meet.symm.trans (Sum.inr_injective e)))
      simp [sumBicone, Hom₂.mat, this]
    · refine Eq.trans ?_ (id_mat _ _ w).symm
      simp [sumBicone, Hom₂.mat]
      congr

variable (X Y) in
/-- Two objects have a direct sum. -/
theorem nonempty_binaryDirectSum : Nonempty (BinaryDirectSum X Y) :=
  (exists_binaryDirectSum_pt X Y).elim fun S _ => ⟨S⟩

/-- Graded 2-vector spaces have a zero object and direct sums. -/
theorem hasFiniteDirectSums : HasFiniteDirectSums (GradedTwoVect k G) where
  toIsLocallyAdditive := isLocallyAdditive
  exists_isZero := ⟨⟨PEmpty, fun e => e.elim⟩, isZero_of_isEmpty ⟨fun e => PEmpty.elim e⟩⟩
  nonempty_binaryDirectSum := nonempty_binaryDirectSum

/-- A functor with exactly one basis vector is a simple functor. -/
theorem simple_of_unique (f : X ⟶ Y) [Unique f.basis] : Simple f :=
  have := (isSemisimple_of_forall_decomposition homOrthogonal_single single_scalar
    single_id_ne_zero nonempty_decomposition).2.1 (place f default)
  Simple.of_iso (relabel (f := f) (g := single (place f default)) (Equiv.ofUnique _ Unit)
    (fun b => congrArg f.src (Unique.eq_default b).symm)
    (fun b => congrArg f.tgt (Unique.eq_default b).symm))

/-- An object with one summand is simple. -/
theorem simple_id_of_unique (X : GradedTwoVect k G) [Unique X.ι] : Simple (𝟙 X) :=
  @simple_of_unique _ _ _ X X (𝟙 X) (inferInstanceAs (Unique X.ι))

/-- A simple object has exactly one summand. -/
theorem card_of_simple_id (X : GradedTwoVect k G) (h : Simple (𝟙 X)) :
    Fintype.card X.ι = 1 := by
  obtain ⟨p, ⟨e⟩⟩ := (isSemisimple_of_forall_decomposition homOrthogonal_single single_scalar
    single_id_ne_zero nonempty_decomposition).2.2.2 (𝟙 X) h
  have hne : Nonempty X.ι := by
    by_contra hX
    exact (Simple.not_isZero (𝟙 X))
      (isZero_of_isEmpty ⟨fun x => hX ⟨x⟩⟩)
  refine Fintype.card_eq_one_iff.2 ⟨hne.some, fun y => ?_⟩
  by_contra hy
  have hc : ∀ η : 𝟙 X ⟶ 𝟙 X, ∃ c : k, η = c • 𝟙 _ := fun η => by
    obtain ⟨c, hc⟩ := single_scalar p (e.inv ≫ η ≫ e.hom)
    refine ⟨c, ?_⟩
    have := congrArg (fun t => e.hom ≫ t ≫ e.inv) hc
    simpa using this
  let η : 𝟙 X ⟶ 𝟙 X :=
    ⟨fun a b => if a = b ∧ a = y then 1 else 0, fun _ _ h => if_neg fun e => h ⟨e.1, e.1⟩⟩
  obtain ⟨c, hc⟩ := hc η
  have h₁ := congrArg (fun t : 𝟙 X ⟶ 𝟙 X => t.mat y y) hc
  have h₂ := congrArg (fun t : 𝟙 X ⟶ 𝟙 X => t.mat hne.some hne.some) hc
  simp only [smul_mat] at h₁ h₂
  rw [id_mat, if_pos rfl, mul_one] at h₁ h₂
  simp only [η, Hom₂.mat, and_self, if_true] at h₁
  simp only [η, Hom₂.mat, true_and, if_neg (Ne.symm hy)] at h₂
  exact one_ne_zero (h₁.trans h₂.symm)

/-- Two objects whose summands correspond, degree by degree, are equivalent. -/
theorem nonempty_equivalence (e : X.ι ≃ Y.ι) (he : ∀ x, Y.deg (e x) = X.deg x) :
    Nonempty (Bicategory.Equivalence X Y) := by
  obtain ⟨u⟩ := nonempty_comp_transpose_iso (f := reindex e he) (Equiv.refl _) (fun _ => rfl)
    e.injective
  obtain ⟨c⟩ := nonempty_comp_transpose_iso (f := transpose (reindex e he)) e (fun _ => rfl)
    Function.injective_id
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u.symm c⟩

variable (k G) in
/-- Over a finite set of degrees there are finitely many simple objects up to equivalence. -/
theorem finite_equivalenceClasses [Finite G] :
    Finite (Quot fun X Y : {X : GradedTwoVect k G // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  refine Finite.of_surjective (fun g : G => Quot.mk _ ⟨⟨Unit, fun _ => g⟩,
    @simple_id_of_unique k _ G _ (inferInstanceAs (Unique Unit))⟩) fun q => ?_
  induction q using Quot.ind with
  | mk X =>
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 (card_of_simple_id X.1 X.2)
    refine ⟨X.1.deg x, Quot.sound (nonempty_equivalence ?_ ?_)⟩
    · exact ⟨fun _ => x, fun _ => (), fun _ => rfl, fun y => (hx y).symm⟩
    · exact fun _ => rfl

end HigherFusion.GradedTwoVect

end
