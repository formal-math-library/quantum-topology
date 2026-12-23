/-
The finite families of objects of a linear Gray category are direct sums of its objects.
-/
import Canon.Lemmas.Bicategory.DirectSum.Family
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extended
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Family.Inclusion

/-!
# Finite families are direct sums

* `FurtherProofs.GrayCategories.Family.directSum X`: a finite family of objects is their direct
  sum.
* `FurtherProofs.GrayCategories.Family.isAdditivelyDense_inclusion`: the inclusion of a linear
  Gray category in its finite families is additively dense.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.GrayCategories

open MultifusionClassification (IsAdditivelyDense)

variable {k : Type w} [Field k] {ι : Type}

namespace Family

variable {B : LinearTwoCat.{w, u} k} {X Y : Family B}

namespace Hom

/-- A matrix without entries is zero. -/
theorem isZero {F : Hom X Y} (h : ∀ s t, ¬F.place s t) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2 (funext fun p => (h _ _ p.left).elim)

/-- The 2-morphism between two matrices that have the same entries at common places. -/
def compare {F F' : Hom X Y} (h : ∀ p : Place F F', F.entry p.left = F'.entry p.right) : F ⟶ F' :=
  fun p => eqToHom (h p)

end Hom

/-- The inclusion of a member in a family. -/
abbrev inj (X : Family B) (s : Fin X.card) : Hom (single (X.obj s)) X where
  place _ t := s = t
  entry h := eqToHom (congrArg X.obj h)
  row h h' := h.symm.trans h'
  column _ _ := Subsingleton.elim _ _

/-- The projection of a family to a member. -/
abbrev proj (X : Family B) (s : Fin X.card) : Hom X (single (X.obj s)) where
  place t _ := t = s
  entry h := eqToHom (congrArg X.obj h)
  row _ _ := Subsingleton.elim _ _
  column h h' := h.trans h'.symm

/-- The inclusion of a member followed by the projection to it is an identity. -/
theorem inj_mul_proj (X : Family B) (s : Fin X.card) : (inj X s).mul (proj X s) = Hom.one _ :=
  Hom.ext_entry (fun _ _ => iff_of_true ⟨s, rfl, rfl⟩ (Subsingleton.elim _ _)) fun _ _ _ _ =>
    (Hom.entry_mul (F := inj X s) (G := proj X s) rfl rfl _).trans (Strict.comp_id _)

/-- The two ways round a member of a family. -/
theorem entry_proj_mul_inj (X : Family B) (s : Fin X.card)
    (p : Hom.Place (Hom.one X) ((proj X s).mul (inj X s))) :
    (Hom.one X).entry p.left = ((proj X s).mul (inj X s)).entry p.right := by
  obtain ⟨_, _, h, ⟨_, h', h''⟩⟩ := p
  exact (Hom.entry_comp_eqToHom (F := Hom.one X) h' h'' h).symm.trans
    (Hom.entry_mul (F := proj X s) (G := inj X s) h' h'' _).symm

/-- The projection of the identity of a family to a member. -/
noncomputable abbrev unit (X : Family B) (s : Fin X.card) : Hom.one X ⟶ (proj X s).mul (inj X s) :=
  Hom.compare (entry_proj_mul_inj X s)

/-- The inclusion of a member in the identity of a family. -/
noncomputable abbrev counit (X : Family B) (s : Fin X.card) :
    (proj X s).mul (inj X s) ⟶ Hom.one X :=
  Hom.compare fun p => (entry_proj_mul_inj X s ⟨p.src, p.tgt, p.right, p.left⟩).symm

/-- The identity of a family is the sum of the projections to its members. -/
theorem sum_unit_counit (X : Family B) : ∑ s, unit X s ≫ counit X s = 𝟙 (Hom.one X) := by
  funext ⟨t, t', h, h'⟩
  obtain rfl : t = t' := h
  refine (Finset.sum_apply (M := fun p : Hom.Place (Hom.one X) (Hom.one X) =>
    ((Hom.one X).entry p.left ⟶ (Hom.one X).entry p.right)) _ _ _).trans ?_
  rw [Finset.sum_eq_single t]
  · exact (Hom.comp_apply (unit X t) (counit X t) rfl ⟨0, rfl, rfl⟩ h').trans (eqToHom_trans _ _)
  · exact fun s _ hs => Hom.comp_apply_of_not (unit X s) (counit X s) fun ⟨_, e, _⟩ => hs e.symm
  · exact fun e => (e (Finset.mem_univ t)).elim

/-- Each member is a retract of the identity of a family. -/
theorem counit_comp_unit (X : Family B) (s : Fin X.card) :
    counit X s ≫ unit X s = 𝟙 ((proj X s).mul (inj X s)) := by
  funext ⟨t, t', h, h'⟩
  have e : (Hom.one X).place t t' := by
    obtain ⟨_, h₁, h₂⟩ := h
    exact h₁.trans h₂
  exact (Hom.comp_apply (counit X s) (unit X s) h e h').trans (eqToHom_trans _ _)

/-- A finite family of objects is their direct sum. -/
noncomputable def directSum (X : Family B) :
    FamilyDirectSum (B := (core B).toTwoCat.Obj) fun s => single (X.obj s) where
  pt := X
  π := proj X
  incl := inj X
  unit s := eqToIso (C := Hom _ _) (inj_mul_proj X s)
  orth {s t} h := Hom.isZero (F := (inj X s).mul (proj X t)) fun _ _ ⟨_, h₁, h₂⟩ =>
    h (h₁.trans h₂)
  split := unit X
  merge := counit X
  merge_split := counit_comp_unit X
  total := sum_unit_counit X

/-- A matrix with at most one row and at most one column is a sum of 1-morphisms of `B`. -/
theorem exists_sum {x y : B} (F : Hom (single x) (single y)) :
    ∃ (n : ℕ) (f : Fin n → (x ⟶ y)) (s : ∀ t, F ⟶ Hom.single (f t)) (r : ∀ t, Hom.single (f t) ⟶ F),
      ∑ t, s t ≫ r t = 𝟙 F := by
  by_cases p : F.place 0 0
  · have h : F = Hom.single (F.entry p) := by
      refine Hom.ext_entry (fun s t => iff_of_true ?_ trivial) fun s t _ _ => ?_
      · rwa [Subsingleton.elim s 0, Subsingleton.elim t 0]
      · obtain rfl : s = 0 := Subsingleton.elim _ _
        obtain rfl : t = 0 := Subsingleton.elim _ _
        rfl
    exact ⟨1, fun _ => F.entry p, fun _ => eqToHom h, fun _ => eqToHom h.symm,
      (Fin.sum_univ_one _).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))⟩
  · refine ⟨0, Fin.elim0, fun t => t.elim0, fun t => t.elim0,
      (Hom.isZero fun s t => ?_).eq_of_src _ _⟩
    rwa [Subsingleton.elim s 0, Subsingleton.elim t 0]

/-- The 2-morphisms between matrices with one entry are the 2-morphisms between the entries. -/
theorem singleFunctor_bijective (x y : B) :
    (singleFunctor x y).Full ∧ (singleFunctor x y).Faithful := by
  refine ⟨⟨fun {f g} θ => ⟨θ ⟨0, 0, trivial, trivial⟩, funext fun ⟨s, t, _, _⟩ => ?_⟩⟩,
    ⟨fun h => congrFun h ⟨0, 0, trivial, trivial⟩⟩⟩
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : t = 0 := Subsingleton.elim _ _
  rfl

section

variable (D : LinearGrayCat.{w, u} k ι)

/-- The inclusion of a linear Gray category in its finite families is bijective on 2-morphisms. -/
theorem inclusion_bijective {i j : ι} (x y : D.hom i j) :
    (((inclusion.app D).fn i j).map x y).Full ∧ (((inclusion.app D).fn i j).map x y).Faithful :=
  singleFunctor_bijective x y

/-- The inclusion of a linear Gray category in its finite families is additively dense. -/
theorem isAdditivelyDense_inclusion : IsAdditivelyDense (inclusion.app D) where
  exists_sum := exists_sum
  generates _ _ X := ⟨X.card, X.obj, proj X, inj X, unit X, counit X, sum_unit_counit X⟩

end

end Family

end FurtherProofs.GrayCategories
