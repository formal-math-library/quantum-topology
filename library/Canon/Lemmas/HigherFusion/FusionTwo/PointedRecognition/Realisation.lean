/-
Graded 2-vector spaces of basis vectors realised in a linear category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Realising functors of graded 2-vector spaces in a linear category

A family `L` of objects of a linear category `C` indexed by the places between two graded 2-vector
spaces extends to a linear functor on the functors between them, `f ↦ ⨁ b, L (place f b)`, which
is an equivalence when the family is Hom-orthogonal, has scalar endomorphisms and every object is
a finite sum of its members.

## Main definitions and results

* `HigherFusion.GradedTwoVect.realisation`: the functor.
* `HigherFusion.GradedTwoVect.isEquivalence_realisation`: the criterion.
* `HigherFusion.GradedTwoVect.place_eq`: vectors joined by a nonzero entry have one place.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type w} {X Y : GradedTwoVect k G}

/-- Basis vectors joined by a nonzero entry have one place. -/
theorem place_eq {f g : X ⟶ Y} (η : f ⟶ g) {b : f.basis} {c : g.basis} (h : η.mat b c ≠ 0) :
    place f b = place g c :=
  Subtype.ext (Prod.ext (η.ends h).1 (η.ends h).2)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  (L : Place X Y → C)

/-- The matrix entry of a realised natural transformation. -/
def realisationEntry {f g : X ⟶ Y} (η : f ⟶ g) (b : f.basis) (c : g.basis) :
    L (place f b) ⟶ L (place g c) :=
  if h : place f b = place g c then η.mat b c • eqToHom (congrArg L h) else 0

omit [HasFiniteBiproducts C] in
theorem realisationEntry_comp {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (b : f.basis)
    (c : g.basis) (d : h.basis) :
    realisationEntry L η b c ≫ realisationEntry L θ c d =
      if hbd : place f b = place h d then
        (η.mat b c * θ.mat c d) • eqToHom (congrArg L hbd) else 0 := by
  by_cases h₀ : η.mat b c * θ.mat c d = 0
  · rw [h₀]
    rcases mul_eq_zero.1 h₀ with h | h <;> · unfold realisationEntry; split_ifs <;> simp [h]
  · have h₁ := place_eq η (left_ne_zero_of_mul h₀)
    have h₂ := place_eq θ (right_ne_zero_of_mul h₀)
    rw [realisationEntry, realisationEntry, dif_pos h₁, dif_pos h₂, dif_pos (h₁.trans h₂),
      Linear.smul_comp, Linear.comp_smul, smul_smul, eqToHom_trans]

omit [HasFiniteBiproducts C] in
theorem realisationEntry_add {f g : X ⟶ Y} (η θ : f ⟶ g) :
    realisationEntry L (η + θ) = fun b c => realisationEntry L η b c + realisationEntry L θ b c := by
  funext b c
  simp only [realisationEntry, add_mat, add_smul]
  split_ifs <;> simp

omit [HasFiniteBiproducts C] in
theorem realisationEntry_smul {f g : X ⟶ Y} (r : k) (η : f ⟶ g) :
    realisationEntry L (r • η) = fun b c => r • realisationEntry L η b c := by
  funext b c
  simp only [realisationEntry, smul_mat]
  split_ifs <;> simp [smul_smul]

/-- The functor sending a functor of graded 2-vector spaces to the sum of the objects of its
basis vectors and a natural transformation to its matrix. -/
@[implicit_reducible]
def realisation : (X ⟶ Y) ⥤ C where
  obj f := ⨁ fun b : f.basis => L (place f b)
  map η := biproduct.matrix (realisationEntry L η)
  map_id f := by
    refine biproduct.hom_ext _ _ fun c => biproduct.hom_ext' _ _ fun b => ?_
    rw [biproduct.matrix_π, biproduct.ι_desc, Category.id_comp, biproduct.ι_π]
    by_cases h : b = c
    · subst h
      rw [realisationEntry, dif_pos rfl, dif_pos rfl, id_mat, if_pos rfl]
      simp
    · rw [dif_neg h, realisationEntry, id_mat, if_neg h]
      split_ifs <;> simp
  map_comp {f g h} η θ := by
    refine biproduct.hom_ext _ _ fun d => biproduct.hom_ext' _ _ fun b => ?_
    rw [biproduct.matrix_π, biproduct.ι_desc, Category.assoc, biproduct.matrix_π,
      biproduct.ι_matrix_assoc, biproduct.lift_desc]
    simp only [realisationEntry_comp]
    rw [realisationEntry, comp_mat]
    split_ifs <;> simp [Finset.sum_smul]

theorem realisation_map_component {f g : X ⟶ Y} (η : f ⟶ g) (b : f.basis) (c : g.basis) :
    biproduct.ι (fun b : f.basis => L (place f b)) b ≫ (realisation L).map η ≫
        biproduct.π (fun c : g.basis => L (place g c)) c = realisationEntry L η b c :=
  biproduct.matrix_components _ _ _

instance realisation_additive : (realisation L).Additive where
  map_add {f g η θ} := by
    change biproduct.matrix _ = biproduct.matrix _ + biproduct.matrix _
    refine biproduct.hom_ext' _ _ fun b => biproduct.hom_ext _ _ fun c => ?_
    simp [realisationEntry_add]

instance realisation_linear : (realisation L).Linear k where
  map_smul {f g} η r := by
    change biproduct.matrix _ = r • biproduct.matrix _
    refine biproduct.hom_ext' _ _ fun b => biproduct.hom_ext _ _ fun c => ?_
    simp [realisationEntry_smul]

/-- The realisation of a functor with one basis vector is the object of its place. -/
def realisationSingle (p : Place X Y) : (realisation L).obj (single p) ≅ L p :=
  letI : Unique (single p).basis := inferInstanceAs (Unique Unit)
  biproductUniqueIso fun b : (single p).basis => L (place (single p) b)

variable {L}

/-- The realisation of a Hom-orthogonal family of nonzero objects is faithful. -/
theorem realisation_faithful (h0 : ∀ p, 𝟙 (L p) ≠ 0) : (realisation L).Faithful where
  map_injective {f g η θ} h := by
    ext b c
    by_cases hp : place f b = place g c
    · have h' : realisationEntry L η b c = realisationEntry L θ b c := by
        rw [← realisation_map_component, h, realisation_map_component]
      rw [realisationEntry, realisationEntry, dif_pos hp, dif_pos hp, ← sub_eq_zero,
        ← sub_smul, smul_eq_zero, sub_eq_zero] at h'
      refine h'.resolve_right fun h'' => h0 (place f b) ?_
      have h3 := congrArg (fun t => t ≫ eqToHom (congrArg L hp.symm)) h''
      simpa using h3
    · rw [not_imp_comm.1 (place_eq η) hp, not_imp_comm.1 (place_eq θ) hp]

/-- The realisation of a Hom-orthogonal family with scalar endomorphisms is full. -/
theorem realisation_full (o : HomOrthogonal L) (hs : ∀ p (φ : L p ⟶ L p), ∃ c : k, φ = c • 𝟙 (L p)) :
    (realisation L).Full where
  map_surjective {f g} φ := by
    let e : ∀ (b : f.basis) (c : g.basis), L (place f b) ⟶ L (place g c) := fun b c =>
      biproduct.ι (fun b : f.basis => L (place f b)) b ≫ φ ≫
        biproduct.π (fun c : g.basis => L (place g c)) c
    let m : f.basis → g.basis → k := fun b c =>
      if h : place f b = place g c then
        (hs _ (e b c ≫ eqToHom (congrArg L h.symm))).choose else 0
    refine ⟨⟨m, fun b c h => dif_neg fun hp : place f b = place g c => h ⟨congrArg (fun q => q.1.1) hp, congrArg (fun q => q.1.2) hp⟩⟩, ?_⟩
    refine biproduct.hom_ext _ _ fun c => biproduct.hom_ext' _ _ fun b => ?_
    rw [realisation_map_component, realisationEntry]
    by_cases h : place f b = place g c
    · rw [dif_pos h]
      have hc := (hs _ (e b c ≫ eqToHom (congrArg L h.symm))).choose_spec
      change m b c • _ = e b c
      simp only [m, dif_pos h]
      have hc' := congrArg (fun t => t ≫ eqToHom (congrArg L h)) hc
      simpa using hc'.symm
    · rw [dif_neg h]
      exact (o.eq_zero h _).symm

/-- A family that is Hom-orthogonal, nonzero, with scalar endomorphisms and of which every object
is a finite sum has an equivalence as realisation. -/
theorem isEquivalence_realisation (o : HomOrthogonal L) (h0 : ∀ p, 𝟙 (L p) ≠ 0)
    (hs : ∀ p (φ : L p ⟶ L p), ∃ c : k, φ = c • 𝟙 (L p))
    (hdec : ∀ Z : C, Nonempty (Decomposition L Z)) : (realisation L).IsEquivalence where
  faithful := realisation_faithful h0
  full := realisation_full o hs
  essSurj := ⟨fun Z => by
    obtain ⟨d⟩ := hdec Z
    let f : X ⟶ Y := ⟨Fin d.n, fun j => (d.idx j).1.1, fun j => (d.idx j).1.2, fun j => (d.idx j).2⟩
    refine ⟨f, ⟨⟨biproduct.desc d.ι, biproduct.lift d.π, ?_, ?_⟩⟩⟩
    · change biproduct.desc (f := fun j => L (d.idx j)) d.ι ≫ biproduct.lift d.π = 𝟙 _
      refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
      simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.comp_id]
      rw [biproduct.ι_π]
      by_cases h : i = j
      · subst h
        rw [dif_pos rfl]
        exact d.ι_π i
      · rw [dif_neg h]
        exact d.ι_π_ne i j h
    · exact biproduct.lift_desc.trans d.total⟩

end HigherFusion.GradedTwoVect

end
