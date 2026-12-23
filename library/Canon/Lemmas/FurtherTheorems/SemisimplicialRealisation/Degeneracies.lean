/-
Degenerate simplices adjoined to a semisimplicial space.
-/
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Mathlib.Topology.Constructions

/-!
# Semisimplicial spaces with degenerate simplices

A semisimplicial space gives a simplicial space whose simplices are its own with a surjection onto
the vertices.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.along φ a`: the simplex with the vertices `φ i` of `a`.
* `FurtherTheorems.SemisimplicialRealisation.withDegeneracies A`: the simplicial space.
-/

open CategoryTheory Limits Opposite SemiSimplexCategory

noncomputable section

namespace FurtherTheorems.SemisimplicialRealisation

variable (A : SemiSimplicialObject TopCat.{0})

/-- The simplices of `A` with a surjection from `n` onto the vertices. -/
abbrev Degenerate (n : SimplexCategory) : Type :=
  Σ i : Σ q : SemiSimplexCategory, {f : n ⟶ toSimplexCategory.obj q // Epi f}, A.obj (op i.1)

variable {A} {m n : SimplexCategory} {q q' r : SemiSimplexCategory}

/-- A map of simplices is a surjection followed by an injection. -/
theorem exists_comp_eq (φ : n ⟶ toSimplexCategory.obj r) :
    ∃ (q : SemiSimplexCategory) (f : n ⟶ toSimplexCategory.obj q) (ε : q ⟶ r),
      Epi f ∧ f ≫ toSimplexCategory.map ε = φ := by
  have h₁ : Mono (image.ι φ) := inferInstance
  have h₂ : Epi (factorThruImage φ) := inferInstance
  refine ⟨⟨(image φ).len⟩, factorThruImage φ, @homOfMono ⟨(image φ).len⟩ r (image.ι φ) h₁, h₂, ?_⟩
  exact (congrArg (factorThruImage φ ≫ ·) (@toSimplexCategory_map_homOfMono ⟨(image φ).len⟩ r
    (image.ι φ) h₁)).trans (image.fac φ)

/-- Two factorisations of a map of simplices into a surjection and an injection agree. -/
theorem mk_eq_mk_of_comp_eq (f : n ⟶ toSimplexCategory.obj q) (hf : Epi f) (ε : q ⟶ r)
    (f' : n ⟶ toSimplexCategory.obj q') (hf' : Epi f') (ε' : q' ⟶ r)
    (h : f ≫ toSimplexCategory.map ε = f' ≫ toSimplexCategory.map ε') (a : A.obj (op r)) :
    (⟨⟨q, f, hf⟩, A.map ε.op a⟩ : Degenerate A n) = ⟨⟨q', f', hf'⟩, A.map ε'.op a⟩ := by
  have e : toSimplexCategory.obj q = toSimplexCategory.obj q' :=
    (SimplexCategory.image_eq rfl).symm.trans (SimplexCategory.image_eq h.symm)
  obtain rfl : q = q' := SemiSimplexCategory.ext (congrArg SimplexCategory.len e)
  have hs := SimplexCategory.epi_iff_surjective.1 hf
  have hs' := SimplexCategory.epi_iff_surjective.1 hf'
  obtain rfl : ε = ε' := by
    refine SemiSimplexCategory.hom_ext (OrderEmbedding.range_inj.1 ?_)
    have h' := congrArg (fun g : n ⟶ toSimplexCategory.obj r ↦ Set.range g.toOrderHom) h
    exact (hs.range_comp _).symm.trans (h'.trans (hs'.range_comp _))
  obtain rfl := (cancel_mono _).1 h
  rfl

/-- The simplex with the vertices `φ i` of `a`. -/
def along (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r)) : Degenerate A n :=
  ⟨⟨(exists_comp_eq φ).choose, (exists_comp_eq φ).choose_spec.choose,
    (exists_comp_eq φ).choose_spec.choose_spec.choose_spec.1⟩,
      A.map (exists_comp_eq φ).choose_spec.choose_spec.choose.op a⟩

/-- The simplex with some of the vertices of `a`, from a factorisation. -/
theorem along_comp_eq_mk (f : n ⟶ toSimplexCategory.obj q) (hf : Epi f) (ε : q ⟶ r)
    (a : A.obj (op r)) :
    along (f ≫ toSimplexCategory.map ε) a = ⟨⟨q, f, hf⟩, A.map ε.op a⟩ :=
  mk_eq_mk_of_comp_eq _ _ _ _ _ _
    (exists_comp_eq (f ≫ toSimplexCategory.map ε)).choose_spec.choose_spec.choose_spec.2 a

/-- The simplex with all vertices. -/
theorem along_eq_mk (f : n ⟶ toSimplexCategory.obj q) (hf : Epi f) (a : A.obj (op q)) :
    along f a = ⟨⟨q, f, hf⟩, a⟩ := by
  have h := along_comp_eq_mk f hf (𝟙 q) a
  rwa [toSimplexCategory.map_id, Category.comp_id, op_id, A.map_id] at h

/-- The simplex with some of the vertices of a face. -/
theorem along_map (φ : n ⟶ toSimplexCategory.obj q) (ε : q ⟶ r) (a : A.obj (op r)) :
    along φ (A.map ε.op a) = along (φ ≫ toSimplexCategory.map ε) a := by
  obtain ⟨p, f, δ, hf, rfl⟩ := exists_comp_eq φ
  rw [along_comp_eq_mk f hf, Category.assoc, ← toSimplexCategory.map_comp, along_comp_eq_mk f hf,
    op_comp, A.map_comp]
  rfl

/-- The simplex with some of the vertices depends continuously on the simplex. -/
theorem continuous_along (φ : n ⟶ toSimplexCategory.obj r) :
    Continuous fun a : A.obj (op r) ↦ along φ a := by
  obtain ⟨p, f, δ, hf, rfl⟩ := exists_comp_eq φ
  simp only [along_comp_eq_mk f hf]
  exact continuous_sigmaMk.comp (A.map δ.op).hom.continuous

/-- Some of the vertices of the simplex with some of the vertices of `a`. -/
theorem along_along (α : m ⟶ n) (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r)) :
    along (α ≫ (along φ a).1.2.1) (along φ a).2 = along (α ≫ φ) a := by
  obtain ⟨p, f, δ, hf, rfl⟩ := exists_comp_eq φ
  rw [along_comp_eq_mk f hf, along_map, Category.assoc]

variable (A) in
/-- The simplicial space of the simplices of `A` with surjections onto the vertices. -/
def withDegeneracies : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj n := TopCat.of (Degenerate A n.unop)
  map α := TopCat.ofHom ⟨fun x ↦ along (α.unop ≫ x.1.2.1) x.2,
    continuous_sigma fun i ↦ continuous_along (α.unop ≫ i.2.1)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦
    (congrArg (along · x.2) (Category.id_comp x.1.2.1)).trans (along_eq_mk _ x.1.2.2 x.2)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun x ↦
    (congrArg (along · x.2) (Category.assoc β.unop α.unop x.1.2.1)).trans
      (along_along β.unop (α.unop ≫ x.1.2.1) x.2).symm

end FurtherTheorems.SemisimplicialRealisation
