import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.KanExtension.ColimitUnique

/-!
# Uniqueness of traces

The trace of an associative algebra in a symmetric monoidal infinity-category is unique up to
equivalence.

## Main results

* `InfinityCat.IsHochschildTrace.areNaturallyEquivalent`
* `InfinityCat.IsHochschildTrace.exists_equivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- A cone of pointed sets whose apex has one point and whose legs forget no point is determined
by its diagram. -/
theorem FinPtd.cone_ext {K : Type u} [Category.{0} K] {γ γ' : Join K (Fin 1) ⥤ FinPtd.{u}}
    (h : Join.inclLeft K (Fin 1) ⋙ γ = Join.inclLeft K (Fin 1) ⋙ γ')
    (h₁ : (γ.obj (.right 0)).card = 1) (h₁' : (γ'.obj (.right 0)).card = 1)
    (hγ : ∀ x i, γ.map (Join.edge x 0) i ≠ none) (hγ' : ∀ x i, γ'.map (Join.edge x 0) i ≠ none) :
    γ = γ' := by
  have hr : γ.obj (.right 0) = γ'.obj (.right 0) := ULift.ext _ _ (h₁.trans h₁'.symm)
  have ho : ∀ z, γ.obj z = γ'.obj z := by
    rintro (a | i)
    · exact Functor.congr_obj h a
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hr
  have key : ∀ {m m' n n' : FinPtd.{u}} (_ : m = m') (_ : n = n') (f : m ⟶ n) (f' : m' ⟶ n'),
      n.card = 1 → (∀ i, f i ≠ none) → (∀ i, f' i ≠ none) → HEq f f' := by
    rintro m _ n _ rfl rfl f f' hn hf hf'
    refine heq_of_eq (funext fun i ↦ ?_)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hf' i)
    rw [hj, hj']
    exact congrArg some (Fin.ext (by have := j.2; have := j'.2; omega))
  refine CategoryTheory.Functor.hext ho fun z z' f ↦ ?_
  rcases z with a | i <;> rcases z' with b | j
  · exact Functor.hcongr_hom h (ULift.down f)
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact key (ho _) hr _ _ h₁ (hγ a) (hγ' a)
  · exact (Join.false_of_right_to_left f).elim
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 _ := ULift.down_injective (Subsingleton.elim _ _)
    rw [γ.map_id, γ'.map_id, hr]

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V}
  {c c' : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V}

/-- All traces lie over the same cone of pointed sets. -/
theorem IsHochschildTrace.comp_eq (h : IsHochschildTrace q T c) (h' : IsHochschildTrace q T c') :
    c' ≫ q = c ≫ q := by
  obtain ⟨γ, hγ, h₁, hl⟩ := h.exists_legs
  obtain ⟨γ', hγ', h₁', hl'⟩ := h'.exists_legs
  obtain ⟨k, hk, -, hk₁, -⟩ := h.exists_folding
  obtain ⟨k', hk', -, hk₁', -⟩ := h'.exists_folding
  have e : nerveMap (Join.inclLeft _ _) ≫ c ≫ q = ι₁ ≫ nerveHomotopy DeltaN.circleFolding := by
    rw [← Category.assoc, ← hk₁, Category.assoc, hk]
    rfl
  have e' : nerveMap (Join.inclLeft _ _) ≫ c' ≫ q = ι₁ ≫ nerveHomotopy DeltaN.circleFolding := by
    rw [← Category.assoc, ← hk₁', Category.assoc, hk']
    rfl
  rw [hγ] at e ⊢
  rw [hγ'] at e' ⊢
  exact congrArg nerveMap (FinPtd.cone_ext (NerveCone.nerveMap_injective (e'.trans e.symm))
    h₁' h₁ hl' hl)

/-- **The cones of all traces of an associative algebra are equivalent.** -/
theorem IsHochschildTrace.areNaturallyEquivalent (h : IsHochschildTrace q T c)
    (h' : IsHochschildTrace q T c') : AreNaturallyEquivalent c c' := by
  obtain ⟨k, hk, hk₀, hk₁, hkc⟩ := h.exists_folding
  obtain ⟨k', hk', hk₀', hk₁', hkc'⟩ := h'.exists_folding
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨η, -, -, hη₀, hη₁, hηq, hη⟩ := hq.exists_homotopy_between_ends k k'
    (hk'.trans hk.symm) (hk₀'.trans hk₀.symm) hkc hkc'
  exact NerveCone.areNaturallyEquivalent_of_isColimitOver hq h.isColimitOver h'.isColimitOver
    (h.comp_eq h') η (hη₀.trans hk₁) (hη₁.trans hk₁')
    (hηq.trans (congrArg (fst _ _ ≫ ·) (congrArg (· ≫ q) hk₁))) hη

/-- **The trace of an associative algebra is unique up to equivalence.** -/
theorem IsHochschildTrace.exists_equivalence (h : IsHochschildTrace q T c)
    (h' : IsHochschildTrace q T c') :
    ∃ e : Edge (c.app _ (nerveEquiv.symm (Join.right 0)))
      (c'.app _ (nerveEquiv.symm (Join.right 0))), IsInvertibleEdge e := by
  obtain ⟨H, rfl, rfl, hH⟩ := h.areNaturallyEquivalent h'
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact ⟨Edge.mk _ (δ_one_component H _) (δ_zero_component H _),
    (isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hH _))⟩

end InfinityCat
