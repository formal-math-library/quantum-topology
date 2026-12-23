import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Colimits in a set

The fibres of a category of elements are sets, as infinity-categories.  In a set every cocone on
a diagram that has a vertex is a colimit cocone.

## Main results

* `InfinityCat.fibreElementsToNerve`: the fibre over `b` is the nerve of a discrete order.
* `InfinityCat.isColimitCocone_fibre_nerveMap_π`: cocones in the fibre are colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B : Type u} [Category.{0} B] (F : B ⥤ Type u) (b : B)

/-- The one-element subsets of the value of `F` at `b`.  Ordered by inclusion they are the
elements of this set with the discrete order. -/
abbrev Singletons : Type u :=
  {s : Set (F.obj b) // ∃ a, s = {a}}

variable {F b} in
/-- The order of the one-element subsets is discrete. -/
theorem Singletons.eq_of_le {s t : Singletons F b} (h : s ≤ t) : s = t := by
  obtain ⟨_, a, rfl⟩ := s
  obtain ⟨_, a', rfl⟩ := t
  exact Subtype.ext (congrArg (fun x => ({x} : Set _))
    (Set.singleton_subset_singleton.1 (show ({a} : Set _) ⊆ {a'} from h)))

/-- The map from the fibre over `b` to the nerve of the one-element subsets of the value of `F`
at `b`. -/
def fibreElementsToNerve :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
      nerve (Singletons F b) where
  app Δ := ↾fun x => (Functor.const _).obj ⟨{fibreElementsEquiv F b Δ x}, _, rfl⟩
  naturality _ Δ' f := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun a => (Functor.const (Fin (Δ'.unop.len + 1))).obj
      (⟨{a}, _, rfl⟩ : Singletons F b)) (fibreElementsEquiv_map F b f x)

/-- The fibre over `b` is the nerve of the one-element subsets of the value of `F` at `b`. -/
instance isIso_fibreElementsToNerve : IsIso (fibreElementsToNerve F b) := by
  have : ∀ Δ, IsIso ((fibreElementsToNerve F b).app Δ) := fun Δ => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y h => (fibreElementsEquiv F b Δ).injective (Set.singleton_injective
      (congrArg (fun s : (nerve (Singletons F b)).obj Δ => (s.obj 0).1) h)), fun y => ?_⟩
    obtain ⟨a, ha⟩ := (y.obj 0).2
    refine ⟨(fibreElementsEquiv F b Δ).symm a,
      CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _⟩
    refine Eq.trans (Subtype.ext ?_) (Singletons.eq_of_le (y.map (homOfLE (Fin.zero_le i))).le)
    exact (congrArg (fun x => ({x} : Set _)) (Equiv.apply_symm_apply _ a)).trans ha.symm
  exact NatIso.isIso_of_isIso_app _

/-- In a fibre of a category of elements every cocone on a diagram that has a vertex is a
colimit cocone. -/
theorem isColimitCocone_fibre_nerveMap_π {K : SSet.{u}} (k : K _⦋0⦌)
    (h : K ⊗ Δ[1] ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}))
    (x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌)
    (hx : ι₁ ≫ h = const x) : IsColimitCocone h x := by
  rw [← isColimitCocone_comp_iso_iff (fibreElementsToNerve F b)]
  obtain ⟨y, hy⟩ := nerveEquiv.symm.surjective ((fibreElementsToNerve F b).app _ x)
  have h₁ : ι₁ ≫ h ≫ fibreElementsToNerve F b = const (nerveEquiv.symm y) :=
    (ι₁_comp_comp_eq_const _ hx).trans (congrArg const hy.symm)
  rw [← hy, isColimitCocone_nerve_iff]
  refine ⟨h₁, ?_⟩
  have key : ∀ k : K _⦋0⦌, nerveEquiv ((ι₀ ≫ h ≫ fibreElementsToNerve F b).app _ k) = y :=
    fun k => (Singletons.eq_of_le (nerve_homotopy_le _ k)).trans (by
      rw [h₁]
      exact (congrArg nerveEquiv (const_app_zero (Y := nerve (Singletons F b)) _ k)).trans
        (nerveEquiv.apply_symm_apply y))
  convert isLUB_singleton
  exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨k, key k⟩, by rintro _ ⟨k, rfl⟩; exact key k⟩

end InfinityCat
