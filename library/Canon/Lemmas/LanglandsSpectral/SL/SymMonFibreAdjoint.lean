import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.PiAdjunction
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.InfinityCat.ProjectionMap

/-!
# Left adjoints of a symmetric monoidal functor on all fibres

By Segal's condition the functor of fibres over `{*, 1, …, n}` of a symmetric monoidal functor is
a power of the functor of underlying infinity-categories, so a left adjoint of that functor gives
left adjoints on all fibres (Lurie, *Higher algebra*, Example 7.3.2.8).

## Main results

* `LanglandsSpectral.exists_fibre_leftAdjoint`: the adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

/-- The fibre of a symmetric monoidal infinity-category over `{*, 1, …, n}`. -/
noncomputable abbrev fibreQCatPt (C : SymmetricMonoidalInfinityCategory.{u}) (n : ℕ) :
    SSet.QCat.{u} :=
  ⟨(fibre C.proj (NFin.pt n) : SSet.{u}),
    @quasicategory_fibre _ _ C.proj C.isSymmetricMonoidal.isCoCartesianFibration.1 _⟩

/-- The functor of fibres over `{*, 1, …, n}` of a symmetric monoidal functor. -/
noncomputable abbrev fibreFunctorPt {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) (n : ℕ) :
    fibreQCatPt C n ⟶ fibreQCatPt D n :=
  ObjectProperty.homMk (fibreMap f hf.1 (NFin.pt n))

/-- **A left adjoint of the underlying functor gives left adjoints on all fibres.** -/
theorem exists_fibre_leftAdjoint {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {L : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction L (underlyingFunctor hf)) (n : ℕ) :
    ∃ Ln, Nonempty (InfinityCat.Adjunction Ln (fibreFunctorPt hf n)) := by
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨F, hF, hFe⟩ := C.isSymmetricMonoidal.segal n
  obtain ⟨G, hG, hGe⟩ := D.isSymmetricMonoidal.segal n
  obtain ⟨a⟩ := InfinityCat.Adjunction.nonempty_pi
    (Z := fun _ : Fin n => underlyingQCat D) (Z' := fun _ : Fin n => underlyingQCat C)
    (fun _ => adj)
  have e : AreNaturallyEquivalent (fibreMap f hf.1 (NFin.pt n) ≫ Pi.lift G)
      (Pi.lift F ≫ Limits.Pi.map fun _ : Fin n => fibreMap f hf.1 (NFin.pt 1)) := by
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp
      (AreNaturallyEquivalent.pi_lift (A := (fibre C.proj (NFin.pt n) : SSet.{u}))
        (f := fun i => fibreMap f hf.1 (NFin.pt n) ≫ G i)
        (g := fun i => F i ≫ fibreMap f hf.1 (NFin.pt 1))
        fun i => (hF i).areNaturallyEquivalent_fibreMap hD f hf.1 hf.2 (hG i))
    · exact Pi.hom_ext _ _ fun i => by simp
    · exact Pi.hom_ext _ _ fun i => by simp
  let ΦC : fibreQCatPt C n ⟶ piQCat fun _ : Fin n => underlyingQCat C :=
    ObjectProperty.homMk (Pi.lift F)
  let ΦD : fibreQCatPt D n ⟶ piQCat fun _ : Fin n => underlyingQCat D :=
    ObjectProperty.homMk (Pi.lift G)
  exact exists_leftAdjoint_of_equivalence (fibreFunctorPt hf n) a (ΦC := ΦC) (ΦD := ΦD) hFe hGe e

end LanglandsSpectral
