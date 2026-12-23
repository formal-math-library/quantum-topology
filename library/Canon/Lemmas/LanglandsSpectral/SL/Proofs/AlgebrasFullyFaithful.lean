import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.InfinityCat.MappingSpaces.Product
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebrasPullback
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SectionsFullyFaithful

/-!
# Fully faithful monoidal functors are fully faithful on commutative algebras

A symmetric monoidal functor that is fully faithful on underlying infinity-categories is so on
all fibres by Segal's condition, hence on commutative algebras.  So a map of prestacks with fully
faithful pullback of sheaves has fully faithful restriction of sections of algebras.

## Main results

* `LanglandsSpectral.isFullyFaithful_algebrasMap`: on commutative algebras.
* `LanglandsSpectral.isFullyFaithful_algebrasMap_pullback`: for pullback of sheaves.
* `LanglandsSpectral.isFullyFaithful_algebraRestriction`: for sections of algebras.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
open DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : InfinityCat.SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor C D f)

/-- A symmetric monoidal functor that is fully faithful on underlying infinity-categories is so
on all fibres. -/
theorem isFullyFaithful_fibreMap_of_underlying
    (h₁ : InfinityCat.IsFullyFaithful (underlyingMap f hf.1)) (s : NFin.{u} _⦋0⦌) :
    InfinityCat.IsFullyFaithful (InfinityCat.fibreMap f hf.1 s) := by
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have := hD.1
  obtain ⟨n, rfl⟩ : ∃ n, s = NFin.pt n := ⟨_, (nerveEquiv.symm_apply_apply s).symm⟩
  obtain ⟨G, hG, hGe⟩ := C.isSymmetricMonoidal.segal n
  obtain ⟨G', hG', hGe'⟩ := D.isSymmetricMonoidal.segal n
  have := InfinityCat.quasicategory_fibre C.proj (NFin.pt.{u} n)
  have := InfinityCat.quasicategory_fibre D.proj (NFin.pt.{u} n)
  have := InfinityCat.quasicategory_fibre C.proj (NFin.pt.{u} 1)
  have := InfinityCat.quasicategory_fibre D.proj (NFin.pt.{u} 1)
  have : Quasicategory (∏ᶜ fun _ : Fin n => (fibre C.proj (NFin.pt.{u} 1) : SSet.{u})) := hGe.2.1
  have : Quasicategory (∏ᶜ fun _ : Fin n => (fibre D.proj (NFin.pt.{u} 1) : SSet.{u})) := hGe'.2.1
  let P := Limits.Pi.map fun _ : Fin n => InfinityCat.fibreMap f hf.1 (NFin.pt.{u} 1)
  have hP : InfinityCat.IsFullyFaithful P :=
    isFullyFaithful_of_fan (productIsProduct _) (productIsProduct _) (F := P)
      (f := fun _ => InfinityCat.fibreMap f hf.1 (NFin.pt.{u} 1)) (fun i => Pi.map_π _ i)
      fun _ => h₁
  refine isFullyFaithful_of_comp_right hGe'.isFullyFaithful
    (IsFullyFaithful.of_areNaturallyEquivalent
      (isFullyFaithful_comp_of_quasicategory hGe.isFullyFaithful hP) ?_)
  have e : InfinityCat.fibreMap f hf.1 (NFin.pt n) ≫ Pi.lift G' =
      Pi.lift fun i => InfinityCat.fibreMap f hf.1 (NFin.pt n) ≫ G' i :=
    Pi.hom_ext _ _ fun i => by simp
  have e' : Pi.lift G ≫ P = Pi.lift fun i => G i ≫ InfinityCat.fibreMap f hf.1 (NFin.pt 1) :=
    Pi.hom_ext _ _ fun i => by simp [P]
  rw [e, e']
  refine AreNaturallyEquivalent.pi_lift fun i => ?_
  have : Quasicategory (fibre D.proj (NFin.pt.{u} 1) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre D.proj _
  exact AreNaturallyEquivalent.symm
    ((hG i).areNaturallyEquivalent_fibreMap hD f hf.1 hf.2 (hG' i))

/-- An algebra is a section that sends inert edges to coCartesian edges. -/
theorem isOperadMap_id_iff {V : SSet.{u}} (q : V ⟶ NFin.{u}) {t : NFin.{u} ⟶ V} (ht : t ≫ q = 𝟙 _) :
    IsOperadMap (𝟙 _) q t ↔
      ∀ e ∈ {e | NFin.IsInertEdge e}, IsCoCartesianEdge q (t.app _ e) := by
  refine ⟨fun h e he => (h.2 e ⟨he, isCoCartesianEdge_id _⟩).2, fun h =>
    ⟨ht, fun e he => ⟨?_, h e he.1⟩⟩⟩
  rw [show q.app _ (t.app _ e) = e from ConcreteCategory.congr_hom (NatTrans.congr_app ht _) e]
  exact he.1

/-- Composition of sections with a fibrewise fully faithful map over the base, with the source
projection named. -/
theorem isFullyFaithful_sectionsPostcomposition_of_eq {X Y B L : SSet.{u}} [Quasicategory B]
    {q : Y ⟶ B} {F : X ⟶ Y} {p : X ⟶ B} (h : F ≫ q = p) (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap F h s))
    {m : L ⟶ B} {S : Set (L _⦋1⦌)} {P : (L ⟶ X) → Prop} {Q : (L ⟶ Y) → Prop}
    (hP : ∀ t, t ≫ p = m → (P t ↔ ∀ e ∈ S, IsCoCartesianEdge p (t.app _ e)))
    (hQ : ∀ t, t ≫ q = m → (Q t ↔ ∀ e ∈ S, IsCoCartesianEdge q (t.app _ e)))
    (hPQ : ∀ t, t ≫ p = m → P t → Q (t ≫ F)) :
    InfinityCat.IsFullyFaithful
      (sectionsPostcomposition (π := p) (π' := q) (m := m) (P := P) (Q := Q) h hPQ) := by
  subst h
  exact isFullyFaithful_sectionsPostcomposition hq hp hF hff hP hQ hPQ

include hf in
/-- **A symmetric monoidal functor that is fully faithful on underlying infinity-categories is
fully faithful on commutative algebras.** -/
theorem isFullyFaithful_algebrasMap
    (h₁ : InfinityCat.IsFullyFaithful (underlyingMap f hf.1)) :
    InfinityCat.IsFullyFaithful (algebrasMap hf) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exact isFullyFaithful_sectionsPostcomposition_of_eq hf.1
    D.isSymmetricMonoidal.isCoCartesianFibration C.isSymmetricMonoidal.isCoCartesianFibration hf.2
    (isFullyFaithful_fibreMap_of_underlying hf h₁) (fun t ht => isOperadMap_id_iff C.proj ht)
    (fun t ht => isOperadMap_id_iff D.proj ht) _

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} (φ : X ⟶ Y)

/-- **Fully faithful pullback of sheaves is fully faithful on commutative algebras.** -/
theorem isFullyFaithful_algebrasMap_pullback
    (h : InfinityCat.IsFullyFaithful (underlyingPullback φ)) :
    InfinityCat.IsFullyFaithful (algebrasMap (isSymmetricMonoidalFunctor_pullback φ)) :=
  isFullyFaithful_algebrasMap _ h

/-- **Restriction of sections of algebras along a map with fully faithful pullback of sheaves is
fully faithful.** -/
theorem isFullyFaithful_algebraRestriction
    (h : InfinityCat.IsFullyFaithful (underlyingPullback φ)) :
    InfinityCat.IsFullyFaithful (MarkedPair.restriction (algebraFamilyProj k) (dgPointsMap φ)
      (dgPointsMap_algebra φ)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := (sheafTensor X).isSymmetricMonoidal.isCoCartesianFibration.1
  have := (sheafTensor Y).isSymmetricMonoidal.isCoCartesianFibration.1
  have hA : Quasicategory (algebrasInSections (dgPoints.algebra Y) : SSet.{u + 1}) :=
    inferInstanceAs (Quasicategory (sectionsWith (sheafTensor Y).proj (𝟙 _)
      (IsOperadMap (𝟙 _) (sheafTensor Y).proj) : SSet.{u + 1}))
  have hA' : Quasicategory (algebrasInSections (dgPoints.algebra X) : SSet.{u + 1}) :=
    inferInstanceAs (Quasicategory (sectionsWith (sheafTensor X).proj (𝟙 _)
      (IsOperadMap (𝟙 _) (sheafTensor X).proj) : SSet.{u + 1}))
  have := InfinityCat.quasicategory_of_iso (algebrasInSectionsIso (dgPoints.algebra Y))
  have := InfinityCat.quasicategory_of_iso (algebrasInSectionsIso (dgPoints.algebra X))
  have e := (Iso.inv_comp_eq _).2 (algebrasMap_pullback_comp_iso φ)
  rw [← e]
  have : Quasicategory (commutativeAlgebras (sheafTensor Y).proj : SSet.{u + 1}) := hA
  have : Quasicategory (commutativeAlgebras (sheafTensor X).proj : SSet.{u + 1}) := hA'
  exact isFullyFaithful_comp_of_quasicategory
    (isEquivalence_of_isIso_map (algebrasInSectionsIso (dgPoints.algebra Y)).inv).isFullyFaithful
    (isFullyFaithful_comp_of_quasicategory (isFullyFaithful_algebrasMap_pullback φ h)
      (isEquivalence_of_isIso_map
        (algebrasInSectionsIso (dgPoints.algebra X)).hom).isFullyFaithful)

end LanglandsSpectral
