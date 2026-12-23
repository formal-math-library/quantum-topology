import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.InfinityCat.CoCartesianInitialPush
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsParts
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Affine diagonals from affine opens of agreement

If any two elements of a functor over an algebra agree exactly on an affine open of its spectrum,
then the prestack of the functor has affine diagonal.

## Main result

* `FurtherNotions.hasAffineDiagonal_of_etale`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

noncomputable section

namespace FurtherNotions

open DerivedGeometry

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}

/-- **If elements agree exactly on an affine open, the diagonal is affine.**  The affine open is
given by an étale epimorphism. -/
theorem hasAffineDiagonal_of_etale [Algebra ℚ k] (h : ∀ (R : CommAlgCat.{u} k) (a b : F.obj R),
    ∃ (R' : CommAlgCat.{u} k) (φ : R ⟶ R'), φ.hom.toRingHom.Etale ∧ Epi φ ∧
      ∀ (S : CommAlgCat.{u} k) (ψ : R ⟶ S), F.map ψ a = F.map ψ b ↔ ∃ g, φ ≫ g = ψ) :
    HasAffineDiagonal (elementsPrestack F).proj := by
  have := animatedAlgebras.quasicategory k
  let π := animatedAlgebras.piZero k
  refine (isDiscreteLeftFibration_nerveElements π F).hasAffineDiagonal_iff.2
    fun T a b hab hl ⟨t, ht⟩ ↦ ?_
  let p := (elementsPrestack F).proj
  have hb : ∀ x, p.app _ (b.app _ x) = (a ≫ p).app _ x := fun x ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hab (op ⦋0⦌)) x).symm
  choose α hα using fun x ↦ exists_eq_elementsOverVertex π F (a.app _ x)
    (rfl : _ = (a ≫ p).app (op ⦋0⦌) x)
  choose β hβ using fun x ↦ exists_eq_elementsOverVertex π F (b.app _ x) (hb x)
  obtain ⟨R', φ, hφ, hφe, hR'⟩ := h _ (α t) (β t)
  have hset : ∀ {x} (e : Edge t x), a.app _ x = b.app _ x ↔ ∃ g, φ ≫ g = pointMap π (a ≫ p) e := by
    intro x e
    have h₁ : F.map (pointMap π (a ≫ p) e) (α t) = α x :=
      map_eq_of_elementsOver_edge π F (e.map (a ≫ p)) (e.map a).edge rfl
        ((vertexOf_zero_one _).trans ((e.map a).src_eq.trans (hα t)))
        ((vertexOf_edge_one _).trans ((e.map a).tgt_eq.trans (hα x)))
    have h₂ : F.map (pointMap π (a ≫ p) e) (β t) = β x :=
      map_eq_of_elementsOver_edge π F (e.map (a ≫ p)) (e.map b).edge
        (ConcreteCategory.congr_hom (NatTrans.congr_app hab (op ⦋1⦌)) e.edge).symm
        ((vertexOf_zero_one _).trans ((e.map b).src_eq.trans (hβ t)))
        ((vertexOf_edge_one _).trans ((e.map b).tgt_eq.trans (hβ x)))
    refine Iff.trans ?_ (hR' _ (pointMap π (a ≫ p) e))
    rw [hα, hβ]
    exact (elementsOverVertex_injective π F _).eq_iff.trans (Eq.congr h₁ h₂).symm
  obtain ⟨B, e, i, -, he, hi⟩ := animatedAlgebras.exists_etale_edge
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) _ φ hφ
  obtain ⟨e₁, ht₁, hpe⟩ := hl.exists_lift_edge t e.edge e.src_eq
  obtain rfl : (a ≫ p).app _ (T.δ 0 e₁) = B := by
    rw [δ_naturality_apply (a ≫ p) 0 e₁]
    exact (congrArg _ hpe).trans e.tgt_eq
  let e' : Edge t (T.δ 0 e₁) := Edge.mk e₁ ht₁ rfl
  obtain rfl : e'.map (a ≫ p) = e := Edge.ext hpe
  have hy : T.δ 0 e₁ ∈ {x | a.app _ x = b.app _ x} :=
    (hset e').2 ⟨i.inv, (Iso.comp_inv_eq i).2 hi.symm⟩
  have : Epi (nerve.homEquiv (e'.map ((a ≫ p) ≫ π))) := by
    have h' : nerve.homEquiv (e'.map ((a ≫ p) ≫ π)) = φ ≫ i.inv := (Iso.eq_comp_inv i).2 hi
    rw [h']
    exact epi_comp φ i.inv
  refine ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, IsStronglyInitial.push_nerve (π := π) hl
    (Set.subset_univ _) (ht.fullSubcomplex (P := Set.univ)
      ((vertex_mem_fullSubcomplex_iff _).2 (Set.mem_univ _))) e' he fun x hx f ↦ ?_⟩
  obtain ⟨g, hg⟩ := (hset f).1 hx
  exact ⟨i.hom ≫ g, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hi).trans hg)⟩

end FurtherNotions

end
