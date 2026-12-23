import Canon.Lemmas.FurtherTheory.GluedManifold.SingleFamily
import Canon.Lemmas.FurtherNotions.GluedExcision.Isotopy
import Canon.Lemmas.FurtherNotions.GluedExcision.Monoidal

/-!
# The algebra of the preimages of disc-like subsets

Let `p` be a real function on a manifold with values in an interval `J` that is the projection of
a product over the interior of `J`.  The values of a symmetric monoidal functor on the preimages
of the disc-like open subsets of `J` form an algebra on `J`.

## Main results

* `FurtherNotions.GluedExcision.isAlgebra_preimageMap_comp`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat
open FactorizationHomology (IntervalOp)
open FurtherTheory.GluedHomology

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc IsDiscLike IsIsotopyEquivalence inclEdge)

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {J : Set ℝ} {p : C(M, ℝ)}
  (hp : ∀ U, IsDiscLike J U → P.Mem (p ⁻¹' U)) {Y : Type*} [TopologicalSpace Y]
  {e : (p ⁻¹' interior J) ≃ₜ Y × interior J}

/-- The map of the preimages sends the inclusions that are isotopy equivalences to invertible
edges. -/
theorem isInvertibleEdge_map_preimageMap (hJ : J.OrdConnected)
    (he : ∀ x, ((e x).2 : ℝ) = p x) (hpJ : ∀ x, p x ∈ J) {U U' : Set ℝ}
    (h : IsIsotopyEquivalence J U U') :
    IsInvertibleEdge ((inclEdge.{u} h.isDiscLike_left h.isDiscLike_right h.subset).map
      (preimageMap p hp)) := by
  let D : Disc.{u} J := ⟨U, h.isDiscLike_left⟩
  let D' : Disc.{u} J := ⟨U', h.isDiscLike_right⟩
  let a : D ⟶ D' := ⟨⟨h.subset⟩⟩
  obtain ⟨l, h₁, h₂⟩ := exists_isotopyInverse hJ he hpJ h
    (j := (preimagesCocone p hp).ι.app D) Subtype.range_coe
    (j' := (preimagesCocone p hp).ι.app D') Subtype.range_coe
    ((preimagesCocone p hp).w a)
  have hinj : ∀ ⦃A B : Mfld P⦄ (f : A ⟶ B), Function.Injective ((Mfld.forget P).map f) :=
    fun _ _ => Mfld.injective_forget_map
  have h₁' := (FurtherTheory.joined_single_map_iff (hC := Mfld.continuous_comp) hinj _ _).2 h₁
  have h₂' := (FurtherTheory.joined_single_map_iff (hC := Mfld.continuous_comp) hinj _ _).2 h₂
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h₁' h₂'
  refine isInvertibleEdge_of_edge_eq ?_ (OperadicNerve.isInvertibleEdge_of_joined _ _ h₁' h₂')
  exact (preimageMap_app_mk₁ p hp ((Disc.single.{u} J).map a)).symm

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {F : MfldOp P ⟶ V}

/-- **Algebras from preimages.**  Let `p` be a real function on a manifold with values in the
interval `J` that is the projection of a product over the interior of `J`.  The values of a
symmetric monoidal functor on the preimages of the disc-like open subsets of `J` form an algebra
on `J`. -/
theorem isAlgebra_preimageMap_comp (hJ : J.OrdConnected) (he : ∀ x, ((e x).2 : ℝ) = p x)
    (hpJ : ∀ x, p x ∈ J) (hq : IsSymmetricMonoidal q) (hF : IsSymMonFunctor (MfldOp.proj P) q F) :
    IntervalOp.IsAlgebra J q (preimageMap p hp ≫ F) :=
  ⟨hq, isSymMonFunctor_preimageMap_comp p hp hF, fun _ _ h =>
    (isInvertibleEdge_map_preimageMap hp hJ he hpJ h).map F⟩

end FurtherNotions.GluedExcision
