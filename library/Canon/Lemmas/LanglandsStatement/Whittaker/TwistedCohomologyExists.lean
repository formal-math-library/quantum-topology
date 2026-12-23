import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Existence of cohomology twisted by a sheaf

The three steps in the definition of `F ↦ Γ(Z, Q F ⊗ x)[n]` can be carried out: a pair of functors
to sheaves lifts to pairs of sheaves by the Segal condition and the transport along the fold is
its tensor product; pointwise final objects over the values of a functor are the values of a
right adjoint, natural in the argument; and stable infinity-categories have all shifts.

## Main results

* `InfinityCat.exists_isShift_of_isStableCategory`: shifts in a stable infinity-category.
* `LanglandsStatement.exists_isTensorWith`: tensor products with a sheaf.
* `LanglandsStatement.exists_isRightAdjointOn`: right adjoints on the values of a functor.
* `LanglandsStatement.exists_isTwistedCohomology`,
  `LanglandsStatement.exists_isTwistedCohomology_of_presentable`: the twisted cohomology exists.
-/

noncomputable section

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace InfinityCat

variable {C : SSet.{u}}

/-- In a stable infinity-category every object has all shifts. -/
theorem exists_isShift_of_isStableCategory (hC : IsStableCategory C) (n : ℤ) (x : C _⦋0⦌) :
    ∃ y, IsShift C n x y := by
  cases n with
  | ofNat m =>
    induction m generalizing x with
    | zero => exact ⟨x, ⟨Iso.refl _⟩⟩
    | succ m ih =>
      obtain ⟨z, hz⟩ := exists_isSuspension hC x
      obtain ⟨y, hy⟩ := ih z
      exact ⟨y, z, hz, hy⟩
  | negSucc m =>
    have h : ∀ (m : ℕ) (x : C _⦋0⦌), ∃ y, IsShift C (Int.negSucc m) x y := by
      intro m
      induction m with
      | zero =>
        intro x
        obtain ⟨y, hy⟩ := exists_isSuspension_to hC x
        exact ⟨y, x, hy, ⟨Iso.refl _⟩⟩
      | succ m ih =>
        intro x
        obtain ⟨z, hz⟩ := ih x
        obtain ⟨y, hy⟩ := exists_isSuspension_to hC z
        exact ⟨y, z, hy, hz⟩
    exact h m x

end InfinityCat

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Every functor has a tensor product with every sheaf**, once the tuples of sheaves form a
symmetric monoidal infinity-category. -/
theorem exists_isTensorWith {X : SSet.{u + 1}} {Z : Prestack k}
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (Q : X ⟶ Prestack.QCoh Z) :
    ∃ T, IsTensorWith x Q T := by
  have hp := hZ.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (fibre (Prestack.qcohProj Z) (NFin.pt 1) : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨G, hG, -, -, Φ, -, hΦ⟩ := hZ.segal 2
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (NFin.fold 2)
  let W : X ⟶ fibre (Prestack.qcohProj Z) (NFin.pt 2) :=
    Limits.Pi.lift ![Q, SSet.const x] ≫ Φ
  have key : ∀ i, AreNaturallyEquivalent (W ≫ G i) (![Q, SSet.const x] i) := fun i => by
    have := AreNaturallyEquivalent.comp_left (hΦ.comp_right (Limits.Pi.π _ i))
      (Limits.Pi.lift ![Q, SSet.const x])
    simpa [W] using this
  exact ⟨W ≫ F, W, F, G 0, G 1, hF, hG 0, hG 1, key 0, key 1, areNaturallyEquivalent_refl _⟩

/-- **Pointwise final objects give a right adjoint on the values of every functor.** -/
theorem exists_isRightAdjointOn {X C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (π : C ⟶ D)
    (h : ∀ d, ∃ u : (overObjects π d) _⦋0⦌, IsStronglyFinal u) (T : X ⟶ D) :
    ∃ R, IsRightAdjointOn π T R := by
  choose v hv using h
  let f := fun d => SSet.yonedaEquiv.symm (v d)
  let g := fun d => arrowsFrom.mk (f d ≫ overObjects.base π d) (overObjects.homotopy (f d))
    (overObjects.ι₀_homotopy (f d))
  let m := fun d => SSet.yonedaEquiv (g d)
  have hm : ∀ d, (arrowsFrom.π π).app _ (m d) = d := fun d => by
    change (arrowsFrom.π π).app _ (SSet.yonedaEquiv (g d)) = d
    rw [← SSet.yonedaEquiv_comp, ← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk,
      overObjects.ι₁_homotopy, ← Equiv.eq_symm_apply, SSet.yonedaEquiv_symm_zero]
  have hgb : ∀ d, SSet.yonedaEquiv.symm (m d) ≫ arrowsFrom.base π = f d ≫ overObjects.base π d :=
    fun d => by rw [Equiv.symm_apply_apply]; exact arrowsFrom.mk_base _ _ _
  have hgh : ∀ d, arrowsFrom.homotopy (SSet.yonedaEquiv.symm (m d)) = overObjects.homotopy (f d) :=
    fun d => by rw [Equiv.symm_apply_apply]; exact arrowsFrom.homotopy_mk _ _ _
  obtain ⟨s, hs, hsπ⟩ := IsFinalOver.exists_extension_vertices m (𝟙 D) hm fun n b _ =>
    arrowsFrom.isFinalOver_of_isStronglyFinal (v _) _ (hm _) (hv _) (hgb _) (hgh _)
  refine ⟨T ≫ s ≫ arrowsFrom.base π, T ▷ Δ[1] ≫ arrowsFrom.homotopy s, ?_, ?_,
    fun x => ⟨v (T.app _ x), ?_, ?_, ?_⟩⟩
  · rw [ι₀_comp_assoc, arrowsFrom.ι₀_homotopy]
    simp only [Category.assoc]
  · rw [ι₁_comp_assoc, arrowsFrom.ι₁_homotopy, hsπ, Category.comp_id]
  · have := quasicategory_overObjects π (T.app _ x)
    exact (isStronglyFinal_iff_isHomTerminal _).1 (hv _)
  · rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hs]
    change (overObjects.base π _).app _ (v (T.app _ x)) =
      (arrowsFrom.base π).app _ (m (T.app _ x))
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, hgb]
  · have e : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ T ≫ s =
        SSet.yonedaEquiv.symm (m (T.app _ x)) := by
      rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp, NatTrans.comp_app_apply, hs]
    rw [← comp_whiskerRight_assoc, ← arrowsFrom.homotopy_comp, Category.assoc, e, hgh]

/-- **The cohomology twisted by a sheaf exists**, given the symmetric monoidal structure on
sheaves, stability of the sheaves on the point and final objects over all sheaves for pullback
from the point. -/
theorem exists_isTwistedCohomology {X : SSet.{u + 1}} {Z : Prestack k}
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (hpt : IsStableCategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}))
    (hadj : ∀ d, ∃ u : (overObjects (Prestack.underlyingPullback (Prestack.toPoint Z)) d) _⦋0⦌,
      IsStronglyFinal u)
    (Q : X ⟶ Prestack.QCoh Z) (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c := by
  have := hpt.quasicategory
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨T, hT⟩ := exists_isTensorWith hZ x Q
  obtain ⟨c₀, hc₀⟩ := exists_isRightAdjointOn _ hadj T
  obtain ⟨y, hy⟩ := exists_isShift_of_isStableCategory (isStableCategory_ihom X hpt) n (homVertexEquiv _ _ c₀)
  exact ⟨(homVertexEquiv _ _).symm y, isTwistedCohomology_iff.2
    ⟨T, c₀, hT, hc₀, by rwa [Equiv.apply_symm_apply]⟩⟩

/-- The twisted cohomology exists when the sheaves on the point are presentable and stable,
pullback from the point preserves colimits and the sheaves on the prestack have small mapping
spaces. -/
theorem exists_isTwistedCohomology_of_presentable {X : SSet.{u + 1}} {Z : Prestack k}
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (hpt : IsStableCategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}))
    (hpres : ∀ h : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}),
      @IsPresentable.{w} (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) h)
    (hsmall : HasSmallFillers.{w} (Prestack.QCoh Z : SSet.{u + 1}))
    (hπ : PreservesSmallColimits.{w} (Prestack.underlyingPullback (Prestack.toPoint Z)))
    (Q : X ⟶ Prestack.QCoh Z) (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c := by
  have := hpt.quasicategory
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  exact exists_isTwistedCohomology hZ hpt (fun d => exists_isStronglyFinal_overObjects
    (hpres inferInstance) hsmall _ ((preservesSmallColimits_iff _).1 hπ) d) Q x n

end LanglandsStatement

end
