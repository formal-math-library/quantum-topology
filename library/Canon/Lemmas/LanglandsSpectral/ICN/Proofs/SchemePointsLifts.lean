import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackOpenImages
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.AlgebraicPointLocus

/-!
# Points of a scheme that is smooth over an extension of the ground field

Let `W` be a scheme that is smooth over an algebraic extension `K` of the ground field, and `G` a
stack with an initial point over `K`.  The image of `G` in the stack of `W` lies in one affine open,
corepresented by a smooth `K`-algebra.  So the points of the stack of `W` over a map bijective on
`H₀` are determined by their images if these come from `G`.

## Main results

* `LanglandsSpectral.π₀_mk_eq_of_transports_of_specOver`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (overFibreMap)
open ClassicalLanglands CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Points of a scheme that is smooth over an extension.** Let `W` be smooth over `K`, and `i` an
initial point of `G`, over `K`.  Points of the stack of `W` that are transported to the image of a
point of `G` along a map bijective on `H₀` are in one component. -/
theorem π₀_mk_eq_of_transports_of_specOver {k K : Type u} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] {W : Over (Spec (CommRingCat.of k))}
    {ψ : W ⟶ Picard.specOver k K} [AlgebraicGeometry.IsSeparated W.hom]
    [AlgebraicGeometry.Smooth ψ.left] {F G : Prestack k}
    {η : (schemeOrdinaryPoints k).obj W ⟶ F.obj} (hη : SSet.IsUniversalMapTo IsDerivedStack η)
    {i : G.points _⦋0⦌} (hi : IsStronglyInitial i)
    (hiK : G.proj.app _ i = discretePoint (CommAlgCat.of k K)) (φ : G ⟶ F)
    {A B : CommDGAlgCat.{u} k} (hA : ∀ j < 0, A.obj.deg j = ⊥) (hB : ∀ j < 0, B.obj.deg j = ⊥)
    {q : A ⟶ B} (hq : Function.Bijective (homologyZeroMap q))
    {x x' : (algebraFibre F.obj A) _⦋0⦌} {z : (algebraFibre G.obj B) _⦋0⦌}
    (hx : Transports (resolvedClass q) x ((overFibreMap φ.hom _).app _ z))
    (hx' : Transports (resolvedClass q) x' ((overFibreMap φ.hom _).app _ z)) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  have hcl := isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ hη
  obtain ⟨s, cI, hs, hcn, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  -- the image of the initial point is one point of the scheme
  let y₀ : F.points _⦋0⦌ := φ.hom.left.app _ i
  have hy₀ : F.proj.app _ y₀ = discretePoint (CommAlgCat.of k K) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w φ.hom) (op ⦋0⦌)) i).trans hiK
  obtain ⟨r, -⟩ := exists_piZero_ofAlgebraFunctor_iso k
  let e : pointRing (animatedAlgebras.piZero k) F.proj y₀ ≅ CommAlgCat.of k K :=
    eqToIso (congrArg (fun a => nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) a)) hy₀) ≪≫
      r (CommAlgCat.of k K)
  let E : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) F.proj y₀) ≃ PrimeSpectrum K :=
    (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso e).toRingEquiv).toEquiv
  have : Subsingleton (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) F.proj y₀)) :=
    E.subsingleton
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := (Scheme.isBasis_affineOpens W.left).exists_subset_of_mem_open
    (Set.mem_univ ((s y₀).left (E.symm default))) isOpen_univ
  obtain ⟨C, j, hj, hrange⟩ := Scheme.exists_algSpec_range_eq hU
  obtain ⟨hmem, hinit⟩ := isStronglyInitial_image_of_isOpenImmersion hη cI hs hcn hst j
  -- so the images of all points of `G` are in one affine open
  have hP : (pullback.fst _ _ : _ ⟶ F.obj.left).app _ ((overFibreMap φ.hom _).app _ z) ∈
      pointLocus s (Set.range j.left) := by
    rw [fst_app_overFibreMap φ.hom z]
    obtain ⟨d⟩ := hi.nonempty_edge ((pullback.fst _ _ : _ ⟶ G.obj.left).app _ z)
    refine pointLocus_edge hs (d.map φ.hom.left) ?_
    rintro _ ⟨p, rfl⟩
    rw [hrange]
    exact Set.mem_of_eq_of_mem (s := (U : Set W.left)) (congrArg (s y₀).left (Subsingleton.elim
      (α := PrimeSpectrum (pointRing (animatedAlgebras.piZero k) F.proj y₀)) p _)) hxU
  -- which is smooth over `K`
  let f : CommAlgCat.of k K ⟶ C := ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage
    (j ≫ ψ : (algSpec (CommRingCat.of k)).obj (op C) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))).unop
  have hf : (algSpec (CommRingCat.of k)).map f.op = j ≫ ψ :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage _
  let _ : Algebra K C := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k K C := .of_algebraMap_eq' f.hom.comp_algebraMap.symm
  have : Algebra.Smooth K C := by
    have : Smooth ((algSpec (CommRingCat.of k)).map f.op).left := by
      rw [hf]
      exact inferInstanceAs (Smooth (j.left ≫ ψ.left))
    exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 this)
  exact π₀_mk_eq_of_mem_pointLocus_of_isAlgebraic hs hA hB hq F.property K C hinit
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
    hx hx' hP

end LanglandsSpectral

end
