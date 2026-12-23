import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.LanglandsTheory.HalfTwist.RootedPoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointHeart
import Canon.Lemmas.MainEquivalence.Connected.SmoothComponent
import Canon.Lemmas.RingTheory.DimensionOfTangent

/-!
# Perverse crystals in étale coordinates

Let a dg point `w` of the de Rham prestack of `Y` have an algebra that is étale over polynomials in
`n` variables, with finite rational fibres over `Y`.  Near each prime it is a smooth chart of
dimension `n`, so the values of a coconnective crystal at `w` have no homology above degree `-n`.
So a coconnective crystal is perverse if it has no maps to crystals whose values at `w` have no
homology from degree `-n` on.

## Main results

* `LanglandsStatement.exists_isSmoothQuasiFiniteChart`: the charts near a prime.
* `LanglandsStatement.valueVanishes_of_charts`: values are read at the charts.
* `LanglandsStatement.isPerverse_of_etale`: perverse crystals.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

/-- **Near each prime an algebra that is étale over polynomials** is a smooth domain of their
dimension. -/
theorem MvPolynomial.exists_away_of_etale {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] {n : ℕ} {f : MvPolynomial (Fin n) k →ₐ[k] A} (hf : f.Etale) (p : Ideal A)
    [p.IsPrime] : ∃ a ∉ p, IsDomain (Localization.Away a) ∧
      Algebra.Smooth k (Localization.Away a) ∧ ringKrullDim (Localization.Away a) = n := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := hf
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  have : Algebra.Smooth k A := .comp k (MvPolynomial (Fin n) k) A
  obtain ⟨a, ha, -, hd⟩ := Algebra.Smooth.exists_isDomain_away k (le_refl p) (le_refl p) (le_refl p)
    (le_refl p)
  have : Algebra.Etale A (Localization.Away a) := .of_isLocalizationAway a
  have : Algebra.Etale (MvPolynomial (Fin n) k) (Localization.Away a) := .comp _ A _
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
    (Localization.Away a) := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 this
  have : Algebra.IsStandardSmoothOfRelativeDimension n k (MvPolynomial (Fin n) k) := by
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)
  have : Algebra.IsStandardSmoothOfRelativeDimension n k (Localization.Away a) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 k (MvPolynomial (Fin n) k)
      (Localization.Away a)
  exact ⟨a, ha, hd, .comp k A _, Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k n⟩

namespace LanglandsStatement

open DerivedGeometry ClassicalPrestack Prestack LanglandsTheory.RootedPoints
open CommDGAlgCat (IsFlatMap zeroHomologyMap)

variable {k : Type u} [Field k] {Y : ClassicalPrestack k}

/-- Finite rational fibres pass along morphisms of points that are epimorphisms on algebras. -/
theorem HasFiniteRationalFibres.of_epi {a b : Y.obj} (h : HasFiniteRationalFibres Y a) (m : a ⟶ b)
    [Epi (Y.p.map m)] : HasFiniteRationalFibres Y b := fun c hc => by
  have := h c hc
  exact Finite.of_injective (β := {f : Y.p.obj a ⟶ Y.p.obj c // ∃ φ : a ⟶ c, Y.p.map φ = f})
    (fun f => ⟨Y.p.map m ≫ f.1, let ⟨φ, hφ⟩ := f.2
      ⟨m ≫ φ, (Y.p.map_comp _ _).trans (congrArg _ hφ)⟩⟩)
    fun f f' e => Subtype.ext ((cancel_epi (Y.p.map m)).1 (congrArg Subtype.val e))

variable [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {w y : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}

/-- The morphism under an edge that is a localisation on `H₀` is an epimorphism on algebras. -/
theorem epi_map_classicalHom (e : Edge w y) {φ : R.1 ⟶ S.1}
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
    (he : (dgPoints.algebra Y.deRham).app _ e.edge = (algebraEdge φ).edge) {a : R.1.zeroHomology}
    (ha : letI := (zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away a S.1.zeroHomology) : Epi (Y.p.map (classicalHom e)) := by
  have hy : (dgPoints.algebra Y.deRham).app _ y = algebraVertex S :=
    (e.map (dgPoints.algebra Y.deRham)).tgt_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 0) he).trans (algebraEdge φ).tgt_eq)
  let := (zeroHomologyMap φ).toRingHom.toAlgebra
  refine ⟨fun g g' h => CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective ?_)⟩
  refine (RingHom.cancel_right (f := (toPointAlgebra hy).comp
    (CommDGAlgCat.zeroClassEquiv S.1).toRingHom) ((toPointAlgebra_spec hy).1.comp
      (CommDGAlgCat.zeroClassEquiv S.1).surjective)).1
        (IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun r => ?_))
  change g.hom (toPointAlgebra hy (CommDGAlgCat.zeroClassEquiv S.1 (zeroHomologyMap φ r))) =
    g'.hom (toPointAlgebra hy (CommDGAlgCat.zeroClassEquiv S.1 (zeroHomologyMap φ r)))
  rw [CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, ← map_classicalHom_toPointAlgebra e φ hw hy he]
  exact ConcreteCategory.congr_hom h (toPointAlgebra hw (CommDGAlgCat.zeroClassEquiv R.1 r))

variable [IsAlgClosed k] {n : ℕ} (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
  (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))
  {f : MvPolynomial (Fin n) k →ₐ[k] R.1.zeroHomology} (hf : f.Etale)
  (hfin : HasFiniteRationalFibres Y (deRhamPointObject Y w))

include hw hR hf hfin

/-- **Near each prime a dg point with étale coordinates is a smooth chart.** -/
theorem exists_isSmoothQuasiFiniteChart (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ a ∉ p, ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
      (y : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) (e : Edge w y), IsFlatMap φ ∧
        (letI := (zeroHomologyMap φ).toRingHom.toAlgebra;
          IsLocalization.Away a S.1.zeroHomology) ∧
        (dgPoints.algebra Y.deRham).app _ e.edge = (algebraEdge φ).edge ∧
          IsSmoothQuasiFiniteChart Y n y := by
  obtain ⟨a, ha, hd, hs, hn⟩ := MvPolynomial.exists_away_of_etale hf p
  obtain ⟨S, φ, hφ, hloc⟩ := exists_localisation_model R a
  obtain ⟨y, e, he⟩ := exists_dgPoints_edge hw φ
  refine ⟨a, ha, S, φ, y, e, hφ, hloc, he, ?_, ?_⟩
  · have hy : (dgPoints.algebra Y.deRham).app _ y = algebraVertex S :=
      (e.map (dgPoints.algebra Y.deRham)).tgt_eq.symm.trans
        ((congrArg ((DGAlgebra k).δ 0) he).trans (algebraEdge φ).tgt_eq)
    rw [hy]
    change IsSmoothIntegralOfDimension S.1 n
    let := (zeroHomologyMap φ).toRingHom.toAlgebra
    have : IsScalarTower k R.1.zeroHomology S.1.zeroHomology :=
      .of_algebraMap_eq fun r => ((zeroHomologyMap φ).commutes r).symm
    let i := (IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a)
      S.1.zeroHomology).restrictScalars k
    exact ⟨fun q hq => have := hR q hq
      LinearMap.IsSemilinearBaseChange.subsingleton_target (hφ.2 q), .of_equiv i,
      i.symm.toMulEquiv.isDomain, (ringKrullDim_eq_of_ringEquiv i.symm.toRingEquiv).trans hn⟩
  · have := epi_map_classicalHom e hw he hloc
    exact HasFiniteRationalFibres.of_epi (a := classicalPointAt w) (b := classicalPointAt y) hfin
      (classicalHom e)

/-- **Vanishing of the values of a crystal is read at the charts.** -/
theorem valueVanishes_of_charts {F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (h : ∀ y, IsSmoothQuasiFiniteChart Y n y → ValueVanishes Y F y m) : ValueVanishes Y F w m := by
  choose a ha S φ y e hφ hloc he hy using fun p : PrimeSpectrum R.1.zeroHomology =>
    exists_isSmoothQuasiFiniteChart hw hR hf hfin p.asIdeal
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hw
  choose M' N hM' hN hg using fun p => exists_homology_baseChange F (e p) (hφ p) (he p)
  choose g hg using fun p => hg p m
  unfold ValueVanishes
  rw [tupleOf_sectionValue_eq, hM]
  refine fun _ => (DGModule.homologyVanishes_iff_subsingleton m).2 ?_
  obtain rfl : M' = fun _ => M := funext fun p =>
    congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp ((hM' p).symm.trans hM)).2.2) 0
  refine LinearMap.IsSemilinearBaseChange.subsingleton_of_localisation a ?_ hg hloc fun p => ?_
  · by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
    exact ha ⟨q, hq.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  · have := h _ (hy p)
    unfold ValueVanishes at this
    rw [tupleOf_sectionValue_eq, hN] at this
    exact (DGModule.homologyVanishes_iff_subsingleton m).1 (this (0 : Fin 1))

/-- **Coconnective crystals without maps to those that vanish at `w` from degree `-n` on** are
perverse. -/
theorem isPerverse_of_etale {F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ perverseCoconnective Y)
    (hsub : ∀ M : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌, (∀ m ≥ -(n : ℤ), ValueVanishes Y M w m) →
      Subsingleton (hoObj F ⟶ hoObj M)) : IsPerverse Y F := by
  refine ⟨fun M hM M' hs => hsub _ fun m hm => ?_, hF⟩
  have h := valueVanishes_of_charts hw hR hf hfin fun y hy => hM n y hy (m + 1)
    (show -(n : ℤ) < m + 1 by omega)
  unfold ValueVanishes at h ⊢
  rw [tupleOf_sectionValue_eq] at h ⊢
  exact (SheafSuspensions.homologyVanishes_iff_of_isSuspension
    (SheafSuspensions.isSuspension_underlyingEvaluation w hs) m).1 h

end LanglandsStatement

end
