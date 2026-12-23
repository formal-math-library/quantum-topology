import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.LanglandsSpectral.LS.Closed.FormsSpan
import Canon.Lemmas.LanglandsSpectral.LS.Closed.InvariantValues
import Canon.Lemmas.LanglandsSpectral.LS.Closed.MembershipBySections
import Canon.Lemmas.LanglandsSpectral.LS.Closed.TestFunctions
import Canon.Lemmas.LanglandsSpectral.LS.Closed.UniversalSection
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentLocus

/-!
# A condition read by nilpotent sections is closed, given deformations over reduced algebras

At a smooth point the reduced singularity ring carries a local system.  When every form on an
overlap gives a deformation over it whose pairing at a point with values in a field is the residue
pairing with the inverse image, one horizontal coadjoint section over the ring has at each point
the section of that point, and the invariant polynomials at it cut out the points read as
nilpotent.  So that set is closed.

## Main results

* `LanglandsSpectral.isClosed_of_deformations`: closedness of such a support condition.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (adjointComodule coadjointComodule)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

variable (H X) in
/-- The bundles with connection over all algebras. -/
abbrev BundlePoint [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] : Type (u + 1) :=
  LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom]
  {Y : Prestack k} {C : ClassicalLanglands.Picard.TwoChartCover X.hom}

-- Unifying the maps into split extensions over a general ring is slow.
set_option maxHeartbeats 800000 in
/-- **A support condition read by nilpotency of sections is closed**, given deformations over
reduced algebras with prescribed forms on the overlap. -/
theorem isClosed_of_deformations (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : IsQuasiSmoothStack Y) {N : SupportCondition Y}
    (σ : BundlePoint H X → Y.points _⦋0⦌)
    (μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B)))
    (hμ : ∀ {A B : BundlePoint H X} (m : A ⟶ B) {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {h : hoObj v.1.1 ⟶ hoObj (σ A)}
      {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] A.toBunPoint.algebra},
      dgPoints.IsEvaluationAlong h θ →
        dgPoints.IsEvaluationAlong (h ≫ μ m) (m.toBunHom.map.hom.comp θ))
    (hpoints : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (T : CommAlgCat.{u} k) [IsReduced T]
      (π : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 →ₐ[k] T),
      ∃ (A : BundlePoint H X) (e : A.toBunPoint.algebra ≃ₐ[k] T) (h : hoObj y.1.1.1 ⟶ hoObj (σ A)),
        dgPoints.IsEvaluationAlong h (e.symm.toAlgHom.comp π))
    (β : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (σ A) →
        A.horizontalSections (coadjointComodule k H) →ₗ[A.toBunPoint.algebra]
          (Fin n → A.toBunPoint.algebra))
    (hβ : ∀ A hA, IsDeformationPairing (β A hA))
    (hiff : ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra)
      {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (_ : Nonempty (SmoothChartAt Y w))
      {a : hoObj w.1.1 ⟶ hoObj (σ A)}
      {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] A.toBunPoint.algebra}
      (_ : dgPoints.IsEvaluationAlong a θ) (_ : Function.Bijective θ)
      (s : A.horizontalSections (coadjointComodule k H))
      (T : chartFunctionals Y w (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+*
        A.toBunPoint.algebra)),
      (∀ (c : SmoothChartAt Y w)
        (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) f
        (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A)),
        d.IsPushforward (chartClass c a)
          (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
            fun _ => (1 : Fin 1 → A.toBunPoint.algebra)) →
          (T.1 c).1 (homClass f) = β A hA 1 d s 0) →
      haveI : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
      (LiesInOnCharts Y w (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+*
        A.toBunPoint.algebra) N T ↔ A.IsNilpotentSection s))
    (Ψ : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra →
      (A.horizontalSections (coadjointComodule k H) ≃ₗ[A.toBunPoint.algebra]
      Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)))
    (hlift : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
        (g : Module.Dual (CommRingCat.of A.toBunPoint.algebra)
          (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)),
      ∃ s : A.horizontalSections (coadjointComodule k H), ∀ {A' : BundlePoint H X} (m : A ⟶ A')
        (hA' : IsField A'.toBunPoint.algebra) (s' : A'.horizontalSections (coadjointComodule k H)),
        LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1 →
          ∀ x x', IsInverseImageForm C (adjointComodule k H) m x x' →
            Ψ A' hA' s' (Submodule.Quotient.mk x') =
              m.toBunHom.map.hom (g (Submodule.Quotient.mk x)))
    (hdef : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
        (x : overlapForms C (adjointComodule k H) A),
      ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A),
        ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra),
          ∃ d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A'),
            d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
              (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
                (coordinatewiseMap m.toBunHom.map.hom)
                (coordinatewiseMap_smul m.toBunHom.map.hom) 1) ∧
            ∀ (s : A'.horizontalSections (coadjointComodule k H)) x',
              IsInverseImageForm C (adjointComodule k H) m x x' →
              β A' hA' 1 d' s 0 = Ψ A' hA' s (Submodule.Quotient.mk x'))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : IsClosed (N y) := by
  have hft := fun y' => finiteType_zeroHomology_smoothPoints hY.2.1 y'
  let R := (algebraOf ((dgPoints.algebra Y).app _ y.1)).1
  have : Algebra.FiniteType k (zeroHomology R) := hft y
  have := Algebra.FiniteType.isNoetherianRing k (zeroHomology R)
  let : Algebra k (SingularityRing R) :=
    ((algebraMap (zeroHomology R) _).comp (algebraMap k (zeroHomology R))).toAlgebra
  let T : CommAlgCat.{u} k :=
    CommAlgCat.of k (SingularityRing R ⧸ nilradical (SingularityRing R))
  have : IsReduced T := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  let π : zeroHomology R →ₐ[k] T :=
    { (Ideal.Quotient.mk (nilradical (SingularityRing R))).comp (algebraMap (zeroHomology R) _) with
      commutes' := fun _ => rfl }
  refine (hpoints y T π).elim fun A h₁ => h₁.elim fun e h₁ => h₁.elim fun h hh => ?_
  have : IsReduced A.toBunPoint.algebra := isReduced_of_injective e e.injective
  let φ : SingularityRing R →+* A.toBunPoint.algebra :=
    e.symm.toAlgHom.toRingHom.comp (Ideal.Quotient.mk (nilradical (SingularityRing R)))
  have hφ : Function.Surjective φ := fun t =>
    (Ideal.Quotient.mk_surjective (e t)).elim fun z hz =>
      ⟨z, (congrArg e.symm hz).trans (e.symm_apply_apply t)⟩
  refine (FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ y.1)).2).elim fun G => ?_
  refine (exists_classMap_amplitude G (hY.isQuasiSmoothAlgebra y)).elim fun n h₂ =>
    h₂.elim fun c hc => ?_
  choose d hd using hdef A
  choose g hgd using fun x => exists_testFunction G hc.1 hc.2.1 hc.2.2 hT
    (isSmoothPoint_of_mem_smoothPoints y) hh φ (d x)
  -- at a field point the functional, its section and the reading of the condition
  have hpt : ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra),
      ∃ s' : A'.horizontalSections (coadjointComodule k H),
        (∀ x x', IsInverseImageForm C (adjointComodule k H) m x x' →
          Ψ A' hA' s' (Submodule.Quotient.mk x') = m.toBunHom.map.hom (g x)) ∧
        ∃ p : PrimeSpectrum (SingularityRing R),
          (∀ z, z ∈ p.asIdeal ↔ m.toBunHom.map.hom (φ z) = 0) ∧
            (p ∈ N y ↔ A'.IsNilpotentSection s') := by
    intro A' m hA'
    have : IsDomain A'.toBunPoint.algebra := IsField.isDomain hA'
    let θ' := m.toBunHom.map.hom.comp (e.symm.toAlgHom.comp π)
    refine (exists_functionalPoint_eq (m.toBunHom.map.hom.toRingHom.comp φ)).elim fun Λ hΛ => ?_
    let := hA'.toField
    have := finite_horizontalSections A' hA' (coadjointComodule k H)
    refine (exists_section_functionalPoint_mem_iff hT hft hY.isQuasiSmoothAlgebra (hβ A' hA')
      (nil := A'.IsNilpotentSection) (hiff A' hA') y
      (hμ m hh) Λ).elim fun s' hs' => ?_
    refine ⟨s', fun x x' hx => ?_, _, fun z => Iff.rfl,
      (iff_of_eq (congrArg (· ∈ N y) hΛ.2)).symm.trans hs'.2⟩
    refine (hd x m hA').elim fun d' hd' => ?_
    exact (hd'.2 s' x' hx).symm.trans (hgd x m.toBunHom.map.hom (μ m) (hμ m hh) (hβ A' hA') d'
      hd'.1 s' fun f d₁ hd₁ => (hs'.1 G f d₁ hd₁).symm.trans (hΛ.1 _))
  refine (exists_universalSection Ψ (hlift A) (fun m _ μ' =>
    IsInverseImageForm.span_eq_top C (adjointComodule k H) m ▸ Submodule.mem_top) g
    (fun m hA' => (hpt m hA').elim fun s' hs' => ⟨s', hs'.1⟩)).elim fun s hs => ?_
  refine (exists_invariantValues A s).elim fun F hF => ?_
  suffices hz : N y = PrimeSpectrum.zeroLocus (φ ⁻¹' F) from
    hz ▸ PrimeSpectrum.isClosed_zeroLocus _
  refine Set.ext fun (p : PrimeSpectrum (SingularityRing R)) => ?_
  let K : CommAlgCat.{u} k := CommAlgCat.of k p.asIdeal.ResidueField
  let ψ : T →ₐ[k] K := Ideal.Quotient.liftₐ _
    (IsScalarTower.toAlgHom k (SingularityRing R) p.asIdeal.ResidueField) fun z hz =>
      Ideal.algebraMap_residueField_eq_zero.2 (nilradical_le_prime p.asIdeal hz)
  let f : A.toBunPoint.algebra ⟶ K := CommAlgCat.ofHom (ψ.comp e.toAlgHom)
  refine (A.exists_lift f).elim fun A' h₃ => h₃.elim fun m hm => ?_
  have hA : A'.toBunPoint.algebra = K :=
    IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) f m
  have hA' : IsField A'.toBunPoint.algebra := hA.symm ▸ Field.toIsField p.asIdeal.ResidueField
  have hf : f = m.toBunHom.map ≫ eqToHom hA :=
    (IsHomLift.fac (LocalSystemPoint.toAlgebra X _) f m).trans (Category.id_comp _)
  have hkey : ∀ z, m.toBunHom.map.hom (φ z) = 0 ↔ z ∈ p.asIdeal := fun z => by
    have h₄ : algebraMap (SingularityRing R) p.asIdeal.ResidueField z =
        (eqToHom hA).hom (m.toBunHom.map.hom (φ z)) :=
      ((congrArg ψ (e.apply_symm_apply _)).symm.trans
        (congrArg (fun j : A.toBunPoint.algebra ⟶ K => j.hom (φ z)) hf))
    rw [← Ideal.algebraMap_residueField_eq_zero, h₄]
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (eqToHom hA)).1).symm
  refine (hpt m hA').elim fun s' hs' => hs'.2.elim fun q hq => ?_
  have hqp : q = p := PrimeSpectrum.ext (Ideal.ext fun z => (hq.1 z).trans (hkey z))
  subst hqp
  refine (hq.2.trans (hF m s' (hs m hA' s' hs'.1))).trans ?_
  exact ⟨fun hr z hz => (hkey z).1 (hr _ hz), fun hr t ht =>
    (hφ t).elim fun z hz => hz ▸ (hkey z).2 (hr (Set.mem_preimage.2 (hz.symm ▸ ht)))⟩

end LanglandsSpectral

end
