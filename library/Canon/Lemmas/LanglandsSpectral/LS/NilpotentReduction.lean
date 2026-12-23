import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.LanglandsSpectral.LS.ChartSolutions
import Canon.Lemmas.LanglandsSpectral.LS.CurveChart
import Canon.Lemmas.LanglandsSpectral.LS.HorizontalOrbitType
import Canon.Lemmas.LanglandsSpectral.LS.SolutionCharts
import Canon.Lemmas.LanglandsSpectral.LS.SolutionConnection
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover

/-!
# Reduction of a nilpotent horizontal section to a parabolic subgroup

Let `A` be a bundle with connection on a curve over an algebraically closed field extension and
`s` a nilpotent horizontal section of its coadjoint bundle.  The orbit of `s` is constant along
the curve, so the points of the torsor where `s` satisfies the equations of the parabolic subgroup
of that orbit form a reduction to the parabolic, kept by the connection, on which `s` kills the
Lie algebra of the parabolic.

## Main results

* `LanglandsSpectral.isSolutionChart_of_point`: the solutions in a chart.
* `LanglandsSpectral.exists_orbit_reduction`: the reduction to a subgroup cut out by the equations
  of the orbit.
* `LanglandsSpectral.exists_parabolic_reduction`: the reduction to a parabolic subgroup.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands WithConv Module
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstSnd)
open LanglandsStatement (exists_coordinateChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A connected reductive group has a maximal torus with a reduced root datum and a
representation with non-degenerate trace form. -/
theorem exists_orbit_data [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (φ : H →ₐc[k] AddMonoidAlgebra k X)
      (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)) (_ : R.IsReduced)
      (_ : RootDecomposition φ R) (M : FDComod k H),
      (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate := by
  have := hH.1
  obtain ⟨X, hX, hfree, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have hcent : ∀ ξ : PointDerivation k H, (∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = 0) →
      ξ ∈ LinearMap.range (torusLieHom φ) := fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  obtain ⟨ι, hfin, R, -, hred, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ hcent
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  exact ⟨X, hX, hfree, φ, ι, hfin, R, hred, F, M,
    (LieModule.traceForm_isSymm k (PointDerivation k H) M).isRefl.nondegenerate_iff_separatingLeft.2
      fun ξ h => hH.eq_zero_of_forall_traceForm hφ hM hcent h⟩

omit [CharZero k] in
/-- The two charts over a field have a common point with values in an algebraically closed
field. -/
theorem exists_chart_common_point {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    (C : Picard.TwoChartCover X.hom) (K : Type u) [CommRing K] [Algebra k K] [Nontrivial K] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω)
      (ψ : K ⊗[k] C.toTwoChartCurve.A₀ →ₐ[k] Ω) (ψ' : K ⊗[k] C.toTwoChartCurve.A₁ →ₐ[k] Ω),
      algHomEquivSpec ψ ≫ prodChart C.ι₀ K = algHomEquivSpec ψ' ≫ prodChart C.ι₁ K := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k] C.toTwoChartCurve.A)
  let ω := IsScalarTower.toAlgHom k (K ⊗[k] C.toTwoChartCurve.A)
    (AlgebraicClosure m.ResidueField)
  refine ⟨_, inferInstance, inferInstance, inferInstance,
    ω.comp (Algebra.TensorProduct.map (AlgHom.id k K) C.toTwoChartCurve.i₀),
    ω.comp (Algebra.TensorProduct.map (AlgHom.id k K) C.toTwoChartCurve.i₁), ?_⟩
  rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
    (isPullback_prodChart_inter K C.isPullback_ι).w]

variable {M : FDComod k H}
  (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)
  {X₀ : Type u} [AddCommGroup X₀] {φ : H →ₐc[k] AddMonoidAlgebra k X₀} {ι₀ : Type v} [Finite ι₀]
  {Y₀ : Type u} [AddCommGroup Y₀] {R : RootDatum ι₀ X₀ Y₀} (F : RootDecomposition φ R)
  {E : Set (PointDerivation k H)} (hE : E.Finite)
  (hEJM : ∀ e ∈ E, e ∈ nilpotentCone k H ∧ ∃ f : PointDerivation k H, ⁅⁅e, f⁆, e⁆ = (2 : k) • e)
  (hcover : ∀ y ∈ nilpotentCone k H, ∃ e ∈ E, ∃ g, lieAdjointRepresentation k H g e = y)

section Chart

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {s : A.horizontalSections (coadjointComodule k H)} (hs : A.IsNilpotentSection s)
  {A₀ : Type u} [CommRing A₀] [Algebra k A₀]
  {ι : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X}
  {r : SchemeTorsor.AffineRestriction A.toBunPoint.torsor (prodChart ι A.toBunPoint.algebra)}
  [IsDedekindDomain (A.toBunPoint.algebra ⊗[k] A₀)] {D : Derivation k A₀ A₀}
  (hD : ∀ m : Ideal (A.toBunPoint.algebra ⊗[k] A₀), m.IsMaximal →
    ∃ t ∈ m, baseDerivation A.toBunPoint.algebra D t ∉ m)
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
  (hd : A.connection.HasDerivation r δ)
  {e f : PointDerivation k H} (he : e ∈ nilpotentCone k H) (hf : ⁅⁅e, f⁆, e⁆ = (2 : k) • e)
  {K₀ : Type u} [Field K₀] [Algebra k K₀] {x₀ : r.torsor.A →ₐ[k] K₀}
  (hx₀ : ∀ η, x₀ (chartValue s r η) =
    algebraMap k K₀ (LieModule.traceForm k (PointDerivation k H) M e η))

include hnd F hE hEJM hcover hs hD hδ hd he hf hx₀ in
/-- **One orbit in a chart**: over every point of the chart the section has a value `e`. -/
theorem exists_point_chart {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (ψ : A.toBunPoint.algebra ⊗[k] A₀ →ₐ[k] K) :
    ∃ x : r.torsor.A →ₐ[k] K,
      (∀ a, x (algebraMap (A.toBunPoint.algebra ⊗[k] A₀) r.torsor.A a) = ψ a) ∧
      ∀ η, x (chartValue s r η) =
        algebraMap k K (LieModule.traceForm k (PointDerivation k H) M e η) := by
  have := finiteType_torsor r
  have : IsNoetherianRing r.torsor.A :=
    Algebra.FiniteType.isNoetherianRing (A.toBunPoint.algebra ⊗[k] A₀) _
  exact exists_point_of_point (coact_chartValue s r) hnd r.torsor.isTorsor
    (lift_chartValue_eq_zero s r hs) (fun I => eq_top_of_derivation_stable hD) hδ.apply_algebraMap
    (derivation_chartValue s r hδ hd) F hE hEJM hcover he hf hx₀ ψ

omit [IsDedekindDomain (A.toBunPoint.algebra ⊗[k] A₀)] in
include hnd F hE hcover hs in
/-- At the generic point of a chart the section has a value in a set of representatives. -/
theorem exists_point_generic [IsDomain (A.toBunPoint.algebra ⊗[k] A₀)] :
    ∃ e ∈ E, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (x : r.torsor.A →ₐ[k] K),
      ∀ η, x (chartValue s r η) =
        algebraMap k K (LieModule.traceForm k (PointDerivation k H) M e η) := by
  have := finiteType_torsor r
  obtain ⟨e, he, x, -, hx⟩ := exists_point_of_type (coact_chartValue s r) hnd r.torsor.isTorsor
    (lift_chartValue_eq_zero s r hs) F hE hcover
    (IsScalarTower.toAlgHom k (A.toBunPoint.algebra ⊗[k] A₀)
      (AlgebraicClosure (FractionRing (A.toBunPoint.algebra ⊗[k] A₀))))
  exact ⟨e, he, _, inferInstance, inferInstance, x, hx⟩

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  (hπ : Function.Surjective π)
  (hker : RingHom.ker (π : H →ₐ[k] H') =
    Ideal.span (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) '' {η |
      π (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) η) = 0}))

include hnd F hE hEJM hcover hs hD hδ hd he hf hx₀ hπ hker in
/-- **The solutions of the equations of the parabolic subgroup in a chart.** -/
theorem isSolutionChart_of_point :
    IsSolutionChart (horizontalVector A s)
      {η | π (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) η) = 0} r π := by
  have := finiteType_torsor r
  have : IsNoetherianRing r.torsor.A :=
    Algebra.FiniteType.isNoetherianRing (A.toBunPoint.algebra ⊗[k] A₀) _
  have hd' : ∀ I : Ideal (A.toBunPoint.algebra ⊗[k] A₀), I ≠ ⊥ →
      (∀ a ∈ I, baseDerivation A.toBunPoint.algebra D a ∈ I) → I = ⊤ :=
    fun I => eq_top_of_derivation_stable hD
  refine ⟨flat_quotient_span_image hd' hδ.apply_algebraMap (derivation_chartValue s r hδ hd) _,
    Algebra.FinitePresentation.of_finiteType.1 inferInstance, fun {K} _ _ _ ψ => ?_,
    fun x y hx hy hxy g hg a ha => ?_⟩
  · obtain ⟨x, hx, hxc⟩ := exists_point_chart hnd F hE hEJM hcover hs hD hδ hd he hf hx₀ ψ
    exact ⟨x, hx, fun η hη => (hxc η).trans (by
      rw [apply_eq_zero_of_map_orbitFunction π hη, map_zero])⟩
  · let L := AlgebraicClosure (FractionRing (A.toBunPoint.algebra ⊗[k] A₀))
    have hL : Function.Injective (algebraMap (A.toBunPoint.algebra ⊗[k] A₀) L) := by
      rw [IsScalarTower.algebraMap_eq _ (FractionRing (A.toBunPoint.algebra ⊗[k] A₀)) L]
      exact (algebraMap (FractionRing (A.toBunPoint.algebra ⊗[k] A₀)) L).injective.comp
        (IsFractionRing.injective _ _)
    obtain ⟨xg, hxg, hxgc⟩ := exists_point_chart hnd F hE hEJM hcover hs hD hδ hd he hf hx₀
      (IsScalarTower.toAlgHom k (A.toBunPoint.algebra ⊗[k] A₀) L)
    exact apply_translation_eq_zero (coact_chartValue s r) r.torsor.isTorsor hd'
      hδ.apply_algebraMap (derivation_chartValue s r hδ hd) hL π hπ hker hxg hxgc hx hy hxy hg ha

omit [IsAlgClosed k] [CharZero k]
  [IsDedekindDomain (A.toBunPoint.algebra ⊗[k] A₀)] in
/-- A value at a point of one chart is a value at a point of another chart over a common
point. -/
theorem exists_point_of_overlap {K : Type u} [Field K] [Algebra k K] {x : r.torsor.A →ₐ[k] K}
    {l : Dual k (PointDerivation k H)} (hx : ∀ η, x (chartValue s r η) = algebraMap k K (l η))
    {ψ : A.toBunPoint.algebra ⊗[k] A₀ →ₐ[k] K}
    (hxψ : ∀ a, x (algebraMap (A.toBunPoint.algebra ⊗[k] A₀) r.torsor.A a) = ψ a)
    {A₁ : Type u} [CommRing A₁] [Algebra k A₁] {ι' : (Spec (.of A₁)).asOver (Spec (.of k)) ⟶ X}
    (r' : SchemeTorsor.AffineRestriction A.toBunPoint.torsor (prodChart ι' A.toBunPoint.algebra))
    (ψ' : A.toBunPoint.algebra ⊗[k] A₁ →ₐ[k] K)
    (h : algHomEquivSpec ψ ≫ prodChart ι A.toBunPoint.algebra =
      algHomEquivSpec ψ' ≫ prodChart ι' A.toBunPoint.algebra) :
    ∃ x' : r'.torsor.A →ₐ[k] K, ∀ η, x' (chartValue s r' η) = algebraMap k K (l η) := by
  have hψ : x.comp (IsScalarTower.toAlgHom k (A.toBunPoint.algebra ⊗[k] A₀) r.torsor.A) = ψ :=
    AlgHom.ext hxψ
  obtain ⟨x', hx', -⟩ := r'.exists_algHom (algHomEquivSpec x ≫ r.point) ψ'
    ((Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec x ≫ ·) r.point_proj).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _)
        ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec hψ))) h))))
  exact ⟨x', fun η => by rw [← chartValue_apply, hx', chartValue_apply, hx]⟩

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- A point of a torsor gives a value to the pulled back functions. -/
theorem totalPullback_eq_zero {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
    {j : Q.tot ⟶ P.tot} (hj : j ≫ P.proj = Q.proj) (a : totalSections Y.hom P.proj.left ⊤)
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q.tot), evalPoint (x ≫ j) a = 0) :
    totalPullback Y.hom _ P.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) j.left
      ((congrArg CommaMorphism.left hj).trans (Category.comp_id _).symm) ⊤ a = 0 :=
  eq_zero_of_forall_point (Z := Q.tot) fun B _ _ x =>
    (evalPoint_eq_zero_iff x _).1 ((specPullback_eq_evalPoint x.left rfl a).trans (h B x))

end Chart

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (hA : IsField A.toBunPoint.algebra)
  (hcl : ∀ p : Polynomial A.toBunPoint.algebra, p.Monic → Irreducible p → ∃ x, p.eval x = 0)
  (s : A.horizontalSections (coadjointComodule k H)) (hs : A.IsNilpotentSection s)

include hA hcl hs hnd F hE hEJM hcover in
/-- **The curve is covered by charts of solutions for one orbit.** -/
theorem exists_isSolutionChart_cover :
    ∃ e ∈ E, ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H'),
      Function.Surjective π →
      RingHom.ker (π : H →ₐ[k] H') =
        Ideal.span (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) '' {η |
          π (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) η) = 0}) →
      ∀ z : (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left,
        ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
          (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶
            X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
          (r : SchemeTorsor.AffineRestriction A.toBunPoint.torsor b),
          IsOpenImmersion b.left ∧ z ∈ Set.range b.left ∧
            IsSolutionChart (horizontalVector A s)
              {η | π (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) η) = 0}
              r π := by
  let _ := hA.toField
  have : IsAlgClosed A.toBunPoint.algebra := .of_exists_root _ hcl
  obtain ⟨C, h₀, h₁, -⟩ := exists_coordinateChartCover (X := X)
  have := C.toTwoChartCurve.finiteType₀
  have := C.toTwoChartCurve.finiteType₁
  have := isDedekindDomain_chart₀ A.toBunPoint.algebra C
  have := isDedekindDomain_chart₁ A.toBunPoint.algebra C
  obtain ⟨φ₀, hφ₀⟩ := h₀.2
  obtain ⟨φ₁, hφ₁⟩ := h₁.2
  obtain ⟨D₀, hD₀⟩ := exists_derivation_ne_zero A.toBunPoint.algebra φ₀ hφ₀
  obtain ⟨D₁, hD₁⟩ := exists_derivation_ne_zero A.toBunPoint.algebra φ₁ hφ₁
  obtain ⟨r₀, δ₀, hδ₀, hd₀⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D₀ A
  obtain ⟨r₁, δ₁, hδ₁, hd₁⟩ := LocalSystemPoint.exists_chartConnection C.ι₁ D₁ A
  obtain ⟨e, heE, K₀, _, _, x₀, hx₀⟩ := exists_point_generic hnd F hE hcover hs (r := r₀)
  obtain ⟨he, f, hf⟩ := hEJM e heE
  obtain ⟨Ω, _, _, _, ψ, ψ', hψ⟩ := exists_chart_common_point C A.toBunPoint.algebra
  obtain ⟨y, hyψ, hy⟩ := exists_point_chart hnd F hE hEJM hcover hs hD₀ hδ₀ hd₀ he hf hx₀ ψ
  obtain ⟨y', hy'⟩ := exists_point_of_overlap hy hyψ r₁ ψ' hψ
  refine ⟨e, heE, fun H' _ _ π hπ hker z => ?_⟩
  have hpair := C.isOpenPair_chart A.toBunPoint.algebra
  exact (hpair.covers z).elim
    (fun hz => ⟨_, inferInstance, inferInstance, _, r₀, hpair.left, hz,
      isSolutionChart_of_point hnd F hE hEJM hcover hs hD₀ hδ₀ hd₀ he hf hx₀ hπ hker⟩)
    fun hz => ⟨_, inferInstance, inferInstance, _, r₁, hpair.right, hz,
      isSolutionChart_of_point hnd F hE hEJM hcover hs hD₁ hδ₁ hd₁ he hf hy' hπ hker⟩

include hA hcl hs hnd F in
/-- **The orbit of a nilpotent horizontal section** over an algebraically closed field: the torsor
is reduced, with its connection, to every subgroup cut out by the equations of this orbit, and there
the section kills the Lie algebra of the subgroup. -/
theorem exists_orbit_reduction [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    ∃ e f x, e ∈ nilpotentCone k H ∧ ⁅⁅e, f⁆, e⁆ = (2 : k) • e ∧
      PointDerivation.map φ x = ⁅e, f⁆ ∧
      ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H'), Function.Surjective π →
      RingHom.ker (π : H →ₐ[k] H') =
        Ideal.span (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) ''
          ((LieModule.traceForm k (PointDerivation k H) M).orthogonal
            (weightAtLeast k ⁅e, f⁆ 2) : Set (PointDerivation k H))) →
      ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
        (C : Q.ConnectionAlongFst) (j : Q.tot ⟶ A.toBunPoint.torsor.tot)
        (hj : j ≫ A.toBunPoint.torsor.proj = Q.proj),
        Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫
          A.toBunPoint.torsor.act ∧
        (∀ {T : Over (Spec (CommRingCat.of k))} (c : T ⟶ firstOver X ⊗ _) (p : T ⟶ Q.tot)
          (hp : p ≫ Q.proj = c ≫ firstSnd X ▷ _), pointAlong C.iso c p hp ≫ j =
            pointAlong A.connection.iso c (p ≫ j) (by rw [Category.assoc, hj, hp])) ∧
        ∀ η, totalPullback
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom _
          A.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) j.left
          ((congrArg CommaMorphism.left hj).trans (Category.comp_id _).symm) ⊤
          (coadjointValue (show equivariantSections _ A.toBunPoint.torsor.proj.left
            A.toBunPoint.torsor.schemeAct A.toBunPoint.torsor.schemeAct_proj
            (coadjointComodule k H) _ from s.1).1 (PointDerivation.map π η)) = 0 := by
  obtain ⟨E, hE, hEJM, hcover⟩ := exists_finite_orbit_representatives hnd F hH
  obtain ⟨e, heE, hcharts⟩ := exists_isSolutionChart_cover hnd F hE
    (fun e he => ⟨(hEJM e he).1, (hEJM e he).2.elim fun f h => ⟨f, h.elim fun _ h => h.1⟩⟩)
    hcover A hA hcl s hs
  obtain ⟨he, f, x, hf, hxf⟩ := hEJM e heE
  refine ⟨e, f, x, he, hf, hxf, fun H' _ _ π hπ hker => ?_⟩
  set l := LieModule.traceForm k (PointDerivation k H) M e
  have horth : ∀ η ∈ (LieModule.traceForm k (PointDerivation k H) M).orthogonal
      (weightAtLeast k ⁅e, f⁆ 2), π (orbitFunction k H l η) = 0 := fun η hη =>
    RingHom.mem_ker.1 (hker.ge (Ideal.subset_span (Set.mem_image_of_mem _ hη)))
  obtain ⟨Q, j, _, hj, hact, hkill, hlift⟩ := exists_solutionTorsor π
    (hcharts H' π hπ (le_antisymm (hker.le.trans (Ideal.span_mono (Set.image_mono horth)))
      (Ideal.span_le.2 (Set.image_subset_iff.2 fun η hη => RingHom.mem_ker.2 hη))))
    hπ s.1.2 fun χ hχ u ξ hξ => lift_map_coact_eq_zero π l hχ u hξ
  obtain ⟨D, hD⟩ := exists_connection_comm hj hact A.connection
    (fun c p => (exists_lift_pointAlong A s hkill hlift c p).1)
    fun c p => (exists_lift_pointAlong A s hkill hlift c p).2
  exact ⟨Q, D, j, hj, hact, hD, fun η => totalPullback_eq_zero hj _ fun B _ _ z =>
    hkill z _ (horth _ (map_mem_orthogonal_of_ker_eq hnd he hf hker η))⟩

include hA hcl hs in
/-- **A nilpotent horizontal section has a reduction to a parabolic subgroup on which it kills
its Lie algebra**, over an algebraically closed field, with a connection that the inclusion
carries to that of the bundle. -/
theorem exists_parabolic_reduction [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
      IsParabolic π ∧
      ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
        (C : Q.ConnectionAlongFst) (j : Q.tot ⟶ A.toBunPoint.torsor.tot)
        (hj : j ≫ A.toBunPoint.torsor.proj = Q.proj),
        Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫
          A.toBunPoint.torsor.act ∧
        (∀ {T : Over (Spec (CommRingCat.of k))} (c : T ⟶ firstOver X ⊗ _) (p : T ⟶ Q.tot)
          (hp : p ≫ Q.proj = c ≫ firstSnd X ▷ _), pointAlong C.iso c p hp ≫ j =
            pointAlong A.connection.iso c (p ≫ j) (by rw [Category.assoc, hj, hp])) ∧
        ∀ η, totalPullback
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom _
          A.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) j.left
          ((congrArg CommaMorphism.left hj).trans (Category.comp_id _).symm) ⊤
          (coadjointValue (show equivariantSections _ A.toBunPoint.torsor.proj.left
            A.toBunPoint.torsor.schemeAct A.toBunPoint.torsor.schemeAct_proj
            (coadjointComodule k H) _ from s.1).1 (PointDerivation.map π η)) = 0 := by
  obtain ⟨X₀, _, _, φ, ι₀, _, R, _, F, M, hnd⟩ := exists_orbit_data hH
  obtain ⟨e, f, x, he, hf, hx, h⟩ := exists_orbit_reduction hnd F A hA hcl s hs hH
  obtain ⟨H', hH'₁, hH'₂, π, hπ, hker⟩ := exists_isParabolic_ker_eq hnd he hf F hx
  exact ⟨H', hH'₁, hH'₂, π, hπ, h H' π hπ.1 hker⟩

end LanglandsSpectral
