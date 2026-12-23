/-
A curve whose surface is covered by the upper half-plane.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Curve
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.RationalPoints
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits

/-!
# Curves covered by the half-plane

Let a holomorphic map from the upper half-plane onto the Riemann surface of a smooth projective
curve over `ℂ` have the orbits of a surface group as fibres.  The functions on an affine open subset
of the curve are then the invariant functions on the half-plane with poles over the complement, so
the curve in two charts is the quotient of the half-plane by the group.

## Main definitions

* `UnitaryBundles.Cover.IsInduced`: the charts that a given map from the half-plane covers.

## Main results

* `CurveField.Complex.exists_forall_value_eq`: meromorphic functions as elements of the field.
* `UnitaryBundles.exists_isChart`: the functions on an open subset.
* `UnitaryBundles.exists_twoChartCover_iff_ne`: two charts, the first one misses a given point.
* `UnitaryBundles.exists_isInduced`: the two charts as quotients of the half-plane.
-/

noncomputable section

open Filter Topology UpperHalfPlane CategoryTheory AlgebraicGeometry AlgebraicSet CurveField
open CurveField.Complex FlatConnection LaszloLoops QuantumRep.SUn StableMappingClass.Moduli
open FurtherProofs.LaszloSection StackVerlinde.Bridge LowDimensionalTopology.TwistedHodge
open ClassicalLanglands ClassicalLanglands.CurveBridge ClassicalLanglands.Picard
open scoped Manifold MatrixGroups

namespace UnitaryBundles

section Surface

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- A meromorphic function on the surface that is continuous off finitely many places is an element
regular off them. -/
theorem _root_.CurveField.Complex.exists_forall_value_eq {F : Surface K → ℂ}
    {U : Set (Surface K)} (hU : Uᶜ.Finite) (hF : RiemannSurface.MeromorphicOn F Set.univ)
    (hc : ∀ y ∈ U, ContinuousAt F y) :
    ∃ f : K, ∀ y ∈ U, f ∈ y.place.ring ∧ value y f = F y := by
  obtain ⟨f, hf⟩ := exists_eventuallyEq_value hF hU.toFinset fun y hy =>
    mdifferentiableAt_of_comp_symm ((MeromorphicAt.analyticAt (hF y trivial) (by
      have h1 := (chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
      have h2 := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
      exact (h2.symm ▸ hc y (by simpa using hy)).comp h1)).differentiableAt)
  refine ⟨f, fun y hy => ?_⟩
  have h1 : Tendsto (fun z => value z f) (𝓝[≠] y) (𝓝 (F y)) :=
    ((hc y hy).tendsto.mono_left nhdsWithin_le_nhds).congr' (hf y)
  have h2 : f ∈ y.place.ring := by
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    exact mem_ring_of_ord_nonneg _
      (ord_nonneg_of_tendsto hf0 (h1.comp (tendsto_chartAt_symm_punctured y)))
  exact ⟨h2, tendsto_nhds_unique
    ((mdifferentiableAt_value h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1⟩

end Surface

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The points of the half-plane with one image are an orbit of the surface group. -/
theorem apply_eq_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {P : ℂ → Y} (hP : IsUniformisation (mirrorMarking h) P) (z z' : ℍ) :
    P z = P z' ↔ ∃ γ, mirrorHom h γ • z = z' := by
  have h1 : (mirrorHom h).comp (SurfaceGroupExtension.toSurfaceGroup g) = mirrorMarking h :=
    PresentedGroup.ext fun o => by
      rcases o with _ | x
      · refine Eq.trans ?_ (congrArg reflectConj hh.1).symm
        simp [SurfaceGroupExtension.toSurfaceGroup]
      · simp [SurfaceGroupExtension.toSurfaceGroup, mirrorHom_of hg hh, markedGenerator]
  rw [hP.eq_iff, ← h1]
  exact ((FurtherTheory.Faithful.Marking.toSurfaceGroup_surjective g).exists
    (p := fun γ => mirrorHom h γ • z = z')).symm

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- **The functions on an open subset of the surface** are functions on the half-plane. -/
theorem exists_isChart (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {P : ℂ → Surface K}
    (hP : IsUniformisation (mirrorMarking h) P) {U : Set (Surface K)} (hU : Uᶜ.Finite)
    (hU' : Uᶜ.Nonempty) {A : Type} [CommRing A] [Algebra ℂ A] {φ : A →ₐ[ℂ] K}
    (hφ : Function.Injective φ) (hφU : ∀ f, (∃ a, φ a = f) ↔ ∀ y ∈ U, f ∈ y.place.ring)
    {D : Set ℍ} (hD : ∀ z : ℍ, z ∈ D ↔ P z ∉ U) :
    ∃ v : {z // z ∉ D} → A →ₐ[ℂ] ℂ, (∀ z a, v z a = value (P z.1) (φ a)) ∧
      IsChart (mirrorHom h) D v := by
  have horb := apply_eq_iff hg hh hP
  have hmem : ∀ z : {z // z ∉ D}, P z.1 ∈ U := fun z => not_not.1 fun h => z.2 ((hD z).2 h)
  have hreg : ∀ (z : {z // z ∉ D}) a, φ a ∈ (P z.1).place.ring := fun z a =>
    (hφU _).1 ⟨a, rfl⟩ _ (hmem z)
  choose σ hσ using hP.surjective
  have hfin : (σ '' Uᶜ).Finite := hU.image σ
  have hS : ∀ z, z ∈ D ↔ ∃ γ, mirrorHom h γ • z ∈ σ '' Uᶜ := fun z => by
    rw [hD]
    constructor
    · intro hz
      obtain ⟨γ, hγ⟩ := (horb z (σ (P z))).1 (hσ _).symm
      exact ⟨γ, _, hz, hγ.symm⟩
    · rintro ⟨γ, y, hy, hγ⟩
      rwa [(horb z _).2 ⟨γ, hγ.symm⟩, hσ]
  have hnear := eventually_notMem (isProperCocompact_mirrorHom hg hh) hfin hS
  refine ⟨fun z =>
    { toFun := fun a => value (P z.1) (φ a)
      map_one' := by rw [map_one, value_one]
      map_mul' := fun a b => by rw [map_mul, value_mul (hreg z a) (hreg z b)]
      map_zero' := by rw [map_zero, ← map_zero (algebraMap ℂ K), value_algebraMap]
      map_add' := fun a b => by rw [map_add, value_add (hreg z a) (hreg z b)]
      commutes' := fun c => by rw [φ.commutes, value_algebraMap]; rfl }, fun _ _ => rfl,
    ⟨_, hfin, hU'.image σ, hS⟩, fun γ z z' hz => AlgHom.ext fun a =>
      congrArg (value · (φ a)) ((horb z.1 z'.1).2 ⟨γ, hz⟩).symm, fun a => ?_, fun n u hu hinv => ?_⟩
  · obtain ⟨n, hn⟩ := (hU.image fun y => -ord y.place (φ a)).bddAbove
    refine ⟨n.toNat, (value · (φ a)) ∘ P, fun _ => rfl, fun z hz => MeromorphicAt.analyticAt
      ((hP.meromorphicAt_apply _ z).1 (meromorphicAt_value _ _))
      ((mdifferentiableAt_value (hreg ⟨z, hz⟩ a)).continuousAt.comp
        (hP.mdifferentiableAt z).continuousAt), fun z hz =>
      ⟨(hP.meromorphicAt_apply _ z).1 (meromorphicAt_value _ _), ?_⟩⟩
    rw [← hP.order_apply]
    rcases eq_or_ne (φ a) 0 with h0 | h0
    · rw [RiemannSurface.order, meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun c => by
        rw [Function.comp_apply, h0, ← map_zero (algebraMap ℂ K), value_algebraMap])]
      exact le_top
    · rw [order_value h0]
      have := hn ⟨_, (hD z).1 hz, rfl⟩
      exact_mod_cast (by dsimp only at this; omega : -(n.toNat : ℤ) ≤ ord (P z).place (φ a))
  · obtain ⟨f, hf, ha, hm⟩ := hu
    have hF : ∀ z : {z // z ∉ D}, f (σ (P z.1)) = f z.1 := fun z => by
      obtain ⟨γ, hγ⟩ := (horb z.1 (σ (P z.1))).1 (hσ _).symm
      have h1 : σ (P z.1) ∉ D := fun h => (hD _).1 h (by rw [hσ]; exact hmem z)
      rw [← hf ⟨_, h1⟩, ← hf z]
      exact hinv γ z ⟨_, h1⟩ hγ
    have hev : ∀ z : ℍ, (fun y => f (σ y)) ∘ P =ᶠ[𝓝[≠] (z : ℂ)] f := fun z => by
      filter_upwards [hnear z] with w hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact hF ⟨w, hw⟩
    obtain ⟨k, hk⟩ := exists_forall_value_eq (F := fun y => f (σ y)) hU (fun y _ => by
      rw [← hσ y, hP.meromorphicAt_apply]
      refine MeromorphicAt.congr ?_ (hev _).symm
      by_cases hz : σ y ∈ D
      exacts [(hm _ hz).1, (ha _ hz).meromorphicAt]) fun y hy => by
        have hz : σ y ∉ D := fun h => (hD _).1 h (by rwa [hσ])
        have h1 : ContinuousAt ((fun y => f (σ y)) ∘ P) (σ y) :=
          (ha _ hz).continuousAt.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hev _).symm
            (hF ⟨_, hz⟩).symm)
        intro V hV
        refine mem_map.2 (mem_of_superset
          (hσ y ▸ hP.image_mem_nhds (h1 (by rwa [Function.comp_apply, hσ]))) ?_)
        rintro _ ⟨w, hw, rfl⟩
        exact hw
    obtain ⟨a, rfl⟩ := (hφU k).2 fun y hy => (hk y hy).1
    have hau : ∀ z : {z // z ∉ D}, value (P z.1) (φ a) = u z := fun z =>
      ((hk _ (hmem z)).2.trans (hF z)).trans (hf z).symm
    refine ⟨a, hau, fun b hb => hφ (by_contra fun hne => ?_)⟩
    obtain ⟨x⟩ : Nonempty (Surface K) := inferInstance
    obtain ⟨y, hy, hyU⟩ := ((eventually_ord_eq_zero (φ b - φ a) x).and
      (CurveField.Complex.eventually_notMem hU.toFinset x)).exists
    have hz : σ y ∉ D := fun h => (hD _).1 h (by rw [hσ]; simpa using hyU)
    refine value_ne_zero (sub_ne_zero.2 hne) hy ?_
    rw [← hσ y, value_sub (hreg ⟨_, hz⟩ b) (hreg ⟨_, hz⟩ a), hau ⟨_, hz⟩, sub_eq_zero]
    exact hb ⟨_, hz⟩

section Curve

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]

/-- Every point is the only one outside the first chart of some cover by two charts. -/
theorem exists_twoChartCover_iff_ne (y : Surface (RationalFunctions X)) :
    ∃ C : TwoChartCover X.hom, ∀ x : Surface (RationalFunctions X),
      (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y := by
  obtain ⟨f, hf, hreg⟩ := exists_pole_only_at y
  have ht : Transcendental ℂ f :=
    exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne fun c hc =>
      hf (hc ▸ y.place.algebraMap_mem c)
  obtain ⟨C, hC⟩ := exists_twoChartCover X.hom ht
  refine ⟨C, fun x => ?_⟩
  rw [hC, toPlace_closedPoint]
  exact ⟨fun h e => hf (e ▸ h), hreg x⟩

/-- The functions on an open subset of the curve in the field of rational functions. -/
def toRationalAlg (U : X.left.Opens) [Nonempty U] :
    letI := (constants X.hom U).toAlgebra
    Γ(X.left, U) →ₐ[ℂ] RationalFunctions X :=
  letI := (constants X.hom U).toAlgebra
  { toRational U with commutes' := toRational_constHom U }

/-- A function and its restriction are one rational function. -/
theorem toRational_map {U V : X.left.Opens} [Nonempty U] [Nonempty V] (hVU : V ≤ U)
    (a : Γ(X.left, U)) :
    toRational V (X.left.presheaf.map (homOfLE hVU).op a) = toRational U a :=
  TopCat.Presheaf.germ_res_apply ..

/-- A function on an open subset that is not constant has a pole outside. -/
theorem exists_toRational_notMem {U : X.left.Opens} [Nonempty U] {a : Γ(X.left, U)}
    (ha : letI := (constants X.hom U).toAlgebra; Transcendental ℂ a) :
    ∃ y : Surface (RationalFunctions X), toRational U a ∉ y.place.ring := by
  let _ := (constants X.hom U).toAlgebra
  exact exists_notMem_ring fun h =>
    ha ((isAlgebraic_algHom_iff (toRationalAlg U) (toRational_injective U)).1 h)

/-- The functions on an open subset of the curve are functions on the half-plane. -/
theorem exists_isChart_opens (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {P : ℂ → Surface (RationalFunctions X)} (hP : IsUniformisation (mirrorMarking h) P)
    (U : X.left.Opens) [Nonempty U]
    (hU : ∃ y : Surface (RationalFunctions X), (closedPoint y : X.left) ∉ U)
    {D : Set ℍ} (hD : ∀ z : ℍ, z ∈ D ↔ (closedPoint (P z) : X.left) ∉ U) :
    letI := (constants X.hom U).toAlgebra
    ∃ v : {z // z ∉ D} → Γ(X.left, U) →ₐ[ℂ] ℂ, (∀ z a, v z a = value (P z.1) (toRational U a)) ∧
      IsChart (mirrorHom h) D v := by
  let _ := (constants X.hom U).toAlgebra
  exact exists_isChart hg hh hP (U := {y | (closedPoint y : X.left) ∈ U}) (φ := toRationalAlg U)
    (((finite_closedPoints_diff X.hom ⊤ U).preimage (placeEquiv X.hom).symm.injective.injOn).subset
      fun y hy => ⟨trivial, hy⟩) hU (toRational_injective U)
    (fun f => ⟨fun ⟨a, ha⟩ y hy => ha ▸ toRational_mem hy a, exists_toRational_eq⟩) hD

/-- The points of the cover `U` are the values of the map `P` from the half-plane. -/
structure Cover.IsInduced {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {C : TwoChartCover X.hom}
    (U : Cover j C.toTwoChartCurve) (P : ℂ → Surface (RationalFunctions X)) : Prop where
  mem_iff₀ : ∀ z : ℍ, z ∈ U.D₀ ↔ (closedPoint (P z) : X.left) ∉ C.U₀
  mem_iff₁ : ∀ z : ℍ, z ∈ U.D₁ ↔ (closedPoint (P z) : X.left) ∉ C.U₁
  apply₀ : ∀ [Nonempty C.U₀] z a, U.v₀ z a = value (P z.1) (toRational C.U₀ a)
  apply₁ : ∀ [Nonempty C.U₁] z a, U.v₁ z a = value (P z.1) (toRational C.U₁ a)

/-- **The two charts of a curve are quotients of the half-plane.** -/
theorem exists_isInduced (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {P : ℂ → Surface (RationalFunctions X)}
    (hP : IsUniformisation (mirrorMarking h) P) (C : TwoChartCover X.hom) :
    ∃ U : Cover (mirrorHom h) C.toTwoChartCurve, U.IsInduced P := by
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  have := C.nonempty_inf
  obtain ⟨y₀, hy₀⟩ := exists_toRational_notMem C.transcendental₀
  obtain ⟨y₁, hy₁⟩ := exists_toRational_notMem C.transcendental₁
  have h₀ : (closedPoint y₀ : X.left) ∉ C.U₀ := fun h => hy₀ (toRational_mem h _)
  have h₁ : (closedPoint y₁ : X.left) ∉ C.U₁ := fun h => hy₁ (toRational_mem h _)
  obtain ⟨v₀, hv₀, hc₀⟩ := exists_isChart_opens hg hh hP C.U₀ ⟨y₀, h₀⟩
    (D := {z : ℍ | (closedPoint (P z) : X.left) ∉ C.U₀}) fun _ => Iff.rfl
  obtain ⟨v₁, hv₁, hc₁⟩ := exists_isChart_opens hg hh hP C.U₁ ⟨y₁, h₁⟩
    (D := {z : ℍ | (closedPoint (P z) : X.left) ∉ C.U₁}) fun _ => Iff.rfl
  obtain ⟨v, hv, hc⟩ := exists_isChart_opens hg hh hP (C.U₀ ⊓ C.U₁) ⟨y₀, fun h => h₀ h.1⟩
    (D := {z : ℍ | (closedPoint (P z) : X.left) ∉ C.U₀} ∪
      {z : ℍ | (closedPoint (P z) : X.left) ∉ C.U₁}) fun z => by
        rw [TopologicalSpace.Opens.mem_inf, not_and_or]
        exact Iff.rfl
  refine ⟨⟨_, _, v₀, v₁, v, hc₀, hc₁, hc, ?_, fun z a => ?_, fun z a => ?_⟩, fun _ => Iff.rfl,
    fun _ => Iff.rfl, hv₀, hv₁⟩
  · rw [Set.disjoint_left]
    intro z hz hz'
    exact (TopologicalSpace.Opens.mem_sup.1
      (C.sup_eq_top.ge (TopologicalSpace.Opens.mem_top _))).elim hz hz'
  · exact (hv z _).trans ((congrArg (value (P z.1)) (toRational_map inf_le_left a)).trans
      (hv₀ ⟨z.1, fun h => z.2 (.inl h)⟩ a).symm)
  · exact (hv z _).trans ((congrArg (value (P z.1)) (toRational_map inf_le_right a)).trans
      (hv₁ ⟨z.1, fun h => z.2 (.inr h)⟩ a).symm)

/-- The first of the two charts as a quotient of the half-plane. -/
theorem exists_cover (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {P : ℂ → Surface (RationalFunctions X)}
    (hP : IsUniformisation (mirrorMarking h) P) (C : TwoChartCover X.hom) [Nonempty C.U₀] :
    ∃ U : Cover (mirrorHom h) C.toTwoChartCurve,
      (∀ z : ℍ, z ∈ U.D₀ ↔ (closedPoint (P z) : X.left) ∉ C.U₀) ∧
      ∀ z a, U.v₀ z a = value (P z.1) (toRational C.U₀ a) := by
  obtain ⟨U, hU⟩ := exists_isInduced hg hh hP C
  exact ⟨U, hU.mem_iff₀, hU.apply₀⟩

/-- The first chart of a pointed cover is the complement of the image of `i`. -/
theorem Cover.IsInduced.mem_iff_ne (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {P : ℂ → Surface (RationalFunctions X)}
    (hP : IsUniformisation (mirrorMarking h) P) {C : TwoChartCover X.hom}
    {U : Cover (mirrorHom h) C.toTwoChartCurve} (hU : U.IsInduced P) {d : ℕ} (hd : U.IsPointed d)
    (y : Surface (RationalFunctions X)) : (closedPoint y : X.left) ∈ C.U₀ ↔ y ≠ P I := by
  obtain ⟨z, rfl⟩ := hP.surjective y
  rw [← not_iff_not, ← hU.mem_iff₀, hd.mem_iff, not_not, eq_comm]
  exact (apply_eq_iff hg hh hP I z).symm

end Curve

end UnitaryBundles
