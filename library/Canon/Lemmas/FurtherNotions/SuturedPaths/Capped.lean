/-
The complex over the integers of a balanced diagram as a weighted complex of the capped diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularPaths
import Canon.Lemmas.FurtherNotions.SuturedPaths.Continuation
import Canon.Lemmas.FurtherNotions.SuturedPaths.HatRegular
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Sutured.Floer

/-!
# The weighted complex of the capping of a balanced diagram

On a capped balanced diagram with data that are the complex structure at the tuples with a point
outside the image of the diagram, the discs and the solutions of continuation equations in classes
that avoid the basepoint stay in the image.  So weights of the classes that are multiplicative on
those with a representative in the image give one weighted signed homology for all paths regular
for the hat complex.

Let the sign of each counted disc of the balanced diagram be a weight of the class of its image
times the sign of the image.  Then the homology over the integers of a set of generators of the
balanced diagram is that of the weighted complex on their images.

## Main results

* `FurtherNotions.SuturedPaths.nonempty_cyclesModBoundaries_equiv_capped`: independence of the path.
* `FurtherNotions.SuturedPaths.nonempty_homology_equiv_weighted`: the identification of the homologies.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FloerAnalysis.Continuation (discs)
open FarFloer FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

/-- Finitely many orbits of index one avoid the basepoints at a regular path of an admissible
diagram. -/
theorem finite_hatOrbit {B : BasedDiagram} (A : Based.AnalyticData B) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hB : B.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : A.IsPath J) (hr : B.IsHatRegular p J) (x y : B.Generator) : Finite (HatOrbit J x y) :=
  finite_sigma_of_classes ((finite_classes A hJ hB x y 1).subset
      fun _ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    fun _ hφ => finite_unparametrizedModuli A hp hp' hJ hr hφ.1 hφ.2

/-- Regularity for the hat complex depends on the path over `[0, 1]` only. -/
theorem isHatRegular_congr {B : BasedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J J' : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (h : EqOn J J' (Icc 0 1)) (hr : B.IsHatRegular p J) : B.IsHatRegular p J' :=
  fun x y φ hφ u hu hne => Conjugation.isRegularDisc_congr_path (fun _ hs => h hs)
    (hr x y φ hφ u ((moduliSpace_congr h _ _ _ _ _).symm ▸ hu) hne)

section Image

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface}
  (C : D.Capping K) (hs : 0 < D.size)

/-- The class has a representative in the image of the diagram. -/
abbrev HasRepInImage [Nonempty D.Surface] {x y : (cappedDiagram C hs).Generator}
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size)) :
    Prop :=
  ∃ u : {u // IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) u},
    Quot.mk _ u = φ ∧ ∀ z, u.1 z ∈ (Stab.mapPoints D.size C.map).target

variable {A : Based.AnalyticData (cappedDiagram C hs)}
  (hA : ∀ s, (∃ a ∈ points s, a ∉ C.map.target) → s ∈ A.nearDiagonal)

include hA

/-- A disc for a field that is the complex structure on the open set of the data, in a class with
multiplicity zero at the basepoint, stays in the image. -/
theorem forall_mem_target_of_field
    {F : ℂ → ∀ s : SymmetricProductSpace C.Closed D.size,
      TangentSpace 𝓘(ℝ, Fin D.size → ℂ) s →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) s}
    (hF : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ s ∈ A.nearDiagonal, ∀ v : Fin D.size → ℂ,
      F ζ s v = Complex.I • v)
    {x y : SymmetricProductSpace C.Closed D.size}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hu : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.size → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ ζ ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.size → ℂ) (diskExtension u) ζ Complex.I =
        F ζ (diskExtension u ζ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.size → ℂ) (diskExtension u) ζ (1 : ℂ)))
    (hfree : IsWFree (range ∘ C.lower) (range ∘ C.upper) ![C.base]
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y))
    (z : closedBall (0 : ℂ) 1) : u z ∈ (Stab.mapPoints D.size C.map).target := by
  intro p hp
  by_contra hpt
  have hla := fun k => (isCompact_range (C.isCurveFamily_lower'.continuous k)).isClosed
  have hua := fun k => (isCompact_range (C.isCurveFamily_upper'.continuous k)).isClosed
  have hsub : C.map.targetᶜ ⊆ (⋃ j, (range ∘ C.lower) j ∪ (range ∘ C.upper) j)ᶜ := by
    refine fun q hq hqU => hq ?_
    simp only [mem_iUnion, mem_union] at hqU
    obtain ⟨k, ⟨s, rfl⟩ | ⟨s, rfl⟩⟩ := hqU
    · exact C.map.map_source (C.lower_mem_source k (mem_range_self s))
    · exact C.map.map_source (C.upper_mem_source k (mem_range_self s))
  have hcomp : p ∈ connectedComponentIn
      (⋃ j, (range ∘ C.lower) j ∪ (range ∘ C.upper) j)ᶜ C.base :=
    C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn
      (show C.base ∈ C.map.targetᶜ from C.base_notMem) hsub hpt
  obtain ⟨v, hv, he, hn⟩ := CLS.hasClassMultiplicity_of_mem_connectedComponentIn hla hua
    (hsub C.base_notMem) hcomp ((hfree 0 0).2 rfl)
  have hoff := connectedComponentIn_subset _ _ hcomp
  simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hoff
  obtain ⟨J₀, ⟨-, -, hVo, -⟩, -⟩ := A.exists_isNearlySymmetric
  refine (Polygon.nonneg_of_homotopicWith (J := F) hVo
    (fun s hs' => hA s ⟨p, Stab.mem_image_mk_iff.1 hs', hpt⟩) hF hsm (fun ζ hζ _ => heq ζ hζ) ?_
    ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 he) hn).2 rfl z
      (Stab.mem_image_mk_iff.2 hp)
  rintro f hf w hw hmem
  rcases le_total 0 (w : ℂ).re with hre | hre
  · exact Stab.notMem_points_of_mem_torus (fun k => (hoff k).1) (hf.2.2.1 w hw hre)
      (Stab.mem_image_mk_iff.1 hmem)
  · exact Stab.notMem_points_of_mem_torus (fun k => (hoff k).2) (hf.2.2.2 w hw hre)
      (Stab.mem_image_mk_iff.1 hmem)

variable [Nonempty D.Surface]

/-- **The classes of the discs** that avoid the basepoint have a representative in the image. -/
theorem hasRepInImage_hatOrbit
    {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hJ : A.IsPath J) {x y : (cappedDiagram C hs).Generator}
    (t : HatOrbit (D := cappedDiagram C hs) J x y) : HasRepInImage C hs t.1.1 := by
  obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
  dsimp only
  obtain ⟨u, ⟨-, hW, rfl, hol⟩, -⟩ := hO
  exact ⟨⟨u, hW⟩, rfl, forall_mem_target_of_field C hs hA (F := fun ζ => J (stripCoordinate ζ))
    (fun ζ hζ => hJ.2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ)) hW hol.1 hol.2 hφ.1⟩

/-- **The classes of the solutions** that avoid the basepoint have a representative in the
image. -/
theorem hasRepInImage_hatMember
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hL : ∀ t, A.IsPath (L t)) {x y : (cappedDiagram C hs).Generator}
    (t : HatMember (D := cappedDiagram C hs) L x y) : HasRepInImage C hs t.1.1 := by
  obtain ⟨⟨φ, hφ⟩, u, hu⟩ := t
  dsimp only
  obtain ⟨-, hW, rfl, hsm, heq⟩ := hu
  exact ⟨⟨u, hW⟩, rfl, forall_mem_target_of_field C hs hA
    (F := fun ζ => L (stripTime ζ) (stripCoordinate ζ))
    (fun ζ hζ => (hL _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ)) hW hsm heq hφ.1⟩

/-- **Independence of the path.**  Weights multiplicative on the classes with a representative in
the image give, on every set of generators closed under these classes, one weighted homology at
all paths regular for the hat complex. -/
theorem nonempty_cyclesModBoundaries_equiv_capped {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
    (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
      (Based.TR.upperTorus (cappedDiagram C hs)))
    (r : ∀ x y : (cappedDiagram C hs).Generator,
      WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) →
          ℤˣ)
    (hD : D.IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤) (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
    (hmul : ∀ (x y z : (cappedDiagram C hs).Generator) (φ ψ),
      HasRepInImage C hs (x := x) (y := y) φ →
      HasRepInImage C hs (x := y) (y := z) ψ → r x z (juxtapose φ ψ) = r x y φ * r y z ψ)
    {S : Set (cappedDiagram C hs).Generator}
    (hS : ∀ (x y : (cappedDiagram C hs).Generator) (φ),
      HasRepInImage C hs (x := x) (y := y) φ → (x ∈ S ↔ y ∈ S))
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hJ : A.IsPath J) (hJ' : A.IsPath J') (hr : (cappedDiagram C hs).IsHatRegular p J)
    (hr' : (cappedDiagram C hs).IsHatRegular p J') :
    Nonempty (FarFloer.CyclesModBoundaries (weightedDifferential o' r J S) ≃ₗ[ℤ]
      FarFloer.CyclesModBoundaries (weightedDifferential o' r J' S)) :=
  nonempty_cyclesModBoundaries_equiv_of_isHatRegular (D := cappedDiagram C hs) (A := A)
    (P := fun x y φ => HasRepInImage C hs (x := x) (y := y) φ)
    (isAdmissible_cappedDiagram C hs hD) hp hp' h𝒥 o' r hmul
    (fun _ hL _ _ t => hasRepInImage_hatOrbit C hs hA hL t)
    (fun _ hL _ _ t => hasRepInImage_hatMember C hs hA hL t) hS hJ hJ' hr hr'

end Image

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K) (hs : 0 < D.size) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
  (or : T.Orientations)
  (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
    (Based.TR.upperTorus (cappedDiagram C hs)))
  (r : ∀ x y : (cappedDiagram C hs).Generator,
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) → ℤˣ)

/-- The signs of the counted discs are weights times the signs of their images. -/
abbrev HasWeightedSigns : Prop :=
  ∀ (J : T.Path) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    D.IsCounted x y φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
    ∀ φ' : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1,
      Stab.pushDisk C.map (C.generatorEquiv x).1 u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ)
          (C.pushPath J.1) (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ' →
        or.diskSign J.1 φ {v | IsTranslate u v} =
          (r (C.generatorEquiv x) (C.generatorEquiv y) φ' : ℤ) *
            o'.diskSign (x := C.generatorEquiv x) (y := C.generatorEquiv y) (C.pushPath J.1) φ'
              {v | IsTranslate (Stab.pushDisk C.map (C.generatorEquiv x).1 u) v}

variable (hK : IsCompact K) (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)
  (hw : HasWeightedSigns C hs or o' r) (J : T.Path)
  (hfin : ∀ x y, Finite (HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) x y))

include hK hVK hout hw hfin

/-- The signed count is the weighted count of the orbits on the capped diagram. -/
theorem signedCount_eq_orbitCount (x y : D.Generator) :
    or.signedCount J.1 x y (D.IsCounted x y) =
      orbitCount o' r (C.pushPath J.1) (C.generatorEquiv x) (C.generatorEquiv y) := by
  have hbij := C.bijOn_image_pushDisk hK hVK hout J x y
  set c := (C.generatorEquiv x).1
  have huniq : ∀ {φ μ ν}, IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper)
      (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1) φ μ →
      IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) φ ν → μ = ν :=
    fun h h' => Based.isMaslovIndex_unique (D := cappedDiagram C hs) h h'
  have hex : ∀ t : (Σ φ : {φ // D.IsCounted x y φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ.1)),
      ∃ t' : HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) (C.generatorEquiv x)
        (C.generatorEquiv y), t'.2.1 = Stab.pushDisk C.map c '' t.2.1 := by
    intro t
    obtain ⟨φ', ⟨h1, -, h3⟩, hO⟩ :=
      hbij.mapsTo ⟨t.1.1, ⟨(t.1.2.1 1).2 rfl, t.1.2⟩, t.2.2⟩
    exact ⟨⟨⟨φ', h3, h1⟩, ⟨_, hO⟩⟩, rfl⟩
  choose e he using hex
  have hebij : Function.Bijective e := by
    refine ⟨fun t t' h => ?_, fun t' => ?_⟩
    · obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
      obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
      obtain rfl : O = O' := hbij.injOn ⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, hO⟩
        ⟨φ', ⟨(hφ'.1 1).2 rfl, hφ'⟩, hO'⟩ (((he ⟨⟨φ, hφ⟩, O, hO⟩).symm.trans
          (congrArg (fun s => s.2.1) h)).trans (he ⟨⟨φ', hφ'⟩, O', hO'⟩))
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
      rfl
    · obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
      obtain ⟨O, ⟨φ, ⟨-, hφ⟩, hO⟩, hOO⟩ := hbij.surjOn
        ⟨φ', ⟨hφ'.2, fun μ hμ => huniq hμ hφ'.2, hφ'.1⟩, hO'⟩
      refine ⟨⟨⟨φ, hφ⟩, O, hO⟩, ?_⟩
      have h := he ⟨⟨φ, hφ⟩, O, hO⟩
      generalize e ⟨⟨φ, hφ⟩, O, hO⟩ = s at h ⊢
      obtain ⟨⟨ψ, hψ⟩, P, hP⟩ := s
      obtain rfl : P = O' := h.trans hOO
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hP hO'
      rfl
  have := hfin (C.generatorEquiv x) (C.generatorEquiv y)
  rw [Signs.signedCount_eq_finsum or (Finite.of_injective e hebij.1)]
  refine finsum_eq_of_bijective e hebij fun t => ?_
  obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := t
  have h := he ⟨⟨φ, hφ⟩, _, u, hu, rfl⟩
  obtain ⟨-, hW, hcls, hol⟩ := id hu
  have hus := C.forall_mem_source hVK hout J hW hol (hcls.symm ▸ hφ)
  rw [Stab.image_pushDisk_orbit hus] at h
  generalize e ⟨⟨φ, hφ⟩, _, u, hu, rfl⟩ = s at h ⊢
  obtain ⟨⟨ψ, hψ⟩, P, hP⟩ := s
  obtain rfl : P = _ := h
  exact hw J x y φ hφ u hu ψ (GLUB.eq_setOf_isTranslate hP (IsTranslate.refl _)).2

/-- **The homology of a set of generators of the balanced diagram is that of the weighted capped
complex** on their images. -/
theorem nonempty_homology_equiv_weighted (G : Set D.Generator) :
    Nonempty (T.homology J or G ≃+
      FarFloer.CyclesModBoundaries (weightedDifferential o' r (C.pushPath J.1)
        (C.generatorEquiv '' G))) := by
  classical
  have : Finite (cappedDiagram C hs).Generator := (cappedDiagram C hs).finite_generator
  have : Finite D.Generator := Finite.of_equiv _ C.generatorEquiv.symm
  let S : ↥G ≃ ↥(C.generatorEquiv '' G : Set (cappedDiagram C hs).Generator) :=
    C.generatorEquiv.image G
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) S
  have := Fintype.ofFinite ↥G
  have := Fintype.ofFinite ↥(C.generatorEquiv '' G : Set (cappedDiagram C hs).Generator)
  have hcomm : L.toLinearMap ∘ₗ or.signedDifferential J.1 D.IsCounted G =
      weightedDifferential o' r (C.pushPath J.1) (C.generatorEquiv '' G) ∘ₗ L.toLinearMap := by
    refine Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single, FarFloer.finsum_single_apply]
    rw [signedCount_eq_orbitCount C hs or o' r hK hVK hout hw J hfin]
    congr 1
    exact congrArg (fun w => orbitCount o' r _ _ w.1) (S.apply_symm_apply z)
  obtain ⟨e⟩ := Signs.nonempty_linearEquiv_of_bijective_homology hcomm
    (fun a _ ⟨b, hb⟩ => ⟨L.symm b, L.injective (by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, L.apply_symm_apply, hb, LinearEquiv.coe_coe])⟩)
    fun b hb => ⟨L.symm b, L.injective (by
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, L.apply_symm_apply, hb]),
      by rw [LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]; exact zero_mem _⟩
  exact ⟨e.toAddEquiv⟩

end FurtherNotions.SuturedPaths
