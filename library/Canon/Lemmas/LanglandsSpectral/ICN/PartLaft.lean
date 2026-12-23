import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.Laft.FilteredOpens
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.OpenAt
import Canon.Lemmas.DerivedGeometry.SmoothPointFiniteness
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredColimits
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPart

/-!
# Zariski open parts of prestacks locally almost of finite type

The stages of a Postnikov tower have the spectrum of the algebra, and an open set at a stage of a
filtered colimit of algebras that contains the image of the spectrum of the colimit contains that
of a later stage.  So a Zariski open part of a prestack locally almost of finite type is one too.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.

## Main results

* `LanglandsSpectral.isConvergent_part`
* `LanglandsSpectral.preservesFilteredColimitsOfTruncated_part`
* `LanglandsSpectral.isLocallyAlmostOfFiniteType_part`
* `LanglandsSpectral.isLocallyAlmostOfFiniteType_coveredPart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras InfinityCat

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] {B Y Y' : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- A bijective map of the chain of an edge is a bijective map along the edge. -/
theorem bijective_edgeMap {a b : B _⦋0⦌} (e : SSet.Edge a b)
    (hb : Function.Bijective ((show ComposableArrows (CommAlgCat.{u} k) 1 from
      π.app (op ⦋1⦌) e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom) :
    Function.Bijective (edgeMap π e).hom :=
  ((bijective_eqToHom _).comp hb).comp (bijective_eqToHom _)

/-- A point and an edge of the base under it: what a set of primes contains along one, its
transport contains along the other. -/
theorem range_pointMap_subset_iff {q : Y ⟶ B} {g g' : Y _⦋0⦌} (F : SSet.Edge g g') {s t : B _⦋0⦌}
    (e : SSet.Edge s t) (he : q.app _ F.edge = e.edge) (hs : q.app _ g = s)
    (U : TopologicalSpace.Opens (PrimeSpectrum (pointRing π q g))) :
    Set.range (PrimeSpectrum.comap (pointMap π q F).hom.toRingHom) ⊆ (U : Set _) ↔
      seenPrimes π e ⊆
        ((congrArg (fun v => pointRing π (𝟙 B) v) hs) ▸ U :
          TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) s))) := by
  subst hs
  obtain rfl : q.app _ g' = t :=
    (F.map q).tgt_eq.symm.trans ((congrArg (B.δ 0) he).trans e.tgt_eq)
  obtain rfl : F.map q = e := SSet.Edge.ext he
  rfl

/-- Along a filtered colimit of algebras, an open set that contains the primes seen by the leg at a
point contains those seen by an edge from it. -/
theorem exists_edge_seenPrimes_subset {K : SSet.{u + 1}} [SSet.Quasicategory K]
    [∀ n, Small.{u} (K.obj n)] (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K)
    {h : K ⊗ Δ[1] ⟶ B} {x : B _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : InfinityCat.IsColimitCocone (h ≫ π) (π.app _ x)) {v : K _⦋0⦌}
    (U : TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) ((ι₀ ≫ h).app _ v))))
    (hU : seenPrimes π (cylinderLeg h hx v) ⊆ U) :
    ∃ (w : K _⦋0⦌) (e : SSet.Edge v w), seenPrimes π (e.map (ι₀ ≫ h)) ⊆ U :=
  exists_edge_range_comap_subset hK π hx hh U hU

end

variable {k : Type u} [CommRing k] {D : Prestack k} {P : Set (D.points _⦋0⦌)}

/-- A Zariski open is local for joint surjectivity on spectra. -/
theorem isCoverDetected_of_isZariskiOpen
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P) :
    IsCoverDetected (animatedAlgebras.piZero k) D.proj P := fun x h ↦
  (mem_iff_openAt_eq_univ (W := D.obj) hP).2 fun q ↦ by
    obtain ⟨y, e, hy, hq⟩ := h q
    exact (mem_iff_range_subset_openAt (W := D.obj) hP e).1 hy hq

variable (hfwd : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)

/-- **Parts of convergent prestacks seen on spectra are convergent.** -/
theorem isConvergent_part (hD : IsConvergent D)
    (hP : IsCoverDetected (animatedAlgebras.piZero k) D.proj P) :
    IsConvergent (⟨fullPart D.obj P, leftFibrations_fullPart D.property hfwd⟩ : Prestack k) := by
  intro T hT
  have : (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up :
      AsSmall.{u + 1} ℕᵒᵖ ⥤ AsSmall.{u + 1} (WithInitial ℕᵒᵖ)).Faithful :=
    ⟨fun {_ _} _ _ h => ULift.ext _ _ (WithInitial.incl.map_injective (congrArg ULift.down h))⟩
  have : Mono (animatedAlgebras.towerInclusion.{u}) :=
    mono_nerveMap_of_injective _ fun _ _ h =>
      ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))
  let i : Over.mk (towerInclusion ≫ T) ⟶ Over.mk T := Over.homMk towerInclusion rfl
  have : Mono i.left := ‹Mono (animatedAlgebras.towerInclusion.{u})›
  refine SSet.isLocalAlong_of_restricts (leftFibrations_fullPart D.property hfwd)
    (SSet.restricts_fullSubcomplex i P
      ((SSet.isLocalAlong_iff_restricts _ D.property).1 (hD T hT)) fun b hb v ↦ ?_)
  obtain ⟨⟨w⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have lev : ∀ m : ℕᵒᵖ, ∃ t,
      nerveEquiv.symm (AsSmall.up.obj (WithInitial.of m : WithInitial ℕᵒᵖ)) =
        towerInclusion.{u}.app (op ⦋0⦌) t :=
    fun m ↦ ⟨nerveEquiv.symm (AsSmall.up.obj m), nerveEquiv.injective rfl⟩
  cases w with
  | of m =>
    obtain ⟨t, ht⟩ := lev m
    exact (congrArg (fun z => b.left.app (op ⦋0⦌) z ∈ P) ht).mpr (hb t)
  | star =>
    obtain ⟨t, ht⟩ := lev (op 0)
    let ε := nerve.edgeMk ((AsSmall.up.{0, 0, u + 1} (C := WithInitial ℕᵒᵖ)).map
      (WithInitial.homTo (op 0)))
    let e := ε.map b.left
    refine hP.mem_of_surjective e ?_ ((congrArg (fun z => b.left.app (op ⦋0⦌) z ∈ P) ht).mpr (hb t))
    have he : D.proj.app _ e.edge = T.app _ (towerEdge 0) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) _) ε.edge
    have key : ∀ σ, σ = T.app _ (towerEdge 0) →
        Function.Bijective ((piZeroChain σ).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
      rintro _ rfl
      exact bijective_piZeroChain_map _ _ ((hT 0).2 0 le_rfl)
    have hb' := bijective_edgeMap (piZero k) (e.map D.proj) (key _ he)
    let ψ := RingEquiv.ofBijective (edgeMap (piZero k) (e.map D.proj)).hom.toRingHom hb'
    intro q
    refine ⟨PrimeSpectrum.comap ψ.symm.toRingHom q,
      (PrimeSpectrum.comap_comp_apply _ _ q).symm.trans ?_⟩
    refine (congrArg (fun φ => PrimeSpectrum.comap φ q) (?_ : _ = RingHom.id _)).trans
      (PrimeSpectrum.ext rfl)
    exact RingHom.ext fun x => ψ.symm_apply_apply x

/-- Along a filtered colimit of algebras, a point of a Zariski open over the colimit lies in it
from a stage on. -/
theorem exists_stage_forall_mem (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P)
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : InfinityCat.IsColimitCocone (h ≫ piZero k) ((piZero k).app _ x)) {a : AsSmall.{u + 1} J}
    {g y : D.points _⦋0⦌} (E : SSet.Edge g y) (hy : y ∈ P)
    (hE : D.proj.app _ E.edge = (cylinderLeg h hx
      (nerveEquiv.symm a : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)).edge)
    (hs : D.proj.app _ g =
      (ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)) :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b), ∀ (g' : D.points _⦋0⦌) (F : SSet.Edge g g'),
      D.proj.app _ F.edge = ((nerve.edgeMk f).map (ι₀ ≫ h)).edge → g' ∈ P := by
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  have : Small.{u} (AsSmall.{u + 1} J) := inferInstanceAs (Small.{u} (ULift J))
  have : LocallySmall.{u} (AsSmall.{u + 1} J) :=
    ⟨fun a b ↦ inferInstanceAs (Small.{u} (ULift (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩
  have := small_nerve_obj_of_locallySmall.{u} (AsSmall.{u + 1} J)
  obtain ⟨w, e, hbf⟩ := exists_edge_seenPrimes_subset (piZero k)
    SatakeTheory.IndCompletion.isCardinalFiltered_nerve.{u, u + 1, u + 1} hx hh _
    ((range_pointMap_subset_iff (piZero k) E _ hE hs
      (openAt (W := D.obj) hP g)).1 ((mem_iff_range_subset_openAt (W := D.obj) hP E).1 hy))
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact ⟨b, f, fun g' F hF ↦ (mem_iff_range_subset_openAt (W := D.obj) hP F).2
    ((range_pointMap_subset_iff (piZero k) F _ hF hs _).2 hbf)⟩

/-- **Zariski open parts preserve filtered colimits of truncated algebras with the whole.** -/
theorem preservesFilteredColimitsOfTruncated_part {n : ℕ}
    (hD : PreservesFilteredColimitsOfTruncated n D)
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P) :
    PreservesFilteredColimitsOfTruncated n
      (⟨fullPart D.obj P, leftFibrations_fullPart D.property hfwd⟩ : Prestack k) := by
  intro J _ _ h x hh
  let K : SSet.{u + 1} := nerve (AsSmall.{u + 1} J)
  let h' : K ⊗ Δ[1] ⟶ animatedAlgebras k := h ≫ (truncated n).ι
  have hx : ι₁ ≫ h' = SSet.const x.1 := congrArg (· ≫ (truncated n).ι) hh.1
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_fst_iff_pointsAtStart _ h' rfl).1 ?_)
  refine isWeakEquivalence_start_fullSubcomplex D.property hfwd hx
    (fun A _ s => exists_homotopy_const_nerve_of_isFiltered A s)
    (isWeakEquivalence_fst_of_pointsAtStart D h' rfl
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hD J h x hh))) fun c g y E hy _ hE ↦ ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective c
  have hs : D.proj.app _ g = (ι₀ ≫ h').app (op ⦋0⦌) (nerveEquiv.symm a) :=
    (E.map D.proj).src_eq.symm.trans
      ((congrArg ((animatedAlgebras k).δ 1) hE).trans (InfinityCat.homotopyEdge h' _).src_eq)
  obtain ⟨b, f, hbf⟩ := exists_stage_forall_mem hP hx
    ((congrArg (InfinityCat.IsColimitCocone · _) (Category.assoc h (truncated n).ι _)).mpr
      (FurtherNotions.DerivedAlgebras.isColimitCocone_piZero hh)) E hy hE hs
  exact ⟨_, nerve.edgeMk f, hbf⟩

/-- **Zariski open parts of prestacks locally almost of finite type** are locally almost of finite
type. -/
theorem isLocallyAlmostOfFiniteType_part (hD : IsLocallyAlmostOfFiniteType D)
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P) :
    IsLocallyAlmostOfFiniteType
      (⟨fullPart D.obj P, leftFibrations_fullPart D.property hfwd⟩ : Prestack k) :=
  ⟨isConvergent_part hfwd hD.1 (isCoverDetected_of_isZariskiOpen hP),
    fun n ↦ preservesFilteredColimitsOfTruncated_part hfwd (hD.2 n) hP⟩

/-- **The part over an open covered part of a prestack locally almost of finite type** is locally
almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_coveredPart {D W : Prestack k} (r : D.obj ⟶ W.obj)
    {ι : Type (u + 1)} (u : ι → W.points _⦋0⦌) (hD : IsLocallyAlmostOfFiniteType D)
    (hu : IsZariskiOpen (animatedAlgebras.piZero k) W.proj
      (coveredLocus (animatedAlgebras.piZero k) W.proj u)) :
    IsLocallyAlmostOfFiniteType (coveredPart r u) := by
  have h := IsZariskiOpen.preimage (animatedAlgebras.piZero k) hu r.left
  rw [Over.w r] at h
  exact isLocallyAlmostOfFiniteType_part (coveredPoints_forward r u) hD h

end LanglandsSpectral

end
