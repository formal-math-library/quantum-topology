import Canon.Lemmas.DerivedGeometry.DG.ConnectionRecognition
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.HomotopyIndex

/-!
# Localisations of tuples of connections keep coCartesian edges

An edge of the nerve of tuples of connections that is coCartesian over pointed finite sets is a
strongly coCartesian map.  Every localisation of the tuples over pointed finite sets with values
in a coCartesian fibration is a symmetric monoidal functor.

## Main results

* `FurtherTheory.DeRhamLine.isStronglyCocartesian_of_isCoCartesianEdge`;
* `FurtherTheory.DeRhamLine.isCoCartesianEdge_app_of_isLocalization`;
* `FurtherTheory.DeRhamLine.isSymMonFunctor_of_isLocalization`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.ConnectionTuples CobordismGeneral.Localisation

namespace FurtherTheory.DeRhamLine

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

/-- The morphism of an edge of a nerve. -/
theorem arrowBelow_toNFin_edgeMk {X Y : ConnectionTuples δ} (φ : X ⟶ Y) :
    arrowBelow (D := FinPtd.{u + 1}) (toNFin δ) (nerve.edgeMk φ) = (positions δ).map φ :=
  (congrArg nerve.homEquiv (Edge.ext (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) :
    (nerve.edgeMk φ).map (toNFin δ) = nerve.edgeMk ((positions δ).map φ))).trans
      (nerve.homEquiv_edgeMk _)

/-- Edges of a nerve with equal classes in the homotopy category have equal morphisms. -/
theorem eq_of_homMk_eq {X Y : ConnectionTuples δ} {f g : X ⟶ Y}
    (h : Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated =
      Truncated.HomotopyCategory.homMk (nerve.edgeMk g).toTruncated) : f = g := by
  let p : nerve (ConnectionTuples δ) ⟶ nerve (ConnectionTuples δ) := 𝟙 _
  have hp : ∀ r : X ⟶ Y, arrowBelow p (nerve.edgeMk r) = r := fun r =>
    (congrArg nerve.homEquiv (Edge.ext rfl :
      (nerve.edgeMk r).map p = nerve.edgeMk r)).trans (nerve.homEquiv_edgeMk r)
  have h' := congrArg (indexFunctor p).map h
  exact (hp f).symm.trans (((indexFunctor_map p (nerve.edgeMk f)).symm.trans
    (h'.trans (indexFunctor_map p (nerve.edgeMk g)))).trans (hp g))

/-- A coCartesian edge over pointed finite sets is a strongly coCartesian map of tuples. -/
theorem isStronglyCocartesian_of_isCoCartesianEdge {X Y : ConnectionTuples δ} (φ : X ⟶ Y)
    (hφ : IsCoCartesianEdge (toNFin δ) (ComposableArrows.mk₁ φ)) :
    (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ := by
  refine { toIsHomLift := IsHomLift.map (positions δ) φ, universal_property' := ?_ }
  intro Z g φ' hφ'
  have hg : (positions δ).map φ ≫ g = (positions δ).map φ' :=
    IsHomLift.eq_of_isHomLift (positions δ) ((positions δ).map φ ≫ g) φ'
  have he : IsCoCartesianEdge (toNFin δ) (nerve.edgeMk φ).edge := hφ
  obtain ⟨r, hr, ⟨s⟩⟩ := IsCoCartesianEdge.exists_comp_eq (D := FinPtd.{u + 1})
    (p := toNFin δ) he (nerve.edgeMk φ') g
    (((congrArg (· ≫ g) (arrowBelow_toNFin_edgeMk φ)).trans hg).trans
      (arrowBelow_toNFin_edgeMk φ').symm)
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective r
  have hχ : (positions δ).map χ = g := (arrowBelow_toNFin_edgeMk χ).symm.trans hr
  refine ⟨χ, ⟨?_, (nerve.nonempty_compStruct_iff φ χ φ').1 ⟨s⟩⟩, fun χ' hχ' => ?_⟩
  · rw [← hχ]
    exact IsHomLift.map (positions δ) χ
  · obtain ⟨hl, hc⟩ := hχ'
    obtain ⟨s'⟩ := (nerve.nonempty_compStruct_iff φ χ' φ').2 hc
    refine eq_of_homMk_eq (IsCoCartesianEdge.eq_of_comp_eq (D := FinPtd.{u + 1}) (p := toNFin δ) he
      ?_ ((Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).symm))
    refine (arrowBelow_toNFin_edgeMk χ').trans (Eq.trans ?_ hr.symm)
    exact (IsHomLift.eq_of_isHomLift (positions δ) g χ').symm

variable {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} {Λ : nerve (ConnectionTuples δ) ⟶ Q}

/-- A localisation of the tuples of connections over pointed finite sets sends strongly
coCartesian maps to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isLocalization (hq : IsCoCartesianFibration q)
    (hΛq : Λ ≫ q = toNFin δ) (hΛ : IsLocalization Λ (quasiIsos δ)) {X Y : ConnectionTuples δ}
    (φ : X ⟶ Y) (hφ : (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ) :
    IsCoCartesianEdge q (Λ.app _ (ComposableArrows.mk₁ φ)) := by
  obtain ⟨E, L, q₀, -, hE, hq₀, hLq, hL, hLcc, -, -⟩ := exists_symMonLocalization δ
  have := hE
  have := hq.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have hLAt : IsLocalizationAt (· ∈ quasiIsos δ) L := isLocalizationAt_mem_of_isLocalization hL
  have hΛAt : IsLocalizationAt (· ∈ quasiIsos δ) Λ := isLocalizationAt_mem_of_isLocalization hΛ
  obtain ⟨T, hTq, hover⟩ := exists_extension_over_of_isLocalizationAt hq hLAt
    hΛAt.1 (hLq.trans hΛq.symm)
  obtain ⟨T₁, hT₁, hLT⟩ := exists_isEquivalence_of_isLocalizationAt hLAt hΛAt
  have hT : InfinityCat.IsEquivalence T := hT₁.of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hLAt inferInstance (natEquiv_trans hLT
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hover.areNaturallyEquivalent)))))
  exact (hover.isCoCartesianEdge_app_iff hq _).1
    (IsEquivalence.isCoCartesianEdge_app (D := FinPtd.{u + 1}) hT
      (fun x => eqToIso (congrArg nerveEquiv (ConcreteCategory.congr_hom
        (NatTrans.congr_app hTq.symm _) x)))
      (fun {x y} d => by
        subst hTq
        exact (Category.comp_id _).trans (Category.id_comp _).symm) (hLcc φ hφ))

/-- **A localisation of the tuples of connections over pointed finite sets is a symmetric monoidal
functor.** -/
theorem isSymMonFunctor_of_isLocalization (hq : IsCoCartesianFibration q)
    (hΛq : Λ ≫ q = toNFin δ) (hΛ : IsLocalization Λ (quasiIsos δ)) :
    IsSymMonFunctor (toNFin δ) q Λ := by
  refine ⟨hΛq, fun e he => ?_⟩
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_app_of_isLocalization hq hΛq hΛ φ
    (isStronglyCocartesian_of_isCoCartesianEdge φ he)

end FurtherTheory.DeRhamLine

end
