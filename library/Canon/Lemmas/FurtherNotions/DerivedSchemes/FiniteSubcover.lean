import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Finite subcovers

The spectrum of an algebra is compact.  So on a prestack with a finite cover by affine Zariski opens
every cover by Zariski opens has a finite subcover.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, 3.3.

## Main results

* `FurtherNotions.exists_finite_subcover`
* `FurtherNotions.hasFiniteAffineOpenCover_iff`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {X : Prestack k}

/-- **Every cover by Zariski opens has a finite subcover** when finitely many affine ones cover. -/
theorem exists_finite_subcover
    (h : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {𝒰 : Set (Set (X.points _⦋0⦌))}
    (hU : ∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) X.proj U)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒰, x ∈ U) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
      ∃ U ∈ 𝒱, x ∈ U := by
  obtain ⟨n, P, hP, hPcov⟩ := h
  choose v hv using fun a ↦ (hP a).2
  choose W hW using fun a (U : 𝒰) ↦ hU U U.2 (v a).1
  have key : ∀ a, ∃ s : Finset 𝒰, ∀ r, ∃ U ∈ s, r ∈ W a U := fun a ↦ by
    have hc : Set.univ ⊆ ⋃ U, (W a U : Set (PrimeSpectrum
        (pointRing (animatedAlgebras.piZero k) X.proj (v a).1))) := fun r _ ↦ by
      obtain ⟨z, e, hz, hr⟩ := exists_field_point X.property (v a).1 r
      have hz' : IsField (pointRing (animatedAlgebras.piZero k) X.proj z.pt) :=
        (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv.isField hz
      obtain ⟨U, hU, hi⟩ := hcov _ hz'
      let := hz'.toField
      let q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) X.proj z.pt) :=
        ⟨⊥, Ideal.isPrime_bot⟩
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hr q ▸ (hW a ⟨U, hU⟩ _ e).1 hi ⟨q, rfl⟩⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun U ↦ (W a U).isOpen) hc
    exact ⟨s, fun r ↦ by simpa using hs (Set.mem_univ r)⟩
  choose s hs using key
  refine ⟨⋃ a, Subtype.val '' (s a : Set 𝒰), Set.iUnion_subset fun a ↦ ?_,
    Set.finite_iUnion fun a ↦ (s a).finite_toSet.image _, fun x hx ↦ ?_⟩
  · rintro _ ⟨U, -, rfl⟩
    exact U.2
  · obtain ⟨a, ha⟩ := hPcov x hx
    obtain ⟨e⟩ := (hv a).nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 ha⟩
    let e' : Edge (v a).1 x := e.map (InfinityCat.fullSubcomplex _ (P a)).ι
    let := hx.toField
    let q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) X.proj x) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨U, hU, hq⟩ := hs a (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) X.proj e').hom.toRingHom q)
    refine ⟨U, Set.mem_iUnion.2 ⟨a, U, hU, rfl⟩, (hW a U x e').2 ?_⟩
    rintro _ ⟨q', rfl⟩
    exact (Subsingleton.elim q q') ▸ hq

/-- **Finitely many affine Zariski opens cover exactly when some affine Zariski opens do and every
cover by Zariski opens has a finite subcover.** -/
theorem hasFiniteAffineOpenCover_iff :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj ↔
      (∃ 𝒰 : Set (Set (X.points _⦋0⦌)),
        (∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) X.proj U ∧ IsAffineSubprestack U) ∧
          ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒰, x ∈ U) ∧
      ∀ 𝒰 : Set (Set (X.points _⦋0⦌)),
        (∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) X.proj U) →
        (∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒰, x ∈ U) →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧
          ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒱, x ∈ U := by
  refine ⟨fun h ↦ ⟨?_, fun _ ↦ exists_finite_subcover h⟩, fun ⟨⟨𝒰, hU, hcov⟩, h⟩ ↦ ?_⟩
  · obtain ⟨n, P, hP, hcov⟩ := h
    refine ⟨Set.range P, ?_, fun x hx ↦ (hcov x hx).imp' P fun i hi ↦ ⟨⟨i, rfl⟩, hi⟩⟩
    rintro _ ⟨i, rfl⟩
    exact hP i
  · obtain ⟨𝒱, hV, hfin, hcov'⟩ := h 𝒰 (fun U h ↦ (hU U h).1) hcov
    obtain ⟨n, P, -, rfl⟩ := hfin.fin_param
    exact ⟨n, P, fun i ↦ hU _ (hV ⟨i, rfl⟩), fun x hx ↦ by simpa using hcov' x hx⟩

end FurtherNotions

end
