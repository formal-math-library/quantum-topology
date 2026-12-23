import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocus

/-!
# Openness of covered parts is seen over ordinary algebras

The primes of a point seen along edges to points under members of a family pull back along edges.
Every point has an edge to one over an ordinary algebra that is bijective on spectra.  So a covered
part is Zariski open as soon as it is open at the points over ordinary algebras.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, Chapter 2.

## Main results

* `LanglandsSpectral.isZariskiOpen_coveredLocus_of_discretePoints`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
  {ι : Type (u + 1)} {u : ι → P _⦋0⦌}

/-- The primes of a point seen along edges to points under members of a family. -/
private abbrev seen (p : P ⟶ animatedAlgebras k) (u : ι → P _⦋0⦌) (x : P _⦋0⦌) :
    Set (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p x)) :=
  {q | ∃ (i : ι) (z : P _⦋0⦌) (e : Edge x z) (_ : Edge (u i) z),
    q ∈ Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom)}

/-- The map on spectra of a composite. -/
private theorem comap_of_comp {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) (q : PrimeSpectrum C) : PrimeSpectrum.comap h.hom.toRingHom q =
      PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap g.hom.toRingHom q) := by
  subst e
  rfl

/-- A set of primes is open when its preimage along a map with a left inverse on algebras is. -/
private theorem isOpen_of_preimage {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ A)
    (h : f ≫ g = 𝟙 A) {S : Set (PrimeSpectrum A)}
    (hS : IsOpen (PrimeSpectrum.comap f.hom.toRingHom ⁻¹' S)) : IsOpen S :=
  have e : S = PrimeSpectrum.comap g.hom.toRingHom ⁻¹'
      (PrimeSpectrum.comap f.hom.toRingHom ⁻¹' S) :=
    Set.ext fun q ↦ iff_of_eq (congrArg (· ∈ S) (comap_of_comp h q))
  (congrArg IsOpen e).mpr (hS.preimage (PrimeSpectrum.continuous_comap g.hom.toRingHom))

/-- A point with the image of one in a preimage is in the set. -/
private theorem mem_of_eq_of_mem_preimage {α β : Type*} {f : α → β} {S : Set β} {a : β} {q : α}
    (h : a = f q) (hq : q ∈ f ⁻¹' S) : a ∈ S :=
  h.symm ▸ hq

/-- A set contains the range of a map exactly when the preimage is everything. -/
private theorem iff_range_subset_of_preimage_eq {α β : Type*} {f : α → β} {S : Set β} {T : Set α}
    (h : f ⁻¹' S = T) : (∀ q, q ∈ T) ↔ Set.range f ⊆ S := by
  subst h
  rw [Set.range_subset_iff]
  exact forall_congr' fun _ ↦ Set.mem_preimage

variable (hp : leftFibrations p)
include hp

/-- The primes seen pull back along edges. -/
private theorem preimage_seen (u : ι → P _⦋0⦌) {x y : P _⦋0⦌} (e : Edge x y) :
    PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom ⁻¹' seen p u x =
      seen p u y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  ext q
  constructor
  · intro hq
    obtain ⟨v, a, hv, ha⟩ := exists_field_point hp y q
    obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct e a
    have hcomp : pointMap (animatedAlgebras.piZero k) p e ≫
        pointMap (animatedAlgebras.piZero k) p a = pointMap (animatedAlgebras.piZero k) p g :=
      nerve.homEquiv_comp (t.map (p ≫ animatedAlgebras.piZero k))
    have hv' : v.pt ∈ coveredLocus (animatedAlgebras.piZero k) p u :=
      mem_coveredLocus_of_edge hp g fun Q ↦ by
        have hQ : PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p g).hom.toRingHom Q =
            PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom q :=
          (comap_of_comp hcomp Q).trans (congrArg _ (ha Q))
        exact mem_of_eq_of_mem_preimage
          (f := PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom)
          (S := seen p u x) hQ hq
    let := hv.toField
    obtain ⟨i, z, f, d, hf⟩ :=
      hv' (PrimeSpectrum.comap v.ringIso.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩)
    obtain ⟨c, ⟨tc⟩⟩ := InfinityCat.exists_compStruct a f
    exact ⟨i, z, c, d, mem_range_pointMap_comp (animatedAlgebras.piZero k) p tc (ha _) hf⟩
  · rintro ⟨i, z, f, d, hf⟩
    obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct e f
    exact ⟨i, z, g, d, mem_range_pointMap_comp (animatedAlgebras.piZero k) p t rfl hf⟩

/-- A point is covered exactly when the primes seen at a point under it contain its primes. -/
private theorem mem_coveredLocus_iff_range_subset_seen {x y : P _⦋0⦌} (e : Edge x y) :
    y ∈ coveredLocus (animatedAlgebras.piZero k) p u ↔
      Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom) ⊆
        seen p u x := by
  exact iff_range_subset_of_preimage_eq (preimage_seen hp u e)

/-- An open set detecting the covered part at a point consists of the primes seen at it. -/
private theorem isOpen_seen_of_detects {x : P _⦋0⦌}
    {U : TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p x))}
    (hU : ∀ (y : P _⦋0⦌) (e : Edge x y), y ∈ coveredLocus (animatedAlgebras.piZero k) p u ↔
      Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom) ⊆
        U) : IsOpen (seen p u x) := by
  suffices h : (U : Set _) = seen p u x from h ▸ U.isOpen
  ext q
  obtain ⟨v, a, hv, ha⟩ := exists_field_point hp x q
  let := hv.toField
  have hr : Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) p a).hom.toRingHom) = {q} :=
    Set.eq_singleton_iff_unique_mem.2
      ⟨⟨PrimeSpectrum.comap v.ringIso.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩, ha _⟩,
        fun _ ⟨Q, hQ⟩ ↦ hQ.symm.trans (ha Q)⟩
  have h := (hU v.pt a).symm.trans (mem_coveredLocus_iff_range_subset_seen hp a)
  rwa [hr, Set.singleton_subset_iff, Set.singleton_subset_iff] at h

/-- **A covered part is Zariski open when it is open at the points over ordinary algebras.** -/
theorem isZariskiOpen_coveredLocus_of_discretePoints
    (hu : ∀ z : DiscretePoint p, ∃ U : TopologicalSpace.Opens
      (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p z.pt)),
      ∀ (y : P _⦋0⦌) (e : Edge z.pt y), y ∈ coveredLocus (animatedAlgebras.piZero k) p u ↔
        Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom) ⊆
          U) :
    IsZariskiOpen (animatedAlgebras.piZero k) p (coveredLocus (animatedAlgebras.piZero k) p u) :=
  fun x ↦ by
  refine ⟨⟨seen p u x, ?_⟩, fun y e ↦ mem_coveredLocus_iff_range_subset_seen hp e⟩
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint hp x (𝟙 _)
  obtain ⟨U, hU⟩ := hu ⟨z, _, hz⟩
  exact isOpen_of_preimage _ (DiscretePoint.ringIso ⟨z, _, hz⟩).hom he
    ((preimage_seen hp u e).symm ▸ isOpen_seen_of_detects hp hU)

end LanglandsSpectral

end
