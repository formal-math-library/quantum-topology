/-
The open subschemes of an affine scheme, as derived schemes.
-/
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AffineLocal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.LocusPoints
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Open subschemes of an affine scheme

For an open set `U` of the spectrum of a ring `k` the animated `k`-algebras whose spectrum lies over
`U` form a derived stack, the open subscheme `U` of `Spec k`.  When `U` is quasi-compact, finitely
many basic opens cover it, and it is a quasi-compact derived scheme.

## Main results

* `FurtherNotions.openLocus U`: the open subscheme, with `FurtherNotions.isDerivedStack_openLocus`.
* `FurtherNotions.isQuasiCompactScheme_openLocus`: it is a quasi-compact derived scheme.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry Opposite

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The spectrum of the target of a map of algebras lies over the image of that of the source. -/
theorem comap_algebraMap_comap {R S : CommAlgCat.{u} k} (g : R ⟶ S) (q : PrimeSpectrum S) :
    PrimeSpectrum.comap (algebraMap k R) (PrimeSpectrum.comap g.hom.toRingHom q) =
      PrimeSpectrum.comap (algebraMap k S) q := by
  rw [← g.hom.comp_algebraMap]
  rfl

/-- The spectrum of the target of a map lies over every set over which that of the source lies. -/
theorem range_comap_algebraMap_subset {U : Set (PrimeSpectrum k)} ⦃R S : CommAlgCat.{u} k⦄
    (g : R ⟶ S) (h : Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U) :
    Set.range (PrimeSpectrum.comap (algebraMap k S)) ⊆ U := by
  rintro _ ⟨q, rfl⟩
  exact comap_algebraMap_comap g q ▸ h ⟨_, rfl⟩

/-- The spectrum of an algebra lies over a basic open when its element is invertible there. -/
theorem range_comap_algebraMap_subset_basicOpen_iff {R : CommAlgCat.{u} k} {f : k} :
    Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ (PrimeSpectrum.basicOpen f : Set _) ↔
      IsUnit (algebraMap k R f) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hu
    obtain ⟨m, hm, hf⟩ := exists_max_ideal_of_mem_nonunits hu
    exact h ⟨⟨m, hm.isPrime⟩, rfl⟩ hf
  · rintro h _ ⟨q, rfl⟩ hf
    exact q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hf h)

variable (U : TopologicalSpace.Opens (PrimeSpectrum k))

/-- The open subscheme `U` of `Spec k`: the animated algebras whose spectrum lies over `U`. -/
abbrev openLocus : Prestack k :=
  algebraLocus (fun R => Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U)
    range_comap_algebraMap_subset

/-- **An open subscheme is a derived stack.** -/
theorem isDerivedStack_openLocus : IsDerivedStack (openLocus U).obj := by
  refine FurtherTheory.isDerivedStack_algebraLocus _ (fun n A B g hb h => ?_) fun R S g hg h => ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨i, q', rfl⟩ := exists_comap_eq_of_bijective_components g hb q
    exact (comap_algebraMap_comap (g i) q').symm ▸ h i ⟨q', rfl⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hg).2 q
    exact (comap_algebraMap_comap g q').symm ▸ h ⟨q', rfl⟩

/-- The points of an open subscheme at which an element of `k` is invertible. -/
def openChart (f : k) : Set ((openLocus U).points _⦋0⦌) :=
  {x | IsUnit (algebraMap k (pointRing (animatedAlgebras.piZero k) (openLocus U).proj x) f)}

/-- They form a Zariski open. -/
theorem isZariskiOpen_openChart (f : k) :
    IsZariskiOpen (animatedAlgebras.piZero k) (openLocus U).proj (openChart U f) := fun x => by
  refine ⟨PrimeSpectrum.basicOpen (algebraMap k _ f), fun y e => ?_⟩
  refine (range_comap_algebraMap_subset_basicOpen_iff (f := f)).symm.trans
    ⟨fun h => ?_, fun h => ?_⟩
  · rintro _ ⟨q, rfl⟩
    have := h ⟨q, rfl⟩
    rw [← comap_algebraMap_comap (pointMap (animatedAlgebras.piZero k) _ e)] at this
    exact this
  · rintro _ ⟨q, rfl⟩
    rw [← comap_algebraMap_comap (pointMap (animatedAlgebras.piZero k) _ e)]
    exact h ⟨q, rfl⟩

variable {U} in
/-- The animated algebras over which an element of `k` is invertible have an initial one. -/
theorem isAffineSubprestack_openChart [Algebra ℚ k] {f : k}
    (hf : PrimeSpectrum.basicOpen f ≤ U) : IsAffineSubprestack (openChart U f) := by
  let r (A : (animatedAlgebras k) _⦋0⦌) : pointRing (animatedAlgebras.piZero k) (𝟙 _) A :=
    algebraMap k _ f
  have hr : IsNaturalElement (animatedAlgebras.piZero k) (𝟙 _) r := fun e =>
    (pointMap (animatedAlgebras.piZero k) (𝟙 _) e).hom.commutes f
  obtain ⟨y, -, hy, -, hinit⟩ := exists_isStronglyInitial_inter_unitLocus
    (hasLocalisations_piZero (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k))
    (leftHornInclusions.rlp.id_mem _) hr (P := Set.univ) (fun _ _ => trivial)
    (x := animatedAlgebras.ofAlgebra k) (hx := trivial)
    (animatedAlgebras.isStronglyInitial_ofAlgebra.fullSubcomplex _)
  obtain ⟨v, -, hv⟩ := isStronglyInitial_fullSubcomplex_of_subset
    (P := algebraLocusSet fun R : CommAlgCat.{u} k =>
      Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U)
    (fun A hA => (range_comap_algebraMap_subset_basicOpen_iff.2 hA.2).trans hf)
    (R := openChart U f) (fun _ => (and_iff_right trivial).symm) hinit
  exact ⟨v, hv⟩

/-- A field over which some elements of `k` do not all vanish has one of them as a unit. -/
theorem exists_isUnit_algebraMap_of_isField {R : CommAlgCat.{u} k} (hR : IsField R) {t : Set k}
    (h : Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ (PrimeSpectrum.zeroLocus t)ᶜ) :
    ∃ f ∈ t, IsUnit (algebraMap k R f) := by
  let := hR.toField
  obtain ⟨f, hf, hf0⟩ := Set.not_subset.1 (h ⟨⊥, rfl⟩)
  exact ⟨f, hf, isUnit_iff_ne_zero.2 hf0⟩

/-- **A quasi-compact open subscheme is a quasi-compact derived scheme.** -/
theorem isQuasiCompactScheme_openLocus [Algebra ℚ k] (hU : IsCompact (U : Set (PrimeSpectrum k))) :
    (openLocus U).IsQuasiCompactScheme := by
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨hU, U.isOpen⟩
  refine ⟨isDerivedStack_openLocus U, t.card, fun i => openChart U (t.equivFin.symm i),
    fun i => ⟨isZariskiOpen_openChart U _, isAffineSubprestack_openChart fun q hq =>
      ht.subset fun h => hq (h (t.equivFin.symm i).2)⟩, fun x hx => ?_⟩
  obtain ⟨f, hf, hu⟩ := exists_isUnit_algebraMap_of_isField (R := piZeroObj x.1) hx
    (((vertex_mem_fullSubcomplex_iff _).1 x.2).trans ht.superset)
  exact ⟨t.equivFin ⟨f, hf⟩, by dsimp only; rwa [Equiv.symm_apply_apply]⟩

end FurtherNotions

end
