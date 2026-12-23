import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledScheme
import Canon.Lemmas.FurtherNotions.DerivedSchemes.TwoCopies
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The derived scheme of an affine scheme with a closed part doubled

`Spec k` with the complement of an open `U` doubled, as a prestack on animated algebras, is covered
by two affine opens.  If that complement has codimension two, as for the plane with doubled origin,
then its diagonal is not affine and every cover by affine opens has two members that do not meet
in an affine.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack`
* `FurtherNotions.not_exists_isStronglyInitial_doubledPrestack`,
  `FurtherNotions.exists_forall_notMem_doubledPrestack`
* `FurtherNotions.not_hasAffineDiagonal_doubledPrestack`
* `FurtherNotions.exists_not_isAffineSubprestack_inter_doubledPrestack`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry Simplicial InfinityCat SSet

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (U : (Spec (CommRingCat.of k)).Opens)

/-- `Spec k` with the complement of the open `U` doubled, as a prestack. -/
abbrev doubledPrestack : Prestack k :=
  elementsPrestack (largeSchemePoints (doubledScheme U))

/-- **`Spec k` with a closed part doubled is covered by two affine opens.** -/
theorem hasFiniteAffineOpenCover_doubledPrestack :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (doubledPrestack U).proj := by
  refine ⟨2, ![elementsIn fun R ↦ {sectionPoint (firstCopy U) R},
      elementsIn fun R ↦ {sectionPoint (secondCopy U) R}], fun i ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i
    · exact ⟨isZariskiOpen_elementsIn (exists_opens_sectionPoint (firstCopy U)),
        isAffineSubprestack_elementsIn (map_sectionPoint (firstCopy U))⟩
    · exact ⟨isZariskiOpen_elementsIn (exists_opens_sectionPoint (secondCopy U)),
        isAffineSubprestack_elementsIn (map_sectionPoint (secondCopy U))⟩
  · let := hx.toField
    exact (eq_sectionPoint_or U (elementAt x)).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩

/-- The copies agree where an element with basic open in `U` is invertible. -/
theorem sectionPoint_copies_eq_of_isUnit {x : k} (hx : PrimeSpectrum.basicOpen x ≤ U)
    (R : CommAlgCat.{u} k) (h : IsUnit (algebraMap k R x)) :
    sectionPoint (firstCopy U) R = sectionPoint (secondCopy U) R :=
  (sectionPoint_copies_iff U R).2 fun p ↦ hx (show x ∉ (algebraMap k R) ⁻¹' p.asIdeal from
    fun hp ↦ p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hp h))

variable {U}

/-- The copies differ over the ground ring when there is something to double. -/
theorem sectionPoint_copies_ne (hU : U ≠ ⊤) : sectionPoint (firstCopy U) (CommAlgCat.of k k) ≠
    sectionPoint (secondCopy U) (CommAlgCat.of k k) := fun h ↦
  hU (top_le_iff.1 fun p _ ↦ (sectionPoint_copies_iff U (CommAlgCat.of k k)).1 h p)

variable [IsDomain k] {x y : k}

/-- **An affine part does not contain both copies.** -/
theorem notMem_secondCopy (hx : x ≠ 0) (hX : PrimeSpectrum.basicOpen x ≤ U) (hU : U ≠ ⊤)
    {P : Set ((doubledPrestack U).points _⦋0⦌)} (hP : ∀ {x y}, Edge x y → x ∈ P → y ∈ P)
    (haff : IsAffineSubprestack P)
    (h : (classicalPoint (sectionPoint (firstCopy U) (CommAlgCat.of k k))).pt ∈ P) :
    (classicalPoint (sectionPoint (secondCopy U) (CommAlgCat.of k k))).pt ∉ P :=
  notMem_of_isAffineSubprestack (map_sectionPoint _) (map_sectionPoint _)
    (sectionPoint_copies_ne hU) hP haff (sectionPoint_copies_eq_of_isUnit U hX _
      (IsUnit.mk0 (algebraMap k (FractionRing k) x) fun h ↦ hx
        (FaithfulSMul.algebraMap_injective k (FractionRing k) (h.trans (map_zero _).symm)))) h

/-- **`Spec k` with a closed part doubled is not affine.** -/
theorem not_exists_isStronglyInitial_doubledPrestack (hx : x ≠ 0)
    (hX : PrimeSpectrum.basicOpen x ≤ U) (hU : U ≠ ⊤) :
    ¬ ∃ v : (doubledPrestack U).points _⦋0⦌, IsStronglyInitial v := fun ⟨_, hv⟩ ↦
  notMem_secondCopy hx hX hU (P := Set.univ) (fun _ _ ↦ trivial) ⟨_, isStronglyInitial_univ hv⟩
    trivial trivial

/-- **No affine parts contain all points**: over `k × k` there is one in both copies. -/
theorem exists_forall_notMem_doubledPrestack (hx : x ≠ 0) (hX : PrimeSpectrum.basicOpen x ≤ U)
    (hU : U ≠ ⊤) {ι : Type*} {P : ι → Set ((doubledPrestack U).points _⦋0⦌)}
    (hP : ∀ i {x y}, Edge x y → x ∈ P i → y ∈ P i) (haff : ∀ i, IsAffineSubprestack (P i)) :
    ∃ x, ∀ i, x ∉ P i := by
  let R := CommAlgCat.of k k
  obtain ⟨v, hv⟩ := (bijective_points_prod (doubledScheme U) R R).2
    ((sectionPoint (firstCopy U) R).down, (sectionPoint (secondCopy U) R).down)
  have h₀ : (largeSchemePoints (doubledScheme U)).map
      (CommAlgCat.ofHom (AlgHom.fst k k k) : CommAlgCat.of k (k × k) ⟶ R) ⟨v⟩ =
      sectionPoint (firstCopy U) R := ULift.ext _ _ (congrArg Prod.fst hv :)
  have h₁ : (largeSchemePoints (doubledScheme U)).map
      (CommAlgCat.ofHom (AlgHom.snd k k k) : CommAlgCat.of k (k × k) ⟶ R) ⟨v⟩ =
      sectionPoint (secondCopy U) R := ULift.ext _ _ (congrArg Prod.snd hv :)
  refine ⟨(classicalPoint (F := largeSchemePoints (doubledScheme U))
    (R := CommAlgCat.of k (k × k)) ⟨v⟩).pt, fun i hi ↦ ?_⟩
  obtain ⟨e₀, -⟩ := exists_edge_classicalPoint_map (F := largeSchemePoints (doubledScheme U)) ⟨v⟩
    (CommAlgCat.ofHom (AlgHom.fst k k k) : CommAlgCat.of k (k × k) ⟶ R)
  obtain ⟨e₁, -⟩ := exists_edge_classicalPoint_map (F := largeSchemePoints (doubledScheme U)) ⟨v⟩
    (CommAlgCat.ofHom (AlgHom.snd k k k) : CommAlgCat.of k (k × k) ⟶ R)
  exact notMem_secondCopy hx hX hU (hP i) (haff i) (h₀ ▸ hP i e₀ hi) (h₁ ▸ hP i e₁ hi)

variable (hx : Prime x) (hxy : ¬ x ∣ y) (hX : PrimeSpectrum.basicOpen x ≤ U)
  (hY : PrimeSpectrum.basicOpen y ≤ U) (hU : U ≠ ⊤)
include hx hxy hX hY hU

/-- **With a closed part of codimension two doubled, the diagonal is not affine.** -/
theorem not_hasAffineDiagonal_doubledPrestack : ¬ HasAffineDiagonal (doubledPrestack U).proj := by
  refine not_hasAffineDiagonal_elementsPrestack (map_sectionPoint (firstCopy U))
    (map_sectionPoint (secondCopy U)) (sectionPoint_copies_ne hU) hx hxy
    (fun R φ h ↦ sectionPoint_copies_eq_of_isUnit U hX R ?_)
    fun R φ h ↦ sectionPoint_copies_eq_of_isUnit U hY R ?_
  all_goals exact φ.commutes _ ▸ h

/-- **With a closed part of codimension two doubled, affine opens that cover do not meet in
affines.** -/
theorem exists_not_isAffineSubprestack_inter_doubledPrestack {ι : Type*}
    {P : ι → Set ((doubledPrestack U).points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) (doubledPrestack U).proj (P i) ∧
      IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) (doubledPrestack U).proj x) →
      ∃ i, x ∈ P i) : ∃ i j, ¬ IsAffineSubprestack (P i ∩ P j) := by
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum k, p ∉ U := by
    by_contra! h
    exact hU (top_le_iff.1 fun p _ ↦ h p)
  let A := Localization.AtPrime p.asIdeal
  have hle := p.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDomain A := IsLocalization.isDomain_localization hle
  have hinj : Function.Injective (algebraMap k A) := IsLocalization.injective A hle
  have hxp : x ∈ p.asIdeal := by_contra fun h ↦ hp (hX h)
  have hxA : Prime (algebraMap k A x) := by
    rw [← Ideal.span_singleton_prime fun h ↦ hx.ne_zero (hinj (h.trans (map_zero _).symm)),
      ← Set.image_singleton, ← Ideal.map_span]
    refine IsLocalization.isPrime_of_isPrime_disjoint p.asIdeal.primeCompl A _
      ((Ideal.span_singleton_prime hx.ne_zero).2 hx) ?_
    exact Set.disjoint_left.2 fun a ha h ↦
      ha ((Ideal.span_singleton_le_iff_mem _).2 hxp h)
  have hxyA : ¬ algebraMap k A x ∣ algebraMap k A y := by
    rintro ⟨z, hz⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl z
    have h : s * y = x * a := hinj (by
      rw [map_mul, map_mul, hz, mul_left_comm, IsLocalization.mk'_spec'])
    exact (hx.dvd_or_dvd ⟨a, h⟩).elim
      (fun hs ↦ s.2 (Ideal.mem_of_dvd _ hs hxp)) hxy
  refine exists_not_isAffineSubprestack_inter (map_sectionPoint (firstCopy U))
    (map_sectionPoint (secondCopy U)) (fun h ↦ hp ?_) hxA hxyA
    (fun R φ h ↦ sectionPoint_copies_eq_of_isUnit U hX R ?_)
    (fun R φ h ↦ sectionPoint_copies_eq_of_isUnit U hY R ?_) (eq_sectionPoint_or U) hP hcov
  · have hA := (sectionPoint_copies_iff U (CommAlgCat.of k A)).1 h (IsLocalRing.closedPoint A)
    exact (PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := p.asIdeal)) :
      PrimeSpectrum.comap (algebraMap k A) (IsLocalRing.closedPoint A) = p) ▸ hA
  · exact ((φ.comp (IsScalarTower.toAlgHom k k A)).commutes x) ▸ h
  · exact ((φ.comp (IsScalarTower.toAlgHom k k A)).commutes y) ▸ h

end FurtherNotions

end
