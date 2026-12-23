/-
The punctured plane, a quasi-compact derived scheme that is not affine.
-/
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AffineLocus
import Canon.Lemmas.FurtherNotions.DerivedSchemes.OpenSubscheme

/-!
# The punctured plane

Let `x` and `y` be elements of a domain `k` of which `x` is prime and does not divide `y`, and let
them not generate the unit ideal.  The open subscheme of `Spec k` where they do not both vanish is
not affine: a function on it is a fraction with the denominator `x ^ n` and one with the denominator
`y ^ m`, so it comes from `k`.  An example is the plane without its origin.

## Main results

* `FurtherNotions.not_isStronglyInitial_openLocus`: the open subscheme is not affine.
* `FurtherNotions.puncturedPlane`, with `FurtherNotions.isQuasiCompactScheme_puncturedPlane` and
  `FurtherNotions.not_isStronglyInitial_puncturedPlane`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry Opposite

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The point of an open subscheme that an algebra gives whose spectrum lies over it. -/
def openPoint {U : TopologicalSpace.Opens (PrimeSpectrum k)} {R : CommAlgCat.{u} k}
    (h : Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U) : (openLocus U).points _⦋0⦌ :=
  ⟨AffineOpenPoints.discrete R, (vertex_mem_fullSubcomplex_iff _).2
    (range_comap_algebraMap_subset (piZeroOfAlgebraIso R).inv h)⟩

/-- The ring of that point is the algebra. -/
def openPointRing {U : TopologicalSpace.Opens (PrimeSpectrum k)} {R : CommAlgCat.{u} k}
    (h : Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U) :
    pointRing (animatedAlgebras.piZero k) (openLocus U).proj (openPoint h) ≅ R :=
  piZeroOfAlgebraIso R

/-- A map of algebras gives an edge between their points. -/
def openPointEdge {U : TopologicalSpace.Opens (PrimeSpectrum k)} {R S : CommAlgCat.{u} k}
    (h : Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U)
    (h' : Set.range (PrimeSpectrum.comap (algebraMap k S)) ⊆ U) (f : R ⟶ S) :
    SSet.Edge (openPoint h) (openPoint h') :=
  fullSubcomplexEdge ((nerve.edgeMk f).map (animatedAlgebras.ofAlgebraFunctor k))

/-- The open set where two elements do not both vanish. -/
def nonvanishing (x y : k) : TopologicalSpace.Opens (PrimeSpectrum k) :=
  PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y

/-- The spectrum of an algebra lies over it when the elements generate the unit ideal. -/
theorem range_subset_nonvanishing_iff {R : CommAlgCat.{u} k} {x y : k} :
    Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ nonvanishing x y ↔
      ∃ a b : R, a * algebraMap k R x + b * algebraMap k R y = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hne
    obtain ⟨m, hm, hI⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap k R x, algebraMap k R y})
      fun h1 => by
        obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 h1)
        exact hne a b hab
    rcases h ⟨⟨m, hm.isPrime⟩, rfl⟩ with h | h
    · exact h (hI (Ideal.subset_span (by simp)))
    · exact h (hI (Ideal.subset_span (by simp)))
  · rintro ⟨a, b, hab⟩ _ ⟨q, rfl⟩
    by_contra h
    rw [SetLike.mem_coe, nonvanishing, TopologicalSpace.Opens.mem_sup, not_or] at h
    simp only [PrimeSpectrum.mem_basicOpen, not_not] at h
    exact q.2.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ add_mem (Ideal.mul_mem_left _ a h.1)
      (Ideal.mul_mem_left _ b h.2)))

/-- A map of algebras that factors through the localisation away from `x` takes every element to a
fraction with a power of `x` as denominator. -/
theorem exists_mul_pow_eq_of_comp {A B C K : CommAlgCat.{u} k} {x : k}
    (i : B ≅ CommAlgCat.of k (Localization.Away x)) (j : C ≅ K) {f : A ⟶ B} {g : B ⟶ C} {e : A ⟶ C}
    (h : f ≫ g = e) (a : A) :
    ∃ (n : ℕ) (p : k), (e ≫ j.hom).hom a * algebraMap k K x ^ n = algebraMap k K p := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj x ((f ≫ i.hom).hom a : Localization.Away x)
  refine ⟨n, p, ?_⟩
  have h1 : e ≫ j.hom = (f ≫ i.hom) ≫ i.inv ≫ g ≫ j.hom := by simp [← h]
  rw [h1, ← (i.inv ≫ g ≫ j.hom).hom.commutes, ← (i.inv ≫ g ≫ j.hom).hom.commutes, ← map_pow]
  exact (map_mul (i.inv ≫ g ≫ j.hom).hom _ _).symm.trans
    (congrArg (i.inv ≫ g ≫ j.hom).hom hp)

/-- Let an open subscheme have an initial point, and let `x` be invertible only over it.  Then its
functions become fractions with a power of `x` as denominator in the field of fractions. -/
theorem exists_pointMap_mul_pow_eq [IsDomain k] {U : TopologicalSpace.Opens (PrimeSpectrum k)}
    {v : (openLocus U).points _⦋0⦌} (hv : IsStronglyInitial v) {x : k} (hx : x ≠ 0)
    (hU : PrimeSpectrum.basicOpen x ≤ U)
    (h : Set.range (PrimeSpectrum.comap (algebraMap k (CommAlgCat.of k (FractionRing k)))) ⊆ U)
    (e : SSet.Edge v (openPoint h))
    (a : pointRing (animatedAlgebras.piZero k) (openLocus U).proj v) :
    ∃ (n : ℕ) (p : k),
      (pointMap (animatedAlgebras.piZero k) (openLocus U).proj e ≫ (openPointRing h).hom).hom a *
        algebraMap k (FractionRing k) x ^ n = algebraMap k (FractionRing k) p := by
  let R := CommAlgCat.of k (Localization.Away x)
  have hR : Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U :=
    (range_comap_algebraMap_subset_basicOpen_iff.2 (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away x) x)).trans hU
  let f : R ⟶ CommAlgCat.of k (FractionRing k) := CommAlgCat.ofHom
    (IsLocalization.Away.liftAlgHom (S := Localization.Away x) x
      (f := Algebra.ofId k (FractionRing k)) (isUnit_iff_ne_zero.2 (by simpa [Algebra.ofId_apply])))
  obtain ⟨e₀⟩ := hv.nonempty_edge (openPoint hR)
  obtain ⟨t⟩ := hv.nonempty_compStruct e₀ (openPointEdge hR h f) e
  exact exists_mul_pow_eq_of_comp (openPointRing hR) (openPointRing h)
    (AffineOpenPoints.pointMap_comp (animatedAlgebras.piZero k) (openLocus U).proj t) a

/-- **The open subscheme where two coprime elements do not both vanish is not affine.** -/
theorem not_isStronglyInitial_openLocus [IsDomain k] {x y : k} (hx : Prime x) (hxy : ¬ x ∣ y)
    (h : ∀ a b : k, a * x + b * y ≠ 1) (v : (openLocus (nonvanishing x y)).points _⦋0⦌) :
    ¬ IsStronglyInitial v := by
  intro hv
  have hy0 : y ≠ 0 := fun h => hxy (h ▸ dvd_zero x)
  have hinj := IsFractionRing.injective k (FractionRing k)
  have hx0 : algebraMap k (FractionRing k) x ≠ 0 := by simpa using hx.ne_zero
  have hy1 : algebraMap k (FractionRing k) y ≠ 0 := by simpa using hy0
  have hK : Set.range (PrimeSpectrum.comap (algebraMap k (CommAlgCat.of k (FractionRing k)))) ⊆
      nonvanishing x y :=
    range_subset_nonvanishing_iff.2 ⟨(algebraMap k (FractionRing k) x)⁻¹, 0, by
      rw [zero_mul, add_zero]
      exact inv_mul_cancel₀ hx0⟩
  obtain ⟨e⟩ := hv.nonempty_edge (openPoint hK)
  -- every function on an initial point comes from `k`
  have key (a : pointRing (animatedAlgebras.piZero k) (openLocus (nonvanishing x y)).proj v) :
      ∃ p : k, (pointMap (animatedAlgebras.piZero k) _ e ≫ (openPointRing hK).hom).hom a =
        algebraMap k (FractionRing k) p := by
    obtain ⟨n, p, hp⟩ := exists_pointMap_mul_pow_eq hv hx.ne_zero le_sup_left hK e a
    obtain ⟨m, q, hq⟩ := exists_pointMap_mul_pow_eq hv hy0 le_sup_right hK e a
    have hpq : p * y ^ m = q * x ^ n := hinj (by
      rw [map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
      exact mul_right_comm _ _ _)
    obtain ⟨r, rfl⟩ := hx.pow_dvd_of_dvd_mul_right n (fun h => hxy (hx.dvd_of_dvd_pow h))
      (Dvd.intro_left q hpq.symm)
    refine ⟨r, mul_right_cancel₀ (pow_ne_zero n hx0) (hp.trans ?_)⟩
    rw [map_mul, map_pow, mul_comm]
  obtain ⟨a, b, hab⟩ := range_subset_nonvanishing_iff.1 ((vertex_mem_fullSubcomplex_iff _).1 v.2)
  obtain ⟨p, hp⟩ := key a
  obtain ⟨q, hq⟩ := key b
  refine h p q (hinj ?_)
  have hφ {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] FractionRing k) {a b : A}
      (hab : a * algebraMap k A x + b * algebraMap k A y = 1) :
      φ a * algebraMap k _ x + φ b * algebraMap k _ y = 1 := by
    rw [← φ.commutes x, ← φ.commutes y, ← map_mul, ← map_mul, ← map_add, hab, map_one]
  rw [map_add, map_mul, map_mul, map_one, ← hp, ← hq]
  exact hφ (pointMap (animatedAlgebras.piZero k) _ e ≫ (openPointRing hK).hom).hom hab

variable (K : Type u) [CommRing K]

/-- The plane without its origin. -/
def puncturedPlane : Prestack (MvPolynomial (Fin 2) K) :=
  openLocus (nonvanishing (MvPolynomial.X 0) (MvPolynomial.X 1))

/-- The punctured plane is a quasi-compact derived scheme. -/
theorem isQuasiCompactScheme_puncturedPlane [Algebra ℚ K] :
    (puncturedPlane K).IsQuasiCompactScheme :=
  isQuasiCompactScheme_openLocus _
    ((PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _))

/-- **The punctured plane is not affine.** -/
theorem not_isStronglyInitial_puncturedPlane [IsDomain K] (v : (puncturedPlane K).points _⦋0⦌) :
    ¬ IsStronglyInitial v :=
  not_isStronglyInitial_openLocus MvPolynomial.X_prime (by simp)
    (fun a b h => by simpa using congrArg MvPolynomial.constantCoeff h) v

end FurtherNotions

end
