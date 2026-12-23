/-
Homogeneous coordinates of points with values in rings.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.Values

/-!
# Homogeneous coordinates of points with values in rings

A point of a projective scheme with values in a ring may have homogeneous coordinates in the ring.
They are unique up to an invertible factor if the ring is a domain.

## Main definitions and results

* `AlgebraicGeometry.ProjectiveChartData.HasCoordinates`: the coordinates of a point.
* `AlgebraicGeometry.ProjectiveChartData.HasCoordinates.exists_unit`: their uniqueness.
* `AlgebraicGeometry.ProjectiveChartData.exists_fraction`: near a prime every point has coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.ProjectiveChartData

open FurtherTheory.EquivariantSheaf

variable {B : Type u} [CommRing B] {X : Scheme.{u}} {t : X ⟶ Spec (.of B)}
  (D : ProjectiveChartData t) {R R' : Type u} [CommRing R] [CommRing R']

/-- The ratios of the coordinates of a point multiply. -/
theorem valueAt_ratio_mul {x : Spec (.of R) ⟶ X} {i j : D.index} (hi : ⊤ ≤ x ⁻¹ᵁ D.chart i)
    (hj : ⊤ ≤ x ⁻¹ᵁ D.chart j) (k : D.index) :
    valueAt x hi (D.ratio i j) * valueAt x hj (D.ratio j k) = valueAt x hi (D.ratio i k) := by
  have hij : ⊤ ≤ x ⁻¹ᵁ (D.chart i ⊓ D.chart j) := fun y _ => ⟨hi trivial, hj trivial⟩
  have h := congrArg (valueAt x hij) (D.ratio_mul i j k)
  rwa [map_mul, valueAt_map hij inf_le_left hi, valueAt_map hij inf_le_right hj,
    valueAt_map hij inf_le_left hi] at h

/-- A point with values in a ring has the homogeneous coordinates `p`: they generate the unit ideal,
and where `p i` is not zero the point lies in the chart `i` and the ratios are those of `p`. -/
def HasCoordinates (x : Spec (.of R) ⟶ X) (p : D.index → R) : Prop :=
  Ideal.span (Set.range p) = ⊤ ∧ ∀ (κ : Type u) [Field κ] (φ : R →+* κ) (i : D.index), φ (p i) ≠ 0 →
    ∃ h : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ x) ⁻¹ᵁ D.chart i,
      ∀ k, valueAt _ h (D.ratio i k) * φ (p i) = φ (p k)

variable {D}

/-- The coordinates after a change of the ring. -/
theorem HasCoordinates.comp {x : Spec (.of R) ⟶ X} {p : D.index → R} (h : D.HasCoordinates x p)
    (f : R →+* R') : D.HasCoordinates (Spec.map (CommRingCat.ofHom f) ≫ x) fun k => f (p k) := by
  refine ⟨?_, fun κ _ φ i hi => ?_⟩
  · have h1 := congrArg (Ideal.map f) h.1
    rwa [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at h1
  · have h1 := h.2 κ (φ.comp f) i hi
    have h2 : Spec.map (CommRingCat.ofHom (φ.comp f)) ≫ x =
        Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom f) ≫ x := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rwa [h2] at h1

/-- The coordinates have no common zero. -/
theorem HasCoordinates.exists_ne_zero {x : Spec (.of R) ⟶ X} {p : D.index → R}
    (h : D.HasCoordinates x p) {κ : Type u} [Field κ] (φ : R →+* κ) : ∃ i, φ (p i) ≠ 0 := by
  by_contra! h0
  have h1 : Ideal.span (Set.range p) ≤ RingHom.ker φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact h0 i)
  rw [h.1] at h1
  exact RingHom.ker_ne_top φ (top_unique h1)

/-- Homogeneous coordinates may be multiplied by an invertible factor. -/
theorem HasCoordinates.mul_left {x : Spec (.of R) ⟶ X} {p : D.index → R}
    (h : D.HasCoordinates x p) {u : R} (hu : IsUnit u) : D.HasCoordinates x fun k => u * p k := by
  refine ⟨top_unique (h.1.ge.trans (Ideal.span_le.2 ?_)), fun κ _ φ i hi => ?_⟩
  · rintro _ ⟨k, rfl⟩
    have h1 : ((hu.unit⁻¹ : Rˣ) : R) * (u * p k) = p k := by
      rw [← mul_assoc, hu.val_inv_mul, one_mul]
    exact h1 ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [map_mul] at hi
    obtain ⟨h1, h2⟩ := h.2 κ φ i (right_ne_zero_of_mul hi)
    refine ⟨h1, fun k => ?_⟩
    rw [map_mul, map_mul, ← h2 k]
    ring

/-- Where a coordinate is invertible, the point lies in its chart. -/
theorem HasCoordinates.top_le_preimage {x : Spec (.of R) ⟶ X} {p : D.index → R}
    (h : D.HasCoordinates x p) {i : D.index} (hi : IsUnit (p i)) : ⊤ ≤ x ⁻¹ᵁ D.chart i := by
  intro y _
  let P : PrimeSpectrum R := y
  obtain ⟨h1, -⟩ := h.2 P.asIdeal.ResidueField (algebraMap R _) i (hi.map _).ne_zero
  obtain ⟨z, hz⟩ := (PrimeSpectrum.residueField_comap P).ge (Set.mem_singleton P)
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap R P.asIdeal.ResidueField)) z = y := hz
  rw [← h2]
  exact h1 trivial

/-- The ratios of the coordinates, over a domain. -/
theorem HasCoordinates.valueAt_ratio [IsDomain R] {x : Spec (.of R) ⟶ X} {p : D.index → R}
    (h : D.HasCoordinates x p) {i : D.index} (hi : ⊤ ≤ x ⁻¹ᵁ D.chart i) (k : D.index) :
    valueAt x hi (D.ratio i k) * p i = p k := by
  let φ := algebraMap R (FractionRing R)
  obtain ⟨j, hj⟩ := h.exists_ne_zero φ
  obtain ⟨h1, h2⟩ := h.2 _ φ j hj
  apply FaithfulSMul.algebraMap_injective R (FractionRing R)
  rw [map_mul, ← h2 i, ← h2 k, ← valueAt_comp, ← mul_assoc, mul_comm (valueAt _ _ _),
    D.valueAt_ratio_mul]

/-- The coordinate of a chart in which the point lies is not zero. -/
theorem HasCoordinates.ne_zero [IsDomain R] {x : Spec (.of R) ⟶ X} {p : D.index → R}
    (h : D.HasCoordinates x p) {i : D.index} (hi : ⊤ ≤ x ⁻¹ᵁ D.chart i) : p i ≠ 0 := fun h0 => by
  obtain ⟨k, hk⟩ := h.exists_ne_zero (algebraMap R (FractionRing R))
  rw [← h.valueAt_ratio hi k, h0, mul_zero, map_zero] at hk
  exact hk rfl

/-- **Homogeneous coordinates are unique up to an invertible factor**, over a domain. -/
theorem HasCoordinates.exists_unit [IsDomain R] {x : Spec (.of R) ⟶ X} {p q : D.index → R}
    (hp : D.HasCoordinates x p) (hq : D.HasCoordinates x q) : ∃ u : Rˣ, ∀ k, q k = u * p k := by
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R (FractionRing R)
  obtain ⟨i, hi⟩ := hp.exists_ne_zero φ
  obtain ⟨h1, h2⟩ := hp.2 _ φ i hi
  have h3 : ∀ k, q k * p i = q i * p k := fun k => hφ (by
    rw [map_mul, map_mul, ← (hq.comp φ).valueAt_ratio h1 k, ← h2 k]
    ring)
  have h4 : ∀ k l, q l * p k = q k * p l := fun k l =>
    mul_right_cancel₀ (fun h0 => hi (by rw [h0, map_zero]) : p i ≠ 0) (by
      linear_combination p k * h3 l - p l * h3 k)
  cases nonempty_fintype D.index
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hp.1.ge (Submodule.mem_top (x := 1)))
  obtain ⟨d, hd⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hq.1.ge (Submodule.mem_top (x := 1)))
  have h5 : ∀ k, q k = (∑ l, c l * q l) * p k := fun k => by
    rw [Finset.sum_mul, ← mul_one (q k), ← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by linear_combination - c l * h4 k l
  refine ⟨Units.mkOfMulEqOne (∑ l, c l * q l) (∑ k, d k * p k) ?_, h5⟩
  rw [Finset.mul_sum, ← hd]
  exact Finset.sum_congr rfl fun k _ => by linear_combination - d k * h5 k

variable (D)

/-- A point lies in a chart near each prime of its ring, and there the ratios are fractions. -/
theorem exists_fraction (x : Spec (.of R) ⟶ X) (P : PrimeSpectrum R) :
    ∃ (i : D.index) (s : R) (q : D.index → R), s ∉ P.asIdeal ∧
      ∀ (S : Type u) [CommRing S] (φ : R →+* S), (∀ a ∉ P.asIdeal, IsUnit (φ a)) →
        ∃ h : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ x) ⁻¹ᵁ D.chart i,
          ∀ k, φ s * valueAt _ h (D.ratio i k) = φ (q k) := by
  let L := Localization.AtPrime P.asIdeal
  let y := Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (D.iSup_chart.ge (TopologicalSpace.Opens.mem_top (y (IsLocalRing.closedPoint L))))
  have h1 := top_le_preimage_of_isLocalRing hi
  obtain ⟨⟨s, hs⟩, hq⟩ := IsLocalization.exist_integer_multiples_of_finite P.asIdeal.primeCompl
    fun k => valueAt y h1 (D.ratio i k)
  choose q hq using hq
  refine ⟨i, s, q, hs, fun S _ φ hφ => ?_⟩
  let ψ : L →+* S := IsLocalization.lift (M := P.asIdeal.primeCompl) fun a => hφ a a.2
  have h2 : φ = ψ.comp (algebraMap R L) := (IsLocalization.lift_comp _).symm
  have h3 : Spec.map (CommRingCat.ofHom φ) ≫ x = Spec.map (CommRingCat.ofHom ψ) ≫ y := by
    rw [h2, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [h3]
  refine ⟨top_le_preimage_comp h1 ψ, fun k => ?_⟩
  rw [valueAt_comp, h2]
  refine (map_mul ψ _ _).symm.trans (congrArg ψ ?_)
  rw [hq, Algebra.smul_def]

end AlgebraicGeometry.ProjectiveChartData
