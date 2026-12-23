/-
The branches of a localization at a point.
-/
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Branches
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# The branches of a localization

Two maps of a ring of functions to discrete valuation rings, the germs on the two branches at a
point, are branches of the local ring of the point.  A curve that has charts to the union of the
axes at its closed points has them at all points.

## Main results

* `FurtherNotions.StableMap.hasBranches_of_isLocalization`: the branches of a localization.
* `FurtherNotions.StableMap.hasBranches_stalk`: the branches of the local ring at a point of a chart.
* `FurtherNotions.StableMap.hasAxesChart_of_forall_isClosed`: charts at all points.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

namespace FurtherNotions.StableMap

/-- Two maps of a ring of functions to discrete valuation rings give branches of the local ring of a
point, if some function vanishing at the point is a uniformiser of the first and one of the second,
a function that vanishes on a branch is killed by one that does not vanish on some branch, and a
quotient of functions that has the same value on both branches is one after multiplication by a
function that does not vanish at the point. -/
theorem hasBranches_of_isLocalization {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R]
    [Algebra A R] {P : Ideal A} [P.IsPrime] [IsLocalization.AtPrime R P] {V : Fin 2 → Type}
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, IsDiscreteValuationRing (V i)]
    {r : ∀ i, A →+* V i} (hP : ∀ i, (maximalIdeal (V i)).comap (r i) = P)
    (ht : ∀ i, ∃ t ∈ P, maximalIdeal (V i) = Ideal.span {r i t})
    (hc : ∀ i b, ∃ c, b - r i c ∈ maximalIdeal (V i))
    (h0 : ∀ i s, r i s = 0 → ∃ e, s * e = 0 ∧ ∃ j, r j e ≠ 0)
    (hd : ∀ {s a c : A} {b : ∀ i, V i}, (∀ i, r i a = r i s * b i) →
      (∀ i, b i - r i c ∈ maximalIdeal (V i)) → ∃ u ∉ P, s ∣ u * a) :
    HasBranches R := by
  have hu (i) (u : P.primeCompl) : IsUnit (r i u) := by
    by_contra h
    exact u.2 ((hP i).le h)
  let ρ (i) : R →+* V i := IsLocalization.lift (M := P.primeCompl) (hu i)
  have hρ (i) (a : A) : ρ i (algebraMap A R a) = r i a := IsLocalization.lift_eq _ _
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, fun i => ?_, fun i b => ?_,
    fun i s hs hs0 => ?_, fun {s a c b} hb hcb => ?_⟩
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, Ideal.map_map]
    have : (ρ i).comp (algebraMap A R) = r i := RingHom.ext (hρ i)
    rw [this]
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 (hP i).ge) ?_
    obtain ⟨t, ht, h⟩ := ht i
    rw [h, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ ht
  · obtain ⟨c, h⟩ := hc i b
    exact ⟨algebraMap A R c, by rwa [hρ]⟩
  · obtain ⟨⟨a, u⟩, h⟩ := IsLocalization.surj P.primeCompl s
    have ha : r i a = 0 := by rw [← hρ, ← h, map_mul, hs0, zero_mul]
    obtain ⟨e, he, j, hj⟩ := h0 i a ha
    have h1 : algebraMap A R e = 0 := by
      refine (mem_nonZeroDivisors_iff_right.1 (mul_mem hs
        (IsLocalization.map_units R u).mem_nonZeroDivisors)) _ ?_
      rw [h, ← map_mul, mul_comm, he, map_zero]
    exact hj ((hρ j e).symm.trans (by rw [h1, map_zero]))
  · obtain ⟨⟨s', u⟩, h1⟩ := IsLocalization.surj P.primeCompl s
    obtain ⟨⟨a', v⟩, h2⟩ := IsLocalization.surj P.primeCompl a
    obtain ⟨⟨c', w⟩, h3⟩ := IsLocalization.surj P.primeCompl c
    obtain ⟨w', hw⟩ : ∃ w', 1 - (w : A) * w' ∈ P := by
      obtain ⟨w', hw⟩ := hc 0 ↑(hu 0 w).unit⁻¹
      refine ⟨w', (hP 0).le ?_⟩
      have := Ideal.mul_mem_left _ (r 0 w) hw
      rwa [mul_sub, IsUnit.mul_val_inv, ← map_mul, ← map_one (r 0), ← map_sub] at this
    obtain ⟨z, hz, h⟩ := hd (s := s') (a := a' * u) (c := c' * w' * v) (b := fun i => b i * r i v)
      (fun i => by
        rw [map_mul, ← hρ i a', ← h2, ← hρ i s', ← h1, map_mul, map_mul, hρ, hρ, hb]
        ring)
      fun i => by
        have h4 : r i c' = ρ i c * r i w := by rw [← hρ i c', ← h3, map_mul, hρ]
        have h5 : b i * r i v - r i (c' * w' * v) =
            (b i - ρ i c + ρ i c * r i (1 - w * w')) * r i v := by
          rw [map_mul, map_mul, h4, map_sub, map_one, map_mul]
          ring
        rw [h5]
        exact Ideal.mul_mem_right _ _ (add_mem (hcb i) (Ideal.mul_mem_left _ _ ((hP i).ge hw)))
    have h6 : s ∣ algebraMap A R (z * (a' * u)) :=
      .trans ⟨_, h1.symm⟩ (map_dvd (algebraMap A R) h)
    rw [map_mul, map_mul, ← h2] at h6
    have hz' := IsLocalization.map_units R (⟨z, hz⟩ : P.primeCompl)
    rwa [hz'.dvd_mul_left, (IsLocalization.map_units R u).dvd_mul_right,
      (IsLocalization.map_units R v).dvd_mul_right] at h6

variable {C : Scheme.{0}}

/-- **The branches at a point of a chart**: they are the branches of the local ring of the ring of
functions on the chart. -/
theorem hasBranches_stalk {R : CommRingCat.{0}} (i : Spec R ⟶ C) [IsOpenImmersion i]
    {y : PrimeSpectrum R} (h : HasBranches (Localization.AtPrime y.asIdeal)) :
    HasBranches (C.presheaf.stalk (i y)) := by
  obtain ⟨V, _, _, _, r, hr⟩ := h
  let z : Spec R := y
  let e := i.stalkMap z ≫ (Spec.stalkIso R y).hom
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e
  exact ⟨V, _, _, _, _, hr.comp (.of_bijective he) (map_maximalIdeal_of_surjective _ he.2)
    fun s => (he.2 s).imp fun c hc => by simp [hc]⟩

/-- A scheme has charts to the union of the axes at all points if it has them at the closed
points. -/
theorem hasAxesChart_of_forall_isClosed {p : C ⟶ Spec (.of ℂ)} [LocallyOfFiniteType p]
    (h : ∀ y, IsClosed {y} → HasAxesChart p y) (x : C) : HasAxesChart p x := by
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints (Z := closure {x}) ⟨x, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  obtain ⟨U, i, j, hi, hj, hx, hw⟩ := h y hc
  exact ⟨U, i, j, hi, hj, (specializes_iff_mem_closure.2 hy).mem_open i.isOpenMap.isOpen_range hx,
    hw⟩

end FurtherNotions.StableMap
