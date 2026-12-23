/-
Equations and connections on isomorphic bundles over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonProblems
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cardinality
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CoarserCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields

/-!
# Solutions on isomorphic bundles

Isomorphisms of two bundles over a four-orbifold with the same ends carry connections with limits to
such connections, and solutions to solutions if the perturbations are given slice by slice.  So the
solutions modulo automorphisms can be counted on each of the bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.areCarried_iff`: equivalent connections on one
  bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreCarried.exists_isomorphism`: **solutions**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.orbitNumber_one_eq_natCard`: their number.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphic.exists_areCarried`: **connections
  with limits**.
-/

open scoped Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A A' : M → FormSpace}

/-- Gauge equivalent connections. -/
theorem areCarried_of_isGaugeEquivalent (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (h : F.IsGaugeEquivalent A A') : W.AreCarried W G A' A := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨K, hK, hKv⟩ := F.exists_mem_innerAutomorphisms hv
  have h0 := ne_zero_of_mem_gaugeGroup hv
  have h1 (x : M) (q : ℍ[ℝ]) : (K x).symm q = (v x)⁻¹ * q * v x :=
    (K x).symm_apply_eq.2 (by simp [hKv, mul_assoc, h0])
  obtain ⟨-, R, hR⟩ := innerAutomorphisms_le_symmetries (W := W) hG hK
  refine ⟨K, _, isBundleMap_of_mem_gaugeGroup hv h1, ⟨R, fun k t ht => ⟨fun _ => rfl, hR k t ht⟩⟩,
    fun x => PiLp.ext fun i => ?_⟩
  rw [gaugeTransform_apply, PiLp.add_apply, gaugeTransform_apply, formMap_one_apply]
  simp [h1]

omit [J.Boundaryless] in
/-- If bounded connections correspond, then the reference connections differ by a bounded form. -/
private theorem exists_norm_shift_le {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
    (hA : F.theory.IsField A) (hA' : F'.theory.IsField A')
    (h : ∀ x, A' x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) :
    ∃ D, ∀ x, ‖b x‖ ≤ D := by
  obtain ⟨C, hC⟩ := hA.2
  obtain ⟨D, hD⟩ := hA'.2
  refine ⟨D + C, fun x => ?_⟩
  rw [eq_sub_of_add_eq' (h x).symm]
  exact (norm_sub_le _ _).trans (add_le_add (hD x) ((norm_formMap_one _ _).trans_le (hC x)))

/-- **Equivalent connections on one bundle.** -/
theorem areCarried_iff (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hA : F.theory.IsField A) (hA' : F.theory.IsField A') : W.AreCarried W G A' A ↔
      (F.theory.coarsen (F.AreSymmetric (W.symmetries G))).IsGaugeEquivalent A A' := by
  rw [isGaugeEquivalent_coarsen_iff (innerAutomorphisms_le_symmetries hG) hA hA']
  refine ⟨fun ⟨U, b, hU, ⟨R, hR⟩, h⟩ => ?_, ?_⟩
  · exact ⟨U, ⟨⟨b, hU⟩, R, fun k t ht => (hR k t ht).2⟩, b, ⟨hU, exists_norm_shift_le hA hA' h⟩,
      funext fun x => (IsTurn.carry_apply _ A x).trans (h x).symm⟩
  · rintro ⟨U, ⟨-, R, hR⟩, b, h, rfl⟩
    exact ⟨U, b, h.isBundleMap, ⟨R, fun k t ht => ⟨fun _ => rfl, hR k t ht⟩⟩, h.carry_apply A⟩

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Equivalent connections** correspond under an isomorphism of the problems, if the terms of the
families are given by the same vector fields on the slices. -/
theorem AreCarried.exists_isomorphism {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {P' : Family F' Λ} (h : W'.AreCarried W G A' A)
    (hQ : ∀ l, W'.AreSlicewise W G (P'.term l) (P.term l))
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) (hT : T'.IsIdentification T (.refl M))
    (hP : ∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x) (hA : F.theory.IsField A)
    (hA' : F'.theory.IsField A') :
    ∃ e : (P.problem fun _ _ => ()).Isomorphism (P'.problem fun _ _ => ()), e.field A = A' := by
  obtain ⟨U, b, hU, ⟨R, hR⟩, h⟩ := h
  obtain ⟨e, he⟩ := AreSlicewise.exists_isomorphism hQ hG hT hP hU (exists_norm_shift_le hA hA' h)
    fun k t ht => (hR k t ht).2
  exact ⟨e, (he A).trans (funext h).symm⟩

/-- **The number of solutions without signs** modulo automorphisms is the number of points of a set
`Y`, if the family `φ` contains all regular solutions and two of them are equivalent exactly if they
lie over the same point. -/
theorem orbitNumber_one_eq_natCard {P : Family F Unit}
    (hQ : W.AreSlicewise W G (P.term ()) (P.term ()))
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k) {K : Set (Unit × (M → FormSpace))}
    {Z Y : Type*} {f : Z → Y} (hf : f.Surjective) {φ : Z → M → FormSpace}
    (hφ : ∀ z, ((), φ z) ∈ (P.problem fun _ _ => ()).solutions K ∧
      (P.problem fun _ _ => ()).IsRegular ((), φ z))
    (hφ' : ∀ A, ((), A) ∈ (P.problem fun _ _ => ()).solutions K →
      (P.problem fun _ _ => ()).IsRegular ((), A) → ∃ z, φ z = A)
    (hfφ : ∀ z z', f z = f z' ↔ W.AreCarried W G (φ z) (φ z')) :
    F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) K 1 = Nat.card Y := by
  have hs := (P.problem fun _ _ => ()).solutions_coarsen (r := F.AreSymmetric (W.symmetries G)) K
  refine Problem.count_one_eq_natCard hf (φ := fun z => ((), φ z))
    (fun z => ⟨hs.superset (hφ z).1, (hφ z).2⟩) (fun y hy hr => ?_) (fun z z' => ?_)
      fun y hy y' hy' _ h hr => ?_
  · obtain ⟨z, hz⟩ := hφ' y.2 (hs.subset hy) hr
    exact ⟨z, rfl, hz ▸ (F.theory.coarsen _).equivalence.refl _⟩
  · rw [hfφ, areCarried_iff hG (hφ z').1.1.isField (hφ z).1.1.isField]
    exact ⟨fun h => ⟨rfl, (F.theory.coarsen _).equivalence.symm h⟩,
      fun h => (F.theory.coarsen _).equivalence.symm h.2⟩
  · have hy := (hs.subset hy).1
    have hy' := (hs.subset hy').1
    obtain ⟨e, he⟩ := ((areCarried_iff hG hy.isField hy'.isField).2 h).exists_isomorphism
      (fun _ => hQ) hG (MetricBundle.isIdentification_refl F.toMetricBundle).toIsIdentification
        (fun _ _ => rfl) hy.isField hy'.isField
    have h1 := (e.isRegular_iff hy).2 hr
    exact (Prod.ext rfl he : e.pairs y = y') ▸ h1

variable [Finite κ] {s : ∀ k, (N k).Orbit (G k)}

/-- **Equivalent connections have the same limits.** -/
theorem AreCarried.mem_withOrbits (hG : ∀ k, (N k).IsUniformGroup (G k))
    (hW : ∀ k, (W'.endAt k).map = (W.endAt k).map) (h : W'.AreCarried W G A' A)
    (hA : F.IsConnection A) (hs : A ∈ W.withOrbits G s) : A' ∈ W'.withOrbits G s := by
  obtain ⟨U, b, hU, ⟨R, hR⟩, h⟩ := h
  exact funext h ▸ carry_mem_withOrbits hG hW hU (fun k t ht => (hR k t ht).2) hA hs

/-- **Connections with limits** are equivalent to bounded connections on each isomorphic bundle. -/
theorem AreIsomorphic.exists_areCarried (h : W'.AreIsomorphic W G)
    (hG : ∀ k, (N k).IsUniformGroup (G k)) (hW : ∀ k, (W'.endAt k).map = (W.endAt k).map)
    (hA : F.IsConnection A) (hs : A ∈ W.withOrbits G s) :
    ∃ A', F'.theory.IsField A' ∧ W'.AreCarried W G A' A := by
  obtain ⟨U, b, hU, R, hR⟩ := h
  have hA' : F'.IsConnection fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x :=
    (hU.isConnection_iff hU.isPositive rfl rfl).2 hA
  obtain ⟨y, -, A₀, R', hA₀, ⟨v, hv, hn⟩, hc⟩ :=
    carry_mem_withOrbits hG hW hU (fun k t ht => (hR k t ht).2) hA hs
  obtain ⟨D, hD⟩ := hn.exists_norm_le
  obtain ⟨D₀, hD₀⟩ := W'.exists_norm_le hA₀ hc
  exact ⟨_, ⟨hA'.gaugeTransform hv, D + D₀, fun x => by
    simpa using norm_add_le_of_le (hD x) (hD₀ x)⟩, (areCarried_of_isGaugeEquivalent
      (fun k => (hG k).innerAutomorphisms_le) ⟨v, hv, rfl⟩).trans ⟨U, b, hU, ⟨R, hR⟩, fun _ => rfl⟩⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
