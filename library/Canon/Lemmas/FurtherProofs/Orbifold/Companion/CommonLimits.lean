/-
Limits of connections on isomorphic bundles over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitClass
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitSums
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UniformGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields

/-!
# Limits of connections on isomorphic bundles

An isomorphism of two bundles over a four-orbifold with the same ends carries connections with
limits to such connections.  If its slices far out are in groups of automorphisms which commute with
the perturbations of the slices, then the limits are in the same orbits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.carry_mem_withOrbits`
-/

open scoped Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply headForm norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- Fields of linear maps carry measurable sections to measurable sections. -/
private theorem aestronglyMeasurable_apply {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure X} {L : X → V →L[ℝ] V}
    (hL : AEStronglyMeasurable L μ) {f : X → V} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => L x (f x)) μ :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂ hL hf

section Slice

variable {N : SliceDatum J} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hu : N.bundle.IsTurn N.bundle u c}

/-- Automorphisms which commute with the term of a slice carry critical connections to such
connections. -/
theorem QuaternionBundle.IsTurn.Keeps.isCritical_carry (hk : hu.Keeps N.term.toFun)
    {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.term.IsCritical B) :
    N.term.IsCritical (hu.carry B) := by
  refine ⟨hu.isConnection_carry.2 hB.1, fun i x => ?_⟩
  have h1 : N.bundle.curvature (hu.carry B) (i + 1) (i + 2) x =
      (u x).symm (N.bundle.curvature B (i + 1) (i + 2) x) := by
    refine (hu.isBundleMap.curvature_eq (x := x) (fun _ _ => one_mem _) trivial
      (hB.1.1.isDiffAt x) (i + 1) (i + 2)).trans ?_
    simp [Matrix.one_apply]
  rw [h1, hk B hB.1, formMap_one_apply, ← map_add, hB.2, map_zero]

omit [J.Boundaryless] in
/-- The product of the line with an automorphism of the slice carries static connections to such
connections. -/
private theorem carry_liftForm (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p : ℝ × N.Slice) :
    hu.cylinder.carry (fun p => liftForm (B p.2)) p = liftForm (hu.carry B p.2) := by
  refine PiLp.ext fun i => ?_
  rw [hu.cylinder.carry_apply, PiLp.add_apply, formMap_one_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (congrArg (· + (0 : ℍ[ℝ])) (map_zero (u p.2).symm)).trans (add_zero 0)
  · exact congrArg (· + c p.2 i) (formMap_one_apply (u p.2).symm (B p.2) i).symm

/-- **Limits on an end** which correspond under an automorphism of the slice. -/
theorem SliceDatum.HasLimitClass.exists_carries {ε r : ℝ} {A A' : ℝ × N.Slice → FormSpace}
    {x : N.CriticalClass} (h : N.HasLimitClass ε A x) (hk : hu.Keeps N.term.toFun)
    {g : ℝ × N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.cylinder.gaugeGroup)
    (hA : ∀ p, r < ε * p.1 → A' p = hu.cylinder.carry (N.bundle.cylinder.gaugeTransform g A) p) :
    ∃ y, Carries hu x y ∧ N.HasLimitClass ε A' y := by
  obtain ⟨B, v, t, C, rfl, ht, h1, h2⟩ := h
  have h0 := ne_zero_of_mem_gaugeGroup hg
  have hn {p : ℝ × N.Slice} (hp : max t r < ε * p.1) : t < ε * p.1 ∧ r < ε * p.1 := max_lt_iff.1 hp
  let w (p : ℝ × N.Slice) : ℍ[ℝ] := (g p)⁻¹ * v p
  have hw {p : ℝ × N.Slice} (hp : t < ε * p.1) : N.bundle.cylinder.IsSmoothAt w p ∧ ‖w p‖ = 1 :=
    ⟨isSmoothAt_mul (isSmoothAt_inv (hg.1.isSmoothAt p) (h0 p)) (h1 p hp).1.1, by
      simp [w, hg.2 p, (h1 p hp).1.2]⟩
  have key {p : ℝ × N.Slice} (hp : max t r < ε * p.1) :
      N.bundle.cylinder.gaugeTransform (fun p => (u p.2).symm (w p)) A' p -
          liftForm (hu.carry B.1 p.2) = formMap 1 ((u p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (N.bundle.cylinder.gaugeTransform v A p - liftForm (B.1 p.2)) := by
    obtain ⟨hp, hp'⟩ := hn hp
    have h3 : g * w = v := funext fun p => by simp [w, h0]
    rw [gaugeTransform_apply_congr _ (hA p hp'), ← carry_liftForm]
    refine (congrArg (· - _) (hu.cylinder.isBundleMap.gaugeTransform_eq (x := p) trivial
      (hw hp).1.isDiffAt (norm_ne_zero_iff.1 ((hw hp).2.trans_ne one_ne_zero)))).trans ?_
    rw [hu.cylinder.carry_apply, add_sub_add_right_eq_sub, OpenPartialHomeomorph.refl_apply,
      id_eq, ← gaugeTransform_mul_apply (hg.1.isDiffAt p) (hw hp).1.isDiffAt (h0 p), h3, map_sub]
  have h3 : AEStronglyMeasurable (fun p : ℝ × N.Slice =>
      (formMap 1 ((u p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace))
        N.frame.cylinder.volume := by
    have h1 : MetricBundle.IsFibreMap N.bundle.cylinder.forms N.bundle.cylinder.forms (.refl _)
        fun p => formMap 1 ((u p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :=
      hu.cylinder.isBundleMap.isFibreMap_forms
    exact h1.aestronglyMeasurable rfl (.id _)
  refine ⟨⟦⟨_, hk.isCritical_carry B.2⟩⟧, ⟨B, _, rfl, rfl, rfl⟩, ⟨_, hk.isCritical_carry B.2⟩,
    fun p => (u p.2).symm (w p), max t r, C, rfl, ht.trans (le_max_left _ _), fun p hp =>
      ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact hu.cylinder.isBundleMap.isSmoothAt_comp (x := p) trivial (hw (hn hp).1).1
  · rw [LinearIsometryEquiv.norm_map, (hw (hn hp).1).2]
  · rw [key hp, norm_formMap_one]
    exact (h1 p (hn hp).1).2
  · have h4 : {p : ℝ × N.Slice | max t r < ε * p.1} ⊆ {p | t < ε * p.1} := fun p hp => (hn hp).1
    have h5 := h2.mono_measure (Measure.restrict_mono h4 le_rfl)
    refine (h5.of_le (f := fun p => formMap 1 ((u p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (N.bundle.cylinder.gaugeTransform v A p - liftForm (B.1 p.2)))
        (aestronglyMeasurable_apply h3.restrict h5.1)
          (ae_of_all _ fun p => (norm_formMap_one _ _).le)).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
      (measurable_const.mul measurable_fst))] with p hp using (key hp).symm

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {W' : F'.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {R : ℝ}

/-- **Isomorphisms of bundles with the same ends** carry connections with limits to connections with
limits in the same orbits. -/
theorem QuaternionBundle.Ends.carry_mem_withOrbits (hG : ∀ k, (N k).IsUniformGroup (G k))
    (hW : ∀ k, (W'.endAt k).map = (W.endAt k).map)
    (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (hU : ∀ k t, R < ε k * t → (fun y => U ((W'.endAt k).map (t, y))) ∈ G k) {A : M → FormSpace}
    (hA : F.IsConnection A) {s : ∀ k, (N k).Orbit (G k)} (hs : A ∈ W.withOrbits G s) :
    (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) ∈ W'.withOrbits G s := by
  obtain ⟨x, hx, hxA⟩ := hs
  rw [W.mem_withLimits_iff_forall hA] at hxA
  suffices h1 : ∀ k, ∃ y, (N k).orbit (G k) y = s k ∧ (N k).HasLimitClass (ε k)
      ((fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) ∘ (W'.endAt k).map) y by
    choose y hy hyA using h1
    exact ⟨y, hy, (W'.mem_withLimits_iff_forall
      ((h.isConnection_iff h.isPositive rfl rfl).2 hA)).2 hyA⟩
  intro k
  obtain ⟨g, hg, u, hu, hgu⟩ :=
    (W'.endAt k).exists_eq_conj (W.sign_mul_self k) (hW k) h one_pos
  obtain ⟨t, ht⟩ : ∃ t, max R 1 < ε k * t := ⟨ε k * (max R 1 + 1), by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact lt_add_one _⟩
  have hu' : u ∈ G k := ((W'.endAt k).slice_mem_iff hg hgu (hG k).innerAutomorphisms_le
    ((le_max_right _ _).trans_lt ht)).1 (hU k t ((le_max_left _ _).trans_lt ht))
  obtain ⟨c, hc⟩ := (N k).bundle.exists_isTurn hu
  obtain ⟨y, ⟨B, B', hB, hB', hBB⟩, hy⟩ := (hxA k).exists_carries ((hG k).keeps hc hu') hg
    fun p hp => (W'.endAt k).carry_map (hW k) h hg hc zero_le_one hgu hA hp
  refine ⟨y, .trans (Quot.sound ?_).symm (hx k), hy⟩
  exact ⟨u, hu', c, hc, B, B', hB, hB', hBB⟩

end FurtherProofs.Orbifold
