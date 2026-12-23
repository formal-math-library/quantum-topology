/-
Sums over limits modulo automorphisms on equivalent bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitSums

/-!
# Sums over limits on equivalent bundles

Two orbifolds with ends have equivalent bundles, by a homeomorphism which is the identity far out on
the ends.  Then the same limits of connections correspond under automorphisms, and there are as many
automorphisms which move no limits.  So sums over limits modulo automorphisms agree.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.hiddenOrder_eq`: the automorphisms which
  move no limits.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.orbitSum_eq`: **sums over limits**.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁]
  [I₁.Boundaryless] [T2Space M₁] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {j : OpenPartialHomeomorph M₁ M}
  {V : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M₁} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {W : F.Ends N ε} {W₁ : F₁.Ends N ε} {R : ℝ}
  (e : F₁.IsEquivalence F j V K)
  (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
include e hj

omit hj [J.Boundaryless] [T2Space M] in
/-- Conjugations with gauge transformations are carried back to such. -/
private theorem conj_mem_innerAutomorphisms {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ F.innerAutomorphisms) :
    (fun x => (V x).trans ((U (j x)).trans (V x).symm)) ∈ F₁.innerAutomorphisms := by
  obtain ⟨v, hv, hU⟩ := hU
  refine ⟨fun x => (V x).symm (v (j x)), ⟨MetricBundle.isSmooth_iff.2 fun x =>
    e.isBundleMap.isSmoothAt_comp (e.mem_source x) (hv.1.isSmoothAt _), fun x => ?_⟩, fun x q => ?_⟩
  · exact ((V x).symm.norm_map _).trans (hv.2 _)
  · refine (eq_mul_inv_iff_mul_eq₀ ?_).2 ((V x).injective ?_)
    · simp [ne_zero_of_mem_gaugeGroup hv]
    · simp [e.map_mul, hU, ne_zero_of_mem_gaugeGroup hv]

/-- **The automorphisms which move no limits** correspond. -/
theorem hiddenOrder_eq : W₁.hiddenOrder = W.hiddenOrder := by
  let Φ : (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) →* (M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    { toFun := fun U x => (V x).trans ((U (j x)).trans (V x).symm)
      map_one' := funext fun x => LinearIsometryEquiv.ext fun q => (V x).symm_apply_apply q
      map_mul' := fun U U' => funext fun x => LinearIsometryEquiv.ext fun q =>
        congrArg (fun q => (V x).symm (U (j x) q)) ((V x).apply_symm_apply _).symm }
  have h1 (U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hU : U ∈ W₁.symmetries fun k => (N k).bundle.innerAutomorphisms) :
      ∃ U' ∈ W.symmetries fun k => (N k).bundle.innerAutomorphisms, Φ U' = U := by
    refine ⟨_, e.symm.conj_mem_symmetries (W := W₁) (W₁ := W) (R := R) (fun k t y ht => by
      rw [← hj k t y ht, e.symm_apply_apply]) hU,
        funext fun x => LinearIsometryEquiv.ext fun q => ?_⟩
    simp [Φ, e.symm_apply_apply]
  have h2 : W₁.symmetries (fun k => (N k).bundle.innerAutomorphisms) =
      (W.symmetries fun k => (N k).bundle.innerAutomorphisms).map Φ :=
    le_antisymm (fun U hU => h1 U hU) (Subgroup.map_le_iff_le_comap.2 fun U hU =>
      e.conj_mem_symmetries hj hU)
  have h3 : F.innerAutomorphisms = F₁.innerAutomorphisms.comap Φ := by
    refine le_antisymm (fun U hU => e.conj_mem_innerAutomorphisms hU) fun U hU => ?_
    convert e.symm.conj_mem_innerAutomorphisms hU using 1
    refine funext fun x => LinearIsometryEquiv.ext fun q => ?_
    simp [Φ, e.apply_symm_apply]
  rw [Ends.hiddenOrder, Ends.hiddenOrder, h2, h3, Subgroup.relIndex_comap]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁] [BorelSpace M₁]

/-- The same limits correspond under automorphisms. -/
theorem limitSetoid_le : W.limitSetoid G ≤ W₁.limitSetoid G := by
  refine fun {x y} => Relation.EqvGen.mono (fun x y h => ?_) x y
  obtain ⟨A, ⟨A₀, r, hA₀, hA, hx⟩, _, ⟨B₀, r', hB₀, hB, hy⟩, U, hU, b, h, rfl⟩ := h
  have h1 : A₀ ∈ W.withLimits x := ⟨A₀, r, hA₀, .of_isNear (.refl T A₀), hx⟩
  have h2 : h.carry A₀ ∈ W.withLimits y :=
    ⟨B₀, r', hB₀, (h.inClass_carry.2 hA.symm).trans hB, hy⟩
  exact ⟨_, (e.carry_mem_withLimits hj).2 h1, _, (e.carry_mem_withLimits hj).2 h2,
    (e.areSymmetric_carry_iff hj hA₀).2 ⟨U, hU, b, h, rfl⟩⟩

/-- **Sums over limits modulo automorphisms** agree. -/
theorem orbitSum_eq {α : Type*} [AddCommMonoid α] (f : (∀ k, (N k).CriticalClass) → α)
    (s : ∀ k, (N k).Orbit (G k)) : W₁.orbitSum G f s = W.orbitSum G f s := by
  classical
  have h1 : W₁.limitSetoid G = W.limitSetoid G := le_antisymm
    (e.symm.limitSetoid_le (W := W₁) (W₁ := W) (R := R) fun k t y ht => by
      rw [← hj k t y ht, e.symm_apply_apply]) (e.limitSetoid_le hj)
  exact congrArg (fun r : Setoid (∀ k, (N k).CriticalClass) => ∑ᶠ o : Quotient r,
    if ∀ k, SliceDatum.orbit (G k) (o.out k) = s k then f o.out else 0) h1

end FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence
