/-
Limits of connections under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer

/-!
# Limits of connections under equivalences

Let two manifolds with ends be equivalent, by a diffeomorphism which is the identity far out on the
ends.  Then connections which correspond have the same limits.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.inClass_carry`: connections which
  differ by a square integrable form, up to gauge transformations.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carry_mem_withLimits`: **the limits
  agree**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}

/-- Far out on the ends the carried connections are the given ones if the diffeomorphism is the
identity there. -/
theorem exists_carry_map_eq {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
    {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K) {W : F.Ends S ε}
    {W' : F'.Ends S ε} {R : ℝ}
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y)) :
    ∃ r, ∀ (A : M → FormSpace) k t y, r < ε k * t →
      h.carry A ((W'.endAt k).map (t, y)) = A ((W.endAt k).map (t, y)) := by
  obtain ⟨r, hr⟩ := (h.isCompact.image W'.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max 0 (max R r), fun A k t y ht => ?_⟩
  obtain ⟨h0, hR, hr'⟩ := (max_lt_iff.1 ht).imp_right max_lt_iff.1
  rw [h.carry_eq fun hK => ?_, hj k t y hR]
  exact ((hr (mem_image_of_mem _ hK)).trans_lt hr').ne
    (W'.isEndSystem.apply_map k (t, y) (((W'.endAt k).mem_source_map (t, y)).2 h0))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [I'.Boundaryless] [SigmaCompactSpace N]

section Class

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  (h : F'.IsEquivalence F j U K) {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
include h

theorem isNear_carry : T'.IsNear (h.carry A) (h.carry B) ↔ T.IsNear A B := by
  have h1 (x : N) : h.carry A x - h.carry B x =
      formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j x) - B (j x)) := by
    rw [map_sub]
    exact add_sub_add_right_eq_sub _ _ _
  obtain ⟨C, hC⟩ := h.exists_norm_formMap_le
  have h2 : MemLp (fun x => h.carry A x - h.carry B x) 2 T'.volume ↔
      MemLp (fun y => A y - B y) 2 T.volume := by
    simp only [h1]
    exact h.memLp_formMap_iff (f := fun y => A y - B y)
  refine ⟨fun ⟨h3, D, hD⟩ => ⟨h2.1 h3, |C| * D, fun y => ?_⟩,
    fun ⟨h3, D, hD⟩ => ⟨h2.2 h3, |C| * D, fun x => ?_⟩⟩
  · rw [← h.apply_symm_apply y]
    refine (hC (j.symm y) _).2.trans ?_
    rw [← h1]
    gcongr
    exacts [le_abs_self C, hD _]
  · rw [h1]
    refine (hC _ _).1.trans ?_
    gcongr
    exacts [le_abs_self C, hD _]

theorem inClass_carry : F'.InClass (h.carry A) (h.carry B) ↔ F.InClass A B := by
  constructor
  · rintro ⟨u, hu, hn⟩
    obtain ⟨B', hB'⟩ := h.carry.surjective (F'.gaugeTransform u (h.carry B))
    rw [← hB'] at hn
    obtain ⟨v, hv, rfl⟩ := h.isGaugeEquivalent_carry.1 ⟨u, hu, hB'.symm⟩
    exact ⟨v, hv, h.isNear_carry.1 hn⟩
  · rintro ⟨u, hu, hn⟩
    obtain ⟨v, hv, h1⟩ := h.isGaugeEquivalent_carry.2 ⟨u, hu, rfl⟩
    exact ⟨v, hv, h1 ▸ h.isNear_carry.2 hn⟩

end Class

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}

/-- **Connections which correspond have the same limits** if the diffeomorphism is the identity far
out on the ends. -/
theorem carry_mem_withLimits (h : F'.IsEquivalence F j U K) {W : F.Ends S ε} {W' : F'.Ends S ε}
    {R : ℝ} (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {A : M → FormSpace} {x : ∀ k, (S k).CriticalClass} :
    h.carry A ∈ W'.withLimits x ↔ A ∈ W.withLimits x := by
  obtain ⟨r, h1⟩ := h.exists_carry_map_eq hj
  constructor
  · rintro ⟨A₀, R₀, hA₀, hA, hx⟩
    obtain ⟨A₁, rfl⟩ := h.carry.surjective A₀
    refine ⟨A₁, max R₀ r, h.isConnection_carry.1 hA₀, h.inClass_carry.1 hA,
      fun k => (hx k).imp fun B hB => hB.imp_right fun hB t y ht => ?_⟩
    obtain ⟨ht, ht'⟩ := max_lt_iff.1 ht
    exact (h1 A₁ k t y ht').symm.trans (hB t y ht)
  · rintro ⟨A₀, R₀, hA₀, hA, hx⟩
    refine ⟨h.carry A₀, max R₀ r, h.isConnection_carry.2 hA₀, h.inClass_carry.2 hA,
      fun k => (hx k).imp fun B hB => hB.imp_right fun hB t y ht => ?_⟩
    obtain ⟨ht, ht'⟩ := max_lt_iff.1 ht
    exact (h1 A₀ k t y ht').trans (hB t y ht)

/-- **The numbers of solutions with given limits agree** for a problem and its image. -/
theorem IsImage.number_eq [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    {h : F'.IsEquivalence F j U K} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ} (hP : h.IsImage P P')
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {W : F.Ends S ε} {W' : F'.Ends S ε}
    {R : ℝ} (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {x : ∀ k, (S k).CriticalClass} {V : Set Λ}
    {sgn : Λ × (N → FormSpace) → (Λ × F'.theory.bundle.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T'.volume × Φ) → ℤ}
    (hs : ∀ z ∈ P'.solutions {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V},
      ∀ z' ∈ P'.solutions {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V}, z.1 = z'.1 →
        F'.IsGaugeEquivalent z.2 z'.2 → P'.IsRegular z →
          P'.IsRegular z' ∧ sgn z (P'.linearization z) = sgn z' (P'.linearization z')) :
    P.number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} (fun z L =>
      sgn (z.1, h.carry z.2) ((hP.transfer hc hc').isomorphism.operators z.1 L)) =
        P'.number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V} sgn := by
  have h1 : (hP.transfer hc hc').isomorphism.pairs ⁻¹' {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V} =
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} := by
    ext z
    exact and_congr_left' (h.carry_mem_withLimits hj)
  rw [← h1]
  exact (hP.transfer hc hc').isomorphism.number_eq hs

end FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence
