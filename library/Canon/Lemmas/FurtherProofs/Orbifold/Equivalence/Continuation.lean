/-
Unique continuation under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.BundleMaps

/-!
# Unique continuation under equivalences over orbifolds

Let two orbifolds with bundles of quaternion algebras be equivalent.  If forms orthogonal to the
range of the linearised equations over the one are zero as soon as they vanish far out, for all
metrics, then this holds over the other one.  So equations with unique continuation from the ends
are carried along equivalences.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.hasContinuation`: unique continuation.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.mem_continuationData`: metrics and terms.
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace valueTurn)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {T : MetricFrame I M 4}
  {T' : MetricFrame I' L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set L}

/-- **Unique continuation** is carried along equivalences, if it holds for all metrics. -/
theorem QuaternionBundle.IsEquivalence.hasContinuation (h : F'.IsEquivalence F j U K)
    {Z : M → Set M} {S : Set M} (hZ : ∀ G : T.Stretch, (F.stretch G).HasContinuation Z S)
    (G' : T'.Stretch) :
    (F'.stretch G').HasContinuation (fun x => j ⁻¹' Z (j x)) (j ⁻¹' S) := by
  have k := h.symm
  set G := k.comap G'
  have h1 := k.isBundleMap.stretch G G'
    (R := fun y => G.toFun y * k.matrix y * (G'.toFun (j.symm y))⁻¹) fun y _ =>
      (Matrix.nonsing_inv_mul_cancel_right _ _ (G'.det_pos _).ne'.isUnit).symm
  refine h1.hasContinuation k.source_eq (k.isIsometry_comap G') k.target_eq ?_ ?_
  · have h2 : (F.stretch G).forms.IsSmooth (G.components k.shift) :=
      MetricBundle.isSmooth_iff.2 fun y => h1.isSmoothAt_shift (k.mem_source y)
    obtain ⟨C, hC⟩ := k.isCompact.exists_bound_of_continuousOn h2.continuous_norm.continuousOn
    refine ⟨max C 0, fun y => ?_⟩
    by_cases hy : y ∈ j '' K
    · exact ((le_abs_self _).trans (hC y hy)).trans (le_max_left _ _)
    · refine (le_of_eq ?_).trans (le_max_right _ _)
      rw [norm_eq_zero]
      ext i : 1
      simp [MetricFrame.Stretch.components_apply, k.shift_eq_zero hy]
  · have h2 (s : Set M) : j.symm ⁻¹' (j ⁻¹' s) = s := by
      ext y
      rw [mem_preimage, mem_preimage, h.apply_symm_apply]
    simpa only [h2, h.apply_symm_apply] using hZ G

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε}
  {W' : F'.Ends S ε} {R R' : ℝ}

/-- **Equations with unique continuation** are carried along equivalences. -/
theorem QuaternionBundle.IsEquivalence.mem_continuationData (h : F'.IsEquivalence F j U K)
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hR : 0 ≤ R) (hK : ∀ x ∈ K, W'.time x ≤ R) (hR' : R < R') {G : T.Stretch}
    (hG : ∀ x, (G.toFun x).PosDef) {τ : (M → FormSpace) → M → FormSpace}
    {τ' : (L → FormSpace) → L → FormSpace}
    (hτ : ∀ A, F.IsConnection A → ∀ x, τ' (h.carry A) x =
      formMap (valueTurn (h.turn (h.comap G) G x)) (U x).symm (τ A (j x)))
    (hGτ : (G, τ) ∈ W.continuationData R') : (h.comap G, τ') ∈ W'.continuationData R' := by
  obtain ⟨⟨r, hr, hrR', h1⟩, Z, h2, h3, h4⟩ := Ends.mem_continuationData_iff.1 hGτ
  -- far out the points have the same places on the ends
  have key (x : L) (k : κ) (hx : x ∈ (W'.endAt k).map.target ∧ R < W'.time x ∨
      j x ∈ (W.endAt k).map.target ∧ R < W.time (j x)) : x ∈ (W'.endAt k).map.target ∧
        j x ∈ (W.endAt k).map.target ∧
          (W'.endAt k).map.symm x = (W.endAt k).map.symm (j x) := by
    obtain ⟨p, hp, e1, e2⟩ : ∃ p : ℝ × (S k).Slice, R < ε k * p.1 ∧
        (W'.endAt k).map p = x ∧ (W.endAt k).map p = j x := by
      obtain ⟨hk, hx⟩ | ⟨hk, hx⟩ := hx
      · rw [Ends.time_eq hk] at hx
        exact ⟨_, hx, (W'.endAt k).map.right_inv hk,
          (hj k _ _ hx).symm.trans (congrArg j ((W'.endAt k).map.right_inv hk))⟩
      · rw [Ends.time_eq hk] at hx
        exact ⟨_, hx, h.homeomorph.injective ((hj k _ _ hx).trans ((W.endAt k).map.right_inv hk)),
          (W.endAt k).map.right_inv hk⟩
    have s1 := ((W'.endAt k).mem_source_map p).2 (hR.trans_lt hp)
    have s2 := ((W.endAt k).mem_source_map p).2 (hR.trans_lt hp)
    refine ⟨e1 ▸ (W'.endAt k).map.map_source s1, e2 ▸ (W.endAt k).map.map_source s2, ?_⟩
    rw [← e2, (W.endAt k).map.left_inv s2, ← e1, (W'.endAt k).map.left_inv s1]
  have ht (x : L) (hx : R < W'.time x ∨ R < W.time (j x)) : W.time (j x) = W'.time x := by
    obtain ⟨k, hk⟩ : ∃ k, x ∈ (W'.endAt k).map.target ∧ R < W'.time x ∨
        j x ∈ (W.endAt k).map.target ∧ R < W.time (j x) := by
      obtain hx | hx := hx
      · obtain ⟨k, p, hp, e⟩ := W'.isEndSystem.exists_map_eq (hR.trans_lt hx)
        exact ⟨k, .inl ⟨e ▸ (W'.endAt k).map.map_source hp, hx⟩⟩
      · obtain ⟨k, p, hp, e⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hx)
        exact ⟨k, .inr ⟨e ▸ (W.endAt k).map.map_source hp, hx⟩⟩
    obtain ⟨h5, h6, e⟩ := key x k hk
    rw [Ends.time_eq h5, Ends.time_eq h6, e]
  refine Ends.mem_continuationData_iff.2
    ⟨⟨max r R, hr.trans (le_max_left _ _), max_lt hrR' hR', fun x hx => ?_⟩,
      fun x => j ⁻¹' Z (j x), fun x y hxy => ?_, fun G' r' f g hfg h0 => ?_,
        fun A B x hA hB hAB => ?_⟩
  · have hx' := (le_max_right r R).trans_lt hx
    exact (h.comap_toFun G (fun h5 => (hK x h5).not_gt hx') (hG _)).trans
      (h1 _ ((le_max_left r R).trans_lt (hx.trans_eq (ht x (.inl hx')).symm)))
  · have h5 : R' ≤ W.time (j x) ∨ R' ≤ W.time (j y) :=
      hxy.imp (fun h5 => h5.trans_eq (ht x (.inl (hR'.trans_le h5))).symm)
        fun h5 => h5.trans_eq (ht y (.inl (hR'.trans_le h5))).symm
    refine (h2 h5).trans (exists_congr fun k => ⟨fun ⟨hx, hy, e⟩ => ?_, fun ⟨hx, hy, e⟩ => ?_⟩)
    · have e' : W.time (j y) = W.time (j x) := by rw [Ends.time_eq hy, Ends.time_eq hx, e]
      have h6 : R < W.time (j x) := h5.elim hR'.trans_le fun h5 => (hR'.trans_le h5).trans_eq e'
      obtain ⟨hx', -, ex⟩ := key x k (.inr ⟨hx, h6⟩)
      obtain ⟨hy', -, ey⟩ := key y k (.inr ⟨hy, h6.trans_eq e'.symm⟩)
      exact ⟨hx', hy', by rw [ex, ey, e]⟩
    · have e' : W'.time y = W'.time x := by rw [Ends.time_eq hy, Ends.time_eq hx, e]
      have h6 : R < W'.time x := hxy.elim hR'.trans_le fun h5 => (hR'.trans_le h5).trans_eq e'
      obtain ⟨-, hx', ex⟩ := key x k (.inl ⟨hx, h6⟩)
      obtain ⟨-, hy', ey⟩ := key y k (.inl ⟨hy, h6.trans_eq e'.symm⟩)
      exact ⟨hx', hy', by rw [← ex, ← ey, e]⟩
  · refine h.hasContinuation (S := {y | max r' R < W.time y}) (fun G => h3 G _) G' f g hfg
      (h0.mono fun x hx hx' => hx ?_)
    exact (le_max_left r' R).trans_lt
      (LT.lt.trans_eq hx' (ht x (.inr ((le_max_right r' R).trans_lt hx'))))
  · obtain ⟨A, rfl⟩ := h.carry.surjective A
    obtain ⟨B, rfl⟩ := h.carry.surjective B
    rw [h.isConnection_carry] at hA hB
    show τ' (h.carry A) x = τ' (h.carry B) x
    rw [hτ A hA, hτ B hB]
    refine congrArg _ (h4 hA hB fun z hz => ?_)
    have h5 := hAB (j.symm z) (by rwa [mem_preimage, h.apply_symm_apply])
    have h6 (A : M → FormSpace) : A z = formMap (h.matrix (j.symm z))⁻¹
        (U (j.symm z) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h.carry A (j.symm z) - h.shift (j.symm z)) :=
      congrFun (h.carry.symm_apply_apply A).symm z
    rw [h6 A, h6 B, h5]

end FurtherProofs.Orbifold
