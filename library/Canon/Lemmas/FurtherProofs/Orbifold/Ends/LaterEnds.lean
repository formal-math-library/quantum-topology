/-
The later parts of the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One

/-!
# Later ends of orbifolds

The parts of the ends of a four-orbifold after a given time are ends of the orbifold as well.  The
connections with given limits at the ends are the same.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_later`
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The ends from the time `b` on.**  They have the same connections with given limits, and
equations which are cylindrical on the whole ends are so on the later ones. -/
theorem QuaternionBundle.Ends.exists_later (W : F.Ends N ε) {b : ℝ} (hb : 0 ≤ b) :
    ∃ W' : F.Ends N ε,
      (∀ k t y, (W'.endAt k).map (t, y) = (W.endAt k).map (t + ε k * b, y)) ∧
      (∀ x, W'.time x = W.time x - b) ∧ (∀ x, W'.withLimits x = W.withLimits x) ∧
      (∀ R, W.continuationData R ⊆ W'.continuationData R) ∧
      ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ),
        P.IsCylindrical W → P.IsCylindrical W' := by
  have h1 (x : M) (_ : b < W.time x) : (1 : T.Stretch).toFun x = 1 := rfl
  let V := W.stretch hb h1
  let W' : F.Ends N ε :=
    { endAt k :=
        { map := (V.endAt k).map
          mem_source_map := (V.endAt k).mem_source_map
          isIdentification := ((V.endAt k).isIdentification.trans (F.isIdentification_stretch
            isOpen_univ fun _ _ => rfl).symm).of_eqOnSource ⟨(inter_univ _).symm, fun _ _ => rfl⟩ }
      sign_mul_self := W.sign_mul_self
      time x := W.time x - b
      isEndSystem := ⟨V.isEndSystem.contMDiff, V.isEndSystem.isCompact_le,
        V.isEndSystem.apply_map, V.isEndSystem.iUnion_target, V.isEndSystem.disjoint⟩ }
  have h2 (k : κ) (t : ℝ) : ε k * (t + ε k * b) = ε k * t + b := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  refine ⟨W', fun _ _ _ => rfl, fun _ => rfl, fun x => ?_, fun R z hz => ?_, fun P hP => ?_⟩
  · ext A
    constructor
    · rintro ⟨A₀, r, hA₀, hA, hx⟩
      refine ⟨A₀, r + b, hA₀, hA, fun k => (hx k).imp fun B hB => ⟨hB.1, fun t y ht => ?_⟩⟩
      have h3 := hB.2 (t - ε k * b) y (show r < ε k * (t - ε k * b) by
        have h4 := h2 k (t - ε k * b)
        rw [sub_add_cancel] at h4
        exact lt_of_add_lt_add_right (ht.trans_eq h4))
      have h4 : (W'.endAt k).map (t - ε k * b, y) = (W.endAt k).map (t, y) := by
        show (W.endAt k).map (t - ε k * b + ε k * b, y) = _
        rw [sub_add_cancel]
      exact (congrArg A₀ h4).symm.trans h3
    · rintro ⟨A₀, r, hA₀, hA, hx⟩
      refine ⟨A₀, r, hA₀, hA, fun k => (hx k).imp fun B hB => ⟨hB.1, fun t y ht => ?_⟩⟩
      exact hB.2 (t + ε k * b) y (show r < ε k * (t + ε k * b) by
        rw [h2]
        exact lt_add_of_lt_of_nonneg ht hb)
  · obtain ⟨⟨r, hr, hrR, hz1⟩, Z, hZ, hz2, hz3⟩ := mem_continuationData_iff.1 hz
    refine mem_continuationData_iff.2 ⟨⟨r, hr, hrR, fun x hx => hz1 x (hx.trans_le
      (sub_le_self _ hb))⟩, Z, fun x y hxy => ?_, fun G s => ?_, hz3⟩
    · have h3 {x : M} (hx : R ≤ W'.time x) : b < W.time x := by
        have h4 : R ≤ W.time x - b := hx
        linarith
      refine (hZ (hxy.imp (fun h => h.trans (sub_le_self _ hb))
        fun h => h.trans (sub_le_self _ hb))).trans (exists_congr fun k => ⟨?_, ?_⟩)
      · rintro ⟨hx, hy, e⟩
        have h4 : W.time y = W.time x := by rw [time_eq hx, time_eq hy, e]
        have h5 : b < W.time x := hxy.elim h3 fun h => h4 ▸ h3 h
        have hx' := (W.target_stretch hb h1 k).superset ⟨hx, h5⟩
        have hy' := (W.target_stretch hb h1 k).superset ⟨hy, h5.trans_eq h4.symm⟩
        refine ⟨hx', hy', ?_⟩
        rwa [(W.symm_stretch hb h1 hx').2.2, (W.symm_stretch hb h1 hy').2.2, add_left_inj] at e
      · rintro ⟨hx, hy, e⟩
        refine ⟨(W.symm_stretch hb h1 hx).1, (W.symm_stretch hb h1 hy).1, ?_⟩
        rw [(W.symm_stretch hb h1 hx).2.2, (W.symm_stretch hb h1 hy).2.2]
        exact congrArg (· + ε k * b) e
    · have h3 : {x | s < W'.time x} = {x | s + b < W.time x} := by
        ext x
        exact lt_sub_iff_add_lt (a := s) (b := b) (c := W.time x)
      rw [h3]
      exact hz2 G (s + b)
  · obtain ⟨r, hr⟩ := hP.isAdapted
    obtain ⟨R, hR, hR'⟩ := hP.exists_isLocalOver
    have h3 (x y : M) (h : max R (W.time y) = max R (W.time x)) :
        max R (W'.time y) = max R (W'.time x) := by
      have h4 (x : M) : max R (W'.time x) = max R (max R (W.time x) - b) := by
        show max R (W.time x - b) = _
        rw [← max_sub_sub_right, ← max_assoc, max_eq_left (sub_le_self R hb)]
      rw [h4, h4, h]
    refine ⟨hP.isStraight, ⟨r, fun k A hA t y ht => ?_⟩, R, hR.mono h3, fun m => (hR' m).mono h3⟩
    exact hr k A hA (t + ε k * b) y (show r < ε k * (t + ε k * b) by
      rw [h2]
      exact lt_add_of_lt_of_nonneg ht hb)

end FurtherProofs.Orbifold
