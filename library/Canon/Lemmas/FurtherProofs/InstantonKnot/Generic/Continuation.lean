/-
Equations with unique continuation from the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap

/-!
# Unique continuation from the ends

The terms of an equation on a four-manifold with ends may see the connection on sets which are
slices far out on the ends, and circles or other sets in a compact part.  The equation has unique
continuation if a form orthogonal to the range of its linearisation is zero as soon as it vanishes
far out on the ends.  This only depends on the sets, and not on the metric.  For example equations
have it whose terms only see the slices of ends and necks.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SeesSlices W Z R`: from the time `R` on the
  sets `Z x` are the slices of the ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.continuationData W R`: the metrics and terms
  of equations with unique continuation.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.slicedData_subset`: sliced terms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.mem_continuationData_add`: further terms
  which begin late on the ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

/-- From the time `R` on the set `Z x` is the slice of the end `W` through `x`, and other points do
not see this part. -/
def SeesSlices (W : F.Ends N ε) (Z : M → Set M) (R : ℝ) : Prop :=
  ∀ ⦃x y⦄, R ≤ W.time x ∨ R ≤ W.time y → (y ∈ Z x ↔ ∃ k, x ∈ (W.endAt k).map.target ∧
    y ∈ (W.endAt k).map.target ∧ ((W.endAt k).map.symm y).1 = ((W.endAt k).map.symm x).1)

/-- The metrics and terms of equations with unique continuation.  On the ends `W` the metric becomes
constant before the time `R`.  The terms see sets `Z x`, which are the slices of the ends from the
time `R` on, and for all metrics a form orthogonal to the range of the linearised equation is zero
if it vanishes far out on the ends. -/
def continuationData (W : F.Ends N ε) (R : ℝ) :
    Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | (∃ r, 0 ≤ r ∧ r < R ∧ ∀ x, r < W.time x → z.1.toFun x = 1) ∧ ∃ Z, W.SeesSlices Z R ∧
    (∀ G r, (F.stretch G).HasContinuation Z {x | r < W.time x}) ∧ F.DependsOn Z z.2}

variable {W : F.Ends N ε} {G : T.Stretch} {R R' R₀ c : ℝ}
  {q τ τ' : (M → FormSpace) → M → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Later ends for another metric are seen along their slices. -/
theorem SeesSlices.stretch {Z : M → Set M} (hZ : W.SeesSlices Z R) (hR : 0 ≤ R)
    (h : ∀ x, R < W.time x → G.toFun x = 1) {k : κ} {x y : M} (hy : y ∈ Z x)
    (hxy : x ∈ ((W.stretch hR h).endAt k).map.target ∨
      y ∈ ((W.stretch hR h).endAt k).map.target) :
    x ∈ ((W.stretch hR h).endAt k).map.target ∧ y ∈ ((W.stretch hR h).endAt k).map.target ∧
      (((W.stretch hR h).endAt k).map.symm y).1 = (((W.stretch hR h).endAt k).map.symm x).1 := by
  have h1 := W.target_stretch hR h k
  obtain ⟨j, hxj, hyj, e⟩ := (hZ (hxy.imp (fun h => (h1.subset h).2.le)
    fun h => (h1.subset h).2.le)).1 hy
  have h2 : W.time y = W.time x := by rw [time_eq hxj, time_eq hyj, e]
  obtain ⟨rfl, h3⟩ : j = k ∧ R < W.time x := by
    obtain h | h := hxy
    · exact ⟨W.isEndSystem.disjoint.eq (not_disjoint_iff.2 ⟨x, hxj, (h1.subset h).1⟩),
        (h1.subset h).2⟩
    · exact ⟨W.isEndSystem.disjoint.eq (not_disjoint_iff.2 ⟨y, hyj, (h1.subset h).1⟩),
        (h1.subset h).2.trans_eq h2⟩
  have hx' := h1.superset ⟨hxj, h3⟩
  have hy' := h1.superset ⟨hyj, h3.trans_eq h2.symm⟩
  refine ⟨hx', hy', ?_⟩
  rwa [(W.symm_stretch hR h hx').2.2, (W.symm_stretch hR h hy').2.2, add_left_inj] at e

/-- More time for the ends. -/
theorem continuationData_mono (h : R ≤ R') : W.continuationData R ⊆ W.continuationData R' :=
  fun _ ⟨⟨r, h0, h1, h2⟩, Z, h3, h4⟩ =>
    ⟨⟨r, h0, h1.trans_le h, h2⟩, Z, fun _ _ hxy => h3 (hxy.imp h.trans h.trans), h4⟩

/-- Other metrics. -/
theorem mem_continuationData_of_eq_one (h : (G, τ) ∈ W.continuationData R) {G' : T.Stretch} {r : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hG : ∀ x, r < W.time x → G'.toFun x = 1) :
    (G', τ) ∈ W.continuationData R := ⟨⟨r, hr, hrR, hG⟩, h.2⟩

theorem pos_of_mem_continuationData {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}
    (h : z ∈ W.continuationData R) : 0 < R :=
  let ⟨⟨_, h0, h1, _⟩, _⟩ := h
  h0.trans_lt h1

/-- Terms which agree at connections. -/
theorem mem_continuationData_congr (h : (G, τ) ∈ W.continuationData R)
    (hτ : ∀ A, F.IsConnection A → τ' A = τ A) : (G, τ') ∈ W.continuationData R := by
  obtain ⟨h0, Z, h1, h2, h3⟩ := h
  exact ⟨h0, Z, h1, h2, fun A B x hA hB hAB => by
    show τ' A x = τ' B x
    rw [hτ A hA, hτ B hB]
    exact h3 hA hB hAB⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Late terms see the slices. -/
theorem IsLate.dependsOn (hq : W.IsLate q R) (hR : 0 < R) {Z : M → Set M} (hZ : W.SeesSlices Z R) :
    F.DependsOn Z q := by
  intro A B x hA hB hAB
  obtain hx | hx := lt_or_ge (W.time x) R
  · rw [hq.eq_zero hA hx, hq.eq_zero hB hx]
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_le hx)
  have hk := (W.endAt k).map.map_source hp
  exact hq.eq_of_slice k hA hB hk fun y hy hyt => hAB y ((hZ (.inl hx)).2 ⟨k, hk, hy, hyt⟩)

/-- **Multiples and further terms** which begin late on the ends. -/
theorem mem_continuationData_add (h : (G, τ) ∈ W.continuationData R) (hq : W.IsLate q R)
    (hτ : ∀ A x, τ' A x = c • τ A x + q A x) : (G, τ') ∈ W.continuationData R := by
  have hR := pos_of_mem_continuationData h
  obtain ⟨h0, Z, h1, h2, h3⟩ := h
  exact ⟨h0, Z, h1, h2, fun A B x hA hB hAB => by
    show τ' A x = τ' B x
    rw [hτ, hτ, hq.dependsOn hR h1 hA hB hAB, show τ A x = τ B x from h3 hA hB hAB]⟩

variable [BoundarylessManifold I M]

/-- **The perturbations in a detecting space** begin late on the ends. -/
theorem isLate_of_isDetecting {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : PerturbationSpace F X} {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)}
    (hD : D.IsDetecting W 𝓣 R) (w : X) : W.IsLate (D.perturbation w).toFun R :=
  IsSliced.tsum fun i => IsSliced.const_smul (W.isLate_of_isWeightedTerm
    (fun _ _ hx => (D.term i).eq_zero fun h =>
      (hD.lt_time (D.isSummable.support_subset i h)).not_gt hx) fun k =>
    let ⟨S, φ, _, _, _, h⟩ := hD.exists_isWeightedTerm k
    ⟨S i, φ i, h i⟩) _

variable [SigmaCompactSpace M] [T2Space M]

/-- **Sliced terms** have unique continuation from the ends. -/
theorem slicedData_subset (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    W.slicedData R₀ ⊆ W.continuationData R₀ := by
  rintro ⟨G, τ⟩ ⟨R, R', hR, hRR', hR', η, Ω, t, N', J', h1, h2⟩
  have h3 := h1.inter_lt hR hRR'
  have h4 := h3.toIsProductSystem
  refine ⟨⟨R, hR, hRR'.trans_le hR', fun _ => h1.eq_one⟩, _, fun x y hxy => ?_,
    fun G' r => (F.stretch G').hasContinuation_sliceThrough 
    ((MetricFrame.isProductSystem_stretch G').2 ((MetricFrame.isProductSystem_stretch G).1 h4))
    fun C hC hne => ?_, (h2.mono inter_subset_left).dependsOn h4⟩
  · constructor
    · rintro ⟨-, j, hx, hy, hyt⟩
      obtain ⟨k, h5, h6⟩ : ∃ k, N' j = {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} ∧
          ∃ c, ∀ x ∈ N' j, t j x = ((W.endAt k).map.symm x).1 + c := by
        obtain hx' | hy' := hxy
        · obtain ⟨k, j', c, hj', h5, h6⟩ := h1.exists_of_lt hR (hRR'.trans_le (hR'.trans hx'))
          obtain rfl := h4.eq_of_mem _ _ _ hx hj'
          exact ⟨k, h5, c, h6⟩
        · obtain ⟨k, j', c, hj', h5, h6⟩ := h1.exists_of_lt hR (hRR'.trans_le (hR'.trans hy'))
          obtain rfl := h4.eq_of_mem _ _ _ hy hj'
          exact ⟨k, h5, c, h6⟩
      obtain ⟨c, h6⟩ := h6
      exact ⟨k, (h5.subset hx).1, (h5.subset hy).1, by
        rwa [h6 y hy, h6 x hx, add_left_inj] at hyt⟩
    · rintro ⟨k, hx, hy, hyt⟩
      have h5 : W.time y = W.time x := by rw [time_eq hx, time_eq hy, hyt]
      have hx' : R' ≤ W.time x := hR'.trans (by simpa [h5] using hxy)
      obtain ⟨j, c, hj, ht⟩ := h1.exists_eq k
      have hxj : x ∈ N' j := hj ▸ ⟨hx, hRR'.trans_le hx'⟩
      have hyj : y ∈ N' j := hj ▸ ⟨hy, (hRR'.trans_le hx').trans_eq h5.symm⟩
      exact ⟨fun h => (hx'.trans_eq h5.symm).not_gt h.2, j, hxj, hyj, by
        rw [ht y hyj, ht x hxj, hyt]⟩
  · obtain ⟨k, V, -, ⟨y, hy⟩, hV⟩ := W.isEndSystem.exists_map_mem hC (hM C hC hne)
    obtain ⟨j, c, hj, ht⟩ := h1.exists_eq k
    have h5 (s : ℝ) (hs : R < s) : (W.endAt k).map (ε k * s, y) ∈ C ∧
        (W.endAt k).map (ε k * s, y) ∈ N' j ∧ W.time ((W.endAt k).map (ε k * s, y)) = s ∧
          t j ((W.endAt k).map (ε k * s, y)) = ε k * s + c := by
      have h6 : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
      have h7 : 0 < ε k * (ε k * s) := (hR.trans_lt hs).trans_eq h6.symm
      have h8 := ((W.endAt k).mem_source_map (ε k * s, y)).2 h7
      have h9 : W.time ((W.endAt k).map (ε k * s, y)) = s :=
        (W.time_map k (p := (ε k * s, y)) h7).trans h6
      have h10 : (W.endAt k).map (ε k * s, y) ∈ N' j :=
        hj ▸ ⟨(W.endAt k).map.map_source h8, hs.trans_eq h9.symm⟩
      exact ⟨hV _ h7 y hy, h10, h9, (ht _ h10).trans (congrArg (fun q : ℝ × (N k).Slice => q.1 + c)
        ((W.endAt k).map.left_inv h8))⟩
    obtain ⟨h6, h7, h8, -⟩ := h5 ((R + R') / 2) (by linarith)
    obtain ⟨-, h9, -, h10⟩ := h5 (max r R + 1) (by linarith [le_max_right r R])
    refine ⟨j, ⟨_, h6, ⟨h1.mem (R := R) (R' := R') ?_ ?_, ?_⟩, h7⟩, {s | r < ε k * (s - c)},
      isOpen_lt continuous_const (by fun_prop), ⟨_, (h4.isProduct j).mapsTo h9, ?_⟩, ?_⟩
    · rw [h8]
      linarith
    · rw [h8]
      linarith
    · show W.time _ < R'
      rw [h8]
      linarith
    · show r < ε k * (t j _ - c)
      rw [h10, add_sub_cancel_right, ← mul_assoc, W.sign_mul_self, one_mul]
      linarith [le_max_left r R]
    · rintro x ⟨hx, hxr⟩
      have h11 : r < ε k * (t j x - c) := hxr
      rwa [ht x hx, add_sub_cancel_right, ← time_eq (hj.subset hx).1] at h11

end QuaternionBundle.Ends

/-- Sliced families have unique continuation from the ends. -/
theorem Family.IsSliced.mem_continuationData [BoundarylessManifold I M] [SigmaCompactSpace M]
    [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    {W : F.Ends N ε} {R : ℝ} (h : P.IsSliced W R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (l : Λ) :
    (P.metric l, P.term l) ∈ W.continuationData R :=
  let ⟨_, _, h1, h2, h3, h⟩ := h
  let ⟨_, _, _, _, _, h4, _, h5⟩ := h l
  QuaternionBundle.Ends.slicedData_subset hM ⟨_, _, h1, h2, h3, _, _, _, _, _, h4, h5⟩

end FurtherProofs.InstantonKnot
