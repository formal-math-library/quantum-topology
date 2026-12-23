/-
Metrics and terms of equations which only depend on slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.StretchedTerms

/-!
# Sliced data

The terms of an equation on a four-manifold with ends are sliced if they only depend on the slices
of some products, such as ends and necks.  They stay so if they are switched off up to a term which
begins late on the ends.  This late term alone is sliced for all metrics which are products on the
ends.  So sliced data are joined by paths of sliced data.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLate W q R`: the term `q` on the ends
  begins after the time `R`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.slicedData W R`: the metrics and terms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.mem_slicedData_of_switch`: terms which are
  switched off.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.mem_slicedData_of_isLate`: late terms.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {G G' G'' : T.Stretch} {R R' R₀ c : ℝ}
  {q τ τ' : (M → FormSpace) → M → FormSpace}

/-- The term `q` vanishes before the time `R` on the ends, and then it only depends on the
connection on the slices. -/
def IsLate (q : (M → FormSpace) → M → FormSpace) (R : ℝ) : Prop :=
  F.IsSliced {x | W.time x < R} (fun k x => ((W.endAt k).map.symm x).1)
    (fun k => (W.endAt k).map.target) q

/-- The metrics and terms for which the terms vanish off disjoint products, such as ends and necks,
and only depend on the connection on the slices there.  The ends `W` are among these products, and
they begin before the time `R₀` and before the terms on them. -/
def slicedData (R₀ : ℝ) : Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | ∃ R R', 0 ≤ R ∧ R < R' ∧ R' ≤ R₀ ∧ ∃ (η : Type) (Ω : Set M) (t : η → M → ℝ) (N' : η → Set M)
    (J' : η → Set ℝ), W.IsProductSystem z.1 R R' Ω t N' J' ∧ F.IsSliced Ω t N' z.2}

variable {W}

/-- More time for the ends. -/
theorem slicedData_mono (h : R ≤ R') : W.slicedData R ⊆ W.slicedData R' := fun _ hz =>
  let ⟨r, r', hr, hrr', hr', hz⟩ := hz
  ⟨r, r', hr, hrr', hr'.trans h, hz⟩

/-- Terms which agree at connections. -/
theorem mem_slicedData_congr (h : (G, τ) ∈ W.slicedData R)
    (hτ : ∀ A, F.IsConnection A → τ' A = τ A) : (G, τ') ∈ W.slicedData R := by
  obtain ⟨r, r', hr, hrr', hr', η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨r, r', hr, hrr', hr', η, Ω, t, N', J', h1, fun hA hx => ?_, fun j A B x hA hB hx h => ?_⟩
  · exact (congrFun (hτ _ hA) _).trans (h2.eq_zero hA hx)
  · exact (congrFun (hτ _ hA) _).trans ((h2.eq_of_slice j hA hB hx h).trans
      (congrFun (hτ _ hB) _).symm)

omit [FiniteDimensional ℝ E] in
/-- The time of a point on an end. -/
theorem time_eq {k : κ} {x : M} (hx : x ∈ (W.endAt k).map.target) :
    W.time x = ε k * ((W.endAt k).map.symm x).1 :=
  (congrArg W.time ((W.endAt k).map.right_inv hx)).symm.trans
    (W.isEndSystem.apply_map k _ ((W.endAt k).map.map_target hx))

variable (W) in
/-- **Weighted slice terms** on the ends which begin late. -/
theorem isLate_of_isWeightedTerm (h0 : ∀ A x, W.time x < R → q A x = 0)
    (h : ∀ k, ∃ (S : SliceTerm (N k).bundle) (φ : ℝ → ℝ),
      (W.toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} q) : W.IsLate q R := by
  refine ⟨fun _ hx => h0 _ _ hx, fun k A B x hA hB hx hAB => ?_⟩
  obtain ⟨S, φ, hφ⟩ := h k
  obtain ⟨⟨s, y⟩, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
  have hs : 0 < ε k * s := ((W.endAt k).mem_source_map (s, y)).1 hp
  refine (hφ A hA s hs y).trans (Eq.trans ?_ (hφ B hB s hs y).symm)
  refine congrArg (fun b => φ s • liftForm (S.toFun b y))
    (funext fun z => PiLp.ext fun m => ?_)
  have hz : (s, z) ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map (s, z)).2 hs
  exact congrArg (fun a : FormSpace => a m.succ) (hAB _ ((W.endAt k).map.map_source hz)
    ((congrArg Prod.fst ((W.endAt k).map.left_inv hz)).trans
      (congrArg Prod.fst ((W.endAt k).map.left_inv hp)).symm))

/-- Late terms only depend on the slices of the products. -/
theorem IsLate.isSliced (hq : W.IsLate q R₀) {η : Type*} {Ω : Set M} {t : η → M → ℝ}
    {N' : η → Set M} {J' : η → Set ℝ} (h : W.IsProductSystem G R R' Ω t N' J') (hR : 0 ≤ R)
    (hRR' : R < R') (hR' : R' ≤ R₀) : F.IsSliced (Ω ∩ {x | W.time x < R'}) t N' q := by
  refine ⟨fun hA hx => hq.eq_zero hA (hx.2.trans_le hR'), fun j A B x hA hB hx hAB => ?_⟩
  obtain hx₀ | hx₀ := lt_or_ge (W.time x) R₀
  · rw [hq.eq_zero hA hx₀, hq.eq_zero hB hx₀]
  obtain ⟨k, j', c, hj', h1, h2⟩ := h.exists_of_lt hR (hRR'.trans_le (hR'.trans hx₀))
  obtain rfl := h.toIsProductSystem.eq_of_mem _ _ _ hx hj'
  refine hq.eq_of_slice k hA hB (h1.subset hx).1 fun y hy hyx => ?_
  have hyj : y ∈ N' j := h1 ▸ ⟨hy, (hRR'.trans_le (hR'.trans hx₀)).trans_eq (by
    rw [time_eq hy, time_eq (h1.subset hx).1, hyx])⟩
  exact hAB y hyj (by rw [h2 y hyj, h2 x hx, hyx])

variable (W) in
omit [FiniteDimensional ℝ E] in
/-- **The ends are products** after the time at which the metric becomes a product. -/
theorem exists_isProductSystem [J.Boundaryless] [∀ k, PreconnectedSpace (N k).Slice]
    (h : ∀ x, R < W.time x → G.toFun x = 1) (hR : 0 ≤ R) (hRR' : R < R') :
    ∃ (t : κ → M → ℝ) (N' : κ → Set M) (J' : κ → Set ℝ),
      W.IsProductSystem G R R' {x | W.time x < R'} t N' J' := by
  have h2 (k : κ) : PreconnectedSpace (((W.stretch hR h).endAt k).toEnd
      (W.sign_mul_self k)).toEnd.Slice := inferInstanceAs (PreconnectedSpace (N k).Slice)
  have h3 := (W.stretch hR h).isEndSystem.isProductSystem (sub_pos.2 hRR')
  have h4 : {x | (W.stretch hR h).time x < R' - R} = {x | W.time x < R'} := by
    ext x
    exact sub_lt_sub_iff_right R
  rw [h4] at h3
  refine ⟨_, _, _, h3, fun hx => h _ hx, fun _ hx => hx, fun k => ⟨k, -(ε k * R),
    W.target_stretch hR h k, fun x hx => ?_⟩⟩
  have h5 : W.time x - R = ε k * (((W.stretch hR h).endAt k).map.symm x).1 := time_eq hx
  rw [time_eq ((W.target_stretch hR h k).subset hx).1] at h5
  show (((W.stretch hR h).endAt k).map.symm x).1 = ((W.endAt k).map.symm x).1 + -(ε k * R)
  linear_combination -ε k * h5 + (((W.endAt k).map.symm x).1 -
    (((W.stretch hR h).endAt k).map.symm x).1) * W.sign_mul_self k

/-- **Terms which are switched off** up to a late term. -/
theorem mem_slicedData_of_switch (h : (G, τ) ∈ W.slicedData R₀) (hq : W.IsLate q R₀)
    (hτ : ∀ A x, τ' A x = q A x + c • (τ A x - q A x)) : (G, τ') ∈ W.slicedData R₀ := by
  obtain ⟨R, R', hR, hRR', hR', η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨R, R', hR, hRR', hR', η, _, t, N', J', h1.inter_lt hR hRR', ?_⟩
  have h3 := hq.isSliced h1 hR hRR' hR'
  have h4 : τ' = fun A x => c • τ A x + (1 - c) • q A x := by
    funext A x
    rw [hτ]
    module
  rw [h4]
  exact ((h2.mono inter_subset_left).const_smul c).add (h3.const_smul (1 - c))

/-- **Late terms** are sliced for all metrics which are products on the ends. -/
theorem mem_slicedData_of_isLate [J.Boundaryless] [∀ k, PreconnectedSpace (N k).Slice]
    (hq : W.IsLate q R₀) (h : ∀ x, R < W.time x → G.toFun x = 1) (hR : 0 ≤ R) (hR₀ : R < R₀) :
    (G, q) ∈ W.slicedData R₀ := by
  obtain ⟨t, N', J', h1⟩ := W.exists_isProductSystem h hR hR₀
  exact ⟨R, R₀, hR, hR₀, le_rfl, κ, _, t, N', J', h1, (hq.isSliced h1 hR hR₀ le_rfl).mono
    fun x hx => ⟨hx, hx⟩⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
