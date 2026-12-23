/-
Families of equations whose terms only depend on slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.DetectingSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Universal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends

/-!
# Sliced families

Let the parts of a four-manifold on which the terms of an equation do not vanish be products, such
as ends and necks.  The terms are sliced if at each time they only depend on the connection on the
slice.  Then solutions and the forms orthogonal to the range of the linearised equation are
determined by their restrictions to a slice.  Further perturbations on the ends keep a family
sliced.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsProductSystem W G R R' Ω t N' J'`: the ends
  after a time are among the products.
* `FurtherProofs.InstantonKnot.Family.IsSlicedAfter P W R R'`: the terms of a family are sliced.
* `FurtherProofs.InstantonKnot.Family.IsSliced P W R₀`: they are sliced from some time on.

## Main results

* `FurtherProofs.InstantonKnot.PerturbationSpace.IsDetecting.isSliced`: the perturbations in a
  detecting space are sliced.
* `FurtherProofs.InstantonKnot.Family.IsCylindrical.withTerms`: further perturbations keep a
  family cylindrical.
* `FurtherProofs.InstantonKnot.Family.IsSlicedAfter.withTerms`: further perturbations keep a
  family sliced.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The manifold with the metric `G` is covered by the open set `Ω` and the products `N'`.  Among
these are the ends `W` after the time `R`, and they begin in `Ω`. -/
structure QuaternionBundle.Ends.IsProductSystem (W : F.Ends N ε) (G : T.Stretch) (R R' : ℝ)
    {η : Type*} (Ω : Set M) (t : η → M → ℝ) (N' : η → Set M) (J' : η → Set ℝ) : Prop where
  toIsProductSystem : (T.stretch G).IsProductSystem Ω t N' J'
  eq_one {x : M} : R < W.time x → G.toFun x = 1
  mem {x : M} : R < W.time x → W.time x < R' → x ∈ Ω
  exists_eq (k : κ) : ∃ j c, N' j = {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} ∧
    ∀ x ∈ N' j, t j x = ((W.endAt k).map.symm x).1 + c

namespace QuaternionBundle.Ends.IsProductSystem

variable {W : F.Ends N ε} {G : T.Stretch} {R R' : ℝ} {η : Type*} {Ω : Set M} {t : η → M → ℝ}
  {N' : η → Set M} {J' : η → Set ℝ} (h : W.IsProductSystem G R R' Ω t N' J')
include h

/-- Points after the time `R` only lie on the ends. -/
theorem exists_of_lt {x : M} (hR : 0 ≤ R) (hx : R < W.time x) :
    ∃ k j c, x ∈ N' j ∧ N' j = {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} ∧
      ∀ x ∈ N' j, t j x = ((W.endAt k).map.symm x).1 + c := by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hx)
  obtain ⟨j, c, h1, h2⟩ := h.exists_eq k
  exact ⟨k, j, c, h1 ▸ ⟨(W.endAt k).map.map_source hp, hx⟩, h1, h2⟩

/-- The open set may end at the time `R'`. -/
theorem inter_lt (hR : 0 ≤ R) (hRR' : R < R') :
    W.IsProductSystem G R R' (Ω ∩ {x | W.time x < R'}) t N' J' where
  toIsProductSystem :=
    { h.toIsProductSystem with
      isOpen := h.toIsProductSystem.isOpen.inter
        (isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const)
      mem_or_exists_mem := fun x => by
        by_cases hx : W.time x < R'
        · exact (h.toIsProductSystem.mem_or_exists_mem x).imp (fun h => ⟨h, hx⟩) id
        · obtain ⟨-, j, -, hj, -⟩ := h.exists_of_lt hR (hRR'.trans_le (not_lt.1 hx))
          exact .inr ⟨j, hj⟩
      exists_inter_eq := fun j => by
        obtain ⟨O, hO, hj⟩ := h.toIsProductSystem.exists_inter_eq j
        by_cases hx : ∃ x ∈ N' j, R < W.time x
        · obtain ⟨x, hxj, hx⟩ := hx
          obtain ⟨k, j', c, hj', h1, h2⟩ := h.exists_of_lt hR hx
          obtain rfl := h.toIsProductSystem.eq_of_mem _ _ _ hj' hxj
          refine ⟨O ∩ {s | ε k * (s - c) < R'}, hO.inter (isOpen_lt (by fun_prop)
            continuous_const), ?_⟩
          rw [← inter_assoc, hj, preimage_inter, ← inter_assoc]
          ext y
          refine and_congr_right fun hy => ?_
          have hyk : y ∈ (W.endAt k).map.target := (h1.subset hy.1).1
          have h3 := W.isEndSystem.apply_map k _ ((W.endAt k).map.map_target hyk)
          show W.time y < R' ↔ ε k * (t j' y - c) < R'
          rw [h2 y hy.1, add_sub_cancel_right]
          exact (congrArg (· < R') ((congrArg W.time ((W.endAt k).map.right_inv hyk)).symm.trans
            h3)).to_iff
        · push Not at hx
          refine ⟨O, hO, ?_⟩
          rw [← hj]
          ext y
          exact ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, (hx y hy.1).trans_lt hRR'⟩⟩ }
  eq_one := h.eq_one
  mem hx hx' := ⟨h.mem hx hx', hx'⟩
  exists_eq := h.exists_eq

end QuaternionBundle.Ends.IsProductSystem

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : PerturbationSpace F X} {W : F.Ends N ε} {G : T.Stretch} {R R' R₀ : ℝ}
  {η : Type*} {Ω : Set M} {t : η → M → ℝ} {N' : η → Set M} {J' : η → Set ℝ}

/-- The perturbations in a detecting space only depend on the connection on the slices. -/
theorem PerturbationSpace.IsDetecting.isSliced {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)}
    (hD : D.IsDetecting W 𝓣 R₀) (h : W.IsProductSystem G R R' Ω t N' J') (hR : 0 ≤ R)
    (hRR' : R < R') (hR₀ : R' ≤ R₀) (w : X) :
    F.IsSliced (Ω ∩ {x | W.time x < R'}) t N' (D.perturbation w).toFun := by
  refine .tsum fun i => .const_smul ?_ _
  have h0 {x : M} (hx : W.time x ≤ R₀) (A : M → FormSpace) : (D.term i).toFun A x = 0 :=
    (D.term i).eq_zero fun h => (hD.lt_time (D.isSummable.support_subset i h)).not_ge hx
  refine ⟨fun hA hx => h0 (hx.2.le.trans hR₀) _, fun j A B x hA hB hx hAB => ?_⟩
  obtain hx₀ | hx₀ := le_or_gt (W.time x) R₀
  · rw [h0 hx₀, h0 hx₀]
  obtain ⟨k, j', c, hj', h1, h2⟩ := h.exists_of_lt hR (hRR'.trans_le (hR₀.trans hx₀.le))
  obtain rfl := h.toIsProductSystem.eq_of_mem _ _ _ hj' hx
  obtain ⟨S, φ, -, -, -, h3⟩ := hD.exists_isWeightedTerm k
  obtain ⟨⟨s, y⟩, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset (h1.subset hx).1
  have hs : 0 < ε k * s := ((W.toEnd k).toEnd.mem_source_map (s, y)).1 hp
  refine (h3 i A hA s hs y).trans (Eq.trans ?_ (h3 i B hB s hs y).symm)
  refine congrArg (fun b => φ i s • liftForm ((S i).toFun b y))
    (funext fun z => PiLp.ext fun m => ?_)
  have hz : (s, z) ∈ (W.endAt k).map.source := ((W.toEnd k).toEnd.mem_source_map (s, z)).2 hs
  have ht : W.time ((W.endAt k).map (s, z)) = W.time ((W.endAt k).map (s, y)) :=
    (W.isEndSystem.apply_map k (s, z) hz).trans (W.isEndSystem.apply_map k (s, y) hp).symm
  have hzj : (W.endAt k).map (s, z) ∈ N' j' :=
    h1 ▸ ⟨(W.endAt k).map.map_source hz, (h1.subset hx).2.trans_eq ht.symm⟩
  have h4 {z : (N k).Slice} (hz : (s, z) ∈ (W.endAt k).map.source)
      (hzj : (W.endAt k).map (s, z) ∈ N' j') : t j' ((W.endAt k).map (s, z)) = s + c :=
    (h2 _ hzj).trans (congrArg (fun q : ℝ × (N k).Slice => q.1 + c) ((W.endAt k).map.left_inv hz))
  exact congrArg (fun a : FormSpace => a m.succ) (hAB _ hzj ((h4 hz hzj).trans (h4 hp hx).symm))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- Terms which vanish on an open set vanish on smaller ones. -/
theorem QuaternionBundle.IsSliced.mono {Q : (M → FormSpace) → M → FormSpace} {Ω' : Set M}
    (h : F.IsSliced Ω t N' Q) (hΩ : Ω' ⊆ Ω) : F.IsSliced Ω' t N' Q :=
  ⟨fun hA hx => h.eq_zero hA (hΩ hx), h.eq_of_slice⟩

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- For each parameter the terms of the family `P` vanish off disjoint products, such as ends and
necks, and there they only depend on the connection on the slices.  The ends `W` after the time `R`
are among these products, and there the terms vanish before the time `R'`. -/
def Family.IsSlicedAfter (P : Family F Λ) (W : F.Ends N ε) (R R' : ℝ) : Prop :=
  ∀ l, ∃ (η : Type) (Ω : Set M) (t : η → M → ℝ) (N' : η → Set M) (J' : η → Set ℝ),
    W.IsProductSystem (P.metric l) R R' Ω t N' J' ∧ F.IsSliced Ω t N' P.fixedTerm.toFun ∧
      F.IsSliced Ω t N' (P.term l)

/-- The terms of the family `P` are sliced, and the products on the ends `W` begin before the time
`R₀`. -/
def Family.IsSliced (P : Family F Λ) (W : F.Ends N ε) (R₀ : ℝ) : Prop :=
  ∃ R R', 0 ≤ R ∧ R < R' ∧ R' ≤ R₀ ∧ P.IsSlicedAfter W R R'

omit [BoundarylessManifold I M] in
/-- A family which is sliced after the start of the ends. -/
theorem Family.IsSlicedAfter.isSliced {P : Family F Λ} (h : P.IsSlicedAfter W 0 R) (hR : 0 < R)
    (hR₀ : 0 < R₀) : P.IsSliced W R₀ := by
  refine ⟨0, min R R₀, le_rfl, lt_min hR hR₀, min_le_right _ _, fun l => ?_⟩
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := h l
  exact ⟨η, Ω, t, N', J', ⟨h1.toIsProductSystem, h1.eq_one,
    fun hx hx' => h1.mem hx (hx'.trans_le (min_le_left _ _)), h1.exists_eq⟩, h2⟩

/-- Perturbations in a space whose terms only depend on the connection on the fibres. -/
theorem PerturbationSpace.isLocalOver_perturbation {π : M → ℝ}
    (hD : ∀ i, (D.term i).IsLocalOver π) (w : X) : (D.perturbation w).IsLocalOver π :=
  fun f h x hfh => tsum_congr fun i => congrArg (_ * ·) (hD i f h x hfh)

namespace Family

variable [T2Space M] {P : Family F Λ} {ι : Type} [Fintype ι] {b : ι → Λ → ℝ}
  (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (w : ι → X)

/-- **Further perturbations** keep a family cylindrical. -/
theorem IsCylindrical.withTerms (hP : P.IsCylindrical W)
    (hD : ∀ i, (D.term i).IsLocalOver W.time) : (P.withTerms D w hPD hb).IsCylindrical W := by
  obtain ⟨R, h1, h2⟩ := hP.exists_isLocalOver
  refine ⟨hP.posDef, hP.isAdapted, R, h1, Sum.rec h2 fun i f h x hfh => ?_⟩
  refine PerturbationSpace.isLocalOver_perturbation hD (w i) f h x fun y hy => hfh y ?_
  show max R (W.time y) = max R (W.time x)
  rw [hy]

/-- **Further perturbations** on the ends keep a family sliced. -/
theorem IsSlicedAfter.withTerms (hP : P.IsSlicedAfter W R R') (hR : 0 ≤ R) (hRR' : R < R')
    (hR' : R' ≤ R₀) {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (hD : D.IsDetecting W 𝓣 R₀) :
    (P.withTerms D w hPD hb).IsSlicedAfter W R R' := by
  intro l
  obtain ⟨η, Ω, t, N', J', h1, h2, h3⟩ := hP l
  refine ⟨η, _, t, N', J', h1.inter_lt hR hRR', h2.mono inter_subset_left, ?_⟩
  have h4 (i : ι) := (hD.isSliced h1 hR hRR' hR' (w i)).const_smul (b i l)
  have h5 (A : M → FormSpace) : (P.withTerms D w hPD hb).term l A =
      P.term l A + ∑ i, b i l • (D.perturbation (w i)).toFun A := P.addTerms_term _ _ _ _ _ l A
  refine ⟨fun hA hx => ?_, fun k A B x hA hB hx hAB => ?_⟩
  · rw [h5, Pi.add_apply, h3.eq_zero hA hx.1, zero_add, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h4 i).eq_zero hA hx
  · rw [h5, h5, Pi.add_apply, Pi.add_apply, h3.eq_of_slice k hA hB hx hAB, Finset.sum_apply,
      Finset.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (h4 i).eq_of_slice k hA hB hx hAB)

/-- Further perturbations on the ends keep a family sliced from some time on. -/
theorem IsSliced.withTerms (hP : P.IsSliced W R₀) {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)}
    (hD : D.IsDetecting W 𝓣 R₀) : (P.withTerms D w hPD hb).IsSliced W R₀ :=
  let ⟨R, R', hR, hRR', hR', h⟩ := hP
  ⟨R, R', hR, hRR', hR', h.withTerms hPD hb w hR hRR' hR' hD⟩

end Family

end FurtherProofs.InstantonKnot
