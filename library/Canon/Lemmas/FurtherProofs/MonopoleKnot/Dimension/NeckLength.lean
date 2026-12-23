/-
The dimension of monopoles on a four-manifold with a neck does not depend on its length.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Neck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable

/-!
# The dimension and the length of the neck

The dimension of the monopoles with given limits on a four-manifold with a neck is the same for all
lengths of the neck.  The slices of the neck need not have critical points.

The linearised equations get an exponential weight which grows along the neck.  This adds a small
multiple of the identity to the operators on the slices of the neck, so these are bounded below at
any field, and the index on the manifold is given by the indices on its halves and on the cylinders.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSliceOperator_hessian_add`: Hessians with a
  small shift are bounded below.
* `FurtherProofs.MonopoleKnot.exists_forall_hasDimension`: the dimension.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Filter Module
open FurtherProofs.PropertyP (IsLayered isLayered_fieldMulL symbolAt)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The extended Hessian with a small shift** is bounded below. -/
theorem SliceDatum.exists_isSliceOperator_hessian_add (D : SliceDatum)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    ∃ m > 0, ∀ s : ℝ, s ≠ 0 → |s| < m → ∃ c > 0,
      IsSliceOperator (D.hessian hx + s • LinearMap.id) (D.hessian hx + s • LinearMap.id) c := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨m, hm, h1⟩ := exists_gap_add_smul (solvableOperator_sliceOperator D.isTame.smooth hx
    D.isTame D.contMDiff_field D.field_ne_zero hn).toRegularOperator
  refine ⟨m, hm, fun s hs hsm => ?_⟩
  obtain ⟨c, hc, h2⟩ := h1 s hs hsm
  let A : Module.End ℝ (SmoothSection D.pairs) := D.hessian hx + s • LinearMap.id
  have h3 : A.IsSymmetric := fun u v => by
    simp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, D.isSymmetric_hessian hx u v]
  have h4 {u : ℝ × D.Slice → SlicePair} (hu : D.pairs.cylinder.IsSmooth u) :
      D.pairs.cylinder.IsSmooth fun p => A (hu.path p.1) p.2 :=
    (isSmooth_hessian_path hx hu).add (hu.const_smul s)
  refine ⟨c, hc, (isNormalPair_of_isSymmetric h3 fun v => ?_).isPathBounded hc.le, h4, h4⟩
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  have h5 : A (D.sectionEquiv v) =
      D.sectionEquiv (sliceOperator hn D.isTame.smooth hx v + s • v) := by
    rw [map_add, map_smul]
    exact congrArg (fun v => D.sectionEquiv (sliceOperator _ _ hx v) + _)
      (D.sectionEquiv.symm_apply_apply v)
  rw [h5, D.sectionEquiv.norm_map, D.sectionEquiv.norm_map]
  exact h2 v

section Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}
  {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → S.End} {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} {R R' : ℝ} {φ : M → ℝ}
  {a : κ → ℝ}

/-- **The linearised equations with a weight** are Fredholm, if their operators on the slices are
bounded below. -/
private theorem isFredholm_add_weightTerm (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hP : P.IsAdapted Φ) (hu : S.pairs.IsSmooth u) (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    (hB : P.IsTermDeriv l u B) (hτ : IsLayered τ B)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (hφ : T.IsExponent φ)
    (hφa : ∀ k (p : ℝ × (Φ k).datum.Slice), R' < (Φ k).sign * p.1 → ∀ i,
      frameDeriv T.frame i φ ((Φ k).map p) = (Pi.single 0 (a k) : Fin 4 → ℝ) i)
    (ha : ∀ k, ∃ c > 0, IsSliceOperator ((Φ k).datum.hessian (hx k) + a k • LinearMap.id)
      ((Φ k).datum.hessian (hx k) + a k • LinearMap.id) c) :
    (S.pairs.diracOperator pairSymbol
      (fieldMulL T.volume _ hm + B + T.weightTerm pairSymbol hφ)).IsFredholm := by
  obtain ⟨R₁, hR₁, h1⟩ := hB.isEndOperator h hP hu hx hux hm
  have hR : 0 < max R₁ R' := lt_max_of_lt_left hR₁
  have h2 : IsEndOperator τ (fun k => (Φ k).toMetricEnd) (fun k => (Φ k).datum.hessian (hx k))
      (max R₁ R') slicePair slicePair
        (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)) :=
    fun J v hJ hv hs k hv' => (h1 J v hJ hv (fun y hy => (le_max_left R₁ R').trans_lt (hs hy)) k
      hv').mono fun p hp hr => hp ((le_max_left _ _).trans_lt hr)
  have h3 := h2.add_weightTerm hR (fun p => congrArg slicePair (pairSymbol_zero p)) hφ
    fun k p hp => hφa k p ((le_max_right _ _).trans_lt hp)
  choose c hc hD using ha
  obtain ⟨c', hc', hc0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hc k)).and
    self_mem_nhdsWithin).exists
  exact (S.isParallelSymbol_pairSymbol.isFredholm_of_isEndOperator isDiracSymbol_pairSymbol h
    (fun k => (Φ k).isSliceBundle_pairs) (fun k => (Φ k).isSliceBundle_targets)
      (((isLayered_fieldMulL hm τ).add hτ).add (T.isLayered_weightTerm hφ pairSymbol τ)) h3 hR
        (fun k => (hD k).mono (le_of_lt hc0) (hc' k).2.le) hc0).1

end Fredholm

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N] [T2Space N]
  [SigmaCompactSpace N] {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V}
  {F' : MetricBundle T' V} {γ : Fin n → V →L[ℝ] W}
  {j : OpenPartialHomeomorph N M} {χ : N → ℝ} {χ' : M → ℝ} {δ : ℝ} {φ : M → ℝ} {φ' : N → ℝ}
  {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {B' : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume}

omit [FiniteDimensional ℝ W] in
/-- Weights which agree on the common part commute with a cut-off there. -/
private theorem isCompactOperator_add_weightTerm (s : T'.IsSharedCutoff T j δ χ χ')
    (hj : F'.IsIdentification F j) (hφ : T.IsExponent φ) (hφ' : T'.IsExponent φ')
    (hφφ' : ∀ x ∈ j.source, ∀ i, frameDeriv T'.frame i φ' x = frameDeriv T.frame i φ (j x))
    (h : IsCompactOperator (F'.diracOperator γ B' ∘L s.cutJets hj -
      s.cutLp W ∘L F.diracOperator γ B)) :
    IsCompactOperator (F'.diracOperator γ (B' + T'.weightTerm γ hφ') ∘L s.cutJets hj -
      s.cutLp W ∘L F.diracOperator γ (B + T.weightTerm γ hφ)) := by
  have h1 := commuteCut_fieldMulL (hF := hj) (χ := χ) (χ' := χ') (hφ.memLp_symbolAt γ)
    (hφ'.memLp_symbolAt γ) (fun x hx => by simp only [symbolAt, hφφ' x hx]) s
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp (h.add h1)
  show F'.diracOperator γ B' (s.cutJets hj J) - s.cutLp W (F.diracOperator γ B J) +
    (T'.weightTerm γ hφ' (F'.jetValue (s.cutJets hj J)) -
      s.cutLp W (T.weightTerm γ hφ (F.jetValue J))) =
    F'.diracOperator γ (B' + T'.weightTerm γ hφ') (s.cutJets hj J) -
      s.cutLp W (F.diracOperator γ (B + T.weightTerm γ hφ) J)
  rw [F'.diracOperator_eq_add (B := B'), F.diracOperator_eq_add (B := B),
    F'.diracOperator_eq_add (B := B' + _), F.diracOperator_eq_add (B := B + _)]
  simp only [_root_.add_apply, map_add]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N] in
/-- Functions which agree up to a constant have the same derivatives. -/
private theorem frameDeriv_eq_of_eventually (hj : T'.IsIdentification T j)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ' : ContMDiff I' 𝓘(ℝ) ∞ φ') {x : N} (hx : x ∈ j.source) {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, φ (j y) = φ' y + c) (i : Fin n) :
    frameDeriv T'.frame i φ' x = frameDeriv T.frame i φ (j x) := by
  rw [← hj.frameDeriv_comp hx i (hφ.mdifferentiableAt (by simp))]
  have h1 := MetricBundle.deriv_add (F := MetricBundle.trivial T' ℝ) (i := i)
    (hφ'.mdifferentiableAt (x := x) (by simp)) (mdifferentiableAt_const (c := c))
  simp only [MetricBundle.deriv_trivial, frameDeriv_fun_const, add_zero] at h1
  rw [← h1, frameDeriv, frameDeriv, (show φ ∘ j =ᶠ[𝓝 x] fun y => φ' y + c from h).mfderiv_eq]
  rfl

/-- **A weight which is constant off a compact set** does not change the index. -/
private theorem isFredholm_add_weightTerm_iff [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτ' : ∀ R, IsCompact {x | τ x ≤ R}) (hφ : T.IsExponent φ) {R : ℝ}
    (h0 : ∀ x, R < τ x → ∀ i, frameDeriv T.frame i φ x = 0)
    (h : (F.diracOperator γ B).IsFredholm) :
    (F.diracOperator γ (B + T.weightTerm γ hφ)).IsFredholm ∧
      (F.diracOperator γ (B + T.weightTerm γ hφ)).toLinearMap.index =
        (F.diracOperator γ B).toLinearMap.index := by
  have h1 : IsCompactOperator (T.weightTerm γ hφ ∘L F.jetValue) := by
    refine F.isCompactOperator_comp_jetValue hτ hτ' fun ε hε => ⟨R, fun f hf => ?_⟩
    have h2 : T.weightTerm γ hφ f = 0 := Lp.ext (by
      filter_upwards [T.coeFn_weightTerm γ hφ f, Lp.coeFn_zero W 2 T.volume, hf] with x h1 h2 h3
      rw [h1, h2]
      rcases le_or_gt (τ x) R with hx | hx
      · simp [h3 hx]
      · simp [h0 x hx])
    rw [h2, norm_zero]
    positivity
  have h2 : F.diracOperator γ (B + T.weightTerm γ hφ) =
      F.diracOperator γ B + T.weightTerm γ hφ ∘L F.jetValue := by
    refine ContinuousLinearMap.ext fun J => ?_
    show F.diracOperator γ (B + T.weightTerm γ hφ) J =
      F.diracOperator γ B J + T.weightTerm γ hφ (F.jetValue J)
    rw [F.diracOperator_eq_add (B := B + _), F.diracOperator_eq_add (B := B), add_assoc]
    rfl
  rw [h2]
  exact FloerAnalysis.isFredholm_add_compact h h1

end Cut

/-- The derivatives of the time on a cylinder. -/
private theorem frameDeriv_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} (T : MetricFrame I N n) (a : ℝ) (p : ℝ × N)
    (i : Fin (n + 1)) : frameDeriv T.cylinder.frame i (fun q : ℝ × N => a * q.1) p =
      (Pi.single 0 a : Fin (n + 1) → ℝ) i := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (fun q : ℝ × N => a * q.1) p :=
    (contMDiffAt_const.mul contMDiffAt_fst).mdifferentiableAt (n := 1) one_ne_zero
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Pi.single_eq_same]
    exact (frameDeriv_cylinderFrame_zero h1).trans (by simp)
  · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    exact (frameDeriv_cylinderFrame_succ h1 i).trans (frameDeriv_fun_const T.frame i (a * p.1) p.2)

/-- The derivatives of a function which is a multiple of the time far out on an end. -/
private theorem frameDeriv_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} (e : T.End J) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {a c R : ℝ} (hR : 0 ≤ R)
    (h : ∀ p : ℝ × e.Slice, R < e.sign * p.1 → φ (e.map p) = a * p.1 + c) {p : ℝ × e.Slice}
    (hp : R < e.sign * p.1) (i : Fin (n + 1)) :
    frameDeriv T.frame i φ (e.map p) = (Pi.single 0 a : Fin (n + 1) → ℝ) i := by
  have h2 := frameDeriv_eq_of_eventually e.isIdentification hφ
    (φ' := fun q : ℝ × e.Slice => a * q.1) (contMDiff_const.mul contMDiff_fst)
    ((e.mem_source_map p).2 (hR.trans_lt hp)) (c := c) (by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        hp] with q hq using h q hq) i
  exact h2.symm.trans (frameDeriv_cylinder _ _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
  {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : S.Family Λ}
  {P' : S'.Family Λ'} {P'' : S''.Family Λ''} {l : Λ} {l' : Λ'} {l'' : Λ''}
  {u : M → PairSpace} {u' : L → PairSpace} {u'' : R → PairSpace} {R₀ δ : ℝ} {φ : M → ℝ} {φ' : L → ℝ}
  {φ'' : R → ℝ}

/-- The weight on the ends of a half. -/
private theorem frameDeriv_half (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s)
    (a : ℝ) (k : K ⊕ κ) {p : ℝ × (W'.toEnd k).datum.Slice} (hp : 3 < (W'.toEnd k).sign * p.1)
    (i : Fin 4) : frameDeriv T'.frame i (fun x => a * s x) ((W'.toEnd k).map p) =
      (Pi.single 0 (Sum.elim (fun k => a * ε k) 0 k) : Fin 4 → ℝ) i := by
  have hφ : ContMDiff I' 𝓘(ℝ) ∞ fun x => a * s x := contMDiff_const.mul hs.contMDiff
  rcases k with k | k
  · refine frameDeriv_end (W'.toEnd (.inl k)).toMetricEnd hφ (R := 3) (c := -(a * 3)) (by norm_num)
      (fun q hq => ?_) hp i
    have hq : 3 < ε k * q.1 := hq
    have h2 : s (W'.map (.inl k) q) = PropertyP.lateTime (ε k * q.1 - 1) :=
      hs.apply_map k q ((W'.mem_source_map (.inl k) q).2 (show 0 < ε k * q.1 by linarith))
    show a * s (W'.map (.inl k) q) = a * ε k * q.1 + _
    rw [h2, PropertyP.lateTime_of_ge (by linarith)]
    ring
  · refine frameDeriv_end (W'.toEnd (.inr k)).toMetricEnd hφ (R := 3) (c := -a) (by norm_num)
      (fun q hq => ?_) hp i
    exact (congrArg (a * ·) (W'.time_eq_neg_one hs k (p := q) (three_pos.trans hq))).trans
      ((mul_neg_one a).trans (by rw [Sum.elim_inr, Pi.zero_apply, zero_mul, zero_add]))

/-- The weight is constant on the outer ends. -/
private theorem frameDeriv_outer (hX : IsNeckOf X S W' W'') (hW : HasOuterEnds X W' W'' W)
    (hφ : T.IsExponent φ) (hφt : ∀ y, φ y = δ * X.time y) {y : M} (hy : 0 < W.time y) (i : Fin 4) :
    frameDeriv T.frame i φ y = 0 := by
  have e : IsEndSystem W.time fun k => (W.toEnd k).toMetricEnd := W.isEndSystem
  obtain ⟨k, p, hp, rfl⟩ := e.exists_map_eq hy
  have h1 : ∃ c, ∀ q : ℝ × (W.toEnd k).toMetricEnd.Slice, 0 < (W.toEnd k).toMetricEnd.sign * q.1 →
      φ ((W.toEnd k).toMetricEnd.map q) = 0 * q.1 + c := by
    rcases k with k | k
    · refine ⟨δ * (-1 - r), fun q hq => ?_⟩
      have h2 := W'.time_eq_neg_one hX.isEndTime_left k (p := q) hq
      have h3 := X.isNeckHalf_left.apply_eq _ (h2.trans_lt (by linarith [X.pos]))
      rw [zero_mul, zero_add, hφt]
      refine congrArg (δ * ·) ((congrArg X.time (hW.apply_left k q
        ((W.mem_source_map (.inl k) q).2 hq))).trans (h3.trans (congrArg (· - r) h2)))
    · refine ⟨δ * (1 + r), fun q hq => ?_⟩
      have h2 := W''.time_eq_neg_one hX.isEndTime_right k (p := q) hq
      have h3 := X.isNeckHalf_right.apply_eq _ (h2.trans_lt (by linarith [X.pos]))
      have h4 := congrArg X.time (hW.apply_right k q ((W.mem_source_map (.inr k) q).2 hq))
      rw [zero_mul, zero_add, hφt]
      refine congrArg (δ * ·) (h4.trans ?_)
      linarith
  obtain ⟨c, hc⟩ := h1
  exact (frameDeriv_end (W.toEnd k).toMetricEnd hφ.contMDiff le_rfl hc
    (((W.toEnd k).toMetricEnd.mem_source_map p).1 hp) i).trans (by simp)

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [T2Space L] [SigmaCompactSpace L]
  {B' : Lp PairSpace 2 T'.volume →L[ℝ] Lp PairSpace 2 T'.volume}

/-- The linearised equations with a weight. -/
private def weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} (S : SpincBundle T) {u : M → PairSpace}
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume) {φ : M → ℝ} (hφ : T.IsExponent φ) :
    S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume :=
  S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B + T.weightTerm pairSymbol hφ)

variable (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T'.volume)

/-- **The linearised equations** with weights on the left half and on the cylinders. -/
private theorem compact_cylinder (hX : IsNeckOf X S W' W'') (hP' : P'.IsAdapted W'.toEnd) (k : K)
    {x₀ : MonopoleFloer.Field (N k).Slice} (hu' : ∀ t, R₀ < ε k * t →
      (W'.toEnd (.inl k)).time u' t = 0 ∧ (W'.toEnd (.inl k)).slice u' t = x₀)
    (hB' : P'.IsTermDeriv l' u' B') {B₀ : Lp PairSpace 2 (N k).metric.cylinder.volume →L[ℝ]
      Lp PairSpace 2 (N k).metric.cylinder.volume}
    (hB₀ : ((N k).family ℝ).IsTermDeriv 0 ((N k).pathEquiv (0, fun _ => x₀)) B₀)
    (hm₀ : MemLp (fun p => (pairProduct ((N k).pathEquiv (0, fun _ => x₀)
      p)).toContinuousLinearMap) ∞ (N k).metric.cylinder.volume)
    (hφ' : T'.IsExponent φ') (hφt' : ∀ y, φ' y = δ * s y) {φ₀ : ℝ × (N k).Slice → ℝ}
    (hφ₀ : (N k).metric.cylinder.IsExponent φ₀) (hφt₀ : ∀ p, φ₀ p = δ * (ε k * p.1)) :
    IsCompactOperator (weighted S' hm' B' hφ' ∘L
        (hX.hasEnds.left.isSharedCutoff k X.pos).symm.cutJets
          (W'.isIdentification_farPart X.pos k).symm -
            (hX.hasEnds.left.isSharedCutoff k X.pos).symm.cutLp PairSpace ∘L
              weighted (N k).spinc hm₀ B₀ hφ₀) := by
  have e := hX.hasEnds.left
  refine isCompactOperator_add_weightTerm _ _ hφ₀ hφ' (fun x hx i => ?_)
    (hX.isCompactOperator_cylinder hP' k hu' hB' hB₀ hm' hm₀)
  refine frameDeriv_eq_of_eventually (e.isNeckHalf k).toIsIdentification.symm
    hφ₀.contMDiff hφ'.contMDiff hx (c := -(δ * r)) ?_ i
  filter_upwards [OpenPartialHomeomorph.open_source _ |>.mem_nhds hx] with y hy
  have h1 := (e.mem_target_iff k y).1 hy
  have h2 := e.time_apply k ((e.mem_source_iff k _).1 (OpenPartialHomeomorph.map_target _ hy))
  rw [OpenPartialHomeomorph.right_inv _ hy] at h2
  rw [hφt₀, hφt', e.eq_of_pos k y h1, h2]
  ring

omit hm' in
/-- **The linearised equations** with a weight on a half are Fredholm at some field. -/
private theorem exists_half [Finite K] [Finite κ]
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (hP' : P'.IsAdapted W'.toEnd)
    (l' : Λ') {x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice}
    (hx' : ∀ k, IsSmoothField (x' (.inl k)))
    (hy' : ∀ k, (W'.toEnd (.inr k)).datum.IsNondegenerate (x' (.inr k)))
    (hδ : ∀ k, ∃ c > 0, IsSliceOperator ((N k).hessian (hx' k) + (δ * ε k) • LinearMap.id)
      ((N k).hessian (hx' k) + (δ * ε k) • LinearMap.id) c)
    (hφ' : T'.IsExponent φ') (hφt' : ∀ y, φ' y = δ * s y) :
    ∃ (u' : L → PairSpace) (R₀ : ℝ) (B' : Lp PairSpace 2 T'.volume →L[ℝ] Lp PairSpace 2 T'.volume)
      (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T'.volume),
      (∀ k t, R₀ < (W'.toEnd k).sign * t →
        (W'.toEnd k).time u' t = 0 ∧ (W'.toEnd k).slice u' t = x' k) ∧
      P'.IsTermDeriv l' u' B' ∧ (weighted S' hm' B' hφ').IsFredholm := by
  have e : IsEndSystem W'.time fun k => (W'.toEnd k).toMetricEnd := W'.isEndSystem
  have hxs (k) : IsSmoothField (x' k) := by
    rcases k with k | k
    exacts [hx' k, (hy' k).1.smooth]
  obtain ⟨u, R₀, hu, hux⟩ := SpincBundle.exists_isSmooth_eq e hxs
  have hux' (k) : ∃ r, ∃ δ > 0, (W'.toEnd k).IsAsymptotic u (x' k) r δ :=
    ⟨R₀, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (hux k) 1⟩
  obtain ⟨B, hB, hBτ⟩ := SpincBundle.Family.exists_isTermDeriv e hP' l' hu hxs hux'
  have hm := SpincBundle.memLp_pairProduct
    ⟨hu, SpincBundle.exists_norm_le_of_isAsymptotic e hu hxs hux'⟩
  obtain rfl : φ' = fun y => δ * s y := funext hφt'
  refine ⟨u, R₀, B, hm, hux, hB, isFredholm_add_weightTerm e hP' hu hxs hux hB hBτ hm hφ'
    (R' := 3) (a := Sum.elim (fun k => δ * ε k) 0) (fun k p hp i => frameDeriv_half hs δ k hp i) ?_⟩
  rintro (k | k)
  · exact hδ k
  · obtain ⟨c, hc, h1⟩ := SliceDatum.exists_isSliceOperator_hessian (hy' k).1 (hy' k).2
    exact ⟨c, hc, by simpa only [Sum.elim_inr, Pi.zero_apply, zero_smul, add_zero] using h1⟩

/-- **The linearised equations** with a weight on a cylinder are Fredholm at a constant path. -/
private theorem exists_cylinder (D : SliceDatum) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {a : ℝ} (ha : ∃ c > 0, IsSliceOperator (D.hessian hx + a • LinearMap.id)
      (D.hessian hx + a • LinearMap.id) c) {φ₀ : ℝ × D.Slice → ℝ}
    (hφ₀ : D.metric.cylinder.IsExponent φ₀) (hφt₀ : ∀ p, φ₀ p = a * p.1) :
    ∃ (B₀ : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume)
      (hm₀ : MemLp (fun p => (pairProduct (D.pathEquiv (0, fun _ => x)
        p)).toContinuousLinearMap) ∞ D.metric.cylinder.volume),
      (D.family ℝ).IsTermDeriv 0 (D.pathEquiv (0, fun _ => x)) B₀ ∧
        (weighted D.spinc hm₀ B₀ hφ₀).IsFredholm := by
  obtain ⟨⟨B, hB, hBτ⟩, hm⟩ := D.exists_isTermDeriv_const hx
  have e : IsEndSystem D.cylinder.time fun k => (D.cylinder.toEnd k).toMetricEnd :=
    D.cylinder.isEndSystem
  let x' : ∀ k, MonopoleFloer.Field (D.cylinder.toEnd k).datum.Slice
    | .inl _ => x
    | .inr _ => x
  have hx' : ∀ k, IsSmoothField (x' k) := by rintro (k | k) <;> exact hx
  refine ⟨B, hm, hB, isFredholm_add_weightTerm e (D.isAdapted_family ℝ)
    (D.isSmooth_pathEquiv_const hx) hx' (R := 0) (fun k t ht => ?_) hB hBτ hm hφ₀ (R' := 0)
      (a := fun _ => a) (fun k p hp i => ?_) ?_⟩
  · rcases k with k | k
    · exact (D.cylinder.toEnd (.inl k)).time_slice_eq (c := 0) (z := fun _ => x) fun y => rfl
    · exact (D.cylinder.toEnd (.inr k)).time_slice_eq (c := 0) (z := fun _ => x) fun y => rfl
  · obtain rfl : φ₀ = fun p => a * p.1 := funext hφt₀
    exact frameDeriv_cylinder _ _ _ _
  · rintro (k | k) <;> exact ha

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
  (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)

/-- **The linearised equations** with weights on a manifold with a neck and on its left half. -/
private theorem compact_left [Finite K] (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W) (hP : P.IsAdapted W.toEnd) (hP' : P'.IsAdapted W'.toEnd)
    {x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice}
    (hu : ∀ k t, R₀ < ε₁ k * t → (W.toEnd (.inl k)).time u t = 0 ∧
      (W.toEnd (.inl k)).slice u t = x' (.inr k))
    (hu' : ∀ k t, R₀ < (W'.toEnd k).sign * t → (W'.toEnd k).time u' t = 0 ∧
      (W'.toEnd k).slice u' t = x' k)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B')
    (hl : S'.pairs.IsIdentification S.pairs X.left)
    (hφ : T.IsExponent φ) (hφt : ∀ y, φ y = δ * X.time y)
    (hφ' : T'.IsExponent φ') (hφt' : ∀ y, φ' y = δ * s y) :
    IsCompactOperator (weighted S' hm' B' hφ' ∘L
        X.isSharedCutoff.cutJets hl - X.isSharedCutoff.cutLp PairSpace ∘L
          weighted S hm B hφ) := by
  refine isCompactOperator_add_weightTerm _ hl hφ hφ' (fun x hx i => ?_)
    (IsNeckOf.isCompactOperator_left hm hm' hX hW hP hP' hu hu' hB hB' hl)
  refine frameDeriv_eq_of_eventually X.isNeckHalf_left.toIsIdentification hφ.contMDiff
    hφ'.contMDiff hx (c := -(δ * r)) ?_ i
  filter_upwards [X.left.open_source.mem_nhds hx] with y hy
  rw [X.isNeckHalf_left.source_eq] at hy
  rw [hφt, hφt', X.isNeckHalf_left.apply_eq y hy]
  ring

variable [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [T2Space R] [SigmaCompactSpace R]
  {B'' : Lp PairSpace 2 T''.volume →L[ℝ] Lp PairSpace 2 T''.volume}
  (hm'' : MemLp (fun y => (pairProduct (u'' y)).toContinuousLinearMap) ∞ T''.volume)

/-- **The indices of the linearised equations** with weights on the necks add up. -/
private theorem index_add_sum_eq [Fintype K] (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W)
    (hP : P.IsAdapted W.toEnd) (hP' : P'.IsAdapted W'.toEnd) (hP'' : P''.IsAdapted W''.toEnd)
    {x₀ : ∀ k, MonopoleFloer.Field (W.toEnd k).datum.Slice}
    {x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice}
    {x'' : ∀ k, MonopoleFloer.Field (W''.toEnd k).datum.Slice}
    {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hxx' : ∀ k, x' (.inl k) = x k) (hxx'' : ∀ k, x'' (.inl k) = x k)
    (hx' : ∀ k, x₀ (.inl k) = x' (.inr k)) (hx'' : ∀ k, x₀ (.inr k) = x'' (.inr k))
    (hu : ∀ k t, R₀ < (W.toEnd k).sign * t →
      (W.toEnd k).time u t = 0 ∧ (W.toEnd k).slice u t = x₀ k)
    (hu' : ∀ k t, R₀ < (W'.toEnd k).sign * t →
      (W'.toEnd k).time u' t = 0 ∧ (W'.toEnd k).slice u' t = x' k)
    (hu'' : ∀ k t, R₀ < (W''.toEnd k).sign * t →
      (W''.toEnd k).time u'' t = 0 ∧ (W''.toEnd k).slice u'' t = x'' k)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B') (hB'' : P''.IsTermDeriv l'' u'' B'')
    {B₀ : ∀ k, Lp PairSpace 2 (N k).metric.cylinder.volume →L[ℝ]
      Lp PairSpace 2 (N k).metric.cylinder.volume}
    (hB₀ : ∀ k, ((N k).family ℝ).IsTermDeriv 0 ((N k).pathEquiv (0, fun _ => x k)) (B₀ k))
    (hm₀ : ∀ k, MemLp (fun p => (pairProduct ((N k).pathEquiv (0, fun _ => x k)
      p)).toContinuousLinearMap) ∞ (N k).metric.cylinder.volume)
    (hφ : T.IsExponent φ) (hφt : ∀ y, φ y = δ * X.time y)
    (hφ' : T'.IsExponent φ') (hφt' : ∀ y, φ' y = δ * s y)
    (hφ'' : T''.IsExponent φ'') (hφt'' : ∀ y, φ'' y = -δ * s' y)
    {φ₀ : ∀ k, ℝ × (N k).Slice → ℝ} (hφ₀ : ∀ k, (N k).metric.cylinder.IsExponent (φ₀ k))
    (hφt₀ : ∀ k p, φ₀ k p = δ * (ε k * p.1))
    (hD : (weighted S hm B hφ).IsFredholm)
    (hD' : (weighted S' hm' B' hφ').IsFredholm)
    (hD'' : (weighted S'' hm'' B'' hφ'').IsFredholm)
    (hD₀ : ∀ k, (weighted (N k).spinc (hm₀ k) (B₀ k) (hφ₀ k)).IsFredholm) :
    (weighted S hm B hφ).toLinearMap.index +
      ∑ k, (weighted (N k).spinc (hm₀ k) (B₀ k) (hφ₀ k)).toLinearMap.index =
      (weighted S' hm' B' hφ').toLinearMap.index +
        (weighted S'' hm'' B'' hφ'').toLinearMap.index := by
  have hl := SpincBundle.isIdentification_pairs hX.isIdentification_plus_left
  have hr := SpincBundle.isIdentification_pairs hX.isIdentification_plus_right
  obtain ⟨R₁, hR₁⟩ := id hP
  have h1 := compact_left hm' hm hX hW hP hP' (fun k t ht => hx' k ▸ hu (.inl k) t ht) hu' hB hB'
    hl hφ hφt hφ' hφt'
  have h2 := compact_left hm'' hm hX.swap hW.swap (P := P)
    ⟨R₁, fun
      | .inl k => hR₁ (.inr k)
      | .inr k => hR₁ (.inl k)⟩ hP'' (fun k t ht => hx'' k ▸ hu (.inr k) t ht) hu'' hB hB'' hr
    hφ (fun y => (hφt y).trans (neg_mul_neg δ _).symm) hφ'' hφt''
  have h3 := fun k => compact_cylinder hm' hX hP' k (fun t ht => hxx' k ▸ hu' (.inl k) t ht)
    hB' (hB₀ k) (hm₀ k) hφ' hφt' (hφ₀ k) (hφt₀ k)
  have h4 := fun k => compact_cylinder hm'' hX.swap hP'' k
    (fun t ht => hxx'' k ▸ hu'' (.inl k) t ht) hB'' (hB₀ k) (hm₀ k) hφ'' hφt'' (hφ₀ k)
    fun p => (hφt₀ k p).trans (by rw [hX.sign_eq]; ring)
  exact hX.hasEnds.index_add_sum_index hl hr (fun k => W'.isIdentification_farPart X.pos k)
    (fun k => W''.isIdentification_farPart X.pos k) hD hD' hD'' hD₀ h1 h2 h3 h4

/-- **The dimension on a manifold with a neck** and the indices on its halves. -/
private theorem hasDimension_of_isFredholm [Fintype K] [Finite κ] [Finite κ'] {Ψ : Type*}
    [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
    (hX : IsNeckOf X S W' W'') (hW : HasOuterEnds X W' W'' W)
    (hP : P.IsAdapted W.toEnd) (hP' : P'.IsAdapted W'.toEnd) (hP'' : P''.IsAdapted W''.toEnd)
    {x₀ : ∀ k, MonopoleFloer.Field (W.toEnd k).datum.Slice}
    (hx₀ : ∀ k, (W.toEnd k).datum.IsNondegenerate (x₀ k))
    {x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice}
    {x'' : ∀ k, MonopoleFloer.Field (W''.toEnd k).datum.Slice}
    {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hxx' : ∀ k, x' (.inl k) = x k) (hxx'' : ∀ k, x'' (.inl k) = x k)
    (hx' : ∀ k, x₀ (.inl k) = x' (.inr k)) (hx'' : ∀ k, x₀ (.inr k) = x'' (.inr k))
    (hu' : ∀ k t, R₀ < (W'.toEnd k).sign * t →
      (W'.toEnd k).time u' t = 0 ∧ (W'.toEnd k).slice u' t = x' k)
    (hu'' : ∀ k t, R₀ < (W''.toEnd k).sign * t →
      (W''.toEnd k).time u'' t = 0 ∧ (W''.toEnd k).slice u'' t = x'' k)
    (hB' : P'.IsTermDeriv l' u' B') (hB'' : P''.IsTermDeriv l'' u'' B'')
    {B₀ : ∀ k, Lp PairSpace 2 (N k).metric.cylinder.volume →L[ℝ]
      Lp PairSpace 2 (N k).metric.cylinder.volume}
    (hB₀ : ∀ k, ((N k).family ℝ).IsTermDeriv 0 ((N k).pathEquiv (0, fun _ => x k)) (B₀ k))
    (hm₀ : ∀ k, MemLp (fun p => (pairProduct ((N k).pathEquiv (0, fun _ => x k)
      p)).toContinuousLinearMap) ∞ (N k).metric.cylinder.volume)
    (hφ' : T'.IsExponent φ') (hφt' : ∀ y, φ' y = δ * s y)
    (hφ'' : T''.IsExponent φ'') (hφt'' : ∀ y, φ'' y = -δ * s' y)
    {φ₀ : ∀ k, ℝ × (N k).Slice → ℝ} (hφ₀ : ∀ k, (N k).metric.cylinder.IsExponent (φ₀ k))
    (hφt₀ : ∀ k p, φ₀ k p = δ * (ε k * p.1))
    (hD' : (weighted S' hm' B' hφ').IsFredholm) (hD'' : (weighted S'' hm'' B'' hφ'').IsFredholm)
    (hD₀ : ∀ k, (weighted (N k).spinc (hm₀ k) (B₀ k) (hφ₀ k)).IsFredholm)
    (hl : ∀ y, ((P.metric l).toFun y).PosDef) {C : Λ → (M → PairSpace) → Ψ}
    (hC : S.theory.IsCondition C) {v : M → PairSpace} (hv : SpincBundle.IsAsymptotic W.toEnd v x₀) :
    (P.problem C).HasDimension (l, v) ((weighted S' hm' B' hφ').toLinearMap.index +
      (weighted S'' hm'' B'' hφ'').toLinearMap.index -
        ∑ k, (weighted (N k).spinc (hm₀ k) (B₀ k) (hφ₀ k)).toLinearMap.index +
          finrank ℝ Λ - finrank ℝ Ψ) := by
  have e : IsEndSystem W.time fun k => (W.toEnd k).toMetricEnd := W.isEndSystem
  obtain ⟨u, R₁, B, hm, hu, hux, hB, hF⟩ := hP.exists_isFredholm e l hx₀
  obtain ⟨d, hd⟩ := SpincBundle.Family.exists_hasDimension e (fun k => (hx₀ k).1)
    (fun k => (hx₀ k).2) hP hl hC hv.1 hv.2
  have h1 := hP.eq_of_hasDimension hm e hl hx₀ hv hu (hux R₁ le_rfl) hB hF hd
  have hφ := X.isNeckTime.isExponent.const_mul δ
  have h2 := isFredholm_add_weightTerm_iff e.contMDiff e.isCompact_le hφ
    (fun y hy i => frameDeriv_outer hX hW hφ (fun _ => rfl) hy i) hF
  have h3 := index_add_sum_eq (R₀ := max R₀ R₁) hm' hm hm'' hX hW hP hP' hP'' hxx' hxx'' hx' hx''
    (hux _ (le_max_right _ _)) (fun k t ht => hu' k t ((le_max_left _ _).trans_lt ht))
    (fun k t ht => hu'' k t ((le_max_left _ _).trans_lt ht)) hB hB' hB'' hB₀ hm₀ hφ (fun _ => rfl)
    hφ' hφt' hφ'' hφt'' hφ₀ hφt₀ h2.1 hD' hD'' hD₀
  have h4 : d = (weighted S' hm' B' hφ').toLinearMap.index +
      (weighted S'' hm'' B'' hφ'').toLinearMap.index -
        ∑ k, (weighted (N k).spinc (hm₀ k) (B₀ k) (hφ₀ k)).toLinearMap.index +
          finrank ℝ Λ - finrank ℝ Ψ := by
    have h5 := h2.2
    have h6 : (weighted S hm B hφ).toLinearMap.index = _ := h5
    linarith
  exact h4 ▸ hd

/-- **The dimension does not depend on the length of the neck.** -/
theorem exists_forall_hasDimension [Finite K] [Finite κ] [Finite κ'] {Ψ : Type*}
    [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
    {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    [∀ i, BoundarylessManifold I (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
    {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) {P : ∀ i, (S i).Family Λ}
    (hP : ∀ i, (P i).IsAdapted (W i).toEnd) (hP' : P'.IsAdapted W'.toEnd)
    (hP'' : P''.IsAdapted W''.toEnd) (hl : ∀ i l y, (((P i).metric l).toFun y).PosDef)
    {C : ∀ i, Λ → (M i → PairSpace) → Ψ} (hC : ∀ i, (S i).theory.IsCondition (C i))
    {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice} {z : ∀ k, MonopoleFloer.Field (N₂ k).Slice}
    (hy : ∀ k, (N₁ k).IsNondegenerate (y k)) (hz : ∀ k, (N₂ k).IsNondegenerate (z k)) :
    ∃ d : ℤ, ∀ i l v, SpincBundle.IsAsymptotic (W i).toEnd v (fun | .inl k => y k | .inr k => z k) →
      ((P i).problem (C i)).HasDimension (l, v) d := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => (hι.false i).elim⟩
  have := Fintype.ofFinite K
  have h0 (k : K) : IsSmoothField (0 : MonopoleFloer.Field (N k).Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  choose m hm hgap using fun k => (N k).exists_isSliceOperator_hessian_add (h0 k)
  obtain ⟨δ, hδm, hδ⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hm k)).and
    self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hε (k : K) : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
  have hg (k : K) := hgap k (δ * ε k) (mul_ne_zero hδ.ne' fun h => by simpa [h] using hε k) (by
    have h1 : |ε k| = 1 := (mul_self_inj (abs_nonneg _) zero_le_one).1
      ((abs_mul_abs_self _).trans ((hε k).trans (mul_one 1).symm))
    rw [abs_mul, h1, mul_one, abs_of_pos hδ]
    exact (hδm k).2)
  have hg' (k : K) : ∃ c > 0, IsSliceOperator ((N k).hessian (h0 k) + (-δ * ε' k) • LinearMap.id)
      ((N k).hessian (h0 k) + (-δ * ε' k) • LinearMap.id) c := by
    rw [(hX i₀).sign_eq, neg_mul_neg]
    exact hg k
  have hφ' := (hX i₀).isEndTime_left.toIsNeckTime.isExponent.const_mul δ
  have hφ'' := (hX i₀).isEndTime_right.toIsNeckTime.isExponent.const_mul (-δ)
  have hφ₀ (k : K) := ((N k).metric.isNeckTime_cylinder (hε k)).isExponent.const_mul δ
  obtain ⟨u', R₁, B', hm', hu', hB', hD'⟩ := exists_half (hX i₀).isEndTime_left hP' 0
    (x' := fun | .inl k => (0 : MonopoleFloer.Field (N k).Slice) | .inr k => y k) h0 hy hg hφ'
    fun _ => rfl
  obtain ⟨u'', R₂, B'', hm'', hu'', hB'', hD''⟩ := exists_half (hX i₀).isEndTime_right hP'' 0
    (x' := fun | .inl k => (0 : MonopoleFloer.Field (N k).Slice) | .inr k => z k) h0 hz hg' hφ''
    fun _ => rfl
  choose B₀ hm₀ hB₀ hD₀ using fun k => exists_cylinder (N k) (h0 k) (hg k) (hφ₀ k)
    fun p => (mul_assoc _ _ _).symm
  refine ⟨_, fun i l v hv => hasDimension_of_isFredholm (R₀ := max R₁ R₂) hm' hm'' (hX i) (hW i)
    (hP i) hP' hP'' (x₀ := fun | .inl k => y k | .inr k => z k) ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun k t ht => hu' k t ((le_max_left _ _).trans_lt ht))
    (fun k t ht => hu'' k t ((le_max_right _ _).trans_lt ht)) hB' hB'' hB₀ hm₀ hφ' (fun _ => rfl)
    hφ'' (fun _ => rfl) hφ₀ (fun _ _ => rfl) hD' hD'' hD₀ (hl i l) (hC i) hv⟩
  rintro (k | k)
  exacts [hy k, hz k]

end FurtherProofs.MonopoleKnot
