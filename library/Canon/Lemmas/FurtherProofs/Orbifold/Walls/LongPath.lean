/-
Paths of equations from a metric to data with a long neck between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.MetricPath
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearData
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Blended
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Faces
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.HalfData

/-!
# Paths from a metric to data with a long neck

A metric on a part between walls is joined to data with a neck, which becomes longer and longer.  If
the perturbations on both halves are small, all data on the path are near the metric: solutions have
nearly no negative charge on the neck, and elsewhere the metrics have bounded distortion.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.mem_nearData_of_eq_zero`: metrics without a term.
* `FurtherProofs.Orbifold.WallPart.Neck.exists_longPath`: **the path**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceMap)
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.Orbifold

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Where the connection solves the equation without a term its charge is not negative. -/
theorem QuaternionBundle.chargeDensity_nonneg {G : T.Stretch} {A : M → FormSpace} {x : M}
    (hA : F.IsConnection A)
    (h : ∀ i, (F.stretch G).selfDualCurvature (G.components A) i x = 0) :
    0 ≤ F.chargeDensity A x := by
  have h1 := F.energyDensity_le_distortion_mul G (hA.1.isSmoothAt x)
  have h2 : 0 ≤ G.distortion x := mul_nonneg (sq_nonneg _) (G.det_pos x).le
  have h3 := F.abs_chargeDensity_le A x
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, zero_add] at h1
  by_contra! hc
  have h4 : G.distortion x * (2 * F.chargeDensity A x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
  rw [abs_of_neg hc] at h3
  linarith

/-- **Metrics without a term** which are near `G₀`. -/
theorem QuaternionBundle.mem_nearData_of_eq_zero {G₀ G : T.Stretch} {K L B : Set M} {b δ : ℝ}
    (hδ : 0 ≤ δ) (hG : ∀ x ∉ K, G.toFun x = G₀.toFun x) (hB : B ⊆ K ∩ L) (hB' : MeasurableSet B)
    (hb : ∀ x ∈ K \ B, G.distortion x ≤ b) {τ : (M → FormSpace) → M → FormSpace}
    (hτ : ∀ A, F.IsConnection A → τ A = 0) : (G, τ) ∈ F.nearData G₀ K L b δ := by
  refine ⟨fun x hx => ⟨hG x hx, fun A hA => congrFun (hτ A hA) x⟩, B, hB, hB', hb,
    fun A hA h => ⟨?_, ?_⟩⟩
  · refine (neg_nonpos.2 hδ).trans (setIntegral_nonneg hB' fun x _ => ?_)
    refine chargeDensity_nonneg (G := G) hA fun i => ?_
    have h1 := h x i
    rwa [show τ A x i.succ = 0 by rw [hτ A hA]; rfl, add_zero] at h1
  · refine le_of_eq_of_le ?_ hδ
    simp [hτ A hA]

end Near

namespace WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {κ κ₁ κ₂ κ' κ'' : Type} [Finite κ] [Finite κ₁] [Finite κ₂]
  {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)}
  {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ}
  {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂}
  {K : SliceDatum (𝓡 3)} {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)}
  {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ}
  {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} {G₀ G₁ G : X.frame.Stretch} {C D B : Set X.part}
  {b δ η : ℝ} {τ : (X.part → FormSpace) → X.part → FormSpace}

omit [T2Space M] [Finite κ] in
/-- A metric without a term which is near `G₀`. -/
private theorem mem_of_metric (hX : ∀ A, X.bundle.IsConnection A → ∀ x, X.late.toFun A x = 0)
    (hQ : ((1 : X.frame.Stretch), X.late.toFun) ∈ X.ends.continuationData 1) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q < 1) (hG : ∀ x, q < X.ends.time x → G.toFun x = 1) (hδ : 0 ≤ δ)
    (hGD : ∀ x ∉ D, G.toFun x = G₀.toFun x) {L : Set X.part} (hB : B ⊆ D ∩ L)
    (hB' : MeasurableSet B) (hb : ∀ x ∈ D \ B, G.distortion x ≤ b) :
    (G, X.late.toFun) ∈ X.ends.continuationData 1 ∩ X.bundle.nearData G₀ D L b δ :=
  ⟨⟨⟨q, hq, hq', hG⟩, hQ.2⟩,
    QuaternionBundle.mem_nearData_of_eq_zero hδ hGD hB hB' hb fun A hA => funext (hX A hA)⟩

omit [T2Space M] [Finite κ] [Finite κ₁] [Finite κ₂] in
/-- The times of the ends before the neck. -/
private theorem Neck.mem_core_or_time_eq_left (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) {x : Y.part}
    (hx : 0 < n.leftEnds.time x) : (x : M) ∈ u.core ∨
      x ∉ (n.leftEnds.endAt (.inl ())).map.target ∧
        X.ends.time (n.neck.left x) = n.leftEnds.time x := by
  have h1 (k) (x : Y.part) (hx : x ∈ (n.leftEnds.endAt k).map.target) :
      (x : M) ∈ (w₁ (i₁ k)).core :=
    n.isReindexed_leftEnds.elim (motive := fun {N' ε'} (W : Y.bundle.Ends N' ε') =>
      ∀ k (x : Y.part), x ∈ (W.endAt k).map.target → (x : M) ∈ (w₁ (i₁ k)).core)
        (fun k x hx => Y.isPiece.mem_core (i₁ k) n.neck.pos.le hx) k x hx
  obtain ⟨k, p, hp, rfl⟩ := n.leftEnds.isEndSystem.exists_map_eq hx
  have hp' := ((n.leftEnds.endAt k).mem_source_map p).1 hp
  rcases k with k | k
  · exact .inl ((Wall.eq_of_heq (n.isReindexed_leftEnds.slice_eq (.inl ())).symm
      n.heq_left).2.subset (h1 _ _ ((n.leftEnds.endAt (.inl k)).map.map_source hp)))
  · refine .inr ⟨fun h => disjoint_left.1 (n.leftEnds.isEndSystem.disjoint (i := .inl ())
      (j := .inr k) (by simp)) h ((n.leftEnds.endAt (.inr k)).map.map_source hp), ?_⟩
    have h2 := congrFun n.isReindexed_outerEnds.time_eq ((n.outerEnds.endAt (.inl k)).map p)
    rw [n.outerEnds.time_map (.inl k) hp', n.hasOuterEnds.apply_left k p hp'] at h2
    exact ((sub_zero _).symm.trans h2.symm).trans (n.leftEnds.time_map (.inr k) hp').symm

omit [T2Space M] [Finite κ] [Finite κ₁] [Finite κ₂] in
/-- The times of the ends after the neck. -/
private theorem Neck.mem_core_or_time_eq_right (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) {x : Z.part}
    (hx : 0 < n.rightEnds.time x) : (x : M) ∈ u.core ∨
      x ∉ (n.rightEnds.endAt (.inl ())).map.target ∧
        X.ends.time (n.neck.right x) = n.rightEnds.time x := by
  have h1 (k) (x : Z.part) (hx : x ∈ (n.rightEnds.endAt k).map.target) :
      (x : M) ∈ (w₂ (i₂ k)).core :=
    n.isReindexed_rightEnds.elim (motive := fun {N' ε'} (W : Z.bundle.Ends N' ε') =>
      ∀ k (x : Z.part), x ∈ (W.endAt k).map.target → (x : M) ∈ (w₂ (i₂ k)).core)
        (fun k x hx => Z.isPiece.mem_core (i₂ k) n.neck.pos.le hx) k x hx
  obtain ⟨k, p, hp, rfl⟩ := n.rightEnds.isEndSystem.exists_map_eq hx
  have hp' := ((n.rightEnds.endAt k).mem_source_map p).1 hp
  rcases k with k | k
  · exact .inl ((Wall.eq_of_heq (n.isReindexed_rightEnds.slice_eq (.inl ())).symm
      n.heq_right).2.subset (h1 _ _ ((n.rightEnds.endAt (.inl k)).map.map_source hp)))
  · refine .inr ⟨fun h => disjoint_left.1 (n.rightEnds.isEndSystem.disjoint (i := .inl ())
      (j := .inr k) (by simp)) h ((n.rightEnds.endAt (.inr k)).map.map_source hp), ?_⟩
    have h2 := congrFun n.isReindexed_outerEnds.time_eq ((n.outerEnds.endAt (.inr k)).map p)
    rw [n.outerEnds.time_map (.inr k) hp', n.hasOuterEnds.apply_right k p hp'] at h2
    exact ((sub_zero _).symm.trans h2.symm).trans (n.rightEnds.time_map (.inr k) hp').symm

/-- **A path from a metric to data with a long neck.**  On the ends the metric is constant from the
time `q` on. -/
theorem Neck.exists_longPath (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (S : Slab r)
    (hr : 6 ≤ r) (hS : 4 ≤ S.lower) (hS' : S.upper + 4 ≤ 2 * r) (hK : K.IsMorse)
    (hM : ∀ k, (N k).IsMorse) (hM₁ : ∀ k, (N₁ k).IsMorse) (hM₂ : ∀ k, (N₂ k).IsMorse)
    (h𝓣₁ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₁ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣₂ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₂ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hN : ∀ k, (N k).term = 0)
    -- the metric
    (hG₀ : ∀ x, IsStraight (G₀.toFun x)) (hC : IsCompact C) (hG₀C : ∀ x ∉ C, G₀.toFun x = 1)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hG₀q : ∀ x, q < X.ends.time x → G₀.toFun x = 1)
    -- the set where it is changed
    (hD : IsCompact D) (hDu : {x : X.part | (x : M) ∈ u.core ∨
      (∃ k, (x : M) ∈ (w k).core) ∧ X.ends.time x ≤ 1} ⊆ interior D)
    (hDt : ∀ x, X.ends.time x ∈ Icc (1 : ℝ) 4 → x ∈ D)
    (hb : ∀ x ∈ D, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G' : X.frame.Stretch,
      G'.toFun x = (1 - a) • 1 + a • G₀.toFun x ∨ G'.toFun x = (1 - a) • 1 + a • n.metric.toFun x →
        G'.distortion x ≤ b)
    -- the terms are small
    (hη : 0 < η) (hηδ : 12 * η ≤ δ)
    (hηD : (2 * η) ^ 2 * (X.frame.stretch n.metric).volume.real D ≤ δ) (hKη : K.term.bound ≤ η)
    (hYη : ∀ A, Y.bundle.IsConnection A → ∀ x, ‖Y.late.toFun A x‖ ≤ η)
    (hZη : ∀ A, Z.bundle.IsConnection A → ∀ x, ‖Z.late.toFun A x‖ ≤ η) :
    ∃ (V : Family Y.bundle Unit) (R : Family Z.bundle Unit) (P : Family X.bundle ℝ),
      Y.IsComplete V 4 ∧ Z.IsComplete R 4 ∧
      P.IsIn X.ends X.late
        (X.ends.continuationData 1 ∩ X.bundle.nearData G₀ D {x | |n.neck.time x| < r} b δ) ∧
      (∀ t ≤ 0, P.metric t = G₀ ∧ P.term t = X.late.toFun) ∧
      ∃ a s, ∀ t ≥ a, n.neck.IsJoinedTimes (n.neck.longer S (t - s))
        (P.inFrames X.ends n.metric_eq_one) t V () R () := by
  have _ (k) := (hM k).connectedSpace
  have _ := hK.connectedSpace
  have : Finite (κ' ⊕ κ'') := .of_equiv _ i.symm
  have : Finite κ' := .sum_left κ''
  have : Finite κ'' := .sum_right κ'
  have hX (A) (hA : X.bundle.IsConnection A) (x) : X.late.toFun A x = 0 :=
    norm_le_zero_iff.1 (X.norm_late_le le_rfl (fun k B _ y => by
      rw [hN k]
      exact norm_zero.le) A hA x)
  have hM₀ (U : Set X.part) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < X.ends.time y :=
    X.exists_time_pos U (isClopenOnStrata hU) hne
  have hdata : X.data ⊆ X.ends.continuationData 1 :=
    (QuaternionBundle.Ends.isContinuationClass_wallData one_pos hM₀).subset
  -- the metric is changed to the given one near the neck and near the walls
  have hA : IsClosed {x : X.part | (x : M) ∈ u.core ∨
      (∃ k, (x : M) ∈ (w k).core) ∧ X.ends.time x ≤ 1} := by
    have h1 : IsClosed (⋃ k, {x : X.part | (x : M) ∈ (w k).core}) := isClosed_iUnion_of_finite
      fun k => (w k).isCompact_core.isClosed.preimage continuous_subtype_val
    refine (u.isCompact_core.isClosed.preimage continuous_subtype_val).union (.inter ?_
      (isClosed_le X.ends.isEndSystem.contMDiff.continuous continuous_const))
    exact (congrArg IsClosed (Set.ext fun x => mem_iUnion)).mp h1
  obtain ⟨f, hf, hf1, hf0, hf01⟩ := exists_isSmoothFunction_one_nhds (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    hA hDu
  obtain ⟨G₁, hG₁⟩ := MetricFrame.Stretch.exists_blended (G := G₀) (φ := fun x => 1 - f x)
    ((contMDiff_const (c := (1 : ℝ))).sub hf) fun x =>
      hG₀ x _ ⟨sub_nonneg.2 (hf01 x).2, sub_le_self _ (hf01 x).1⟩
  have g1 (x) : G₁.toFun x = f x • 1 + (1 - f x) • G₀.toFun x := by rw [hG₁, sub_sub_cancel]
  have gA {x : X.part} (hx : (x : M) ∈ u.core ∨
      (∃ k, (x : M) ∈ (w k).core) ∧ X.ends.time x ≤ 1) : G₁.toFun x = 1 := by
    rw [g1, hf1.self_of_nhdsSet x hx, one_smul, sub_self, zero_smul, add_zero]
  have gu {x : X.part} (hx : (x : M) ∈ u.core) : G₁.toFun x = 1 := gA (.inl hx)
  have gD {x} (hx : x ∉ D) : G₁.toFun x = G₀.toFun x := by
    rw [g1, hf0 x hx, zero_smul, sub_zero, one_smul, zero_add]
  have g0 {x} (hx : G₀.toFun x = 1) : G₁.toFun x = 1 := by
    rw [g1, hx, ← add_smul, add_sub_cancel, one_smul]
  have gs (x) : IsStraight (G₁.toFun x) := by
    rw [hG₁]
    exact (hG₀ x).shrink ⟨sub_nonneg.2 (hf01 x).2, sub_le_self _ (hf01 x).1⟩
  have gw (x : X.part) (hx : (x : M) ∈ u.core ∨ ∃ k, (x : M) ∈ (w k).core) : G₁.toFun x = 1 :=
    hx.elim gu fun h => (le_or_gt (X.ends.time x) 1).elim (fun h' => gA (.inr ⟨h, h'⟩))
      fun h' => g0 (hG₀q x (hq'.trans h'))
  -- the halves
  obtain ⟨V, hV, hVl, hVG, hVη⟩ := n.exists_isComplete_left gs hC (fun x hx => g0 (hG₀C x hx)) gw
    hη hM₁ h𝓣₁
  obtain ⟨R, hR, hRl, hRG, hRη⟩ := n.exists_isComplete_right gs hC (fun x hx => g0 (hG₀C x hx)) gw
    hη hM₂ h𝓣₂
  have : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  obtain ⟨P₂, hP₂, -, t₀, h₂⟩ := n.exists_isJoinedAlong S hK four_pos (by linarith) hS hS'
    (fun k A hA t y ht => X.isSliceTermAfter k A hA t y (by linarith)) hV.isIn hV.isCylindricalAfter
      hR.isIn hR.isCylindricalAfter (ContinuousLinearEquiv.uniqueProd ℝ ℝ (Unit × Unit)) (g := 0)
        contDiff_const
  have h₂' {t : ℝ} (ht : t₀ ≤ t) : n.neck.IsJoinedTimes (n.neck.longer S t)
      (P₂.inFrames X.ends n.metric_eq_one) t V () R () := by
    have h := h₂ t ht () ()
    rwa [show faceMap (ContinuousLinearEquiv.uniqueProd ℝ ℝ (Unit × Unit)) 0 t ((), ()) = t from
      add_zero t] at h
  -- the classes of the data
  set 𝒟 := X.ends.continuationData 1 ∩ X.bundle.nearData G₀ D {x | |n.neck.time x| < r} b δ
    with h𝒟
  have hδ : 0 ≤ δ := by linarith
  have hQ : ((1 : X.frame.Stretch), X.late.toFun) ∈ X.ends.lateData 1 :=
    ⟨fun _ _ => rfl, fun A x hx => X.late.eq_zero fun h => (X.isLateTerm.le_time x h).not_gt hx,
      X.isLateTerm.isLate⟩
  have hQ' : ((1 : X.frame.Stretch), X.late.toFun) ∈ X.ends.continuationData 1 :=
    hdata ⟨QuaternionBundle.Ends.lateData_subset_layeredData one_pos hQ,
      fun _ _ => rfl⟩
  have m1 {G : X.frame.Stretch} (a : X.part → ℝ) (ha : ∀ x, a x ∈ Icc (0 : ℝ) 1)
      (haD : ∀ x ∉ D, a x = 1) (hG : ∀ x, G.toFun x = (1 - a x) • 1 + a x • G₀.toFun x) :
      (G, X.late.toFun) ∈ 𝒟 := by
    refine mem_of_metric (B := ∅) hX hQ' hq hq' (fun x hx => ?_) hδ (fun x hx => ?_)
      (empty_subset _) .empty fun x hx => hb x hx.1 _ (ha x) _ (.inl (hG x))
    · rw [hG, hG₀q x hx, ← add_smul, sub_add_cancel, one_smul]
    · rw [hG, haD x hx, sub_self, zero_smul, one_smul, zero_add]
  have gc {x : X.part} (hx : 0 < X.ends.time x) : ∃ k, (x : M) ∈ (w k).core := by
    obtain ⟨k, p, hp, rfl⟩ := X.ends.isEndSystem.exists_map_eq hx
    exact ⟨k, X.isPiece.mem_core k n.neck.pos.le ((X.ends.endAt k).map.map_source hp)⟩
  have gt {x : X.part} (hx : 0 < X.ends.time x) : G₁.toFun x = 1 := gw x (.inr (gc hx))
  have gn {x : X.part} (hx : (x : M) ∉ u.core) : n.metric.toFun x = 1 :=
    (n.metric_eq x).trans (u.metric_eq_one hx)
  have gi {x : X.part} (hx : (x : M) ∈ u.core) : x ∈ D := interior_subset (hDu (.inl hx))
  have m2 {t : ℝ} (ht : max t₀ 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
      {τ : (X.part → FormSpace) → X.part → FormSpace}
      (hτ : ∀ A, X.bundle.IsConnection A → τ A = c • P₂.term t A) :
      (P₂.metric t, τ) ∈ X.bundle.nearData G₀ D {x | |n.neck.time x| < r} b δ := by
    refine (h₂' ((le_max_left _ _).trans ht)).mem_nearData (G₁ := G₁) (c := 4) (ρ := 1) (η := 2 * η)
      n.joinsEnds n.hasOuterEnds S (fun k => ?_) (fun k => ?_) four_pos (by linarith) hS hS'
      (n.isReindexed_leftEnds.isCylindricalAfter hV.isCylindricalAfter)
      (n.isReindexed_rightEnds.isCylindricalAfter hR.isCylindricalAfter) (fun x => ?_)
      (fun x hx ht => ?_) (fun x hx ht => ?_) hVG hRG one_pos (fun A hA x => ⟨?_, fun hx => ?_⟩)
      (fun A hA x => ⟨?_, fun hx => ?_⟩) (by linarith) (by linarith) hηD hD
      (fun x hx => ⟨?_, ?_⟩) (fun x hx => ⟨gD hx, gn fun h => hx (gi h)⟩) (fun x hx hxD => ?_)
      (fun x hx hxD => ?_) (fun x hx hxt => ?_) (fun x hx hxt => ?_)
      ((le_max_right _ _).trans ht) hc hτ
    · rw [show N' k = _ from n.isReindexed_outerEnds.slice_eq (.inl k)]
      exact hN _
    · rw [show N'' k = _ from n.isReindexed_outerEnds.slice_eq (.inr k)]
      exact hN _
    · exact (em ((x : M) ∈ u.core)).imp gu gn
    · rcases n.mem_core_or_time_eq_left ht with h | h
      · exact gu (by rwa [n.coe_left x hx])
      · exact gt (h.2 ▸ ht)
    · rcases n.mem_core_or_time_eq_right ht with h | h
      · exact gu (by rwa [n.coe_right x hx])
      · exact gt (h.2 ▸ ht)
    · exact (norm_le_norm_sub_add _ (Y.late.toFun A x)).trans
        ((add_le_add (hVη A hA x) (hYη A hA x)).trans_eq (two_mul η).symm)
    · exact (hVl.mem ()).2.1 A x (n.isReindexed_leftEnds.time_eq ▸ hx)
    · exact (norm_le_norm_sub_add _ (Z.late.toFun A x)).trans
        ((add_le_add (hRη A hA x) (hZη A hA x)).trans_eq (two_mul η).symm)
    · exact (hRl.mem ()).2.1 A x (n.isReindexed_rightEnds.time_eq ▸ hx)
    · exact hb x hx 1 (right_mem_Icc.2 zero_le_one) _ (.inr (by simp))
    · exact hb x hx (1 - f x) ⟨sub_nonneg.2 (hf01 x).2, sub_le_self _ (hf01 x).1⟩ _ (.inl (hG₁ x))
    · by_contra! h
      rcases n.mem_core_or_time_eq_left (one_pos.trans_le h.1) with h' | h'
      · exact hxD (gi (by rwa [n.coe_left x hx]))
      · exact hxD (hDt _ (h'.2 ▸ h))
    · by_contra! h
      rcases n.mem_core_or_time_eq_right (one_pos.trans_le h.1) with h' | h'
      · exact hxD (gi (by rwa [n.coe_right x hx]))
      · exact hxD (hDt _ (h'.2 ▸ h))
    · have h1 : 0 < n.leftEnds.time x :=
        n.leftEnds.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨_, hxt⟩)
      have h2 := (n.mem_core_or_time_eq_left h1).resolve_right fun h => h.1 hxt
      exact gi (by rwa [n.coe_left x hx])
    · have h1 : 0 < n.rightEnds.time x :=
        n.rightEnds.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨_, hxt⟩)
      have h2 := (n.mem_core_or_time_eq_right h1).resolve_right fun h => h.1 hxt
      exact gi (by rwa [n.coe_right x hx])
  have m3 {t : ℝ} (ht : max t₀ 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
      {τ : (X.part → FormSpace) → X.part → FormSpace}
      (hτ : ∀ A x, τ A x = X.late.toFun A x + c • (P₂.term t A x - X.late.toFun A x)) :
      (P₂.metric t, τ) ∈ 𝒟 :=
    ⟨hdata ((QuaternionBundle.Ends.isPathClosed_wallData one_pos hQ).switch_mem (hP₂.mem t) hc hτ),
      m2 ht hc fun A hA => funext fun x => by rw [hτ, hX A hA, zero_add, sub_zero]; rfl⟩
  -- from the metric to the one which is changed near the neck
  obtain ⟨P₀, hP₀, -, p₀⟩ := X.isLateTerm.exists_isOver (Λ := ℝ) hq' one_le_two
    X.isSliceTermAfter hG₀ hC hG₀C hG₀q
  obtain ⟨P₁, hP₁, -, p₁⟩ := X.isLateTerm.exists_isOver (Λ := ℝ) one_pos one_le_two
    X.isSliceTermAfter gs hC (fun x hx => g0 (hG₀C x hx)) fun x => gt
  have n₀ : (G₀, X.late.toFun) ∈ 𝒟 :=
    m1 (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl) fun x => by simp
  have n₁ : (G₁, X.late.toFun) ∈ 𝒟 :=
    m1 (fun x => 1 - f x) (fun x => ⟨sub_nonneg.2 (hf01 x).2, sub_le_self _ (hf01 x).1⟩)
      (fun x hx => by rw [hf0 x hx, sub_zero]) hG₁
  have c0 {A : (X.part → FormSpace) → X.part → FormSpace} (hA : A = X.late.toFun) {c : ℝ}
      {τ : (X.part → FormSpace) → X.part → FormSpace}
      (hτ : ∀ a x, τ a x = X.late.toFun a x + c • (A a x - X.late.toFun a x)) :
      τ = X.late.toFun := funext₂ fun a x => by rw [hτ, hA, sub_self, smul_zero, add_zero]
  have l1 (c : ℝ) (x) : (1 - c) • G₀.toFun x + c • G₁.toFun x =
      (1 - (1 - c * f x)) • 1 + (1 - c * f x) • G₀.toFun x := by
    rw [g1]
    module
  have l2 {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x) : 1 - c * f x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (mul_le_one₀ hc.2 (hf01 x).1 (hf01 x).2),
      sub_le_self _ (mul_nonneg hc.1 (hf01 x).1)⟩
  obtain ⟨A, hA, a1, a2⟩ := Family.exists_path_of_line (P₀ := P₀) (P₁ := P₁) (𝒟 := 𝒟)
    ⟨hP₀, fun t => by rw [(p₀ t).1, (p₀ t).2]; exact n₀⟩
    (fun t _ => ⟨(p₀ t).1.trans (p₀ 0).1.symm, (p₀ t).2.trans (p₀ 0).2.symm⟩)
    ⟨hP₁, fun t => by rw [(p₁ t).1, (p₁ t).2]; exact n₁⟩
    (fun t _ => ⟨(p₁ t).1.trans (p₁ 0).1.symm, (p₁ t).2.trans (p₁ 0).2.symm⟩)
    (fun c hc x => by
      rw [(p₀ 0).1, (p₁ 0).1, l1]
      exact (hG₀ x).shrink (l2 hc x))
    (fun c hc τ hτ => by
      rw [(p₀ 0).1, c0 (p₀ 0).2 hτ]
      exact n₀)
    (fun c hc τ hτ => by
      rw [(p₁ 0).1, c0 (p₁ 0).2 hτ]
      exact n₁)
    fun c hc G hG => m1 (fun x => 1 - c * f x) (l2 hc) (fun x hx => by
      rw [hf0 x hx, mul_zero, sub_zero]) fun x => by rw [hG, (p₀ 0).1, (p₁ 0).1, l1]
  have a3 {t : ℝ} (ht : 11 ≤ t) : A.metric t = G₁ ∧ A.term t = X.late.toFun :=
    ⟨(a2 t ht).1.trans (p₁ _).1, (a2 t ht).2.trans (p₁ _).2⟩
  -- from there to the data with a long neck
  set T := max t₀ 0 with hT
  have cT {t : ℝ} (ht : t ≤ 0) : T + t * smoothTransition t = T := by
    rw [smoothTransition.zero_of_nonpos ht, mul_zero, add_zero]
  have cs : ContDiff ℝ ∞ fun t : ℝ => T + t * smoothTransition t :=
    contDiff_const.add (contDiff_id.mul smoothTransition.contDiff)
  have ct (t : ℝ) : T ≤ T + t * smoothTransition t := by
    rcases le_total t 0 with ht | ht
    · exact (cT ht).ge
    · exact le_add_of_nonneg_right (mul_nonneg ht (smoothTransition.nonneg t))
  have ln {x : X.part} (hx : (x : M) ∉ u.core) :
      n.neck.time x + r ∉ Ioo S.lower S.upper := fun h => by
    have h1 := (n.time_lt_iff x).1 (by linarith [h.2])
    have h2 := (n.neg_time_lt_iff x).1 (by linarith [h.1])
    exact hx (u.target_subset (u.mem_target_iff.2 (abs_lt.2 ⟨by linarith, by linarith⟩)))
  have q1 (x) : (P₂.metric T).toFun x =
      (n.neck.longer S T).toFun x * G₁.toFun x * n.metric.toFun x :=
    (h₂' (le_max_left _ _)).metric_eq hVG hRG x
  have q2 {x : X.part} (hx : (x : M) ∉ u.core) : (P₂.metric T).toFun x = G₁.toFun x := by
    rw [q1, gn hx, mul_one, n.neck.longer_eq_one S (le_max_right _ _) (ln hx), one_mul]
  have q3 {x : X.part} (hx : (x : M) ∈ u.core) : (P₂.metric T).toFun x =
      (n.neck.longer S T).toFun x * n.metric.toFun x := by
    rw [q1, gu hx, mul_one]
  have o0 : (A.comp (f := fun t : ℝ => t + 11) (contDiff_id.add contDiff_const)).metric 0 = G₁ :=
    (a3 (zero_add (11 : ℝ)).ge).1
  have o1 : (P₂.comp cs).metric 0 = P₂.metric T := congrArg P₂.metric (cT le_rfl)
  have o2 : (P₂.comp cs).term 0 = P₂.term T := congrArg P₂.term (cT le_rfl)
  have r1 (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (x : X.part) :
      IsStraight ((1 - c) • G₁.toFun x + c • (P₂.metric T).toFun x) := by
    by_cases hx : (x : M) ∈ u.core
    · rw [gu hx, q3 hx]
      exact (n.isStraight S (le_max_right _ _) x).shrink hc
    · rw [q2 hx, ← add_smul, sub_add_cancel, one_smul]
      exact gs x
  have r2 (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (G : X.frame.Stretch)
      (hG : ∀ x, G.toFun x = (1 - c) • G₁.toFun x + c • (P₂.metric T).toFun x) :
      (G, X.late.toFun) ∈ 𝒟 := by
    have h1 {x : X.part} (hx : (x : M) ∉ u.core) : G.toFun x = G₁.toFun x := by
      rw [hG, q2 hx, ← add_smul, sub_add_cancel, one_smul]
    refine mem_of_metric (B := D ∩ {x | n.neck.time x + r ∈ Ioo S.lower S.upper}) hX hQ' le_rfl
      one_pos (fun x hx => ?_) hδ (fun x hx => ?_) (inter_subset_inter_right _ fun x hx => ?_) ?_
      fun x hx => ?_
    · have h2 := gc hx
      rw [hG, gw x (.inr h2), (hP₂.mem T).2 x h2, ← add_smul, sub_add_cancel, one_smul]
    · rw [h1 fun h => hx (gi h), gD hx]
    · have h2 : n.neck.time x + r ∈ Ioo S.lower S.upper := hx
      have h3 := h2.1
      have h4 := h2.2
      change |n.neck.time x| < r
      rw [abs_lt]
      constructor <;> linarith
    · exact hD.measurableSet.inter (isOpen_Ioo.preimage
        (n.neck.isNeckTime.contMDiff.continuous.add continuous_const)).measurableSet
    · by_cases hu : (x : M) ∈ u.core
      · refine hb x hx.1 c hc G (.inr ?_)
        rw [hG, gu hu, q3 hu, n.neck.longer_eq_one S (le_max_right _ _) fun h => hx.2 ⟨hx.1, h⟩,
          one_mul]
      · exact hb x hx.1 (1 - f x) ⟨sub_nonneg.2 (hf01 x).2, sub_le_self _ (hf01 x).1⟩ G
          (.inl ((h1 hu).trans (hG₁ x)))
  obtain ⟨B, hB, b1, b2⟩ := Family.exists_path_of_line
    (P₀ := A.comp (f := fun t : ℝ => t + 11) (contDiff_id.add contDiff_const)) (P₁ := P₂.comp cs)
    (𝒟 := 𝒟) (hA.comp _)
    (fun t ht => ⟨(a3 (le_add_of_nonneg_left ht)).1.trans o0.symm,
      (a3 (le_add_of_nonneg_left ht)).2.trans (a3 (zero_add (11 : ℝ)).ge).2.symm⟩)
    ⟨hP₂.toIsOver.comp _, fun t => m3 (ct t) (right_mem_Icc.2 zero_le_one) fun A x => by
      rw [one_smul, add_sub_cancel]
      rfl⟩
    (fun t ht => ⟨(congrArg P₂.metric (cT ht)).trans o1.symm,
      (congrArg P₂.term (cT ht)).trans o2.symm⟩)
    (fun c hc x => by rw [o0, o1]; exact r1 c hc x)
    (fun c hc τ hτ => by
      rw [o0, c0 (a3 (zero_add (11 : ℝ)).ge).2 hτ]
      exact n₁)
    (fun c hc τ hτ => by
      rw [o1]
      exact m3 le_rfl hc fun A x => by rw [hτ, o2])
    fun c hc G hG => r2 c hc G fun x => by rw [hG, o0, o1]
  refine ⟨V, R, B.comp (f := fun t : ℝ => t - 10) (contDiff_id.sub contDiff_const), hV, hR,
    hB.comp _, fun t ht => ?_, 23, 22 - T, fun t ht => ?_⟩
  · have h1 := (b1 (t - 10) (by linarith)).trans (a1 (t - 10 + 11) (by linarith))
    exact ⟨h1.1.trans (p₀ _).1, h1.2.trans (p₀ _).2⟩
  · have h1 : (B.comp (f := fun t : ℝ => t - 10) (contDiff_id.sub contDiff_const)).AgreesAt t P₂
        (t - (22 - T)) := by
      have h2 : T + (t - 10 - 12) * smoothTransition (t - 10 - 12) = t - (22 - T) := by
        rw [smoothTransition.one_of_one_le (by linarith)]
        ring
      have h3 := b2 (t - 10) (by linarith)
      exact ⟨h3.1.trans (congrArg P₂.metric h2), h3.2.trans (congrArg P₂.term h2)⟩
    obtain ⟨q, hq, h2, h3⟩ := h₂' (t := t - (22 - T)) (by linarith [le_max_left t₀ 0])
    have h4 := h1.inFrames (W := X.ends) (hG := n.metric_eq_one)
    exact ⟨q, hq, h4.1.trans h2, fun A hA => (congrFun h4.2 A).trans (h3 A hA)⟩

end WallPart

end FurtherProofs.Orbifold
