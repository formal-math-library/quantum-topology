/-
The first vectors and the normals of a path of pinned framings.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.CrossingFields
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanNormals
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckField

/-!
# The fields of a path of pinned framings

Two fans over the same discs give two framings, which are joined by a path of pinned framings.  Read
in a fixed framing, and after a shear, the path gives a path of first vectors, of normals of the
surface which are tangent to the discs, and of fields which cross the discs near the base points.

## Main results

* `FurtherProofs.KuperbergFramed.IsSidePinned.normalSeen_eq`: the normal near the start of a fan.
* `FurtherProofs.KuperbergFramed.exists_pinned_fields`: the three fields.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open TranslationFilling (inner_three)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h k : M → ℝ}
  {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {E F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **In the ball in which the fan starts** the normal of the surface has the third direction of the
chart. -/
theorem IsSidePinned.normalSeen_eq (hF : IsSidePinned h σ γ χ δ F)
    (hFo : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ)
    {v : VecThree} (hv : v ∈ startBall σ) (hv2 : v 2 = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ v) ≠ 0) :
    normalSeen E F (fun p => σ * h p) (χ v) =
      ‖σ • frameColumn E χ 2 v‖⁻¹ • σ • frameColumn E χ 2 v := by
  have hi {i : Fin 3} (hi : i ≠ 2) : inner ℝ (frameColumn F χ i v) (gradVec F h (χ v)) = 0 := by
    simpa [PiLp.inner_apply, gradVec_apply, mul_comm] using
      sum_frameColumn_mul_frameGradient (F := F) hh hχ hv2 hi
  have h2 := inner_frameColumn_two_pos hFo hh hχ hv2 hreg
  have h3 : frameColumn F χ 2 v ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at h2
    exact h2.false
  have hab : vecCross (frameColumn F χ 0 v) (frameColumn F χ 1 v) ≠ 0 := fun h0 => by
    have h4 := det_frameColumn_pos hFo hχ v
    have h5 := congrArg (inner ℝ (frameColumn F χ 2 v)) h0
    rw [inner_zero_right, inner_three] at h5
    simp only [vecCross, Matrix.cons_val] at h5
    refine h4.ne' ?_
    linear_combination h5
  obtain ⟨c, hc⟩ := exists_eq_smul_of_inner_eq_zero hab h3
    ((real_inner_comm _ _).trans (hF.vertical v hv hv2 0 (by decide)))
    ((real_inner_comm _ _).trans (hF.vertical v hv hv2 1 (by decide))) (hi (i := 0) (by decide))
    (hi (i := 1) (by decide))
  have hc0 : 0 < c := by
    rw [hc, real_inner_smul_right] at h2
    exact pos_of_mul_pos_left h2 real_inner_self_nonneg
  have h6 : (E (χ v)).symm (F (χ v) (gradVec F (fun p => σ * h p) (χ v))) =
      c • σ • frameColumn E χ 2 v := by
    rw [gradVec_const_mul F (hh.mdifferentiableAt (by simp)), hc, smul_comm, map_smul, map_smul,
      map_smul, map_smul]
    exact congrArg (fun w => c • σ • (E (χ v)).symm w) ((F (χ v)).apply_symm_apply _)
  rw [normalSeen, h6]
  exact NormedSpace.normalize_smul_of_pos hc0 _

variable [T2Space M] [CompactSpace M]

/-- **A vector field normal to the discs**: the gradients of their equations extend. -/
theorem exists_gradVec_discs (hE : IsFraming o E)
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, IsMeridianChart k (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) :
    ∃ W : M → VecThree, Continuous W ∧
      ∀ j, ∀ p ∈ meridianDisc (e j), W p = gradVec E (fun q => ((e j).symm q).2) p := by
  have h1 (j : Fin g) : ∃ W : M → VecThree, Continuous W ∧ (∀ p ∈ meridianDisc (e j),
      W p = gradVec E (fun q => ((e j).symm q).2) p) ∧
      ∀ p ∈ ⋃ i ∈ {i | i ≠ j}, meridianDisc (e i), W p = 0 :=
    exists_extension_eq_zero (isCompact_meridianDisc (he j)).isClosed
      ((toFinite _).isClosed_biUnion fun i _ => (isCompact_meridianDisc (he i)).isClosed)
      (fun p hp => (continuousAt_gradVec hE ((contMDiffAt_symm_snd (he j) (by
        obtain ⟨x, hx, rfl⟩ := hp
        exact (e j).map_source ((he j).disc_subset hx))).of_le (by simp))).continuousWithinAt)
      fun p hp hp' => by
        obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp'
        exact absurd hp (disjoint_left.1 (hd hi) hpi)
  choose W hWc hW hW0 using h1
  refine ⟨fun p => ∑ j, W j p, continuous_finsetSum _ fun j _ => hWc j, fun j p hp => ?_⟩
  refine (Finset.sum_eq_single j (fun i _ hi => hW0 i p ?_) (by simp)).trans (hW j p hp)
  exact mem_iUnion₂.2 ⟨j, hi.symm, hp⟩

/-- **The first vectors and the normals of a path of pinned framings**, read in a framing `E` and
sheared such that the normals are tangent to given discs. On the surface the first vector `b` is no
multiple of the normal `N` except at the base points and at the point at which the fans start, and
along the circles it is not in the plane of `N` and of a field `a` which crosses the disc. -/
theorem exists_pinned_fields (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hγ : ∀ j, IsEmbedding (γ j))
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hA : ∀ j, Disjoint (χ '' startBall σ) (meridianDisc (e j)))
    (hδ : 0 < δ) {L : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hL : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hLp : ∀ t, IsFraming o (L t) ∧ IsSidePinned h σ γ χ δ (L t)) {x : M → VecThree}
    (hx : Continuous x)
    (hx1 : ∀ p, σ * h p ≤ 0 ∨ p ∈ χ '' startBall σ → x p = EuclideanSpace.single 0 1)
    -- at the ends the normals are tangent to the discs
    (hN : ∀ t, t = 0 ∨ t = 1 → ∀ j z, ‖z‖ = 1 →
      inner ℝ (gradVec E (fun q => ((e j).symm q).2) (e j (z, 0)))
        (normalSeen E (L t) (fun p => σ * h p) (e j (z, 0))) = 0)
    -- the crossing fields at the ends
    {a₀ : unitInterval → Fin g → M → VecThree}
    (ha₀ : ∀ t, t = 0 ∨ t = 1 → ∀ j, (∀ᶠ q in 𝓝 (γ j 1), ContinuousAt (a₀ t j) q ∧
        0 < inner ℝ (gradVec E (fun q => ((e j).symm q).2) q) (a₀ t j q)) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ),
        inner ℝ (gradVec E h (γ j (Circle.exp τ))) (a₀ t j (γ j (Circle.exp τ))) = 0 ∧
        inner ℝ ((L t (γ j (Circle.exp τ))).symm (E (γ j (Circle.exp τ))
          (a₀ t j (γ j (Circle.exp τ))))) (frameVelocity (L t) (γ j) τ) = 0) :
    ∃ (b N : unitInterval × M → VecThree) (a : Fin g → unitInterval × M → VecThree),
      Continuous b ∧ Continuous N ∧ (∀ j, Continuous (a j)) ∧
      (∀ p, b (0, p) = (E p).symm (L 0 p (EuclideanSpace.single 0 1))) ∧
      (∀ p, b (1, p) = (E p).symm (L 1 p (x p))) ∧
      (∀ t p, σ * h p ≤ 0 → b (t, p) ≠ 0) ∧
      (∀ t p, h p = 0 → ‖N (t, p)‖ = 1 ∧ 0 < σ * inner ℝ (gradVec E h p) (N (t, p))) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ p, h p = 0 →
        N (t, p) = normalSeen E (L t) (fun p => σ * h p) p) ∧
      (∀ t j z, ‖z‖ ≤ 1 → inner ℝ (gradVec E (fun q => ((e j).symm q).2) (e j (z, 0)))
        (N (t, e j (z, 0))) = 0) ∧
      (∀ t p, h p = 0 → (∀ j, p ≠ γ j 1) → p ≠ χ !₂[0, σ / 2, 0] → ∀ c : ℝ, 0 ≤ c →
        b (t, p) ≠ c • N (t, p)) ∧
      (∀ t j, ∃ c : ℝ, 0 < c ∧ b (t, γ j 1) = c • N (t, γ j 1)) ∧
      (∀ᶠ p in 𝓝 (χ !₂[0, σ / 2, 0]), ∀ t, N (t, p) = N (0, p) ∧
        ∃ c : ℝ, 0 < c ∧ b (t, p) = c • b (0, p)) ∧
      ∀ j, ∀ᶠ p in 𝓝 (γ j 1), ∀ t,
        0 < inner ℝ (gradVec E (fun q => ((e j).symm q).2) p) (a j (t, p)) ∧
        (t = 0 ∨ t = 1 → ∃ c : ℝ, 0 < c ∧ a j (t, p) = c • a₀ t j p) ∧
        (p ∈ range (γ j) → p ≠ γ j 1 → ∀ c d : ℝ, b (t, p) ≠ c • N (t, p) + d • a j (t, p)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let k : M → ℝ := fun p => σ * h p
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_const.mul hh
  have hkg (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : M) :
      gradVec F k p = σ • gradVec F h p := gradVec_const_mul F (hh.mdifferentiableAt (by simp)) σ
  have hk0 {p : M} : k p = 0 ↔ h p = 0 := by simp [k, hσ0]
  have hkreg (p : M) (hp : k p = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0 := fun h0 => by
    have h1 : gradVec E k p = 0 := by
      ext i
      rw [gradVec_apply, frameGradient, h0]
      rfl
    rw [hkg] at h1
    exact smul_ne_zero hσ0 (gradVec_ne_zero (hreg p (hk0.1 hp))) h1
  -- the normals of the surface, read in `E`
  let T : unitInterval × M → VecThree →L[ℝ] VecThree := fun q => frameChange E (L q.1) q.2
  have hT : Continuous T := continuous_frameChange hE hL
  let n : unitInterval × M → VecThree := fun q => T q (gradVec (L q.1) k q.2)
  have hnc : Continuous n := hT.clm_apply (continuous_iff_continuousAt.2 fun q =>
    continuousAt_gradVec_family hE hL hk.contMDiffAt q.1)
  have hn (t : unitInterval) (p : M) (hp : h p = 0) : 0 < inner ℝ (gradVec E k p) (n (t, p)) := by
    have h1 := inner_gradVec_frameChange (F := L t) (E := E) k p (gradVec (L t) k p)
    exact h1 ▸ real_inner_self_pos.2 (gradVec_ne_zero (hkreg p (hk0.2 hp)))
  have hn0 (t : unitInterval) (p : M) (hp : h p = 0) : n (t, p) ≠ 0 := fun h0 => by
    have h1 := hn t p hp
    rw [h0, inner_zero_right] at h1
    exact h1.false
  obtain ⟨W, hWc, hW⟩ := exists_gradVec_discs hE he hd
  have hdt {j : Fin g} {p : M} (hp : p ∈ meridianDisc (e j)) : p ∈ (e j).target := by
    obtain ⟨y, hy, rfl⟩ := hp
    exact (e j).map_source ((he j).disc_subset hy)
  have hv2 {v : VecThree} (hv : h (χ v) = 0) : v 2 = 0 := by
    rw [← sign_eq_zero_iff, ← hχ.2.2.2, hv, sign_zero]
  obtain ⟨s, N, hsc, hNc, hGs, hs0, hNS, hND, hNC⟩ := exists_tangent_normal
    (continuous_gradVec hE hk) hWc hnc (S := {p | h p = 0}) (D := ⋃ j, meridianDisc (e j))
    (C := χ '' startBall σ) (isClosed_eq hh.continuous continuous_const)
    (isClosed_iUnion_of_finite fun j => (isCompact_meridianDisc (he j)).isClosed)
    ((isCompact_closedBall _ _).image hχ.1.continuous).isClosed (disjoint_iUnion_right.2 hA) hn
    (fun p hp => by
      obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      exact hW j p hp ▸ gradVec_ne_zero (mfderiv_symm_snd_ne_zero (he j) (hdt hp)))
    (fun p hp hpS => by
      obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      exact hW j p hp ▸ exists_inner_gradVec_rim hk (he j) hp (hk0.2 hpS) (hkreg p (hk0.2 hpS)))
    (fun t ht p hp hpS => by
      obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      rw [hW j p hp]
      obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ := id hp
      obtain rfl : r = 0 := hr
      have h1 := hN t ht j z (((he j).eq_zero_iff _ ((he j).disc_subset ⟨hz, rfl⟩)).1 (hk0.2 hpS))
      rw [normalSeen, real_inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hn0 t _ hpS))))
    (fun t p hp hpS => by
      obtain ⟨v, hv, rfl⟩ := hp
      have h1 (t : unitInterval) := (hLp t).2.normalSeen_eq (E := E) (hLp t).1 hh hχ hv (hv2 hpS)
        (hreg _ hpS)
      exact (h1 t).trans (h1 0).symm)
  choose a hac ha using fun j => exists_crossing_field_path hE hk hkreg hL (hγ j) (he j) (hrim j) hδ
    (fun t => (hLp t).2.leaves j) (a₀ := fun t => a₀ t j) fun t ht => ⟨(ha₀ t ht j).1,
      (ha₀ t ht j).2.mono fun τ h1 => ⟨by rw [hkg, real_inner_smul_left, h1.1, mul_zero], h1.2⟩⟩
  -- the shear
  let S : unitInterval × M → VecThree → VecThree := fun q v => v - inner ℝ (gradVec E k q.2) v • s q
  have hS (q : unitInterval × M) {v w : VecThree} (hvw : S q v = S q w) : v = w := by
    have h1 : inner ℝ (gradVec E k q.2) v = inner ℝ (gradVec E k q.2) w := by
      simpa only [S, inner_sub_right, real_inner_smul_right, hGs q.1 q.2, mul_zero, sub_zero] using
        congrArg (inner ℝ (gradVec E k q.2)) hvw
    simpa only [S, h1, sub_left_inj] using hvw
  have hSa (q : unitInterval × M) (c d : ℝ) (v w : VecThree) :
      S q (c • v + d • w) = c • S q v + d • S q w := by
    simp only [S, inner_add_right, real_inner_smul_right, add_smul, smul_sub, mul_smul]
    abel
  have hSs (q : unitInterval × M) (c : ℝ) (v : VecThree) : S q (c • v) = c • S q v := by
    simpa using hSa q c 0 v 0
  have hS0 {t : unitInterval} {p : M} (ht : t = 0 ∨ t = 1 ∨ p ∈ χ '' startBall σ) (v : VecThree) :
      S (t, p) v = v := by simp [S, hs0 t p ht]
  have hγ0 (j : Fin g) (z : Circle) : h (γ j z) = 0 := by
    obtain ⟨⟨w, r⟩, ⟨hw, hr⟩, hwz⟩ := (hrim j).superset (mem_range_self z)
    obtain rfl : r = 0 := hr
    rw [← hwz]
    exact hk0.1 (((he j).eq_zero_iff _ ((he j).disc_subset ⟨sphere_subset_closedBall hw, rfl⟩)).2
      (mem_sphere_zero_iff_norm.1 hw))
  let e₀ : VecThree := EuclideanSpace.single 0 1
  let b : unitInterval × M → VecThree := fun q =>
    S q (T q ((1 - (q.1 : ℝ)) • e₀ + (q.1 : ℝ) • x q.2))
  have hb (t : unitInterval) {p : M} (hp : σ * h p ≤ 0 ∨ p ∈ χ '' startBall σ) :
      b (t, p) = S (t, p) (T (t, p) e₀) := by
    simp only [b, hx1 p hp, ← add_smul, sub_add_cancel, one_smul, e₀]
  have hbc : Continuous b := by
    have h1 : Continuous fun q : unitInterval × M =>
        T q ((1 - (q.1 : ℝ)) • e₀ + (q.1 : ℝ) • x q.2) := hT.clm_apply (by fun_prop)
    exact h1.sub ((Continuous.inner (𝕜 := ℝ) ((continuous_gradVec hE hk).comp continuous_snd)
      h1).smul hsc)
  have hNn (t : unitInterval) {p : M} (hp : h p = 0) :
      N (t, p) = ‖S (t, p) (n (t, p))‖⁻¹ • S (t, p) (n (t, p)) := hNS t p hp
  have hSn (t : unitInterval) {p : M} (hp : h p = 0) : S (t, p) (n (t, p)) ≠ 0 := fun h0 =>
    hn0 t p hp (hS (t, p) (h0.trans (by simp [S])))
  refine ⟨b, N, a, hbc, hNc, hac, fun p => ?_, fun p => ?_, fun t p hp h0 => ?_, fun t p hp => ?_,
    fun t ht p hp => ?_, fun t j z hz => ?_, fun t p hp hpγ hpχ c hc h0 => ?_, fun t j => ?_, ?_,
    fun j => ?_⟩
  · refine (hS0 (.inl rfl) _).trans (congrArg (T (0, p)) ?_)
    simp [e₀]
  · refine (hS0 (.inr (.inl rfl)) _).trans (congrArg (T (1, p)) ?_)
    simp
  · rw [hb t (.inl hp)] at h0
    have h1 : T (t, p) e₀ = 0 := hS (t, p) (h0.trans (by simp [S]))
    rw [← map_zero (T (t, p))] at h1
    simpa [e₀] using (bijective_frameChange E (L t) p).injective h1
  · rw [hNn t hp]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hSn t hp))]
    · have h1 : inner ℝ (gradVec E k p) (S (t, p) (n (t, p))) =
          inner ℝ (gradVec E k p) (n (t, p)) := by
        simp only [S, inner_sub_right, real_inner_smul_right, hGs t p, mul_zero, sub_zero]
      rw [← real_inner_smul_left, ← hkg, real_inner_smul_right, h1]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hSn t hp))) (hn t p hp)
  · rw [hNn t hp, hS0 (by tauto)]
    rfl
  · have h1 : e j (z, 0) ∈ meridianDisc (e j) :=
      mem_image_of_mem (e j) ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
    rw [← hW j _ h1]
    exact hND t _ (mem_iUnion.2 ⟨j, h1⟩)
  · -- the first vector is normal to the surface
    rw [hb t (.inl (hk0.2 hp).le), hNn t hp, smul_smul, ← hSs] at h0
    have h1 : e₀ = (c * ‖S (t, p) (n (t, p))‖⁻¹) • gradVec (L t) k p :=
      (bijective_frameChange E (L t) p).injective (by rw [map_smul]; exact hS (t, p) h0)
    have h2 : 0 ≤ c * ‖S (t, p) (n (t, p))‖⁻¹ := mul_nonneg hc (inv_nonneg.2 (norm_nonneg _))
    generalize c * ‖S (t, p) (n (t, p))‖⁻¹ = y at h1 h2
    have h3 (i : Fin 3) : e₀ i = y * (σ * frameGradient (L t) h p i) := by
      rw [h1, hkg]
      rfl
    have h4 : 1 = y * (σ * frameGradient (L t) h p 0) := by simpa [e₀] using h3 0
    have h5 : 0 < σ * frameGradient (L t) h p 0 :=
      pos_of_mul_pos_right (h4 ▸ one_pos) h2
    have h6 : y ≠ 0 := fun h0 => by simp [h0] at h4
    have h7 : IsCombingZero (L t) h p := by
      constructor
      · simpa [e₀, h6, hσ0] using (h3 1).symm
      · simpa [e₀, h6, hσ0] using (h3 2).symm
    rcases (hLp t).2.mem p hp h7 h5 with ⟨j, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hpγ j rfl
    · obtain ⟨h8, h9⟩ := (hLp t).2.modelCombing_eq_zero (hLp t).1 hχ hh hv (hv2 hp) h7
        (right_ne_zero_of_mul h5.ne')
      exact hpχ (congrArg χ (eq_center_of_modelCombing hσ hv (hv2 hp) h8 h9))
  · have hp := hγ0 j 1
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hLp t).2.zero j
    have h4 : gradVec (L t) k (γ j 1) = (σ * frameGradient (L t) h (γ j 1) 0) • e₀ := by
      rw [hkg]
      ext i
      fin_cases i <;> simp [gradVec_apply, h1, h2, e₀]
    have h5 : n (t, γ j 1) = (σ * frameGradient (L t) h (γ j 1) 0) • T (t, γ j 1) e₀ := by
      simp only [n, h4, map_smul]
    have h6 : S (t, γ j 1) (T (t, γ j 1) e₀) ≠ 0 := fun h0 => hSn t hp (by
      rw [h5, hSs, h0, smul_zero])
    refine ⟨_, norm_pos_iff.2 h6, ?_⟩
    rw [hb t (.inl (hk0.2 hp).le), hNn t hp, h5, hSs]
    have h7 := NormedSpace.normalize_smul_of_pos h3 (S (t, γ j 1) (T (t, γ j 1) e₀))
    exact ((congrArg _ h7).trans (NormedSpace.norm_smul_normalize _)).symm
  · filter_upwards [(hχ.2.2.1.isLocalDiffeomorph hχ.1).isOpenMap.image_mem_nhds
      (closedBall_mem_nhds (!₂[0, σ / 2, 0] : VecThree) (one_half_pos (α := ℝ)))] with p hp t
    refine ⟨hNC t p hp, ?_⟩
    rw [hb t (.inr hp), hb 0 (.inr hp), hS0 (.inr (.inr hp)), hS0 (.inr (.inr hp))]
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨c, hc, h1⟩ := (hLp t).2.model v hv
    obtain ⟨c', hc', h2⟩ := (hLp 0).2.model v hv
    refine ⟨c / c', div_pos hc hc', ?_⟩
    have h3 (t : unitInterval) : T (t, χ v) e₀ = (E (χ v)).symm (L t (χ v) e₀) := rfl
    rw [h3, h3, h1, h2, map_smul, map_smul, smul_smul, div_mul_cancel₀ _ hc'.ne']
  · filter_upwards [ha j] with p h1 t
    refine ⟨(h1 t).1, (h1 t).2.1, fun hpγ hp1 c d h2 => ?_⟩
    obtain ⟨h3, h4⟩ := (h1 t).2.2 hpγ
    obtain ⟨z, rfl⟩ := hpγ
    have h5 : a j (t, γ j z) = S (t, γ j z) (a j (t, γ j z)) := by simp [S, h3]
    rw [hb t (.inl (hk0.2 (hγ0 j z)).le), hNn t (hγ0 j z), smul_smul, h5, ← hSa] at h2
    exact h4 hp1 _ _ (hS _ h2)

end FurtherProofs.KuperbergFramed
