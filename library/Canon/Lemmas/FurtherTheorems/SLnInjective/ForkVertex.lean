/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkRemoval
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallStrands

/-!
# A vertex with a fork at a wall

Two legs of a vertex near a wall turn and come back to the wall, where they have the highest state.
The class of such a web is a combination of those of webs with strands that end on the wall in place
of the vertex, and these are zero.

## Main results

* `FurtherTheorems.SLnInjective.mem_forkStrands_iff_mem_wallStrands`: near the wall the strands of a
  fork are those in place of the vertex.
* `FurtherTheorems.SLnInjective.mk_eq_zero_of_forkVertex`: the class of such a web is zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Real Skein Skein.WebPicture Skein.FramedWeb TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

section Strands

variable {n : ℕ} {i : Fin 2} {a p t : ℝ}

/-- In the half-ball at the wall an arc of a fork is near the vertex. -/
theorem le_three_of_forkDist_le (ha : 3 < a) (h : forkDist i t ≤ 3)
    (h' : |forkPlace a p i t| ≤ 3) : t ≤ 3 := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [forkDist] at h
  rcases le_or_gt (2 / 3) (forkTime i t) with h1 | h1
  · rw [smoothHump_of_ge h1, forkTime] at h
    linarith
  rcases le_or_gt (forkTime i t) (1 / 3) with h2 | h2
  · rw [forkPlace, smoothStep_of_le h2, mul_zero, sub_zero] at h'
    linarith [le_abs_self a]
  · linarith [lt_smoothHump (m := 0) (by linarith) (by linarith : 0 < 1 - forkTime i t)]

/-- In the half-ball at the wall an arc of a fork is a strand that ends on the wall. -/
theorem mem_forkArc_iff (ha : 3 < a)
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hz : z.1 ∈ standardHalfBall) :
    z ∈ framedPoints (halfCurve (forkDist i) (forkPlace a p i) fun t =>
        p * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t)) (Icc 0 (forkEnd i)) ↔
      z ∈ wallStrand p p p := by
  have hT : 52 ≤ forkEnd i := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkEnd]
    linarith
  set F := halfCurve (forkDist i) (forkPlace a p i) fun t =>
    p * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t)
  set G := halfCurve (fun t => t) (fun t => p + (p - p) * smoothTransition (t - 1)) fun t =>
    p * smoothTransition (5 / 2 - t)
  have h1 : ∀ t < 4, F t = G t := fun t ht => by
    obtain ⟨h2, h3⟩ := forkDist_forkPlace_of_le i a p ht.le
    refine tangentBundle_ext (Prod.ext (congrArg₂ halfPoint h2 (h3.trans (by ring))) ?_) rfl
    show _ + endHeight i (forkEnd i - t) = _
    rw [endHeight_of_le i (by linarith), add_zero]
    rfl
  have h2 : ∀ t ≤ 3, 0 ≤ t →
      framedPointsAt F (Icc 0 (forkEnd i)) t = framedPointsAt G (Ici 0) t := fun t ht ht0 => by
    refine framedPointsAt_congr (h1 t (by linarith)) one_pos ?_
    have h3 : (fun t => (F t).proj) =ᶠ[𝓝 t] fun t => (G t).proj := by
      filter_upwards [Iio_mem_nhds (show t < 4 by linarith)] with u hu
      exact congrArg Bundle.TotalSpace.proj (h1 u hu)
    have h4 : Icc 0 (forkEnd i) =ᶠ[𝓝 t] Ici 0 := by
      filter_upwards [Iio_mem_nhds (show t < 4 by linarith)] with u hu
      exact propext ⟨fun h => h.1, fun h => ⟨h, (mem_Iio.1 hu).le.trans (by linarith)⟩⟩
    rw [one_smul]
    show (mfderivWithin 𝓘(ℝ, ℝ) _ (fun t => (F t).proj) _ t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = mfderivWithin 𝓘(ℝ, ℝ) _ (fun t => (G t).proj) _ t (1 : ℝ)
    rw [mfderivWithin_congr_set h4,
      (h3.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq h3.self_of_nhds]
    rfl
  rw [WebPicture.wallStrand, framedPoints_eq_iUnion, framedPoints_eq_iUnion]
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 h
    have h3 : z.1 = (F t).proj := by
      obtain ⟨_, _, _, -, -, rfl⟩ := h
      rfl
    rw [h3] at hz
    obtain ⟨h4, h5, -⟩ := (mem_standardHalfBall_iff (forkDist_nonneg ht)).1 hz
    exact mem_iUnion₂.2 ⟨t, ht.1, h2 t (le_three_of_forkDist_le ha h4 h5) ht.1 ▸ h⟩
  · intro h
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 h
    have h3 : z.1 = (G t).proj := by
      obtain ⟨_, _, _, -, -, rfl⟩ := h
      rfl
    rw [h3] at hz
    have h4 := ((mem_standardHalfBall_iff ht).1 hz).1
    exact mem_iUnion₂.2 ⟨t, ⟨ht, by linarith⟩, (h2 t h4 ht).symm ▸ h⟩

/-- **Near the wall the strands of a fork are those in place of the vertex.** -/
theorem mem_forkStrands_iff_mem_wallStrands (hn : 2 ≤ n) (b : Bool) {a : Fin 2 → ℝ}
    (ha : ∀ i, 3 < a i) {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hz : z.1 ∈ standardHalfBall) : z ∈ forkStrands n b a ↔ z ∈ WebPicture.wallStrands n b := by
  have h1 (i : Fin 2) (p) : z ∈ oriented b (framedPoints (halfCurve (forkDist i)
      (forkPlace (a i) p i) fun t => p * smoothTransition (5 / 2 - t) +
        endHeight i (forkEnd i - t)) (Icc 0 (forkEnd i))) ↔ z ∈ oriented b (wallStrand p p p) := by
    rw [mem_oriented_iff, mem_oriented_iff]
    refine mem_forkArc_iff (ha i) ?_
    cases b <;> exact hz
  have h2 : z ∈ WebPicture.wallStrands n b ↔ ∃ l : Fin n,
      z ∈ oriented b (wallStrand (strandPos n l) (strandPos n l) (strandPos n l)) := by
    simp only [WebPicture.wallStrands, mem_oriented_iff, mem_iUnion]
  rw [mem_forkStrands_iff, h2]
  simp only [h1]
  constructor
  · rintro (⟨i, h⟩ | ⟨l, -, h⟩)
    · refine ⟨⟨n - 1 - i, by omega⟩, ?_⟩
      rwa [strandPos_eq_legPlace (i := i) (by simp; omega)]
    · exact ⟨l, h⟩
  · rintro ⟨l, h⟩
    by_cases hl : (l : ℕ) + 2 < n
    · exact .inr ⟨l, hl, h⟩
    · refine .inl ⟨⟨n - 1 - l, by omega⟩, ?_⟩
      rwa [← strandPos_eq_legPlace (l := l) (by simp; omega)]

end Strands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
  {q : Rˣ} {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ} {u : S → ℝ} {μ ν : ℝ} {a : Fin 2 → ℝ}

/-- **A fork at a wall**: two legs of a vertex near a wall turn and come back to the wall, where
they have the highest state.  Then the class of the web is zero. -/
theorem mk_eq_zero_of_forkVertex [T2Space S] (hn : n = 2 ∨ n = 3) (hψ : IsOrientedHalfDisc o ψ)
    (hψ' : Injective ψ) (hφ : IsHeightChange φ) (hμ : ∀ h ∈ Icc (-3 : ℝ) 21, φ h = μ * h + ν)
    -- a function along which the web may be raised
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hu₀ : ∀ x ∈ (𝓡∂ 2).boundary S, u x = 0)
    (hu₁ : ∀ x : EuclideanHalfSpace 2, x.1 0 < 48 → u (ψ x) = smoothTransition (4 * x.1 0 - 1))
    {W : FramedWeb (𝓡∂ 2) S n} {b : Bool} (ha₀ : 3 < a 0) (ha₁ : a 0 < a 1)
    (hpic : W.HasPicture (Prod.map ψ φ) standardHalfBall (vertexNearWall n b)
      {(halfPoint 1 0, 0)} fun _ => ∅)
    (hfr : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1.1.1 0 < 48 → -3 ≤ z.1.2 → z.1 ∉ standardHalfBall →
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W.frames ↔
          z ∈ forkStrands n b a))
    (hv : ∀ p : EuclideanHalfSpace 2 × ℝ, p.1.1 0 < 48 → -3 ≤ p.2 → p ∉ standardHalfBall →
      Prod.map ψ φ p ∉ W.vertices)
    (hs : ∀ (i : Fin 2) (l : Fin n), (l : ℕ) + 1 = n →
      Prod.map ψ φ (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) ∈ W.states l)
    (hcons : ∀ p ∈ W.carrier, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      p.2 ∈ φ '' Ici (-3) → ∃ i : Fin 2,
        p = Prod.map ψ φ (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ))) :
    StatedSLnSkein.mk o R q W = 0 := by
  have hφ' : Injective φ := (strictMono_of_deriv_pos hφ.2).injective
  have hΦ : Injective (Prod.map ψ φ) := hψ'.prodMap hφ'
  have hinj : Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map ψ φ)) := by
    rintro ⟨p, v, w⟩ ⟨p', v', w'⟩ he
    obtain rfl : p = p' := hΦ (congrArg Sigma.fst he)
    exact tangentPairMap_injective (injective_mfderiv_wallChart hψ hφ p) he
  have ha : ∀ i, 3 < a i := Fin.forall_fin_two.2 ⟨ha₀, ha₀.trans ha₁⟩
  refine mk_eq_zero_of_vertexNearWall hψ hφ hpic (fun p hp hb hc h => ?_) fun s W' hP hW => ?_
  · obtain ⟨y, hy, he⟩ := h
    obtain ⟨i, rfl⟩ := hcons p hp.1 hb hc ⟨y, (by linarith [hy.1] : -3 ≤ y), he⟩
    have h1 : y = 3 + 12 * ((i : ℕ) : ℝ) := hφ' he
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith [hy.2]
  refine mk_eq_zero_of_forkStrands hn hψ hψ' hφ hμ hu hu₀ hu₁ (b := b) ha₀ ha₁ s.injective
    (fun z hz hz' => ?_) (fun p hp hp' h => ?_) (fun i l hl => ?_) (fun l => ?_)
    fun p hp hb hc h => ?_
  · by_cases h : z.1 ∈ standardHalfBall
    · have h1 := Set.ext_iff.1 hP.1 (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z)
      rw [hinj.mem_set_image] at h1
      rw [mem_forkStrands_iff_mem_wallStrands (by omega) b ha h]
      exact ⟨fun h2 => (h1.1 ⟨h2, mem_image_of_mem _ h⟩).1, fun h2 => (h1.2 ⟨h2, h⟩).1⟩
    · have h1 : (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z).1 ∉
        Prod.map ψ φ '' standardHalfBall := fun h1 => h (hΦ.mem_set_image.1 h1)
      rw [← hfr z hz hz' h]
      exact ⟨fun h2 => (hW.1.superset ⟨h2, h1⟩).1, fun h2 => (hW.1.subset ⟨h2, h1⟩).1⟩
  · by_cases h1 : p ∈ standardHalfBall
    · obtain ⟨q, hq, -⟩ := hP.2.1.subset ⟨h, mem_image_of_mem _ h1⟩
      exact hq.1
    · exact hv p hp hp' h1 (hW.2.1.superset ⟨h, fun h2 => h1 (hΦ.mem_set_image.1 h2)⟩).1
  · refine ((hW.2.2 l).subset ⟨hs i l hl, fun h => (ha i).not_ge ?_⟩).1
    exact (le_abs_self _).trans ((mem_standardHalfBall_iff le_rfl).1 (hΦ.mem_set_image.1 h)).2.1
  · exact ((hP.2.2 (s l)).superset (mem_image_of_mem _
      ⟨⟨l, rfl, rfl⟩, openHalfBall_subset (wallCore_subset (wallPoint_mem_wallCore l))⟩)).1
  · by_cases h1 : p ∈ Prod.map ψ φ '' standardHalfBall
    · exact image_mono (fun q hq => hq.2.1) h1
    · obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨i, hi⟩ := hcons x.1 ⟨x, (hW.1.superset ⟨hx, h1⟩).1, rfl⟩ hb hc h
      have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      exact ⟨_, (by linarith : -3 ≤ 3 + 12 * ((i : ℕ) : ℝ)), hi.symm⟩

end FurtherTheorems.SLnInjective
