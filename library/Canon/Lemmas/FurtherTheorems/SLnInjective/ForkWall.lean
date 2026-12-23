/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkEnds
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkRow
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkVertex

/-!
# A fork at a boundary edge

Let the tangle over a face join two neighbouring strands through the port of a boundary side with
two legs of a vertex beside this port.  In a half-disc which widens from the strip of the two
strands to the vertex, the web shows a vertex near a wall two legs of which turn and come back to
the wall.  As the states there are highest, the web is zero in the stated skein module.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.mem_frames_fork_iff`: the picture of the web.
* `FurtherTheorems.SLnInjective.IsRefilled.mk_eq_zero_of_fork`: the class of the web is zero.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Skein Skein.WebPicture Skein.FramedWeb Surface TangleB TangleB.Curve
  CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : Fin 3 → ℝ}
  {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3} {N j : ℕ} {T : Strip N j 2} {a : Fin 2 → ℝ}
  {g : ℝ → ℝ → ℝ} {b : Fin 2 → Bool} {x : Bool} {st : Fin 2 → Fin n}

/-- Near the edge the web consists of the two strands of the strip. -/
theorem HasWallLegs.mem_frames_forkCoords_iff (hL : HasWallLegs o (T.disc k (1 / 160) (κ f))
      (T.height (ε k)) (strandPos 2) (strandPos 2) b st W) (hb : ∀ i, b i = !x) (hj : j + 2 ≤ N)
    (hg : T.IsFunnel k n a g)
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hz : z.1.1.1 0 < 1 / 2) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε k))) z ∈ W.frames ↔
      ∃ i : Fin 2, tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k ε g (p.1.1, p.2)) z ∈
          upRay !₂[1 / 16 * z.1.1.1 0, portPlace k - 1 + a i / 4, 0]
            (dirSign (!x) • !₂[1, 0, 0]) := by
  have hs : ∀ i : Fin 2, strandPos 2 i ∈ Icc (-1 : ℝ) 1 := fun i => by
    fin_cases i <;> norm_num [strandPos]
  have hp : ∀ i : Fin 2, T.place k (strandPos 2 i) = portPlace k - 1 + a i / 4 := fun i => by
    rw [hg.strand_eq hj, Strip.place, T.squeeze_eq _ (hs i)]
  have h := hL.mem_frames_iff_of_near (H := T.forkLevel k ε) (ψ := funnelDisc (κ f) (1 / 16) g)
    (φ := T.forkHeight (ε k)) (α := 10) (β := N / 2) (β₀ := -(N / 2 * a 0) - 1 / 2) (γ := 1 / 12)
    (γ₀ := -3 / 4) (d := 1 / 2) (r' := 1 / 16) (by norm_num)
    (isUpCoords_portCoords (by norm_num) ((T.contDiff_place k).1.comp contDiff_snd)
      (fun _ => (T.contDiff_place k).2) (T.isHeightChange_height _) (T.contDiff_forkLevel k ε))
    (fun i t ht => ?_) (by norm_num) (by norm_num) (fun x => rfl) (g := g)
    (fun t ht y => ?_) (fun h => ?_) (by norm_num) hz
  · simp only [h, hb, hp]
    rfl
  · have h0 := smoothTransition.nonneg (5 / 2 - t)
    have h1 := smoothTransition.le_one (5 / 2 - t)
    have h2 : |T.mid + T.scale * strandPos 2 i| ≤ 1 / 4 := by
      have hl : j + i < N := by omega
      rw [← T.strand i ⟨j + i, hl⟩ rfl]
      exact abs_strandPos_div_le _
    have h3 : T.height (ε k) (strandPos 2 i * smoothTransition (5 / 2 - t)) =
        ε k * T.mid + T.scale * (strandPos 2 i * smoothTransition (5 / 2 - t)) := by
      rw [Strip.height, T.squeeze_eq]
      constructor <;> nlinarith [(hs i).1, (hs i).2]
    rw [h3, Strip.forkLevel, smoothTransition.zero_of_nonpos (x := 64 * _ - 2) (by linarith), hp,
      hg.strand_eq hj, heightTilt_port_of_le ε k h2,
      show 5 / 2 - 160 * (1 / 160 * t) = 5 / 2 - t by ring]
    ring
  · rw [hg.near t (by linarith)]
    ring_nf
  · rw [Strip.forkHeight]
    ring_nf

section Refilled

variable {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} [DecidableEq F]
  {X : ∀ f, FaceTangle n (portWord (w f))} {P : List (ℝ × Bool)} {m c : ℕ} {A : FramedTangleB m c}
  {W₁ W₂ : FramedWeb (𝓡∂ 2) S n} {T : Strip (w f k).length j 2} {u : S → ℝ}

/-- Away from the edge the moved web is given by the picture over the face. -/
theorem IsRefilled.mem_frames_forkCoords_iff (hk : IsFaceCharts o lam κ)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) (h : IsRefilled lam κ ε w X f P A W)
    (hg : T.IsFunnel k n a g) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hu₁ : ∀ s y, 1 / 64 < s → T.forkLevel k (ε f) s y = heightTilt (ε f) y + u (κ f !₂[s, y]))
    (hW₁ : W₁.frames = tangentPairMap (heightShear hu) '' W.frames)
    (hW₂ : AgreeOutside (Prod.map (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) ''
      {p | p.1.1 0 < 3}) W₁ W₂)
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hz : 3 / 10 ≤ z.1.1.1 0) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) z ∈ W₂.frames ↔
      tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k (ε f) g (p.1.1, p.2)) z ∈
          facePicture n (w f) P A := by
  have h1 := h.mem_frames_heightShear_iff (ψ := funnelDisc (κ f) (1 / 16) g) hk hu hW₁
    (d := 1 / 64) (by norm_num) (r := 1 / 16) (by norm_num) (fun _ _ => rfl)
    (Strip.isUpCoords_forkCoords (ε := ε f) hg).contDiff hu₁ (z := z) (by linarith)
  refine Iff.trans ?_ h1
  -- the point is not in the half-disc of the strip
  have h2 : Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k)) z.1 ∉
      Prod.map (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) '' {p | p.1.1 0 < 3} := by
    rintro ⟨p, hp, he⟩
    have h2 : κ f !₂[1 / 160 * p.1.1 0, T.place k (p.1.1 1)] =
      κ f !₂[1 / 16 * z.1.1.1 0, g (z.1.1.1 0) (z.1.1.1 1)] := congrArg Prod.fst he
    have h3 : 0 < 1 / 16 * z.1.1.1 0 := by linarith
    rcases (show 0 ≤ p.1.1 0 from p.1.2).eq_or_lt with h4 | h4
    · refine hk.notMem_boundary (f := f)
        (p := !₂[1 / 16 * z.1.1.1 0, g (z.1.1.1 0) (z.1.1.1 1)]) h3 ?_
      rw [← h2]
      exact (hk.mem_boundary_iff hfk (p := !₂[1 / 160 * p.1.1 0, T.place k (p.1.1 1)])
        (by show 0 ≤ 1 / 160 * p.1.1 0; rw [← h4, mul_zero])
        ((T.abs_place_sub_lt k _).trans (by norm_num))).2
          (by show 1 / 160 * p.1.1 0 = 0; rw [← h4, mul_zero])
    · have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (hk.injOn f (show 0 < 1 / 160 * p.1.1 0 by positivity) h3 h2)
      have h6 : 1 / 160 * p.1.1 0 = 1 / 16 * z.1.1.1 0 := h5
      linarith [show p.1.1 0 < 3 from hp]
  have h3 := Set.ext_iff.1 hW₂.1 (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) z)
  exact ⟨fun h => (h3.2 ⟨h, h2⟩).1, fun h => (h3.1 ⟨h, h2⟩).1⟩

/-- **The picture of the moved web at a port** with a fork: inside the half-ball there is the
vertex, and outside there are the strands of the fork. -/
theorem IsRefilled.mem_frames_fork_iff (hn : n = 2 ∨ n = 3) (hk : IsFaceCharts o lam κ)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) {Q : List (ℝ × Bool)} (hQ : ∀ p ∈ Q, p.1 ≤ -5)
    (h : IsRefilled lam κ ε w X f ((portPlace k - 1, !x) :: Q) A W) (hj : j + 2 ≤ (w f k).length)
    (hg : T.IsFunnel k n a g) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hu₁ : ∀ s y, 1 / 64 < s → T.forkLevel k (ε f) s y = heightTilt (ε f) y + u (κ f !₂[s, y]))
    (hW₁ : W₁.frames = tangentPairMap (heightShear hu) '' W.frames)
    (hW₂ : AgreeOutside (Prod.map (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) ''
      {p | p.1.1 0 < 3}) W₁ W₂)
    (hL : HasWallLegs o (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) (strandPos 2) (strandPos 2)
      b st W₂) (hb : ∀ i, b i = !x)
    (hx : ∀ (i : Fin 2) (l : Fin (w f k).length), (l : ℕ) = j + i → (w f k).get l = !x)
    -- the picture over the face
    (hA : ∀ y : TangentPair (𝓡 3) Space, 1 / 8 ≤ y.1 0 → y.1 0 < 3 → portPlace k - 5 / 4 < y.1 1 →
      y.1 1 < portPlace k + 3 / 8 →
      (∀ l : Fin (w f k).length, j + 2 ≤ (l : ℕ) → y.1 1 < strandPlace k (w f k).length l) →
      (∀ l : Fin (w f k).length, (l : ℕ) < j → y.1 0 ≤ 9 / 8 →
        y.1 1 = strandPlace k (w f k).length l → 0 < y.1 2) → y.1 2 ≠ -1 / 2 →
      (y ∈ facePicture n (w f) ((portPlace k - 1, !x) :: Q) A ↔
        (∃ i : Fin 2, ∃ t ∈ Icc 0 (forkEnd i), y ∈ upRay (faceArc (portPlace k - 1) (a i)
          (legPlace n i) i t) (dirSign x • deriv (faceArc (portPlace k - 1) (a i)
            (legPlace n i) i) t)) ∨
        ∃ l : Fin n, (l : ℕ) + 2 < n ∧ y ∈ upRay !₂[y.1 0, portPlace k - 1 + strandPos n l / 4, 0]
          (dirSign x • !₂[1, 0, 0])))
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hz : z.1.1.1 0 < 48)
    (hz' : -3 ≤ z.1.2) :
    (z.1 ∈ standardHalfBall → (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) z ∈ W₂.frames ↔
          z ∈ vertexNearWall n x)) ∧
      (z.1 ∉ standardHalfBall → (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) z ∈ W₂.frames ↔
          z ∈ forkStrands n x a)) := by
  obtain ⟨hg0, hg1⟩ := hg.lt_place hj
  have hz0 : 0 ≤ z.1.1.1 0 := z.1.1.2
  obtain ⟨y, hy⟩ : ∃ y, y = tangentPairMap (J' := 𝓡 3)
    (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k (ε f) g (p.1.1, p.2)) z := ⟨_, rfl⟩
  have hy0 : y.1 0 = 1 / 16 * z.1.1.1 0 := by rw [hy]; rfl
  have hy1 : y.1 1 = g (z.1.1.1 0) (z.1.1.1 1) := by rw [hy]; rfl
  have hy2 : y.1 2 = T.forkCoords k (ε f) g (z.1.1.1, z.1.2) 2 := by rw [hy]; rfl
  have hyI := hg.mem_Ioo (z.1.1.1 0) (z.1.1.1 1)
  rw [← hy1] at hyI
  -- the picture in the coordinates of the face
  have hfr : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) z ∈ W₂.frames ↔
      y.1 0 ≤ 3 / 16 ∧ y ∈ oriented x (upFan n (portPlace k - 1)) ∨
      (∃ i : Fin 2, ∃ t ∈ Ioc 3 (forkEnd i), y ∈ upRay (faceArc (portPlace k - 1) (a i)
        (legPlace n i) i t) (dirSign x • deriv (faceArc (portPlace k - 1) (a i)
          (legPlace n i) i) t)) ∨
      3 / 16 < y.1 0 ∧ ∃ l : Fin n, (l : ℕ) + 2 < n ∧
        y ∈ upRay !₂[y.1 0, portPlace k - 1 + strandPos n l / 4, 0] (dirSign x • !₂[1, 0, 0]) := by
    rcases lt_or_ge (z.1.1.1 0) 2 with hz2 | hz2
    · have h3 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) z ∈ W₂.frames ↔
          (∃ i : Fin 2, y ∈ upRay !₂[y.1 0, portPlace k - 1 + a i / 4, 0]
            (dirSign (!x) • !₂[1, 0, 0])) ∨ y ∈ oriented x (upFan n (portPlace k - 1)) := by
        rcases lt_or_ge (z.1.1.1 0) (1 / 2) with hz3 | hz3
        · rw [hL.mem_frames_forkCoords_iff hb hj hg hz3, ← hy, ← hy0]
          refine (or_iff_left fun h4 => ?_).symm
          linarith [(mem_oriented_upFan_iff.1 h4).1]
        · rw [h.mem_frames_forkCoords_iff hk hfk hg hu hu₁ hW₁ hW₂ (by linarith), ← hy,
            mem_facePicture_fork_iff hQ hx (by linarith) hyI.1 hyI.2 fun l hl hyl => ?_]
          · refine or_congr_left (exists_congr fun i => ?_)
            have hl : j + i < (w f k).length := by omega
            rw [← hg.place i ⟨j + i, hl⟩ rfl]
            exact ⟨fun ⟨l, h4, h5⟩ => Fin.ext (b := ⟨j + i, hl⟩) h4 ▸ h5, fun h4 => ⟨_, rfl, h4⟩⟩
          · rcases le_or_gt (z.1.1.1 0) (3 / 4) with hz4 | hz4
            · rw [hy1, hg.near _ hz4] at hyl
              exact absurd (add_left_cancel hyl).symm (T.other l hl _).1
            · rcases lt_or_ge (l : ℕ) j with hlj | hlj
              · rw [hy2]
                exact (Strip.forkCoords_pos (p := (z.1.1.1, z.1.2)) hj hz' hz4.le (by linarith) hlj
                  (hy1.symm.trans hyl)).ne'
              · have h4 : j + 1 < (l : ℕ) := by
                  have h5 := hl 0
                  have h6 := hl 1
                  simp at h5 h6
                  omega
                exact absurd (hy1.symm.trans hyl) (hg.lt_strandPlace _ _ l h4).ne
      rw [h3, exists_mem_upRay_iff_faceArc (b := legPlace n) (by linarith) (by linarith),
        and_iff_right (by linarith), or_comm]
      exact or_congr_right (or_iff_left fun h4 => by linarith [h4.1]).symm
    · rw [h.mem_frames_forkCoords_iff hk hfk hg hu hu₁ hW₁ hW₂ (by linarith), ← hy,
        hA y (by linarith) (by linarith) hyI.1 hyI.2 (fun l hl => ?_) (fun l hl hy3 hyl => ?_) ?_,
        exists_faceArc_iff hn (by linarith)]
      · rw [hy2]
        exact (Strip.lt_forkCoords (p := (z.1.1.1, z.1.2)) hj hz' (by linarith)).ne'
      · rw [hy1]
        exact hg.lt_strandPlace _ _ l hl
      · rw [hy2]
        exact Strip.forkCoords_pos (p := (z.1.1.1, z.1.2)) hj hz' (by linarith) (by linarith) hl
          (hy1.symm.trans hyl)
  have hy0' : y.1 0 = z.1.1.1 0 / 16 := by rw [hy0, one_div_mul_eq_div]
  constructor
  · intro hzB
    have h3 : z.1.1.1 0 ≤ 3 := le_of_abs_le (hzB.1 0)
    rw [hfr, Strip.mem_vertexNearWall_iff (ε := ε f) hj hg, ← hy, and_iff_right (by linarith)]
    refine or_iff_left ?_
    rintro (⟨i, t, ht, h4⟩ | ⟨h4, -⟩)
    · have h5 : y.1 0 = forkDist i t / 16 := congrArg (fun p : Space => p 0) (fst_of_mem_upRay h4)
      have h6 : forkEnd i - 3 ≤ t := by
        by_contra! h6
        linarith [lt_forkDist (i := i) (m := 3) (t := t) ht.1 (by linarith)]
      rw [(faceArc_of_ge _ _ _ i h6).1] at h4
      have h7 : y.1 1 = portPlace k - 1 + a i / 4 :=
        congrArg (fun p : Space => p 1) (fst_of_mem_upRay h4)
      rw [hy1, ← hg.strand (z.1.1.1 0) i] at h7
      have h8 := (strictMono_of_deriv_pos (hg.deriv_pos _)).injective h7
      linarith [hg0 i, le_of_abs_le (hzB.1 1)]
    · linarith
  · intro hzB
    rw [hfr, Strip.mem_forkStrands_iff_of_notMem (ε := ε f) hn hj hg hzB, ← hy, ← hy0',
      or_iff_right, show 3 / 16 < y.1 0 ↔ 3 < z.1.1.1 0 by
        rw [hy0']
        constructor <;> intro <;> linarith]
    rintro ⟨h3, h4⟩
    rw [hy, ← Strip.mem_vertexNearWall_iff hj hg, vertexNearWall, mem_oriented_iff] at h4
    simp only [mem_iUnion, ← mem_oriented_iff] at h4
    obtain ⟨l, h4⟩ := h4
    obtain ⟨t, ht, h5, h6, h7⟩ := exists_of_mem_oriented_halfCurve
      (fun t (ht : 1 ≤ t) => zero_le_one.trans ht) h4
    have h8 := fan_mem (sub_nonneg.2 ht)
    refine hzB ⟨Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [h6, abs_mul, abs_of_nonneg h8.1]
      exact (mul_le_one₀ (abs_strandPos_lt_one l).le h8.1 h8.2).trans (by norm_num)
    · rw [h7]
      norm_num

/-- **A fork at a boundary edge.**  Let the tangle over the face `f` begin with caps between two
neighbouring strands through the port of the boundary side `k` and two legs of a vertex beside this
port.  Then the class of the web is zero. -/
theorem IsRefilled.mk_eq_zero_of_fork [T2Space S] {R : Type*} [CommRing R] {q : Rˣ}
    (hn : n = 2 ∨ n = 3) (hk : IsFaceCharts o lam κ) (hfk : lam.IsBoundaryEdge (lam.side f k))
    (he : |ε f k| = 1) {Q L M : List (ℝ × Bool)} {a b : List Bool} {i : ℕ} (hi : i + 2 = n)
    (hQ : IsVertexRow Q) (hQ5 : ∀ p ∈ Q, p.1 ≤ -5) (hrow : rowPlaces n (w f) Q =
      L ++ endPlaces (w f k).length (portPlace k) (w f k).get ++ M)
    (hD : (endPlaces (w f k).length (portPlace k) (w f k).get).map Prod.snd = a ++ [x, x] ++ b)
    (hM : ∀ p ∈ M, 4 - portPlace k < p.1) {v : List Bool} (hc : L.map Prod.snd ++
      (a ++ (List.replicate i (!x) ++ b)) ++ M.map Prod.snd = v) {g : FT.of v ⟶ FT.of []}
    (h : IsRefilled lam κ ε w X f ((portPlace k - 1, !x) :: Q) A W)
    (hm : FT.IsMember (((FT.of (L.map Prod.snd) ◁ sideFork x i a b) ▷ FT.of (M.map Prod.snd)) ≫
      eqToHom (congrArg FT.of hc) ≫ g) A) : StatedSLnSkein.mk o R q W = 0 := by
  have hn2 : 2 ≤ n := by omega
  -- the tangle
  obtain ⟨hj, m', c', A', hA', hmA', hover, hwk, hpic⟩ :=
    exists_isOver_fork hi hQ hQ5 hrow hD hM hc g
  obtain ⟨W', hWW', hW'⟩ := h.exists_isotopic_of_class hk hm hA' hmA' hover
  rw [StatedSLnSkein.mk_eq_of_isotopic hWW']
  -- the coordinates
  obtain ⟨T⟩ := nonempty_strip two_pos hj
  obtain ⟨g, hg⟩ := T.exists_isFunnel (n := n) (by omega) hj k (a := fun i => 4 *
    (strandPlace k (w f k).length ⟨b.length + i, by omega⟩ - portPlace k + 1)) fun i l hl => by
      rw [show l = ⟨b.length + i, by omega⟩ from Fin.ext hl]
      ring
  obtain ⟨hψ, hψ'⟩ := hk.isOrientedHalfDisc_funnelDisc hfk (r := 1 / 16) (by norm_num) hg.contDiff
    hg.deriv_pos fun y => by
      rw [hg.near 0 (by norm_num)]
      exact (T.abs_place_sub_lt k _).trans (by norm_num)
  obtain ⟨u', hu', hu₀', hu₁'⟩ := exists_raise_funnelDisc hk hψ
  -- the moved web
  obtain ⟨u, hu, W₁, W₂, v, st, hu₁, hf₁, hv₁, hW₂, hL, hst, hmk⟩ :=
    hW'.exists_forkLevel hk hn2 hfk he q hj T
  have hfr := fun z hz hz' => hW'.mem_frames_fork_iff (z := z) hn hk hfk hQ5 hj hg hu hu₁ hf₁ hW₂ hL
    (fun i => hwk i _ rfl) hwk hpic hz hz'
  have hv := hW'.mem_vertices_fork_iff hk hfk hQ5 hj hg hu hu₁ hv₁ hW₂ hL
  have hφ := Strip.isHeightChange_forkHeight (T := T) (ε f k)
  have hL' := fun (p : S × ℝ) hp hpb hpc (hph : p.2 ∈ T.forkHeight (ε f k) '' Ici (-3)) =>
    hL.exists_eq_fork hk hfk hj hg (p := p) hp hpb hpc (image_subset_range _ _ hph)
  have h1 : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall := by
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, by norm_num⟩ <;>
      rw [coe_halfPoint zero_le_one] <;> norm_num
  rw [hmk, mk_eq_zero_of_forkVertex hn hψ hψ' hφ
    (fun h hh => Strip.forkHeight_eq (T := T) (ε f k) hh) hu' hu₀' (fun x _ => hu₁' x)
    ((hg.lt_place hj).1 0) (hg.lt_place hj).2 ⟨?_, ?_, fun l => ?_⟩
    (fun z hz hz' => (hfr z hz hz').2) (fun p _ _ hp hpv => hp ((hv p).1 hpv ▸ h1))
    (fun i l hl => ?_) hL', smul_zero]
  · refine inter_pairsOver_of_mem_iff (fun b _ => ?_) fun z hz => (hfr z ?_ hz.2.1).1 hz
    · let L : ModelVec →ₗ[ℝ] ModelVec := (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k))) b :
          ModelVec →L[ℝ] ModelVec).toLinearMap
      have h5 : Function.Injective L := injective_mfderiv_wallChart hψ hφ b
      have h6 : Function.Surjective L := LinearMap.injective_iff_surjective.1 h5
      exact h6
    · exact (le_of_abs_le (hz.1 0)).trans_lt (by norm_num)
  · ext p
    constructor
    · rintro ⟨hp, q, hq, rfl⟩
      exact ⟨q, ⟨(hv q).1 hp, hq⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨(hv q).2 hq, q, hq', rfl⟩
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨hp, q, hq, rfl⟩
    obtain ⟨hpc, hpb⟩ := states_subset W₂ hp
    obtain ⟨i, hi⟩ := hL' _ hpc hpb (connectedComponentIn_eq
      (hψ.mem_connectedComponentIn_boundary ((hψ.2.2.2 _).1 hpb))).symm ⟨q.2, hq.2.1, rfl⟩
    have h2 := congrArg Prod.fst ((hψ'.prodMap (strictMono_of_deriv_pos hφ.2).injective) hi)
    have h3 := hq.1 1
    rw [h2, coe_halfPoint le_rfl] at h3
    exact absurd (le_of_abs_le h3) ((hg.lt_place hj).1 i).not_ge
  · have h2 := hL.mem_states_fork hj hg i
    rwa [show st i = l from Fin.ext (by have := hst i; omega)] at h2

end Refilled

end FurtherTheorems.SLnInjective
