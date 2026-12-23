/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeTransverse
import Canon.Lemmas.FurtherTheorems.SLnInjective.FewerPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPort
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Topology.FinitePieces

/-!
# The points of a web in standard position on the edges

A web in standard position has, on every side of every face, one point for each strand at the port,
and it is transverse to the interior edges.

## Main results

* `FurtherTheorems.SLnInjective.heightTilt_port`: the heights at a port.
* `FurtherTheorems.SLnInjective.IsPlaced.mem_side_iff`: the points on a side of a face.
* `FurtherTheorems.SLnInjective.IsPlaced.sidePoints_eq`: their number.
* `FurtherTheorems.SLnInjective.IsPlaced.isTransverse`: transversality.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.WebPicture Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The places of parallel strands are within `1` of the origin. -/
theorem abs_strandPos_lt {N : ℕ} (j : Fin N) : |strandPos N j| < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast j.pos
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [strandPos, abs_lt, lt_div_iff₀ hN, div_lt_iff₀ hN]
  constructor <;> linarith

/-- The places of parallel strands are different. -/
theorem strandPos_injective (N : ℕ) : Injective (strandPos N) := fun i j h => by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  rw [strandPos, strandPos, div_left_inj' hN] at h
  exact Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = j))

/-- The heights at a port. -/
theorem heightTilt_port_of_le (ε : Fin 3 → ℝ) (k : Fin 3) {s : ℝ} (hs : |s| ≤ 1 / 4) :
    heightTilt ε (portPlace k + s) = ε k * s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [heightTilt, Finset.sum_eq_single k]
  · rw [add_sub_cancel_left, portTilt, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · intro l _ hl
    have h3 : 1 / 2 ≤ |portPlace k + s - portPlace l| := by
      rw [le_abs]
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hl
        | (simp only [portPlace]; norm_num; first | (left; linarith) | (right; linarith))
    rw [portTilt, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- The strands at a port are within `1/4` of it. -/
theorem abs_strandPos_div_le {N : ℕ} (j : Fin N) : |strandPos N j / 4| ≤ 1 / 4 := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith [abs_strandPos_lt j]

/-- The heights of the strands at a port. -/
theorem heightTilt_port (ε : Fin 3 → ℝ) (k : Fin 3) {N : ℕ} (j : Fin N) :
    heightTilt ε (portPlace k + strandPos N j / 4) = ε k * (strandPos N j / 4) :=
  heightTilt_port_of_le ε k (abs_strandPos_div_le j)

/-- Every point of the window at a port is reached by the squeezed plane. -/
theorem exists_toPort_eq {k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (h1 : p 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ v, toPort k v = p := by
  refine ⟨!₂[Real.tan (Real.pi * p 0), Real.tan (Real.pi * (p 1 - portPlace k))], ?_⟩
  ext i
  fin_cases i
  · exact squeeze_tan h0
  · show portPlace k + squeeze _ = p 1
    exact (congrArg (portPlace k + ·) (squeeze_tan h1)).trans (by ring)

/-- The points under the oriented framed points of a curve. -/
theorem exists_mem_oriented_framedPoints {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] (b : Bool) (γ : ℝ → TangentBundle J M) (s : Set ℝ)
    (p : M) : (∃ x ∈ oriented b (framedPoints γ s), x.1 = p) ↔ ∃ t ∈ s, (γ t).proj = p := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases b
    · obtain ⟨t, ht, a, b, c, -, -, h⟩ := hx
      exact ⟨t, ht, (congrArg Sigma.fst h).symm⟩
    · obtain ⟨t, ht, a, b, c, -, -, rfl⟩ := hx
      exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    cases b
    · refine ⟨⟨(γ t).proj, -((1 : ℝ) • curveVelocity γ s t), (1 : ℝ) • (γ t).2 +
        (0 : ℝ) • curveVelocity γ s t⟩, ⟨t, ht, 1, 1, 0, one_pos, one_pos, ?_⟩, rfl⟩
      rw [neg_neg]
    · exact ⟨_, ⟨t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- The points of the half-plane. -/
theorem val_halfPoint {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : (halfPoint t a).1 = !₂[t, a] := by
  ext i
  fin_cases i
  · exact max_eq_left ht
  · rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E} {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {v : F → List Bool} {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3}

/-- A strand passes through the window at its port. -/
theorem strandPos_mem_Ioo {N : ℕ} (j : Fin N) : strandPos N j / 4 ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) := by
  have h := abs_lt.1 (abs_strandPos_lt j)
  constructor <;> linarith

/-- The points of the window at a port of the closed half-plane. -/
theorem port_mem {k : Fin 3} {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8)) :
    (!₂[t, portPlace k + s] : EuclideanSpace ℝ (Fin 2)) ∈
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ |p 1 - portPlace k| < 1 / 2} :=
  ⟨ht, by simpa using (abs_lt.2 hs).trans (by norm_num)⟩

/-- **The points of a placed web on a side of a face.** -/
theorem IsPlaced.mem_side_iff (hk : IsFaceCharts o lam κ) (h : IsPlaced lam κ ε w v W)
    {p : S × ℝ} : p ∈ W.carrier ∧ p.1 ∈ lam.edgeSet (lam.side f k) ↔
      ∃ j : Fin (w f k).length, (κ f !₂[0, portPlace k + strandPos _ j / 4],
        ε f k * (strandPos _ j / 4)) = p := by
  have hpic := h.inter_pairsOver hk f k
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxe⟩
    obtain ⟨s, hs, hp⟩ := h.exists_eq_port hk (mem_image_of_mem _ hx) hxe
    have hxB : x ∈ W.frames ∩ pairsOver (halfThickChart (κ f) (ε f) ''
        {p | p.1.1 ∈ portWindow k (3 / 16)}) := by
      refine ⟨hx, (halfPoint 0 (portPlace k + s), x.1.2 - heightTilt (ε f) (portPlace k + s)), ?_,
        Prod.ext (hp.symm ▸ by simp [halfThickChart, val_halfPoint le_rfl])
          (by simp [halfThickChart, val_halfPoint le_rfl])⟩
      rw [mem_ofPred_eq, val_halfPoint le_rfl]
      exact ⟨by simp, by simpa using abs_lt.2 hs⟩
    rw [hpic] at hxB
    obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hxB
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    obtain ⟨t, ht, hy1⟩ := (exists_mem_oriented_framedPoints _ _ _ y.1).1 ⟨y, hj, rfl⟩
    replace hy1 : y.1 = (halfPoint t (strandPlace k _ j), 0) := hy1.symm
    have hκ : κ f !₂[t, strandPlace k _ j] = κ f !₂[0, portPlace k + s] := by
      rw [← hp]
      simp [tangentPairMap, halfThickChart, hy1, val_halfPoint (show 0 ≤ t from ht)]
    have he := hk.injOn_port f k (port_mem ht (strandPos_mem_Ioo j)) (port_mem le_rfl hs) hκ
    obtain rfl : t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) he
    refine ⟨j, Prod.ext (hκ.symm ▸ hp).symm ?_⟩
    have h2 : (halfThickChart (κ f) (ε f) y.1).2 = ε f k * (strandPos (w f k).length j / 4) := by
      rw [hy1, halfThickChart, val_halfPoint le_rfl]
      simp [strandPlace, heightTilt_port]
    exact h2.symm
  · rintro ⟨j, rfl⟩
    have hj := strandPos_mem_Ioo j
    refine ⟨?_, hk.apply_mem_edgeSet f k (by constructor <;> linarith [hj.1, hj.2])⟩
    obtain ⟨y, hy, hy1⟩ := (exists_mem_oriented_framedPoints ((w f k).get j)
      (halfCurve (fun t => t) (fun _ => strandPlace k _ j) fun _ => 0) (Ici 0)
        (halfPoint 0 (strandPlace k _ j), 0)).2 ⟨0, self_mem_Ici, rfl⟩
    have hm := (hpic.symm.subset (mem_image_of_mem _ ⟨mem_iUnion.2 ⟨j, hy⟩, ?_⟩)).1
    · refine ⟨_, hm, Prod.ext ?_ ?_⟩
      · simp [tangentPairMap, halfThickChart, hy1, val_halfPoint le_rfl, strandPlace]
      · simp [tangentPairMap, halfThickChart, hy1, val_halfPoint le_rfl, strandPlace,
          heightTilt_port]
    · show y.1.1.1 ∈ portWindow k (3 / 16)
      rw [hy1, val_halfPoint le_rfl]
      exact ⟨by simp, by simpa [strandPlace] using abs_lt.2 hj⟩

/-- **The number of points of a placed web on a side of a face.** -/
theorem IsPlaced.ncard_side (hk : IsFaceCharts o lam κ) (h : IsPlaced lam κ ε w v W) (f : F)
    (k : Fin 3) : {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side f k)}.ncard = (w f k).length := by
  have he : {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side f k)} =
      range fun j : Fin (w f k).length => (κ f !₂[0, portPlace k + strandPos _ j / 4],
        ε f k * (strandPos _ j / 4)) := ext fun p => h.mem_side_iff hk
  rw [he, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  intro i j hij
  have h1 := hk.injOn_port f k (port_mem le_rfl (strandPos_mem_Ioo i))
    (port_mem le_rfl (strandPos_mem_Ioo j)) (congrArg Prod.fst hij)
  have h2 : portPlace k + strandPos (w f k).length i / 4 =
      portPlace k + strandPos (w f k).length j / 4 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h1
  exact strandPos_injective _ (by linarith)

/-- **The number of points of a placed web on the sides of the faces.** -/
theorem IsPlaced.sidePoints_eq [Fintype F] (hk : IsFaceCharts o lam κ)
    (h : IsPlaced lam κ ε w v W) : sidePoints lam W = strandNumber w :=
  Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => h.ncard_side hk f k

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A connected set of points of interior edges is on one edge. -/
theorem mem_edgeSet_of_connectedComponentIn {e : E} (he : ¬ lam.IsBoundaryEdge e) {x y : S}
    (hx : x ∈ lam.edgeSet e) (hy : y ∈ lam.interiorEdgeSet)
    (h : connectedComponentIn lam.interiorEdgeSet x = connectedComponentIn lam.interiorEdgeSet y) :
    y ∈ lam.edgeSet e := by
  have := lam.finite_edges
  have hxA : x ∈ lam.interiorEdgeSet := mem_iUnion.2 ⟨⟨e, he⟩, hx⟩
  exact FinitePieces.subset_of_inter_nonempty (C := fun e : {e // ¬ lam.IsBoundaryEdge e} =>
    lam.edgeSet e.1) (fun e => lam.isClosed_edgeSet e.1)
    (fun e e' hne => lam.edgeSet_disjoint fun h => hne (Subtype.ext h))
    (isPreconnected_connectedComponentIn (x := x)) (connectedComponentIn_subset _ _) (i := ⟨e, he⟩)
    ⟨x, mem_connectedComponentIn hxA, hx⟩ (h ▸ mem_connectedComponentIn hy)

/-- The distance from an interior edge is a smooth function near its port. -/
theorem IsFaceCharts.exists_distance (hk : IsFaceCharts o lam κ)
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) : ∃ U : Set S, IsOpen U ∧ ∃ φ : S → ℝ,
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ U ∧ lam.interiorEdgeSet ∩ U = {z ∈ U | φ z = 0} ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), p 0 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
        p 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → κ f p ∈ U ∧ φ (κ f p) = p 0 := by
  have hwall : IsOrientedWallDisc o lam.interiorEdgeSet fun v => κ f (toPort k v) :=
    ⟨fun v => (hk.preservesAt_toPort hb v).1, fun v => (hk.preservesAt_toPort hb v).2,
      (hk.injective_toPort hb).injOn, hk.toPort_mem_interiorEdgeSet_iff hb⟩
  obtain ⟨e, hes, het, hec, hsm, hsm'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (f := fun v => κ f (toPort k v)) isOpen_univ (hk.injective_toPort hb).injOn
      fun v _ => hwall.isLocalDiffeomorphAt v
  have hleft : ∀ v, e.symm (κ f (toPort k v)) = v := fun v => by
    have := e.left_inv (x := v) (hes ▸ mem_univ v)
    rwa [hec] at this
  refine ⟨e.target, e.open_target, fun z => squeeze (e.symm z 0), ?_, ?_, fun p h0 h1 => ?_⟩
  · exact (contDiff_squeeze.comp (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).contMDiff.comp_contMDiffOn hsm'
  · ext z
    rw [inter_comm]
    refine and_congr_right fun hz => ?_
    rw [het, image_univ] at hz
    obtain ⟨v, rfl⟩ := hz
    dsimp only
    rw [hk.toPort_mem_interiorEdgeSet_iff hb, hleft]
    exact ⟨fun h => by rw [h, squeeze_zero], fun h => strictMono_squeeze.injective
      (h.trans squeeze_zero.symm)⟩
  · obtain ⟨v, rfl⟩ := exists_toPort_eq h0 h1
    refine ⟨het ▸ ⟨v, mem_univ v, rfl⟩, ?_⟩
    dsimp only
    rw [hleft]
    rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The upward direction in the thickened coordinates of a face. -/
theorem mfderiv_thickChart_up {c : EuclideanSpace ℝ (Fin 2) → S} {η : Fin 3 → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ c !₂[p 0, p 1]) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart c η) p
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) (0, 1) := by
  let l : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => p + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hl : HasMFDerivAt 𝓘(ℝ) (𝓡 3) l 0 (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).const_add p
    rw [one_smul] at h0
    exact h0.hasFDerivAt.hasMFDerivAt
  have hl0 : l 0 = p := by simp [l]
  have hd : HasMFDerivAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart c η) (l 0) _ :=
    (hl0.symm ▸ (contMDiffAt_thickChart (ε := η) h).mdifferentiableAt (by simp) :).hasMFDerivAt
  have h1 : thickChart c η ∘ l = fun t => ((thickChart c η p).1, (thickChart c η p).2 + t) := by
    funext t
    refine Prod.ext ?_ ?_
    · simp [thickChart, l]
    · simp [thickChart, l]
      ring
  have h2 := hd.comp 0 hl
  rw [h1] at h2
  have h3 : HasMFDerivAt 𝓘(ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t : ℝ => ((thickChart c η p).1, (thickChart c η p).2 + t)) 0 _ :=
    (hasMFDerivAt_const (thickChart c η p).1 (0 : ℝ)).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add (thickChart c η p).2).hasMFDerivAt
  have h4 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1)
    (hasMFDerivAt_unique h2 h3)
  rw [hl0] at h4
  refine Eq.trans (congrArg _ (one_smul ℝ _).symm) (h4.trans ?_)
  rfl

/-- **A placed web is transverse to the interior edges.** -/
theorem IsPlaced.isTransverse (hk : IsFaceCharts o lam κ) (hε : ∀ f k, ε f k ≠ 0)
    (h : IsPlaced lam κ ε w v W) : W.IsTransverse lam.interiorEdgeSet := by
  refine isTransverse_of_frames lam.disjoint_interiorEdgeSet_boundary (fun p hp hpA => ?_)
    (fun x hx hxA => ?_) fun p hp q hq hpA hqA hpq hz => ?_
  · obtain ⟨f, k, hb, s, hs, hps⟩ := h.interior.crossings p (W.vertices_subset_carrier hp) hpA
    have hm : p ∈ W.vertices ∩ thickChart (κ f) (ε f) ''
        {p | !₂[p 0, p 1] ∈ portWindow k (3 / 16)} :=
      ⟨hp, !₂[0, portPlace k + s, p.2 - heightTilt (ε f) (portPlace k + s)],
        ⟨by simp, by simpa using abs_lt.2 hs⟩, Prod.ext hps.symm (by simp [thickChart])⟩
    rw [(h.interior.picture f k hb).2.1, empty_inter, image_empty] at hm
    exact hm
  · obtain ⟨f, k, hb, s, hs, hps⟩ := h.interior.crossings x.1 (mem_image_of_mem _ hx) hxA
    have hxB : x ∈ W.frames ∩ pairsOver (thickChart (κ f) (ε f) ''
        {p | !₂[p 0, p 1] ∈ portWindow k (3 / 16)}) :=
      ⟨hx, !₂[0, portPlace k + s, x.1.2 - heightTilt (ε f) (portPlace k + s)],
        ⟨by simp, by simpa using abs_lt.2 hs⟩, Prod.ext hps.symm (by simp [thickChart])⟩
    rw [(h.interior.picture f k hb).1] at hxB
    obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hxB
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [oriented_upLine] at hj
    obtain ⟨t, a, b, c, ha, hb', rfl⟩ := mem_iUnion.1 hj
    obtain ⟨U, hU, φ, hφ, hAU, hκ⟩ := hk.exists_distance hb
    set d : EuclideanSpace ℝ (Fin 3) := dirSign ((w f k).get j) • !₂[1, 0, 0] with hd
    set P : EuclideanSpace ℝ (Fin 3) := !₂[t, strandPlace k _ j, 0] with hP
    have hj' := strandPos_mem_Ioo j
    have ht : |t| < 3 / 16 := by simpa [hP] using hyB.1
    have hloc : ∀ᶠ q in 𝓝 P, (thickChart (κ f) (ε f) q).1 ∈ U ∧
        φ (thickChart (κ f) (ε f) q).1 = q 0 := by
      have h0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0) P := by fun_prop
      have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1 - portPlace k) P := by
        fun_prop
      have h2 := abs_lt.1 ht
      filter_upwards [h0.preimage_mem_nhds (Ioo_mem_nhds (a := -(1 / 2)) (b := 1 / 2)
          (by simp [hP]; linarith) (by simp [hP]; linarith)), h1.preimage_mem_nhds (Ioo_mem_nhds
            (a := -(1 / 2)) (b := 1 / 2) (by simp [hP, strandPlace]; linarith [hj'.1])
              (by simp [hP, strandPlace]; linarith [hj'.2]))] with q hq0 hq1
      exact hκ !₂[q 0, q 1] hq0 hq1
    obtain ⟨hPU, hPφ⟩ := hloc.self_of_nhds
    have ht0 : t = 0 := by
      have h2 := (hAU.subset ⟨hxA, hPU⟩).2
      exact (hPφ.symm.trans h2 :)
    have hsm : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) !₂[P 0, P 1] := by
      have h2 := (hk.interior_port f k hb (strandPos (w f k).length j / 4)
        (by constructor <;> linarith [hj'.1, hj'.2])).1
      simpa [hP, ht0, strandPlace] using h2
    have hψ := ((contMDiffAt_thickChart (ε := ε f) hsm).mdifferentiableAt (by simp)).hasMFDerivAt
    have hφP := ((hφ.contMDiffAt (hU.mem_nhds hPU)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hφP.comp P ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
      (thickChart (κ f) (ε f) P)).comp P hψ)
    have hproj : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun q : EuclideanSpace ℝ (Fin 3) => q 0) P
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    have heq := hasMFDerivAt_unique hcomp (hproj.congr_of_eventuallyEq (hloc.mono fun q hq => hq.2))
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (a • d)) heq
    have hne : (a • d : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := by
      have hs0 : dirSign ((w f k).get j) ≠ 0 := by
        unfold dirSign
        cases (w f k).get j <;> simp
      simpa [hd] using ⟨ha.ne', hs0⟩
    refine ⟨U, hU.mem_nhds hPU, φ, hφ, hAU, fun h0 => hne (hval.symm.trans h0), c / a, b, hb', ?_⟩
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) (ε f)) P
    have hup : L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (0, 1) := mfderiv_thickChart_up hsm
    show L (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • d) =
      (c / a) • L (a • d) + ((0 : EuclideanSpace ℝ (Fin 2)), b)
    rw [map_add, L.map_smul b, L.map_smul c d, L.map_smul a d, smul_smul,
      div_mul_cancel₀ c ha.ne', add_comm, hup]
    simp
  · obtain ⟨⟨e, he⟩, hpe⟩ := mem_iUnion.1 hpA
    have hqe := mem_edgeSet_of_connectedComponentIn he hpe hqA hpq
    obtain ⟨f, k, rfl⟩ := lam.side_surjective e
    obtain ⟨i, rfl⟩ := (h.mem_side_iff hk).1 ⟨hp, hpe⟩
    obtain ⟨j, rfl⟩ := (h.mem_side_iff hk).1 ⟨hq, hqe⟩
    rw [mul_left_cancel₀ (hε f k) hz]

end FurtherTheorems.SLnInjective
