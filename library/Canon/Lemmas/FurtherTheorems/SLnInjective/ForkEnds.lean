/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkCoords

/-!
# The ends and the vertices at a fork

In the half-disc which widens from a strip of two strands at a boundary edge to a vertex beside the
port, a web whose two ends at the strip have been raised has these ends at the wall, no others at
their heights, and one vertex.

## Main results

* `FurtherTheorems.SLnInjective.exists_raise_funnelDisc`: webs can be raised away from the wall.
* `FurtherTheorems.SLnInjective.HasWallLegs.mem_states_fork`: the states at the ends.
* `FurtherTheorems.SLnInjective.HasWallLegs.exists_eq_fork`: there are no other ends.
* `FurtherTheorems.SLnInjective.IsRefilled.mem_vertices_fork_iff`: there is one vertex.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Skein Skein.WebPicture Skein.FramedWeb Surface TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W W₁ W₂ : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3} {N j : ℕ}
  {T : Strip N j 2} {a : Fin 2 → ℝ} {g : ℝ → ℝ → ℝ} {r e : ℝ} {b : Fin 2 → Bool}
  {st : Fin 2 → Fin n}

/-- There is a function along which a web may be raised away from the wall of a half-disc. -/
theorem exists_raise_funnelDisc (hk : IsFaceCharts o lam κ)
    (hψ : IsOrientedHalfDisc o (funnelDisc (κ f) (1 / 16) g)) :
    ∃ u : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x ∈ (𝓡∂ 2).boundary S, u x = 0) ∧
      ∀ x, u (funnelDisc (κ f) (1 / 16) g x) = smoothTransition (4 * x.1 0 - 1) := by
  obtain ⟨u, hu, hu1, hu0⟩ := hk.exists_contMDiff_eq f
    (v := fun p => smoothTransition (64 * p 0 - 1)) (d := 1 / 64)
    (smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)).sub
      contDiff_const)) (by norm_num) fun p hp =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hb : ∀ x ∈ (𝓡∂ 2).boundary S, u x = 0 := fun x hx =>
    hu0 x fun ⟨p, hp, he⟩ => hk.notMem_boundary hp (he ▸ hx)
  refine ⟨u, hu, hb, fun x => ?_⟩
  rcases (x.2 : 0 ≤ x.1 0).eq_or_lt with h0 | h0
  · rw [hb _ ((hψ.2.2.2 x).2 h0.symm), ← h0, smoothTransition.zero_of_nonpos (by norm_num)]
  · rw [funnelDisc, hu1 _ (mul_pos (by norm_num) h0)]
    simp only [Matrix.cons_val_zero]
    ring_nf

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The half-disc and the heights at a fork are those of the strip near the edge. -/
theorem prodMap_fork_eq (hg : T.IsFunnel k n a g) (hr : 0 < r) {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p.1.1 0 ≤ 3 / 4) :
    Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight e) p =
      Prod.map (T.disc k r (κ f)) (T.height e)
        (halfPoint (p.1.1 0 / (16 * r)) (N / 2 * (p.1.1 1 - a 0) - 1 / 2), p.2 / 12 - 3 / 4) := by
  refine Prod.ext ?_ rfl
  show κ f _ = κ f _
  rw [coe_halfPoint (div_nonneg p.1.2 (by positivity)), hg.near _ hp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 3
  field_simp

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The ends of the strip in the half-disc at a fork. -/
theorem prodMap_fork_end (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) (i : Fin 2) :
    Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight e)
        (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) =
      Prod.map (T.disc k r (κ f)) (T.height e) (halfPoint 0 (strandPos 2 i), strandPos 2 i) := by
  have h1 := abs_strandPos_lt_one i
  refine Prod.ext ?_ ?_
  · show κ f _ = κ f _
    rw [coe_halfPoint le_rfl, coe_halfPoint le_rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    rw [hg.strand, hg.strand_eq hj, Strip.place, T.squeeze_eq _ (abs_le.1 h1.le)]
  · show T.height e _ = T.height e _
    congr 1
    fin_cases i <;> norm_num [strandPos]

/-- The states at the ends of the two strands of a strip. -/
theorem HasWallLegs.mem_states_fork (h : HasWallLegs o (T.disc k r (κ f)) (T.height e)
      (strandPos 2) (strandPos 2) b st W) (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) (i : Fin 2) :
    Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight e)
      (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) ∈ W.states (st i) := by
  rw [prodMap_fork_end (r := r) hj hg]
  refine ((h.picture.2.2 (st i)).superset ⟨_, ⟨⟨i, rfl, rfl⟩, ?_⟩, rfl⟩).1
  show (halfPoint 0 (strandPos 2 i)).1 0 < 5
  rw [coe_halfPoint le_rfl]
  exact (by norm_num : (0 : ℝ) < 5)

/-- There are no other ends at this wall and at heights of the strip. -/
theorem HasWallLegs.exists_eq_fork (hk : IsFaceCharts o lam κ)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) (h : HasWallLegs o (T.disc k r (κ f)) (T.height e)
      (strandPos 2) (strandPos 2) b st W) (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) {p : S × ℝ}
    (hp : p ∈ W.carrier) (hpb : p.1 ∈ (𝓡∂ 2).boundary S)
    (hpc : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (funnelDisc (κ f) (1 / 16) g 0))
    (hph : p.2 ∈ range (T.forkHeight e)) :
    ∃ i : Fin 2, p = Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight e)
      (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) := by
  -- both half-discs meet the same edge
  have hz : ∀ y : ℝ, |y - portPlace k| < 1 / 2 → connectedComponentIn ((𝓡∂ 2).boundary S)
      (κ f !₂[0, y]) = lam.edgeSet (lam.side f k) := fun y hy =>
    IdealTriangulation.connectedComponentIn_boundary_eq hfk (hk.mem_edgeSet (k := k) rfl hy)
  have h1 : funnelDisc (κ f) (1 / 16) g 0 = κ f !₂[0, g 0 0] := by
    show κ f !₂[1 / 16 * (0 : ℝ), g 0 0] = _
    rw [mul_zero]
  have h2 : T.disc k r (κ f) 0 = κ f !₂[0, T.place k 0] := by
    show κ f !₂[r * (0 : ℝ), T.place k 0] = _
    rw [mul_zero]
  have hpl : ∀ y, |T.place k y - portPlace k| < 1 / 2 := fun y =>
    (T.abs_place_sub_lt k y).trans (by norm_num)
  rw [h1, hz _ (by rw [hg.near 0 (by norm_num)]; exact hpl _), ← hz _ (hpl 0), ← h2] at hpc
  obtain ⟨q, hq, rfl⟩ : p ∈ Prod.map (T.disc k r (κ f)) (T.height e) '' {p | p.1.1 0 < 5} := by
    by_contra hc
    obtain ⟨t, ht⟩ := hph
    exact h.heights p hp hc hpb hpc ⟨_, ht⟩
  obtain ⟨x, hx, hxq⟩ := hp
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := h.picture.1.subset ⟨hx, q, hq, hxq.symm⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨t, ht, hyt, -⟩ := exists_of_mem_wallStrand hi
  have hyq : Prod.map (T.disc k r (κ f)) (T.height e) y.1 =
    Prod.map (T.disc k r (κ f)) (T.height e) q := hxq
  have h3 : T.disc k r (κ f) y.1.1 = T.disc k r (κ f) q.1 := congrArg Prod.fst hyq
  have h4 : y.1.1.1 0 = 0 := (h.halfDisc.2.2.2 y.1.1).1 (by rw [h3]; exact hpb)
  rw [hyt, coe_halfPoint ht] at h4
  obtain rfl : t = 0 := h4
  refine ⟨i, ?_⟩
  rw [prodMap_fork_end (r := r) hj hg, ← hyq, hyt, smoothTransition.one_of_one_le (by norm_num),
    mul_one]

/-- Coordinates which keep the upward direction are injective. -/
theorem IsUpCoords.eq_of_apply_eq {G : ModelVec → Space} (hG : IsUpCoords G)
    {p q : EuclideanHalfSpace 2 × ℝ} (h : G (p.1.1, p.2) = G (q.1.1, q.2)) : p = q := by
  have h1 : ∀ p : EuclideanHalfSpace 2 × ℝ, tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3)
      (fun p : EuclideanHalfSpace 2 × ℝ => G (p.1.1, p.2)) ⟨p, 0, 0⟩ = ⟨G (p.1.1, p.2), 0, 0⟩ :=
    fun p => by simp only [tangentPairMap, map_zero]
  exact congrArg Sigma.fst (hG.injective ((h1 p).trans ((congrArg (fun x : Space =>
    (⟨x, 0, 0⟩ : TangentPair (𝓡 3) Space)) h).trans (h1 q).symm)))

/-- **The vertices of the moved web at a port** with one vertex beside it. -/
theorem IsRefilled.mem_vertices_fork_iff [DecidableEq F]
    {x : ∀ f, FaceTangle n (portWord (w f))} {Q : List (ℝ × Bool)} {s : Bool} {m c : ℕ}
    {A : FramedTangleB m c} {T : Strip (w f k).length j 2} {u : S → ℝ}
    (hk : IsFaceCharts o lam κ) (hfk : lam.IsBoundaryEdge (lam.side f k))
    (h : IsRefilled lam κ ε w x f ((portPlace k - 1, s) :: Q) A W) (hQ : ∀ p ∈ Q, p.1 ≤ -5)
    (hj : j + 2 ≤ (w f k).length) (hg : T.IsFunnel k n a g) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hu₁ : ∀ s y, 1 / 64 < s → T.forkLevel k (ε f) s y = heightTilt (ε f) y + u (κ f !₂[s, y]))
    (hW₁ : W₁.vertices = heightShear hu '' W.vertices)
    (hW₂ : AgreeOutside (Prod.map (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) ''
      {p | p.1.1 0 < 3}) W₁ W₂)
    (hL : HasWallLegs o (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) (strandPos 2) (strandPos 2)
      b st W₂) (p : EuclideanHalfSpace 2 × ℝ) :
    Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k)) p ∈ W₂.vertices ↔
      p = (halfPoint 1 0, 0) := by
  rcases lt_or_ge (p.1.1 0) (1 / 2) with h0 | h0
  · -- near the edge the web consists of the two strands
    have h1 : Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k)) p ∉ W₂.vertices := by
      rw [prodMap_fork_eq (r := 1 / 160) hg (by norm_num) (h0.le.trans (by norm_num))]
      intro hv
      have h2 := hL.picture.2.1.subset ⟨hv, _, by
        show (halfPoint _ _).1 0 < 5
        rw [coe_halfPoint (div_nonneg p.1.2 (by norm_num))]
        exact (div_lt_iff₀ (by norm_num)).2 (by linarith), rfl⟩
      rw [empty_inter, image_empty] at h2
      exact h2
    refine iff_of_false h1 ?_
    rintro rfl
    have h2 : (halfPoint 1 0).1 0 < 1 / 2 := h0
    rw [coe_halfPoint zero_le_one] at h2
    exact absurd h2 (by norm_num)
  · -- further on it is the moved web
    have hG0 : 0 < T.forkCoords k (ε f) g (p.1.1, p.2) 0 :=
      mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) h0)
    have hout : Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k)) p ∉
        Prod.map (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) '' {p | p.1.1 0 < 3} := by
      rintro ⟨q, hq, hqp⟩
      have h1 : κ f !₂[1 / 160 * q.1.1 0, T.place k (q.1.1 1)] =
        κ f !₂[1 / 16 * p.1.1 0, g (p.1.1 0) (p.1.1 1)] := congrArg Prod.fst hqp
      have h2 : q.1.1 0 < 3 := hq
      rcases (q.1.2 : 0 ≤ q.1.1 0).eq_or_lt with h3 | h3
      · refine hk.notMem_boundary (f := f)
          (p := !₂[1 / 16 * p.1.1 0, g (p.1.1 0) (p.1.1 1)]) hG0 ?_
        rw [← h1]
        exact (hk.mem_boundary_iff hfk (mul_nonneg (by norm_num) q.1.2)
          ((T.abs_place_sub_lt k _).trans (by norm_num))).2 (mul_eq_zero_of_right _ h3.symm)
      · have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
          (hk.injOn f (mul_pos (by norm_num) h3) hG0 h1)
        have h5 : 1 / 160 * q.1.1 0 = 1 / 16 * p.1.1 0 := h4
        linarith
    have hn : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rcases n.eq_zero_or_pos with hn | hn
      · simp [hn]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact (div_le_one (by positivity)).2 (by linarith)
    have h1 : T.forkCoords k (ε f) g ((halfPoint 1 0).1, 0) = !₂[1 / 16, portPlace k - 1, 0] := by
      rw [coe_halfPoint zero_le_one, Strip.forkCoords_leg hj hg (by norm_num)
        (neg_nonpos.2 (sub_nonneg.2 hn)) zero_le_one, zero_div, add_zero]
    have hpic := (h.hasPicture hk).2.1
    have e1 : Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k)) p ∈ W₂.vertices ↔
        Prod.map (funnelDisc (κ f) (1 / 16) g) (T.forkHeight (ε f k)) p ∈ W₁.vertices :=
      ⟨fun h => (hW₂.2.1.superset ⟨h, hout⟩).1, fun h => (hW₂.2.1.subset ⟨h, hout⟩).1⟩
    have hinj : Injective (heightShear hu) := (heightShear hu).injective
    rw [e1, hW₁, prodMap_eq_heightShear (ψ := funnelDisc (κ f) (1 / 16) g) hu (d := 1 / 64)
      (by norm_num) (by norm_num) (fun x _ => rfl) hu₁ (by linarith),
      hinj.mem_set_image]
    constructor
    · intro hv
      obtain ⟨q, ⟨⟨a', ha', rfl⟩, hq⟩, hqp⟩ := hpic.subset ⟨hv, _, hG0, rfl⟩
      have h2 := hk.injOn_thickChart f (ε f) hq hG0 hqp
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact (Strip.isUpCoords_forkCoords (ε := ε f) hg).eq_of_apply_eq (h2.symm.trans h1.symm)
      · have h3 : a'.1 = g (p.1.1 0) (p.1.1 1) := congrArg (fun v : Space => v 1) h2
        have h4 : -2 ≤ portPlace k := by fin_cases k <;> norm_num [portPlace]
        linarith [hQ a' ha', (hg.mem_Ioo (p.1.1 0) (p.1.1 1)).1]
    · rintro rfl
      refine (hpic.superset ⟨_, ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩, ?_⟩).1
      · exact (by norm_num : (0 : ℝ) < 1 / 16)
      · exact congrArg _ h1.symm

end FurtherTheorems.SLnInjective
