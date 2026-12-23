/-
Unique continuation for four-orbifolds with a part over which nothing depends on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Averages
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Tubes
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticPart

/-!
# Unique continuation for four-orbifolds with a static part

On a four-orbifold with a static part the term of the equation of anti-self-duality does not vanish
before the ends, and it does not see whole slices there.  But it only sees a closed part of the
static part, at the same time.  So the equation has unique continuation from the ends, if each point
off this closed part can be joined to an end.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.mem_continuationData`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (isDiracSymbol_imaginarySymbol)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends.HasStaticPart

variable {W : F.Ends N ε} {τ : (M → FormSpace) → M → FormSpace} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} {R : ℝ} {x y : M}

/-- The part which the term sees from the point `x`: the slice of the end from the time `R` on, and
before it the points of `K` at the same time. -/
private def leaf (W : F.Ends N ε) (j : ℝ × Y.Slice → M) (K : Set Y.Slice) (R : ℝ) (x : M) : Set M :=
  {y | (R ≤ W.time x ∧ ∃ k, x ∈ (W.endAt k).map.target ∧ y ∈ (W.endAt k).map.target ∧
      ((W.endAt k).map.symm y).1 = ((W.endAt k).map.symm x).1) ∨
    W.time x < R ∧ ∃ t, ∃ a ∈ K, ∃ b ∈ K, j (t, a) = x ∧ j (t, b) = y}

variable (h : W.HasStaticPart τ Y j O K e i)
include h

/-- Points of the static part at the same time lie on the same slice of an end. -/
theorem symm_apply {t : ℝ} {a b : Y.Slice} (ha : a ∈ O) (hb : b ∈ O) {k : κ}
    (hk : j (t, a) ∈ (W.endAt k).map.target) : j (t, b) ∈ (W.endAt k).map.target ∧
      ((W.endAt k).map.symm (j (t, b))).1 = ((W.endAt k).map.symm (j (t, a))).1 := by
  have key (c : Bool) (h0 : 0 < ε (e c) * (t - ε (e c))) : j (t, b) ∈ (W.endAt k).map.target ∧
      ((W.endAt k).map.symm (j (t, b))).1 = ((W.endAt k).map.symm (j (t, a))).1 := by
    have h1 {z} (hz : z ∈ O) : j (t, z) = (W.endAt (e c)).map (t - ε (e c), i c z) := by
      rw [h.endAt_map c hz h0, sub_add_cancel]
    have h2 (z) := ((W.endAt (e c)).mem_source_map (t - ε (e c), i c z)).2 h0
    obtain rfl : e c = k := W.isEndSystem.disjoint.eq
      (not_disjoint_iff.2 ⟨_, (W.endAt (e c)).map.map_source (h2 a), h1 ha ▸ hk⟩)
    rw [h1 ha, h1 hb]
    exact ⟨(W.endAt (e c)).map.map_source (h2 b), by
      rw [(W.endAt (e c)).map.left_inv (h2 a), (W.endAt (e c)).map.left_inv (h2 b)]⟩
  have ht : 1 < |t| := by
    by_contra! ht
    refine (h.time_le ha ht).not_gt ?_
    rw [time_eq hk]
    exact ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hk)
  rcases lt_abs.1 ht with h1 | h1
  · exact key true (by rw [h.sign_eq, cond_true]; linarith)
  · exact key false (by rw [h.sign_eq, cond_false]; linarith)

/-- The part of the static part before a time. -/
theorem time_lt_iff {t : ℝ} {a : Y.Slice} (ha : a ∈ O) (hR : 0 < R) :
    W.time (j (t, a)) < R ↔ t ∈ Ioo (-(R + 1)) (R + 1) := by
  rw [mem_Ioo, ← abs_lt]
  obtain h1 | h1 := le_or_gt |t| 1
  · exact iff_of_true ((h.time_le ha h1).trans_lt hR) (by linarith)
  · rw [h.time_apply ha h1, sub_lt_iff_lt_add]

private theorem time_lt_iff_of_mem_leaf (hR : 0 < R) (hy : y ∈ leaf W j K R x) :
    W.time y < R ↔ W.time x < R := by
  obtain ⟨-, k, hx, hy, e⟩ | ⟨-, t, a, ha, b, hb, rfl, rfl⟩ := hy
  · rw [time_eq hx, time_eq hy, e]
  · rw [h.time_lt_iff (h.subset hb) hR, h.time_lt_iff (h.subset ha) hR]

private theorem seesSlices_leaf (hR : 0 < R) : W.SeesSlices (leaf W j K R) R := by
  refine fun x y hxy => ⟨fun hy => ?_, fun ⟨k, hx, hy, e⟩ => .inl ⟨?_, k, hx, hy, e⟩⟩
  · have h1 := h.time_lt_iff_of_mem_leaf hR hy
    obtain ⟨-, hk⟩ | ⟨hx, -⟩ := hy
    · exact hk
    · exact absurd hxy (not_or.2 ⟨hx.not_ge, (h1.2 hx).not_ge⟩)
  · have h1 : W.time y = W.time x := by rw [time_eq hx, time_eq hy, e]
    simpa [h1] using hxy

variable [I.Boundaryless] [J.Boundaryless]

private theorem dependsOn_leaf (hR : 0 < R) : F.DependsOn (leaf W j K R) τ := by
  intro A B x hA hB hAB
  by_cases hx : x ∈ j '' (univ ×ˢ K)
  · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hx
    have h1 (z) (hz : z ∈ K) : A (j (t, z)) = B (j (t, z)) := by
      refine hAB _ ?_
      obtain h2 | h2 := lt_or_ge (W.time (j (t, y))) R
      · exact .inr ⟨h2, t, y, hy, z, hz, rfl, rfl⟩
      · obtain ⟨k, p, hp, e⟩ := W.isEndSystem.exists_map_eq (hR.trans_le h2)
        have hk : j (t, y) ∈ (W.endAt k).map.target := e ▸ (W.endAt k).map.map_source hp
        exact .inl ⟨h2, k, hk, h.symm_apply (h.subset hy) (h.subset hz) hk⟩
    obtain ⟨C, hC, hCA⟩ := h.exists_isConnection hA
    obtain ⟨D, hD, hDB⟩ := h.exists_isConnection hB
    rw [h.term_apply hA hC (fun t y hy => (hCA t y hy).eq_of_nhds) t y (h.subset hy),
      h.term_apply hB hD (fun t y hy => (hDB t y hy).eq_of_nhds) t y (h.subset hy),
      Y.term.toFun_congr_of_dependsOn h.dependsOn (hC.isConnectionPath_timeSlice.isConnection t)
        (hD.isConnectionPath_timeSlice.isConnection t) fun z hz => ?_]
    have h2 : C (t, z) = D (t, z) :=
      (hCA t z hz).eq_of_nhds.trans ((h1 z hz).trans (hDB t z hz).eq_of_nhds.symm)
    exact PiLp.ext fun l => congrArg (fun v : FormSpace => v l.succ) h2
  · rw [h.term_eq_zero hA hx, h.term_eq_zero hB hx]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {G : T.Stretch} (hM : ∀ x ∉ j '' (univ ×ˢ K),
    ∃ y ∈ connectedComponentIn (j '' (univ ×ˢ K))ᶜ x, 0 < W.time y)
include hM

omit [J.Boundaryless] in
private theorem hasContinuation_leaf (hR : 0 < R) (r : ℝ) :
    (F.stretch G).HasContinuation (leaf W j K R) {x | r < W.time x} := by
  classical
  intro f g hf hf0
  have := secondCountableTopology_quotient I M
  have := locallyConnectedSpace_quotient I M
  have htc : Continuous W.time := W.isEndSystem.contMDiff.continuous
  have hj := h.isIdentification.toIsIdentification
  set B : Set M := j '' (univ ×ˢ K)
  set Z : Set M := {x | ∃ V ∈ 𝓝 x, ∀ᵐ y ∂(T.stretch G).volume, y ∈ V → f y = 0}
  have hs := (isParallelSymbol_imaginarySymbol (F := F.stretch G)).adjoint
  have hγ := isDiracSymbol_imaginarySymbol.adjoint
  -- the ends
  have h1 {x : M} (hx : 0 < W.time x) : x ∈ Z := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have h3 : ε k * (ε k * (max r 0 + 1)) = max r 0 + 1 := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
    refine ⟨_, (W.endAt k).map.open_target.mem_nhds ((W.endAt k).map.map_source hp),
      hf.ae_eq_zero_of_isProduct hs hγ ((MetricFrame.isProduct_stretch G).2
        ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd.isProduct) (fun x y hxy hk => ?_)
          (O := {s | r < ε k * s}) (isOpen_lt continuous_const (by fun_prop))
            ⟨ε k * (max r 0 + 1), ?_, ?_⟩ ?_⟩
    · obtain ⟨-, l, hx', hy', e⟩ | ⟨-, t, a, ha, b, hb, rfl, rfl⟩ := hxy
      · obtain rfl : l = k := W.isEndSystem.disjoint.eq (not_disjoint_iff.2 (hk.elim
          (fun hk => ⟨x, hx', hk⟩) fun hk => ⟨y, hy', hk⟩))
        exact ⟨hx', hy', e⟩
      · obtain hk | hk := hk
        · exact ⟨hk, h.symm_apply (h.subset ha) (h.subset hb) hk⟩
        · obtain ⟨hk', e⟩ := h.symm_apply (h.subset hb) (h.subset ha) hk
          exact ⟨hk', hk, e.symm⟩
    · show 0 < ε k * (ε k * (max r 0 + 1))
      rw [h3]
      positivity
    · show r < ε k * (ε k * (max r 0 + 1))
      rw [h3]
      exact (le_max_left r 0).trans_lt (lt_add_one _)
    · filter_upwards [hf0] with x hx hxk hxr using hx ((time_eq hxk).symm ▸ hxr)
  -- the points off the part which the term sees
  have h2 {x : M} (hx : x ∉ B) : x ∈ Z := by
    obtain ⟨X, hX, hU⟩ := hf.exists_field
    obtain ⟨y, hy, hy0⟩ := hM x hx
    refine isPreconnected_connectedComponentIn.induction₂' (fun x y => x ∈ Z → y ∈ Z)
      (fun z hz => mem_nhdsWithin_of_mem_nhds ?_) (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) hy
        (mem_connectedComponentIn hx) (h1 hy0)
    obtain h3 | h3 := lt_or_ge 0 (W.time z)
    · filter_upwards [(isOpen_lt continuous_const htc).mem_nhds h3] with y hy
        using ⟨fun _ => h1 hy, fun _ => h1 h3⟩
    have hUo : IsOpen (Bᶜ ∩ {x | W.time x < R}) :=
      h.isClosed_image.isOpen_compl.inter (isOpen_lt htc continuous_const)
    have h4 (x) : Disjoint (leaf W j K R x) (Bᶜ ∩ {x | W.time x < R}) :=
      disjoint_left.2 fun y hy hyU => by
        have h5 := (h.time_lt_iff_of_mem_leaf hR hy).1 hyU.2
        obtain ⟨h6, -⟩ | ⟨-, t, -, -, b, hb, -, rfl⟩ := hy
        exacts [h6.not_gt h5, hyU.1 ⟨_, ⟨mem_univ t, hb⟩, rfl⟩]
    obtain ⟨C, ⟨hC, hzC, hCc⟩, hCU⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.1
      (hUo.mem_nhds ⟨connectedComponentIn_subset _ _ hz, h3.trans_lt hR⟩)
    have h5 {y y' : M} (hy : y ∈ C) (hy' : y' ∈ C) (hyZ : y ∈ Z) : y' ∈ Z := by
      obtain ⟨U, hU', hU0⟩ := hyZ
      refine ⟨C, hC.mem_nhds hy', hf.isLocalJet.ae_eq_zero hγ hs hC hCc.isPreconnected
        (fun k p => (hX k p).mono inter_subset_left) ?_ isOpen_interior
          ⟨y, hy, mem_interior_iff_mem_nhds.2 hU'⟩ ?_⟩
      · filter_upwards [hU _ hUo h4] with y hy hyC using hy (hCU hyC)
      · filter_upwards [hU0] with y hy hyU using hy (interior_subset hyU)
    filter_upwards [hC.mem_nhds hzC] with y hy using ⟨h5 hzC hy, h5 hy hzC⟩
  -- the part which the term sees
  have h3 {x : M} (hx : x ∈ B) (hxR : W.time x < R) : x ∈ Z := by
    set L : Set ℝ := Ioo (-(R + 1)) (R + 1)
    set N' : Set M := j.target ∩ j.symm ⁻¹' (Prod.fst ⁻¹' L)
    have hN : IsOpen N' := j.isOpen_inter_preimage_symm (isOpen_Ioo.preimage continuous_fst)
    have hNB {t : ℝ} (ht : t ∈ L) {a} (ha : a ∈ K) : j (t, a) ∈ N' ∩ B := by
      have h4 := h.mem_source (p := (t, a)) (h.subset ha)
      exact ⟨⟨j.map_source h4, by rwa [mem_preimage, j.left_inv h4]⟩, _, ⟨mem_univ t, ha⟩, rfl⟩
    have hNO {x} (hx : x ∈ N') : (j.symm x).2 ∈ O := (h.source_eq.subset (j.map_target hx.1)).2
    have ht {t : ℝ} {a} (ha : a ∈ K) : (j.symm (j (t, a))).1 = t := by
      rw [j.left_inv (h.mem_source (h.subset ha))]
    refine ⟨N', hN.mem_nhds ?_, hf.ae_eq_zero_of_tube hs hγ hN (K := N' ∩ B)
      (t := fun x => (j.symm x).1) (J := L) (fun y hy => ?_) (fun y hy => ?_) isOpen_Ioo
        ordConnected_Ioo (fun y hy => hy.2) inter_subset_left (fun C hCL hC => ?_)
          (fun x y hxy hN => ?_) ?_ (O := Ioi 1) isOpen_Ioi ⟨1 + R / 2, ?_, ?_⟩ ?_⟩
    · obtain ⟨⟨t, a⟩, ⟨-, ha⟩, rfl⟩ := hx
      exact (hNB ((h.time_lt_iff (h.subset ha) hR).1 hxR) ha).1
    · exact (isSmoothFunctionAt_proj.1 ((hj.symm.isSmoothFunctionAt_comp_iff (f := Prod.fst)
        hy.1).2 contMDiffAt_fst)).contMDiffWithinAt
    · refine (InstantonKnot.MetricFrame.exists_frameDeriv_stretch_ne_zero G.cover).2 ⟨0, ?_⟩
      refine (hj.symm.frameDeriv_comp hy.1 0 (f := Prod.fst) contMDiffAt_fst).trans_ne ?_
      rw [MetricFrame.frameDeriv_fst, if_pos rfl]
      exact one_ne_zero
    · have h4 : N' ∩ B ∩ (fun x => (j.symm x).1) ⁻¹' C = j '' C ×ˢ K := by
        ext y
        constructor
        · rintro ⟨⟨-, ⟨t, a⟩, ⟨-, ha⟩, rfl⟩, h5⟩
          exact ⟨_, ⟨by rwa [mem_preimage, ht ha] at h5, ha⟩, rfl⟩
        · rintro ⟨⟨t, a⟩, ⟨htC, ha⟩, rfl⟩
          exact ⟨hNB (hCL htC) ha, by rwa [mem_preimage, ht ha]⟩
      rw [h4]
      exact (hC.prod h.isClosed.isCompact).image_of_continuousOn
        (j.continuousOn.mono fun p hp => h.mem_source (h.subset hp.2))
    · have h4 {x} (hx : x ∈ N') : W.time x < R := by
        rw [← j.right_inv hx.1]
        exact (h.time_lt_iff (hNO hx) hR).2 hx.2
      have h5 := hN.elim h4 fun hy => (h.time_lt_iff_of_mem_leaf hR hxy).1 (h4 hy)
      obtain ⟨h6, -⟩ | ⟨-, t, a, ha, b, hb, rfl, rfl⟩ := hxy
      · exact absurd h5 h6.not_gt
      · have h6 := (h.time_lt_iff (h.subset ha) hR).1 h5
        exact ⟨hNB h6 ha, hNB h6 hb, (ht hb).trans (ht ha).symm⟩
    · filter_upwards [PropertyP.ae_eq_zero_of_forall_mem fun x (hx : x ∈ Bᶜ) => h2 hx]
        with x hx hxN hxB using hx fun h => hxB ⟨hxN, h⟩
    · constructor <;> linarith
    · exact lt_add_of_pos_right 1 (half_pos hR)
    · filter_upwards [PropertyP.ae_eq_zero_of_forall_mem
        fun x (hx : x ∈ {x | 0 < W.time x}) => h1 hx] with x hx hxN hx1
      have h4 := hx1.trans_le (le_abs_self (j.symm x).1)
      have h5 := h.time_apply (hNO hxN) h4
      rw [Prod.mk.eta, j.right_inv hxN.1] at h5
      exact hx (h5 ▸ sub_pos.2 h4)
  filter_upwards [PropertyP.ae_eq_zero_of_forall_mem (A := univ) fun x _ => if hx : x ∈ B then
    if hxR : W.time x < R then h3 hx hxR else h1 (hR.trans_le (not_lt.1 hxR)) else h2 hx]
    with x hx using hx (mem_univ x)

/-- **Unique continuation** for four-orbifolds with a static part.  Off the part which the term sees
each point can be joined to an end. -/
theorem mem_continuationData (hG : ∃ r, 0 ≤ r ∧ r < R ∧ ∀ x, r < W.time x → G.toFun x = 1) :
    (G, τ) ∈ W.continuationData R :=
  have hR : 0 < R := let ⟨_, h0, h1, _⟩ := hG; h0.trans_lt h1
  mem_continuationData_iff.2 ⟨hG, _, h.seesSlices_leaf hR,
    fun _ => h.hasContinuation_leaf hM hR, h.dependsOn_leaf hR⟩

end QuaternionBundle.Ends.HasStaticPart

end FurtherProofs.Orbifold
