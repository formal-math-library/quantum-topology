/-
Unique continuation for the circles of latitude over quotients by involutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeContinuation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.UniqueContinuation

/-!
# Unique continuation for the circles of latitude over quotients by involutions

The terms of the equations for the circles of latitude see leaves which an involution keeps.  The
equations have unique continuation over the manifold, so they have it over the quotient.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.mem_continuationData`: the equations for
  the circles of latitude.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {s : Finset (Move I M)} {m : Move I M}

variable {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- **The equations for the circles of latitude** have unique continuation over a quotient by an
involution which keeps the leaves of the terms. -/
theorem QuaternionBundle.Ends.IsBelow.mem_continuationData
    {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
    {W' : F.onCover.Ends (fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
      (Sum.elim (fun _ => -1) fun _ => 1)} (h : W.IsBelow W')
    {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}
    (hW : W₁.IsReindexed W' (Equiv.refl _)) (hs : OrbifoldSpace.IsInvolution s m)
    (D : InstantonKnot.LatitudeSum W₁)
    (hD : ∀ a > D.sum.size 2, ∀ y, ∀ z ∈ D.sum.leaf a D.width y,
      move m z ∈ D.sum.leaf a D.width (move m y)) {r : ℝ} (hr : 0 < r) (σ : ℝ) {G : T.Stretch}
    {τ : (M → FormSpace) → M → FormSpace} (hG : G.cover = D.metric σ)
    (hτ : ∀ A, F.IsConnection A → (D.family r).term σ (A ∘ proj) = τ A ∘ proj) {R : ℝ}
    (hR : 0 < R) : (G, τ) ∈ W.continuationData R := by
  have h1 := D.radius_lt
  have h2 := D.sum.radius_pos
  have h3 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have := InstantonKnot.Circuit.preconnectedSpace_projectivePlane
  have : SigmaCompactSpace (Cover I M) :=
    ⟨⟨fun m => {x | W₁.time x ≤ m}, fun m => W₁.isEndSystem.isCompact_le m,
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W₁.time x))⟩⟩
  obtain ⟨a, ha, h4, h5⟩ := (D.isSplit hr σ).exists_hasContinuation (D.map_tube σ) Real.pi_pos
    one_ne_zero (R := D.width) (by linarith) (by linarith)
  have ht (x : M) : W.time x = W₁.time (lift x) := by
    rw [hW.time_eq, ← h.time_proj, proj_lift]
  have hZ := hD a ha
  set Z := D.sum.leaf a D.width
  refine mem_continuationData_iff.2 ⟨⟨0, le_rfl, hR, fun x hx => ?_⟩, fun x => proj '' Z (lift x),
    ?_, fun G' r' => ?_, fun A B x hA hB hAB => ?_⟩
  · obtain ⟨q, hq, hqx⟩ := (D.isSplit hr σ).mem_cylinderPart (hx.trans_eq (ht x))
    have h6 := (D.isSplit hr σ).metric_eq_one hq
    rwa [← hG, hqx, MetricFrame.Stretch.cover_toFun, Function.comp_apply, proj_lift] at h6
  · have hW' : W'.IsReindexed W₁ (Equiv.refl _) := ⟨fun k => (hW.slice_eq k).symm,
      fun k => (hW.sign_eq k).symm, hW.time_eq.symm, fun k => (hW.endAt_heq k).symm⟩
    have h6 : W'.SeesSlices Z R := hW'.elim (motive := fun W => W.SeesSlices Z R) (h4 R hR)
    have h7 {k} {z : Cover I M} (hz : z ∈ (W'.endAt k).map.target) :
        proj z ∈ (W.endAt k).map.target ∧
          ((W.endAt k).map.symm (proj z)).1 = ((W'.endAt k).map.symm z).1 := by
      obtain ⟨p, hp, rfl⟩ := (W'.endAt k).map.image_source_eq_target.superset hz
      have hp0 := ((W'.endAt k).mem_source_map p).1 hp
      have hp' := ((W.endAt k).mem_source_map (p.1, proj p.2)).2 hp0
      rw [h.proj_map k hp0, (W'.endAt k).map.left_inv hp, (W.endAt k).map.left_inv hp']
      exact ⟨(W.endAt k).map.map_source hp', rfl⟩
    have h8 {k} {x : M} (hx : x ∈ (W.endAt k).map.target) : ∃ z ∈ (W'.endAt k).map.target,
        proj z = x := by
      obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
      have hp0 := ((W.endAt k).mem_source_map p).1 hp
      refine ⟨(W'.endAt k).map (p.1, lift p.2), (W'.endAt k).map.map_source
        (((W'.endAt k).mem_source_map _).2 hp0), ?_⟩
      exact (h.proj_map k (p := (p.1, lift p.2)) hp0).trans
        (congrArg (fun y => (W.endAt k).map (p.1, y)) (proj_lift p.2))
    intro x y hxy
    refine ⟨?_, fun ⟨k, hx, hy, e⟩ => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hx, hy, e⟩ := (h6 (hxy.imp (fun hx => hx.trans_eq (by
        rw [← h.time_proj, proj_lift])) fun hx => hx.trans_eq (h.time_proj z))).1 hz
      have hx' := h7 hx
      rw [proj_lift] at hx'
      exact ⟨k, hx'.1, (h7 hy).1, (h7 hy).2.trans (e.trans hx'.2.symm)⟩
    · obtain ⟨z, hz, rfl⟩ := h8 hx
      obtain ⟨w, hw, rfl⟩ := h8 hy
      have h9 := (h6 (hxy.imp (fun hx => hx.trans_eq (h.time_proj z)) fun hx =>
        hx.trans_eq (h.time_proj w))).2 ⟨k, hz, hw, (h7 hw).2.symm.trans (e.trans (h7 hz).2)⟩
      rcases hs.eq_or_eq_move (proj_lift (I := I) (proj z)).symm with h10 | h10
      · exact ⟨w, by rwa [h10], rfl⟩
      · exact ⟨move m w, by rw [h10]; exact hZ _ _ h9, proj_move m (hs.source_eq ▸ mem_univ w)⟩
  · have h6 : (proj ⁻¹' {x | r' < W.time x} : Set (Cover I M)) = {y | r' < W₁.time y} :=
      ext fun y => by rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, h.time_proj, hW.time_eq]
    exact hs.hasContinuation (F := F.stretch G') hZ (h6 ▸ h5 G'.cover r')
  · show τ A x = τ B x
    have h6 := D.dependsOn_leaf hr σ a (QuaternionBundle.isConnection_comp_proj_iff.2 hA)
      (QuaternionBundle.isConnection_comp_proj_iff.2 hB) (x := lift x) fun y hy =>
        hAB _ (mem_image_of_mem _ hy)
    rwa [hτ A hA, hτ B hB, Function.comp_apply, Function.comp_apply, proj_lift] at h6

end FurtherProofs.Orbifold
