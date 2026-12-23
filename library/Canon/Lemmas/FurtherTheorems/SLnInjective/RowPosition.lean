/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEnds
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowLegs
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPicture
import Canon.Lemmas.QuantumTrace.SLn.InteriorEdges
import Canon.Lemmas.Skein.SLnCut.EndDirection
import Canon.Lemmas.Skein.SLnWeb.Ambient

/-!
# Position of neighbouring ends of a web

Ends of a web which follow each other on a wall can be brought into the position of the standard
pictures at a wall: an isotopy near the boundary makes all ends straight, and a shear of the heights
lifts the chosen ones away from the others.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.eq_of_strand`: the direction of an end.
* `FurtherTheorems.SLnInjective.HasEnds.exists_heightShear`: ends and states of a sheared web.
* `FurtherTheorems.SLnInjective.agreeOutside_of_sdiff_eq`: webs which agree over the interior edges.
* `FurtherTheorems.SLnInjective.HasEnds.exists_hasLegs`: the position.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.WebPicture Surface Real

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {ι : Type*} {W W' : FramedWeb (𝓡∂ 2) S n}
  {p : ι → S × ℝ} {d : ι → Bool}

/-- The framed points of the image of the circles and edges of a web. -/
theorem webFrames_tangentMap {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e)
    (Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) :
    webFrames (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (c i t))
      (fun j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (e j t)) =
      tangentPairMap Φ '' webFrames c e := by
  have hd := Φ.mdifferentiable (by simp)
  rw [webFrames, webFrames, image_union, image_iUnion, image_iUnion]
  refine congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
  · exact framedPoints_tangentMap hd uniqueMDiffOn_univ fun t ht =>
      ((h.1 i).1.1 t ht).mdifferentiableWithinAt (by simp)
  · exact framedPoints_tangentMap hd
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)) fun t ht =>
      ((h.2.1 j).1.1 t ht).mdifferentiableWithinAt (by simp)

/-- The ends of the image of a web are the images of its ends. -/
theorem HasEnds.image (h : HasEnds W p d)
    (Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΦ : RespectsWalls (I := 𝓡∂ 2) Φ) (hf : W'.frames = tangentPairMap Φ '' W.frames)
    (hv : W'.vertices = Φ '' W.vertices) (hs : ∀ k, W'.states k = Φ '' W.states k) :
    HasEnds W' (Φ ∘ p) d := by
  obtain ⟨nC, nE, c, e, s, x, hp, hWf, hWv, hWs, hx, hr, he⟩ := h
  have hb : ∀ y, (endFrame (fun j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
      (e j t)) y).proj = Φ (endFrame e y).proj := fun y => rfl
  refine ⟨nC, nE, _, _, s, x, hp.tangentMap_respectsWalls Φ hΦ,
    hf.trans (by rw [hWf, webFrames_tangentMap hp]), hv.trans ?_, funext fun k => (hs k).trans ?_,
    hx, hr.trans (Set.ext fun y => (fst_mem_boundary_diffeomorph_iff Φ _).symm), fun i => ⟨?_,
      (he i).2⟩⟩
  · rw [hWv]
    ext p
    constructor
    · rintro ⟨_, ⟨hp, y, rfl⟩, rfl⟩
      exact ⟨(fst_mem_interior_diffeomorph_iff Φ _).2 hp, y, rfl⟩
    · rintro ⟨hp, y, rfl⟩
      exact ⟨_, ⟨(fst_mem_interior_diffeomorph_iff Φ _).1 hp, y, rfl⟩, rfl⟩
  · rw [hWs]
    ext p
    constructor
    · rintro ⟨_, ⟨hp, y, rfl, hy⟩, rfl⟩
      exact ⟨(fst_mem_boundary_diffeomorph_iff Φ _).2 hp, y, rfl, hy⟩
    · rintro ⟨hp, y, rfl, hy⟩
      exact ⟨_, ⟨(fst_mem_boundary_diffeomorph_iff Φ _).1 hp, y, rfl, hy⟩, rfl⟩
  · exact congrArg Φ (he i).1

/-- The ends of a web are different points. -/
theorem HasEnds.injective (h : HasEnds W p d) : Function.Injective p := by
  obtain ⟨nC, nE, c, e, s, x, hp, -, -, -, hx, hr, he⟩ := h
  exact fun i j hij => hx (hp.eq_of_boundary (hr.subset (mem_range_self j))
    ((he i).1.trans (hij.trans (he j).1.symm)))

/-- **The direction of an end** is that of a strand of the web which begins there. -/
theorem HasEnds.eq_of_strand [T2Space S] (h : HasEnds W p d) {i : ι} {b : Bool} {γ : ℝ → S × ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) γ (Icc 0 1) 0) (h0 : γ 0 = p i)
    (hsub : oriented b (framedPoints (upCurve (𝓡∂ 2) γ) (Icc 0 1)) ⊆ W.frames) : d i = b := by
  obtain ⟨nC, nE, c, e, s, x, hp, hf, -, -, -, hr, he⟩ := h
  have hy : (endFrame e (x i)).proj.1 ∈ (𝓡∂ 2).boundary S := hr.subset (mem_range_self i)
  rw [(he i).2]
  rw [← (he i).1] at h0
  generalize x i = y at hy h0
  rw [hf] at hsub
  have hyI : endTime y.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc y.2
  let vW : ModelVec := curveVelocity (e y.1) (Icc 0 1) (endTime y.2)
  let vγ : ModelVec := curveVelocity (upCurve (𝓡∂ 2) γ) (Icc 0 1) 0
  let up : ModelVec := (0, 1)
  set σ : ℝ := bif b then 1 else -1 with hσ
  have hσ2 : σ * σ = 1 := by cases b <;> norm_num [σ]
  have hmem : (⟨γ 0, σ • vγ, up⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈
      webFrames c e := by
    refine hsub ?_
    cases b
    · refine ⟨0, left_mem_Icc.2 zero_le_one, 1, 1, 0, one_pos, one_pos, tangentPair_ext rfl ?_ ?_⟩
      · show -((-1 : ℝ) • vγ) = (1 : ℝ) • vγ
        simp
      · show up = (1 : ℝ) • up + (0 : ℝ) • vγ
        simp
    · refine ⟨0, left_mem_Icc.2 zero_le_one, 1, 1, 0, one_pos, one_pos, tangentPair_ext rfl rfl ?_⟩
      show up = (1 : ℝ) • up + (0 : ℝ) • vγ
      simp
  obtain ⟨y', a, -, -, hyy, ha, -, hv, -⟩ := hp.frame_of_end hmem y h0
  obtain rfl : y = y' := (hp.eq_of_boundary hy hyy).symm
  change σ • vγ = a • vW at hv
  have hvγ : vγ = (σ * a) • vW := by rw [mul_smul, ← hv, smul_smul, hσ2, one_smul]
  obtain ⟨g, hgd, hg0, hpos⟩ := exists_coord_pos (I := 𝓡∂ 2) (endFrame e y).proj (v := vW) fun h0 =>
    ((hp.2.1 y.1).1.2.2 _ hyI).ne_zero 0 h0
  let G : ModelVec →L[ℝ] ℝ := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (endFrame e y).proj
  have hG : 0 < G vW := hpos
  have hgγ : HasDerivWithinAt (fun r => σ * g (γ r)) (a * G vW) (Icc 0 1) 0 := by
    have h1 := HasDerivWithinAt.const_mul σ
      (hasDerivWithinAt_comp_Icc (I := 𝓡∂ 2) (G := γ) (t := 0) (h0.symm ▸ hgd) hγ)
    refine h1.congr_deriv ?_
    have h2 : ∀ z, z = (endFrame e y).proj → ∀ v : ModelVec, @Eq ℝ
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g z v) (G v) := by
      rintro _ rfl v
      rfl
    refine (congrArg (σ * ·) (h2 _ h0 vγ)).trans ?_
    show σ * G vγ = a * G vW
    rw [hvγ, map_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, hσ2, one_mul]
  have hsγ := (eventually_sign_of_hasDerivWithinAt hgγ
    (by rw [h0, hg0, mul_zero]) (mul_pos ha hG)).1
  have hgy := hasDerivWithinAt_comp_Icc (I := 𝓡∂ 2) (G := fun r => (e y.1 r).proj)
    (t := endTime y.2) hgd (((hp.2.1 y.1).1.1 _ hyI).mdifferentiableWithinAt (by simp))
  have hsy := eventually_sign_of_hasDerivWithinAt hgy (show g (endFrame e y).proj = 0 from hg0) hpos
  simp only [eventually_nhdsWithin_iff, Function.comp_apply] at hsy
  have hev := hp.eventually_mem_edge hy (Filter.inter_mem hsy.1 hsy.2)
  rw [← h0] at hev
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hsγ' := (hsγ.and (hγ.continuousWithinAt.eventually hev)).filter_mono hle
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩ :=
    ((hsγ'.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and self_mem_nhdsWithin).exists
  obtain ⟨τ, ⟨hτ, hτ1, hτ2⟩, hτe⟩ := hr2 (by
    obtain ⟨z, hz, hzr⟩ := (exists_mem_oriented_framedPoints b (upCurve (𝓡∂ 2) γ) (Icc 0 1)
      (γ r)).2 ⟨r, Ioo_subset_Icc_self hr3, rfl⟩
    exact ⟨z, hsub hz, hzr⟩)
  replace hr1 := hr1 hr4
  rw [← hτe] at hr1
  obtain ⟨j, b'⟩ := y
  cases b'
  · have h1 : 0 < τ := lt_of_le_of_ne hτ.1 fun h => hr1.ne' (by
      rw [← h]
      exact (congrArg (σ * ·) hg0).trans (mul_zero σ))
    have h2 := hτ1 hτ h1
    cases b
    · exact absurd hr1 (by simp only [σ, cond_false]; linarith)
    · rfl
  · have h1 : τ < 1 := lt_of_le_of_ne hτ.2 fun h => hr1.ne' (by
      rw [h]
      exact (congrArg (σ * ·) hg0).trans (mul_zero σ))
    have h2 := hτ2 hτ h1
    cases b
    · rfl
    · exact absurd hr1 (by simp only [σ, cond_true]; linarith)

section Ports

variable {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {lam : IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {δ : ℝ}
  {f : F} {k : Fin 3}

/-- **The points on a boundary edge** of a web in standard position there. -/
theorem HasBoundaryPorts.mem_side_iff (hk : IsFaceCharts o lam κ)
    (h : HasBoundaryPorts lam κ ε w δ W) (hδ : 0 < δ) (hb : lam.IsBoundaryEdge (lam.side f k))
    {p : S × ℝ} : p ∈ W.carrier ∧ p.1 ∈ lam.edgeSet (lam.side f k) ↔
      ∃ j : Fin (w f k).length, (κ f !₂[0, portPlace k + strandPos _ j / 4],
        ε f k * (strandPos _ j / 4)) = p := by
  have hpic := h.picture f k hb
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxe⟩
    obtain ⟨s, hs, hp⟩ : ∃ s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), x.1.1 = κ f !₂[0, portPlace k + s] := by
      obtain ⟨f', k', hb', s, hs, hp⟩ := h.ends x.1 (mem_image_of_mem _ hx)
        (IdealTriangulation.edgeSet_subset_boundary hb hxe)
      have h1 : x.1.1 ∈ lam.edgeSet (lam.side f' k') := hp ▸ hk.mem_edgeSet rfl
        (by simpa using (abs_lt.2 hs).trans (by norm_num))
      have h2 : lam.side f' k' = lam.side f k := by
        by_contra hne
        exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) h1 hxe
      obtain ⟨rfl, rfl⟩ : f' = f ∧ k' = k := by
        have := hb.unique (y₁ := (f', k')) (y₂ := (f, k)) h2 rfl
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      exact ⟨s, hs, hp⟩
    have hxB : x ∈ W.frames ∩ pairsOver (halfThickChart (κ f) (ε f) ''
        {p | p.1.1 ∈ portWindow k δ}) := by
      refine ⟨hx, (halfPoint 0 (portPlace k + s), x.1.2 - heightTilt (ε f) (portPlace k + s)), ?_,
        Prod.ext (hp.symm ▸ by simp [halfThickChart, val_halfPoint le_rfl])
          (by simp [halfThickChart, val_halfPoint le_rfl])⟩
      rw [mem_ofPred_eq, val_halfPoint le_rfl]
      exact ⟨by simpa using hδ, by simpa using abs_lt.2 hs⟩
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
    refine ⟨?_, hk.mem_edgeSet rfl (port_mem le_rfl hj).2⟩
    obtain ⟨y, hy, hy1⟩ := (exists_mem_oriented_framedPoints ((w f k).get j)
      (halfCurve (fun t => t) (fun _ => strandPlace k _ j) fun _ => 0) (Ici 0)
        (halfPoint 0 (strandPlace k _ j), 0)).2 ⟨0, self_mem_Ici, rfl⟩
    have hm := (hpic.symm.subset (mem_image_of_mem _ ⟨mem_iUnion.2 ⟨j, hy⟩, ?_⟩)).1
    · refine ⟨_, hm, Prod.ext ?_ ?_⟩
      · simp [tangentPairMap, halfThickChart, hy1, val_halfPoint le_rfl, strandPlace]
      · simp [tangentPairMap, halfThickChart, hy1, val_halfPoint le_rfl, strandPlace,
          heightTilt_port]
    · show y.1.1.1 ∈ portWindow k δ
      rw [hy1, val_halfPoint le_rfl]
      exact ⟨by simpa using hδ, by simpa [strandPlace] using abs_lt.2 hj⟩

/-- The ends of a web moved by a shear which vanishes on the boundary stay, with all states. -/
theorem HasEnds.exists_heightShear (h : HasEnds W p d) {u : S → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (h0 : ∀ x ∈ (𝓡∂ 2).boundary S, u x = 0) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (h' : HasEnds W' p d),
      W'.frames = tangentPairMap (heightShear hu) '' W.frames ∧
      W'.vertices = heightShear hu '' W.vertices ∧ ∀ s, (h.restate s).Isotopic (h'.restate s) := by
  have hfix : ∀ i, heightShear hu (p i) = p i := fun i =>
    Prod.ext rfl ((congrArg ((p i).2 + ·) (h0 _ (h.fst_mem_boundary i))).trans (add_zero _))
  obtain ⟨W', -, hf, hv, hs⟩ := exists_isotopic_heightShear W hu h0
  have h' : HasEnds W' p d := by
    have h1 := h.image (heightShear hu) (respectsWalls_of_fix
      ((heightShear hu).mdifferentiable (by simp)) fun x hx => Prod.ext rfl (by simp [h0 x.1 hx]))
      hf hv hs
    rwa [show heightShear hu ∘ p = p from funext hfix] at h1
  refine ⟨W', h', hf, hv, fun s => ?_⟩
  obtain ⟨U, hU, hUf, hUv, hUs⟩ := exists_isotopic_heightShear (h.restate s) hu h0
  convert hU using 1
  refine FramedWeb.ext (hf.trans hUf.symm) (hv.trans hUv.symm) (funext fun k => ?_)
  rw [hUs]
  ext q
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, hfix i⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (hfix i).symm⟩

/-- Webs agree over a set of interior points if they have the same framed points and vertices
outside a set which is not over these points. -/
theorem agreeOutside_of_sdiff_eq {A : Set S} (hA : Disjoint A ((𝓡∂ 2).boundary S))
    {B : Set (S × ℝ)} (hB : ∀ q ∈ B, q.1 ∉ A)
    (hf : W.frames \ pairsOver B = W'.frames \ pairsOver B)
    (hv : W.vertices \ B = W'.vertices \ B) : FramedWeb.AgreeOutside (Prod.fst ⁻¹' Aᶜ) W W' :=
  ⟨sdiff_eq_sdiff_of_subset (fun _ hx => hB _ hx) hf, sdiff_eq_sdiff_of_subset hB hv,
    fun _ => Set.ext fun _ => and_congr_left fun hq =>
      iff_of_false (fun h => Set.disjoint_left.1 hA (not_not.1 hq) (W.states_subset h).2)
        fun h => Set.disjoint_left.1 hA (not_not.1 hq) (W'.states_subset h).2⟩

/-- Agreement of webs outside a set is transitive. -/
theorem agreeOutside_trans {B : Set (S × ℝ)} {W W' W'' : FramedWeb (𝓡∂ 2) S n}
    (h : FramedWeb.AgreeOutside B W W') (h' : FramedWeb.AgreeOutside B W' W'') :
    FramedWeb.AgreeOutside B W W'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun k => (h.2.2 k).trans (h'.2.2 k)⟩

/-- A shear changes nothing over a set near which it vanishes. -/
theorem agreeOutside_heightShear {u : S → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) {A : Set S}
    (hA : Disjoint A ((𝓡∂ 2).boundary S)) (h0 : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, u y = 0)
    (hf : W'.frames = tangentPairMap (heightShear hu) '' W.frames)
    (hv : W'.vertices = heightShear hu '' W.vertices) :
    FramedWeb.AgreeOutside (Prod.fst ⁻¹' Aᶜ) W W' := by
  have hid : ∀ q : S × ℝ, q.1 ∈ A → heightShear hu =ᶠ[𝓝 q] id := fun q hq => by
    filter_upwards [continuousAt_fst.eventually (h0 q.1 hq)] with q' hq'
    exact Prod.ext rfl ((congrArg (q'.2 + ·) hq').trans (add_zero _))
  have hid' : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1.1 ∈ A →
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (heightShear hu) x = x := fun x hx => by
    rw [tangentPairMap_congr (hid x.1 hx), tangentPairMap, mfderiv_id]
    rfl
  refine agreeOutside_of_sdiff_eq hA (B := Prod.fst ⁻¹' Aᶜ) (fun _ hq => hq)
    (Set.ext fun x => and_congr_left fun hx => ?_) (Set.ext fun q => and_congr_left fun hq => ?_)
  · rw [hf]
    refine ⟨fun h => ⟨x, h, hid' x (not_not.1 hx)⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [hid' y (not_not.1 hx)]
  · rw [hv]
    refine ⟨fun h => ⟨q, h, (hid q (not_not.1 hq)).eq_of_nhds⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [(hid y (not_not.1 hq)).eq_of_nhds]

/-- Near the edges the shear of a strip vanishes. -/
theorem Strip.IsShear.eventually_eq_zero {m N j : ℕ} {T : Strip N j m} {e r : ℝ} {u : S → ℝ}
    (hT : T.IsShear f k e r κ u) (hk : IsFaceCharts o lam κ) (hr : 0 < r) {x : S} {a : E}
    (hx : x ∈ lam.edgeSet a) : ∀ᶠ y in 𝓝 x, u y = 0 := by
  filter_upwards [(hk.isClosed_image f r hr).isOpen_compl.mem_nhds (by
    rintro ⟨p, hp, rfl⟩
    exact hk.notMem_edgeSet f (hr.trans_le hp) a hx)] with y hy
  by_cases hy' : y ∈ κ f '' {p | 0 < p 0}
  · obtain ⟨p, hp, rfl⟩ := hy'
    have h0 : p 0 < r := not_le.1 fun h => hy ⟨p, h, rfl⟩
    have h1 : p 0 / r < 1 := (div_lt_one hr).2 h0
    rw [hT.1 p hp (by linarith), smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
  · exact hT.2 y hy'

/-- Increasing numbers without gaps are consecutive. -/
theorem exists_eq_add {m N : ℕ} (hm : 0 < m) {l : Fin m → Fin N} (hl : StrictMono l)
    (hc : ∀ i i' l', l i < l' → l' < l i' → ∃ i'', l i'' = l') :
    ∃ j, j + m ≤ N ∧ ∀ i, (l i : ℕ) = j + i := by
  have key : ∀ a (ha : a < m), (l ⟨a, ha⟩ : ℕ) = l ⟨0, hm⟩ + a := by
    intro a
    induction a with
    | zero => exact fun _ => rfl
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have h2 : l ⟨a, by omega⟩ < l ⟨a + 1, ha⟩ := hl (Fin.mk_lt_mk.2 (Nat.lt_succ_self a))
      by_contra h3
      have h4 : (l ⟨a, by omega⟩ : ℕ) + 1 < l ⟨a + 1, ha⟩ := by
        have := Fin.lt_def.1 h2
        omega
      obtain ⟨i, hi⟩ := hc ⟨a, by omega⟩ ⟨a + 1, ha⟩ ⟨l ⟨a, by omega⟩ + 1, h4.trans (Fin.isLt _)⟩
        (Fin.lt_def.2 (Nat.lt_succ_self _)) (Fin.lt_def.2 h4)
      have h5 := Fin.lt_def.1 (hl.lt_iff_lt.1 (show l ⟨a, by omega⟩ < l i by
        rw [hi]; exact Fin.lt_def.2 (Nat.lt_succ_self _)))
      have h6 := Fin.lt_def.1 (hl.lt_iff_lt.1 (show l i < l ⟨a + 1, ha⟩ by
        rw [hi]; exact Fin.lt_def.2 h4))
      simp only at h5 h6
      omega
  refine ⟨l ⟨0, hm⟩, ?_, fun i => key i i.2⟩
  have h1 := key (m - 1) (by omega)
  have h2 := (l ⟨m - 1, by omega⟩).isLt
  omega

/-- A part of a curve has some of its framed points. -/
theorem framedPoints_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {G : ℝ → TangentBundle J M} {s u : Set ℝ} (hu : UniqueDiffOn ℝ u)
    (hG : ∀ t ∈ u, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (G t).proj) s t) (h : u ⊆ s) :
    framedPoints G u ⊆ framedPoints G s := by
  rintro x ⟨t, ht, a, b, c, ha, hb, rfl⟩
  have hv : @Eq E (curveVelocity G u t) (curveVelocity G s t) :=
    congrArg (fun L : ℝ →L[ℝ] E => L 1) (mfderivWithin_subset h (hu t ht).uniqueMDiffWithinAt
      (hG t ht))
  exact ⟨t, h ht, a, b, c, ha, hb, tangentPair_ext rfl (congrArg (a • · : E → E) hv)
    (congrArg (b • (show E from (G t).2) + c • · : E → E) hv)⟩

variable {m : ℕ} {p : Fin m ⊕ ι → S × ℝ} {d : Fin m ⊕ ι → Bool}

/-- **Position of neighbouring ends.**  Consecutive ends on a wall become the ends of a standard
picture, by an isotopy near the boundary and a shear which change nothing over the interior edges.
-/
theorem HasEnds.exists_hasLegs [T2Space S] (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) (hm : 0 < m)
    (h : HasEnds W p d) {C : Set S}
    (hC : ∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inl i)).1 = C)
    (hr : StrictMono fun i => (p (.inl i)).2)
    (hout : ∀ j, connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inr j)).1 = C →
      (∀ i, (p (.inr j)).2 < (p (.inl i)).2) ∨ ∀ i, (p (.inl i)).2 < (p (.inr j)).2) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (p' : Fin m ⊕ ι → S × ℝ) (h' : HasEnds W' p' d)
      (ψ : EuclideanHalfSpace 2 → S) (φ : ℝ → ℝ), HasLegs o W' p' d ψ φ ∧
      (∀ x, ψ x ∉ lam.interiorEdgeSet) ∧
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ (w : Fin m ⊕ ι → Set S) (r : Fin m ⊕ ι → ℝ), IsOrdered p w r → IsOrdered p' w r) ∧
      ∀ s, (h.restate s).Isotopic (h'.restate s) := by
  obtain ⟨w, δ, W₁, hδ, hiso, hB, hv₁, hf₁⟩ := exists_isotopic_hasBoundaryPorts (ε := fun _ _ => 1)
    hk (fun _ _ _ => Or.inl rfl) W lam.isClosed_interiorEdgeSet.isOpen_compl
    lam.disjoint_interiorEdgeSet_boundary.subset_compl_left
  obtain ⟨p₁, h₁, ho₁, hi₁⟩ := h.exists_of_isotopic hn hiso
  have hbd := h₁.fst_mem_boundary
  obtain ⟨hw₁, hlt₁⟩ := ho₁ (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)
    (fun i => (p i).2) ⟨fun i => rfl, fun i j _ => Iff.rfl⟩
  beta_reduce at hw₁ hlt₁
  -- the boundary edge
  obtain ⟨f, k, hb, s₀, hs₀, hp₀⟩ := hB.ends _ (h₁.mem_carrier (.inl ⟨0, hm⟩)) (hbd _)
  have hmem₀ : (p₁ (.inl ⟨0, hm⟩)).1 ∈ lam.edgeSet (lam.side f k) := hp₀ ▸ hk.mem_edgeSet rfl
    (by simpa using (abs_lt.2 hs₀).trans (by norm_num))
  have hCe : C = lam.edgeSet (lam.side f k) := by
    rw [← hC ⟨0, hm⟩, ← hw₁, IdealTriangulation.connectedComponentIn_boundary_eq hb hmem₀]
  have hmem : ∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 = C →
      (p₁ i).1 ∈ lam.edgeSet (lam.side f k) := fun i hi => by
    rw [← hCe, ← hi, ← hw₁]
    exact mem_connectedComponentIn (hbd i)
  have hside := fun q => hB.mem_side_iff hk hδ hb (p := q)
  choose l hl using fun i : Fin m => (hside _).1 ⟨h₁.mem_carrier (.inl i), hmem _ (hC i)⟩
  have hh : ∀ i, (p₁ (.inl i)).2 = strandPos (w f k).length (l i) / 4 := fun i => by
    rw [← hl i, one_mul]
  have hmono : StrictMono l := fun i i' hii => by
    have h2 := (hlt₁ (.inl i) (.inl i') ((hC i).trans (hC i').symm)).2 (hr hii)
    rw [hh, hh] at h2
    by_contra h3
    rcases (not_lt.1 h3).lt_or_eq with h4 | h4
    · linarith [strandPos_lt h4]
    · rw [h4] at h2
      exact lt_irrefl _ h2
  obtain ⟨j, hjm, hj⟩ := exists_eq_add hm hmono fun i i' l' h2 h3 => by
    have h4 := (hside _).2 ⟨l', rfl⟩
    obtain ⟨i'', hi''⟩ := h₁.exists_eq h4.1 (IdealTriangulation.edgeSet_subset_boundary hb h4.2)
    have h5 : connectedComponentIn ((𝓡∂ 2).boundary S) (p i'').1 = C := by
      rw [← hw₁, hi'', hCe, IdealTriangulation.connectedComponentIn_boundary_eq hb h4.2]
    have h6 : (p₁ i'').2 = strandPos (w f k).length l' / 4 := by rw [hi'', one_mul]
    have h7 : (p (.inl i)).2 < (p i'').2 := (hlt₁ _ _ ((hC i).trans h5.symm)).1 (by
      rw [hh, h6]
      linarith [strandPos_lt h2])
    have h8 : (p i'').2 < (p (.inl i')).2 := (hlt₁ _ _ (h5.trans (hC i').symm)).1 (by
      rw [hh, h6]
      linarith [strandPos_lt h3])
    rcases i'' with i'' | i''
    · exact ⟨i'', strandPos_injective _ (by linarith [hh i''])⟩
    · rcases hout i'' h5 with h9 | h9
      · exact absurd (h9 i) h7.not_gt
      · exact absurd (h9 i') h8.not_gt
  -- the shear
  obtain ⟨T⟩ := nonempty_strip hm hjm
  have hδ5 : 0 < δ / 5 := by positivity
  obtain ⟨u, hu, hT⟩ := T.exists_isShear hk f k 1 hδ5
  have hu0 : ∀ x ∈ (𝓡∂ 2).boundary S, u x = 0 := fun x hx =>
    hT.2 x fun ⟨q, hq, he⟩ => hk.notMem_boundary hq (he ▸ hx)
  obtain ⟨W₂, h₂, hf₂, hv₂, hi₂⟩ := h₁.exists_heightShear hu hu0
  rw [show δ = 5 * (δ / 5) by ring] at hB
  obtain ⟨st, hst⟩ := hB.hasWallLegs hk hb hδ5 hn T hjm (by norm_num) hu hT hf₂
  simp only [one_mul] at hst
  obtain ⟨hpic, hno⟩ := hst.hasPicture
  set ψ := T.disc k (δ / 5) (κ f) with hψ
  set φ := T.height 1 with hφ
  have hplace : ∀ i, (ψ (halfPoint 0 (strandPos m i)), φ (strandPos m i)) = p₁ (.inl i) := by
    intro i
    have h3 := T.strand i (l i) (hj i)
    have h4 := T.squeeze_eq _ (abs_le.1 (abs_strandPos_lt i).le)
    rw [← hl i, h3, hψ, hφ, Strip.disc, Strip.height, portDisc, Strip.place, val_halfPoint le_rfl]
    simp [h4]
  have hdir : ∀ i, d (.inl i) = (w f k).get ⟨j + i, by omega⟩ := fun i => by
    have hd := mdifferentiableWithinAt_halfPoint (s := Ici (0 : ℝ)) (x := fun t => t)
      (y := fun _ => strandPos m i) (h := fun t => strandPos m i * smoothTransition (5 / 2 - t))
      contDiffOn_id contDiffOn_const (contDiff_const.mul (smoothTransition.contDiff.comp
        (contDiff_const.sub contDiff_id))).contDiffOn fun t ht => ht
    have hP : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ φ) :=
      hst.halfDisc.1.prodMap hst.height.1.contMDiff
    have hγ : ∀ t ∈ Ici (0 : ℝ), MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t =>
        (ψ (halfPoint t (strandPos m i)), φ (strandPos m i * smoothTransition (5 / 2 - t))))
        (Ici 0) t := fun t ht =>
      (hP.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t (hd t ht)
    refine h₂.eq_of_strand ((hγ 0 self_mem_Ici).mono Icc_subset_Ici_self) ?_ ?_
    · rw [sub_zero, smoothTransition.one_of_one_le (by norm_num), mul_one]
      exact hplace i
    · have h3 := framedPoints_subset (G := upCurve (𝓡∂ 2) fun t =>
        (ψ (halfPoint t (strandPos m i)), φ (strandPos m i * smoothTransition (5 / 2 - t))))
        (u := Icc (0 : ℝ) 1) (s := Ico 0 5) (uniqueDiffOn_Icc one_pos)
        (fun t ht => (hγ t ht.1).mono Ico_subset_Ici_self) fun t ht => ⟨ht.1, by linarith [ht.2]⟩
      have h4 : ∀ (b : Bool) {A B : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))}, A ⊆ B →
          oriented b A ⊆ oriented b B := fun b A B hAB => by
        cases b
        exacts [preimage_mono hAB, hAB]
      refine (h4 _ h3).trans ?_
      rw [← image_wallStrand hst.halfDisc.1 hst.height, ← image_oriented,
        ← oriented_inter_pairsOver]
      rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩
      exact (hst.picture.1.superset ⟨x, ⟨mem_iUnion.2 ⟨i, hx⟩, hxD⟩, rfl⟩).1
  refine ⟨W₂, p₁, h₂, ψ, φ, ⟨hst.halfDisc, hst.height, ?_, fun q hq hqv => ?_,
    fun i => (hplace i).symm, ?_, hno⟩, ?_, ?_, ho₁, fun s => .trans _ _ _ (hi₁ s) (hi₂ s)⟩
  · simp only [hdir]
    exact hpic.1
  · obtain ⟨_, ⟨hq', _⟩, _⟩ := hpic.2.1.subset ⟨hqv, q, hq, rfl⟩
    exact hq'
  · rintro i ⟨q, hq, hqi⟩
    have h3 : ψ q.1 = (p₁ (.inr i)).1 := congrArg Prod.fst hqi
    have h4 : (p₁ (.inr i)).1 ∈ lam.edgeSet (lam.side f k) := by
      refine h3 ▸ hk.mem_edgeSet ?_ ((T.abs_place_sub_lt k _).trans (by norm_num))
      have h5 : q.1.1 0 = 0 := (hst.halfDisc.2.2.2 _).1 (h3 ▸ hbd _)
      simp [h5]
    obtain ⟨l', hl'⟩ := (hside _).1 ⟨h₁.mem_carrier _, h4⟩
    have h5 := hk.injOn_port f k (port_mem le_rfl (strandPos_mem_Ioo l'))
      (port_mem (mul_nonneg hδ5.le q.1.2) (abs_lt.1 (T.abs_lt (q.1.1 1))))
      ((congrArg Prod.fst hl').trans h3.symm)
    have h6 : portPlace k + strandPos (w f k).length l' / 4 =
        portPlace k + (T.mid + T.scale * T.squeeze (q.1.1 1)) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h5
    by_cases h7 : ∃ i' : Fin m, (l' : ℕ) = j + i'
    · obtain ⟨i', hi'⟩ := h7
      obtain rfl : l' = l i' := Fin.ext (hi'.trans (hj i').symm)
      exact Sum.inl_ne_inr (h₁.injective ((hl i').symm.trans hl'))
    · push Not at h7
      exact (T.other l' h7 _).1 (add_left_cancel h6)
  · rintro x hx
    rcases eq_or_lt_of_le x.2 with h3 | h3
    · refine Set.disjoint_left.1 lam.disjoint_interiorEdgeSet_boundary hx ?_
      exact (hst.halfDisc.2.2.2 _).2 h3.symm
    · obtain ⟨x', hx0, hx'⟩ := (hk.image_eq f).subset (mem_image_of_mem _
        (show 0 < (!₂[δ / 5 * x.1 0, T.place k (x.1 1)] : EuclideanSpace ℝ (Fin 2)) 0 from
          mul_pos hδ5 h3))
      obtain ⟨e, he⟩ := mem_iUnion.1 hx
      refine lam.faceMap_notMem_edgeSet_of_pos (f := f) hx0 e ?_
      rw [hx']
      exact he
  · refine agreeOutside_trans (agreeOutside_of_sdiff_eq lam.disjoint_interiorEdgeSet_boundary
      (fun _ hq => hq) hf₁.symm (by rw [hv₁])) (agreeOutside_heightShear hu
        lam.disjoint_interiorEdgeSet_boundary (fun x hx => ?_) hf₂ hv₂)
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    exact hT.eventually_eq_zero hk hδ5 he

end Ports

end FurtherTheorems.SLnInjective
