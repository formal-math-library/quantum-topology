/-
Strips without points of the right edge, cut along the middle line.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.CutLifts

/-!
# A polygon cut into a bigon and itself

An ideal polygon is the strip `[0, 1] × ℝ` without finitely many points of its right edge.  Its
middle line cuts it into a bigon and a copy of itself.  A web that consists of lines near the left
edge can be squeezed to the right half; then the bigon part of every lift consists of lines, and the
polygon part is the web with any states at the left edge.

## Main definitions

* `FurtherTheorems.QuantumTraceNaturality.IsStripCut`: a polygon cut into a bigon and itself.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.IsStripCut.lifts_nonempty`: webs that can be cut.
* `FurtherTheorems.QuantumTraceNaturality.IsStripCut.webPart_frames_eq_lineFrames`: parts of lifts that
  consist of lines.
* `FurtherTheorems.QuantumTraceNaturality.IsStripCut.exists_webPart_right_eq`,
  `FurtherTheorems.QuantumTraceNaturality.IsStripCut.eq_of_webPart_right_eq`: exactly one lift has the
  web as its polygon part.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

universe u

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein Skein.SLnTriangle FurtherTheory.CornerGeneration

/-- The polygon `Q`, the strip without the points `(1, y)`, `y ∈ M`, is cut along its middle line
into the bigon `B` and a copy of itself: the cut surface `G` is their disjoint union. -/
structure IsStripCut {B Q G : Type u} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
    [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
    [IsManifold (𝓡∂ 2) ∞ Q] [TopologicalSpace G] [ChartedSpace (EuclideanHalfSpace 2) G]
    [IsManifold (𝓡∂ 2) ∞ G] (M : Set ℝ) (oB : Manifold.Orientation (𝓡∂ 2) B)
    (oQ : Manifold.Orientation (𝓡∂ 2) Q) (oG : Manifold.Orientation (𝓡∂ 2) G)
    (XB YB : B → ℝ) (PB : ℝ × ℝ → B) (XQ YQ : Q → ℝ) (PQ : ℝ × ℝ → Q) (i : B → G) (r : G → B)
    (j : Q → G) (s : G → Q) (pr : G → Q) : Prop where
  bigon : IsStrip ∅ XB YB PB
  polygon : IsStrip M XQ YQ PQ
  left : IsSummand oB oG i r
  right : IsSummand oQ oG j s
  disjoint : Disjoint (range i) (range j)
  union : range i ∪ range j = univ
  isEdgeGluing : IsEdgeGluing oG oQ (i '' {z | XB z = 1}) (j '' {z | XQ z = 0}) pr
  pr_left : ∀ z, XQ (pr (i z)) = XB z / 2 ∧ YQ (pr (i z)) = YB z
  pr_right : ∀ z, XQ (pr (j z)) = (1 + XQ z) / 2 ∧ YQ (pr (j z)) = YQ z

namespace IsStripCut

variable {B Q G : Type u} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q] [TopologicalSpace G] [ChartedSpace (EuclideanHalfSpace 2) G]
  [IsManifold (𝓡∂ 2) ∞ G] {M : Set ℝ} {oB : Manifold.Orientation (𝓡∂ 2) B}
  {oQ : Manifold.Orientation (𝓡∂ 2) Q} {oG : Manifold.Orientation (𝓡∂ 2) G}
  {XB YB : B → ℝ} {PB : ℝ × ℝ → B} {XQ YQ : Q → ℝ} {PQ : ℝ × ℝ → Q} {i : B → G} {r : G → B}
  {j : Q → G} {s : G → Q} {pr : G → Q} {n : ℕ} {A : Set Line} {V : FramedWeb (𝓡∂ 2) Q n}

/-- The points of the left edge of a strip. -/
theorem mk_zero_mem_stripRegion (M : Set ℝ) (y : ℝ) : ((0 : ℝ), y) ∈ stripRegion M :=
  ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 zero_ne_one⟩

/-- The points of the right edge of the bigon. -/
theorem mk_one_mem_stripRegion (y : ℝ) : ((1 : ℝ), y) ∈ stripRegion ∅ :=
  ⟨⟨zero_le_one, le_rfl⟩, fun _ => notMem_empty _⟩

/-- The wall of the cut is the middle line. -/
theorem image_wall (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr) :
    pr '' (i '' {z | XB z = 1}) = {z | XQ z = 1 / 2} := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (h.pr_left y).1.trans (congrArg (· / 2) hy)
  · intro hz
    have hq := mk_one_mem_stripRegion (YQ z)
    refine ⟨_, ⟨PB (1, YQ z), h.bigon.fst_point _ hq, rfl⟩, h.polygon.ext ?_ ?_⟩
    · rw [(h.pr_left _).1, h.bigon.fst_point _ hq]
      exact Eq.symm hz
    · rw [(h.pr_left _).2, h.bigon.snd_point _ hq]

/-- The map that glues the polygon from its parts cuts it along the middle line. -/
theorem isCutMap (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr) :
    IsCutMap pr {z | XQ z = 1 / 2} :=
  h.image_wall ▸ h.isEdgeGluing.isCutMap

/-- **A web that consists of lines over the middle line can be cut.** -/
theorem lifts_nonempty (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr) (hn : 0 < n)
    (hA : InjOn Line.height A) (hf : ∀ x ∈ V.frames, XQ x.1.1 = 1 / 2 → x ∈ lineFrames XQ YQ A)
    (hv : ∀ p ∈ V.vertices, XQ p.1 ≠ 1 / 2) : (V.lifts pr).Nonempty := by
  have := h.isEdgeGluing.t2Space_source
  obtain ⟨nC, nE, c, e, s, hp, hVf, hVv, hVs⟩ := V.exists_param
  have hm : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Q × ℝ)) (s : Set ℝ) (t : ℝ),
      t ∈ s → (⟨(F t).proj, (1 : ℝ) • curveVelocity F s t,
        (1 : ℝ) • (F t).2 + (0 : ℝ) • curveVelocity F s t⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Q × ℝ)) ∈ framedPoints F s := fun F s t ht =>
    ⟨t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩
  simp only [one_smul, zero_smul, add_zero] at hm
  have hmid : ∀ z : Q, XQ z = 1 / 2 → z ∈ (𝓡∂ 2).interior Q := fun z hz => by
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.polygon.boundary_iff, hz]
    norm_num
  refine h.isCutMap.lifts_nonempty_of_isTransverseDrawing hn hp ⟨fun x hx => ?_, fun i t ht => ?_,
    fun j t ht htA => ?_, fun p hp q hq hpA hqA _ hpq => ?_⟩ hVf hVv
  · exact hv (endFrame e x).proj (hVv ▸ ⟨hmid _ hx, x, rfl⟩) hx
  · exact h.polygon.isTransverseAtB Filter.univ_mem
      (((hp.1 i).1.1 t (mem_univ t)).mdifferentiableWithinAt (by simp))
      (hf _ (hVf ▸ Or.inl (mem_iUnion.2 ⟨i, hm _ _ t (mem_univ t)⟩)) ht)
  · exact h.polygon.isTransverseAtB (Icc_mem_nhds ht.1 ht.2)
      (((hp.2.1 j).1.1 t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt (by simp))
      (hf _ (hVf ▸ Or.inr (mem_iUnion.2 ⟨j, hm _ _ t (Ioo_subset_Icc_self ht)⟩)) htA)
  · obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    obtain ⟨a, ha, ha1, ha2⟩ := h.polygon.mem_fst_image_lineFrames.1 ⟨x, hf x (hVf ▸ hx) hpA, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := h.polygon.mem_fst_image_lineFrames.1 ⟨y, hf y (hVf ▸ hy) hqA, rfl⟩
    obtain rfl : a = b := hA ha hb (ha2.symm.trans (hpq.trans hb2))
    exact Prod.ext (h.polygon.ext (hpA.trans hqA.symm) (ha1.trans hb1.symm)) hpq

/-- A map from a strip to the parts of the polygon keeps lines. -/
theorem tangentPairMap_mem_iff (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M' : Set ℝ}
    {X Y : S → ℝ} {P : ℝ × ℝ → S} (hS : IsStrip M' X Y P) {k : S → G}
    (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k) {c : ℝ} (hX : ∀ z, XQ (pr (k z)) = (c + X z) / 2)
    (hY : ∀ z, YQ (pr (k z)) = Y z) {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
      (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map k (id : ℝ → ℝ)) x) ∈
        lineFrames XQ YQ A ↔ x ∈ lineFrames X Y A := by
  have hp := h.isCutMap.contMDiff
  have hk' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map k (id : ℝ → ℝ)) :=
    hk.prodMap contMDiff_id
  have hp' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
    (Prod.map pr (id : ℝ → ℝ)) := hp.prodMap contMDiff_id
  have hc := tangentPairMap_comp (hk'.mdifferentiable (by simp)) (hp'.mdifferentiable (by simp))
  have h1 := tangentPairMap_mem_lineFrames_iff (A := A) (x := x) (G := pr ∘ k)
    hS.mdifferentiableAt_fst hS.mdifferentiableAt_snd h.polygon.mdifferentiableAt_fst
    h.polygon.mdifferentiableAt_snd ((hp.comp hk).mdifferentiableAt (by simp))
    (((hasDerivAt_id' _).const_add c).div_const 2) one_half_pos (hasDerivAt_id' _) one_ne_zero
    injective_id (.of_forall hX) (.of_forall hY)
  rw [Line.image_move_id] at h1
  rw [← h1]
  exact iff_of_eq (congrArg (· ∈ lineFrames XQ YQ A) (congrFun hc x).symm)

/-- The part of a lift over which the web consists of lines. -/
theorem webPart_frames_eq_lineFrames (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {M' : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S} (hS : IsStrip M' X Y P)
    {k : S → G} {t : G → S} {o : Manifold.Orientation (𝓡∂ 2) S}
    (hk : IsSummand o oG k t) {c : ℝ} (hX : ∀ z, XQ (pr (k z)) = (c + X z) / 2)
    (hY : ∀ z, YQ (pr (k z)) = Y z) {W : FramedWeb (𝓡∂ 2) G n} (hW : W ∈ V.lifts pr)
    (hV : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Q × ℝ), x.1.1 ∈ range (pr ∘ k) →
      (x ∈ V.frames ↔ x ∈ lineFrames XQ YQ A)) :
    (hk.webPart W).frames = lineFrames X Y A := by
  ext x
  rw [hk.webPart_frames, hW.1, ← h.tangentPairMap_mem_iff hS hk.contMDiff hX hY]
  exact hV _ ⟨x.1.1, rfl⟩

/-- The polygon part of a lift of a web that was squeezed to the right half is the web. -/
theorem webPart_right_frames (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {σ : ℝ → ℝ} (hσ : IsSqueeze σ) {δ : ℝ} (hδ : 0 < δ)
    (hσδ : ∀ x, δ / 2 ≤ x → σ x = (1 + x) / 2) {U : FramedWeb (𝓡∂ 2) Q n}
    (hU : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Q × ℝ),
      XQ x.1.1 < δ → (x ∈ U.frames ↔ x ∈ lineFrames XQ YQ A))
    {W : FramedWeb (𝓡∂ 2) G n}
    (hW : W ∈ ((h.polygon.isPushMap_squeeze hσ).pushWeb U).lifts pr) :
    (h.right.webPart W).frames = U.frames := by
  ext x
  rw [h.right.webPart_frames, hW.1]
  rcases lt_or_ge (XQ x.1.1) δ with hx | hx
  · rw [hU x hx, ← h.tangentPairMap_mem_iff h.polygon h.right.contMDiff
      (fun z => (h.pr_right z).1) fun z => (h.pr_right z).2]
    refine h.polygon.mem_pushWeb_squeeze_iff hσ (I := Iio δ) (fun x hx => hU x hx) fun t ht => ?_
    refine hσ.strictMono.lt_iff_lt.1 ?_
    rw [ht, hσδ δ (by linarith)]
    refine ((h.pr_right x.1.1).1.trans_lt ?_)
    linarith
  · have hj' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map j (id : ℝ → ℝ)) := h.right.contMDiff.prodMap contMDiff_id
    have hp' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map pr (id : ℝ → ℝ)) := h.isCutMap.contMDiff.prodMap contMDiff_id
    have hc := tangentPairMap_comp (hj'.mdifferentiable (by simp)) (hp'.mdifferentiable (by simp))
    have hev : ∀ᶠ p : Q × ℝ in 𝓝 x.1, δ / 2 ≤ XQ p.1 :=
      ((h.polygon.contMDiff_fst.continuous.comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (by simp only [comp_apply]; linarith))).mono fun p hp => le_of_lt hp
    have he : Prod.map pr (id : ℝ → ℝ) ∘ Prod.map j id =ᶠ[𝓝 x.1]
        Prod.map (squeeze XQ YQ PQ σ) id := hev.mono fun p hp => by
      refine Prod.ext (h.polygon.ext ?_ ?_) rfl
      · exact (h.pr_right p.1).1.trans ((hσδ _ hp).symm.trans (h.polygon.fst_squeeze hσ _).symm)
      · exact (h.pr_right p.1).2.trans (h.polygon.snd_squeeze hσ _).symm
    have hd := he.mfderiv_eq (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    have h1 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) x) =
        tangentPairMap (Prod.map (squeeze XQ YQ PQ σ) id) x :=
      (congrFun hc x).symm.trans (tangentPair_ext he.self_of_nhds
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ =>
          L x.2.1) hd)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ =>
          L x.2.2) hd))
    refine (iff_of_eq (congrArg
      (· ∈ ((h.polygon.isPushMap_squeeze hσ).pushWeb U).frames) h1)).trans ?_
    exact (h.polygon.isPushMap_squeeze hσ).tangentPairMap_injective.mem_set_image

/-- The part of a lift over which the web has no vertices. -/
theorem webPart_vertices_eq_empty {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {k : S → G}
    {t : G → S} {o : Manifold.Orientation (𝓡∂ 2) S} (hk : IsSummand o oG k t)
    {W : FramedWeb (𝓡∂ 2) G n} (hW : W ∈ V.lifts pr)
    (hV : ∀ p ∈ V.vertices, p.1 ∉ range (pr ∘ k)) : (hk.webPart W).vertices = ∅ := by
  rw [hk.webPart_vertices, hW.2.1, eq_empty_iff_forall_notMem]
  exact fun p hp => hV _ hp ⟨p.1, rfl⟩

/-- The polygon part of a lift of a web that was squeezed to the right half has its vertices. -/
theorem webPart_right_vertices (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {σ : ℝ → ℝ} (hσ : IsSqueeze σ) {δ : ℝ} (hσδ : ∀ x, δ ≤ x → σ x = (1 + x) / 2)
    {U : FramedWeb (𝓡∂ 2) Q n} (hU : ∀ p ∈ U.vertices, δ ≤ XQ p.1) {W : FramedWeb (𝓡∂ 2) G n}
    (hW : W ∈ ((h.polygon.isPushMap_squeeze hσ).pushWeb U).lifts pr) :
    (h.right.webPart W).vertices = U.vertices := by
  have hK : ∀ y : Q, δ ≤ XQ y → squeeze XQ YQ PQ σ y = pr (j y) := fun y hy =>
    h.polygon.ext (((h.polygon.fst_squeeze hσ y).trans (hσδ _ hy)).trans (h.pr_right y).1.symm)
      ((h.polygon.snd_squeeze hσ y).trans (h.pr_right y).2.symm)
  ext ⟨z, t⟩
  rw [h.right.webPart_vertices, hW.2.1]
  constructor
  · rintro ⟨⟨y, t'⟩, hy, he⟩
    obtain rfl : t' = t := congrArg (fun q : Q × ℝ => q.2) he
    have h1 : pr (j y) = pr (j z) := (hK y (hU _ hy)).symm.trans (congrArg Prod.fst he)
    have h2 := congrArg XQ h1
    have h3 := congrArg YQ h1
    rw [(h.pr_right y).1, (h.pr_right z).1] at h2
    rw [(h.pr_right y).2, (h.pr_right z).2] at h3
    rwa [← h.polygon.ext (z := y) (z' := z) (by linarith) h3]
  · exact fun hz => ⟨(z, t), hz, Prod.ext (hK z (hU _ hz)) rfl⟩

/-- The end points of a lift over the right edge of the polygon. -/
theorem mem_webPart_right_states (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {W : FramedWeb (𝓡∂ 2) G n} (hW : W ∈ V.lifts pr) {p : Q × ℝ} (hp : XQ p.1 = 1)
    {k : Fin n} : p ∈ (h.right.webPart W).states k ↔ p ∈ V.states k := by
  have h1 : pr (j p.1) = p.1 := h.polygon.ext (by rw [(h.pr_right _).1, hp]; norm_num)
    (h.pr_right _).2
  have h2 := hW.2.2.1 k (j p.1, p.2) (by
    rw [h1]
    exact (h.polygon.boundary_iff _).2 (.inr hp))
  rw [h.right.webPart_states]
  refine h2.trans (iff_of_eq (congrArg (· ∈ V.states k) (Prod.ext h1 rfl)))

/-- The end points of a lift over the left edge of the bigon. -/
theorem mem_webPart_left_states_left (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {W : FramedWeb (𝓡∂ 2) G n} (hW : W ∈ V.lifts pr) {y t : ℝ} {k : Fin n} :
    (PB (0, y), t) ∈ (h.left.webPart W).states k ↔ (PQ (0, y), t) ∈ V.states k := by
  have hq := fun M' => mk_zero_mem_stripRegion M' y
  have h1 : pr (i (PB (0, y))) = PQ (0, y) := by
    refine h.polygon.ext ?_ ?_
    · rw [(h.pr_left _).1, h.bigon.fst_point _ (hq _), h.polygon.fst_point _ (hq _), zero_div]
    · rw [(h.pr_left _).2, h.bigon.snd_point _ (hq _), h.polygon.snd_point _ (hq _)]
  have h2 := hW.2.2.1 k (i (PB (0, y)), t) (by
    rw [h1]
    exact (h.polygon.boundary_iff _).2 (.inl (h.polygon.fst_point _ (hq _))))
  rw [h.left.webPart_states]
  exact h2.trans (iff_of_eq (congrArg (· ∈ V.states k) (Prod.ext h1 rfl)))

/-- The end points of a lift over the wall. -/
theorem mem_webPart_left_states_right (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {W : FramedWeb (𝓡∂ 2) G n} (hW : W ∈ V.lifts pr) {y t : ℝ} {k : Fin n} :
    (PB (1, y), t) ∈ (h.left.webPart W).states k ↔
      (PQ (0, y), t) ∈ (h.right.webPart W).states k := by
  have h0 := mk_zero_mem_stripRegion M y
  have h1 := mk_one_mem_stripRegion y
  rw [h.left.webPart_states, h.right.webPart_states]
  refine hW.2.2.2 k _ _ t (h.polygon.ext ?_ ?_)
  · rw [(h.pr_left _).1, (h.pr_right _).1, h.bigon.fst_point _ h1, h.polygon.fst_point _ h0,
      add_zero]
  · rw [(h.pr_left _).2, (h.pr_right _).2, h.bigon.snd_point _ h1, h.polygon.snd_point _ h0]

/-- **A lift is determined by its polygon part.** -/
theorem eq_of_webPart_right_eq (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    {W W' : FramedWeb (𝓡∂ 2) G n} (hW : W ∈ V.lifts pr) (hW' : W' ∈ V.lifts pr)
    (he : h.right.webPart W = h.right.webPart W') : W = W' := by
  have hright : ∀ k (y : Q) (t : ℝ), (j y, t) ∈ W.states k ↔ (j y, t) ∈ W'.states k := by
    intro k y t
    have h1 := congrArg (fun U : FramedWeb (𝓡∂ 2) Q n => (y, t) ∈ U.states k) he
    simp only [h.right.webPart_states] at h1
    exact iff_of_eq h1
  refine FramedWeb.ext (hW.1.trans hW'.1.symm) (hW.2.1.trans hW'.2.1.symm)
    (funext fun k => Set.ext ?_)
  rintro ⟨g, t⟩
  rcases (h.union ▸ mem_univ g : g ∈ range i ∪ range j) with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · by_cases hb : pr (i z) ∈ (𝓡∂ 2).boundary Q
    · exact (hW.2.2.1 k (i z, t) hb).trans (hW'.2.2.1 k (i z, t) hb).symm
    by_cases hw : XQ (pr (i z)) = 1 / 2
    · have h0 := mk_zero_mem_stripRegion M (YB z)
      have h1 : pr (i z) = pr (j (PQ (0, YB z))) := by
        refine h.polygon.ext (hw.trans ?_) ?_
        · rw [(h.pr_right _).1, h.polygon.fst_point _ h0, add_zero]
        · rw [(h.pr_left _).2, (h.pr_right _).2, h.polygon.snd_point _ h0]
      exact (hW.2.2.2 k _ _ t h1).trans ((hright k _ t).trans (hW'.2.2.2 k _ _ t h1).symm)
    · refine iff_of_false (fun hk => ?_) fun hk => ?_ <;>
        exact not_or.2 ⟨hb, hw⟩ ((h.isCutMap.mem_boundary_iff _).1 (FramedWeb.states_subset _ hk).2)
  · exact hright k y t

/-- **The web itself is the polygon part of a lift** of the web squeezed to the right half. -/
theorem exists_webPart_right_eq (h : IsStripCut M oB oQ oG XB YB PB XQ YQ PQ i r j s pr)
    (hn : 0 < n) {σ : ℝ → ℝ} (hσ : IsSqueeze σ) {δ : ℝ} (hδ : 0 < δ)
    (hσδ : ∀ x, δ / 2 ≤ x → σ x = (1 + x) / 2) (hA : InjOn Line.height A)
    {U : FramedWeb (𝓡∂ 2) Q n} (hU : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Q × ℝ),
      XQ x.1.1 < δ → (x ∈ U.frames ↔ x ∈ lineFrames XQ YQ A))
    (hUv : ∀ p ∈ U.vertices, δ ≤ XQ p.1) :
    ∃ W ∈ ((h.polygon.isPushMap_squeeze hσ).pushWeb U).lifts pr, h.right.webPart W = U := by
  set V := (h.polygon.isPushMap_squeeze hσ).pushWeb U with hV
  have hσδ' := hσδ δ (by linarith)
  have hVA : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Q × ℝ), XQ x.1.1 = 1 / 2 →
      (x ∈ V.frames ↔ x ∈ lineFrames XQ YQ A) := fun x hx =>
    h.polygon.mem_pushWeb_squeeze_iff hσ (I := Iio δ) (fun x hx => hU x hx) fun t ht =>
      hσ.strictMono.lt_iff_lt.1 (by rw [ht, hx, hσδ']; linarith)
  obtain ⟨L, hL⟩ := h.isCutMap.exists_liftsEquiv <| h.lifts_nonempty (V := V) hn hA
    (fun x hx hx' => (hVA x hx').1 hx) (by
      rintro _ ⟨p, hp, rfl⟩
      show XQ (squeeze XQ YQ PQ σ p.1) ≠ _
      have := hUv p hp
      rw [h.polygon.fst_squeeze hσ, hσδ _ (by linarith)]
      exact (by linarith : 1 / 2 < (1 + XQ p.1) / 2).ne')
  have h0 := mk_zero_mem_stripRegion M
  -- the states of the crossings are those of the web at the left edge
  have hst : ∀ q : V.crossings {z | XQ z = 1 / 2}, ∃ k, (PQ (0, YQ q.1.1), q.1.2) ∈ U.states k := by
    rintro ⟨q, ⟨x, hx, rfl⟩, hq⟩
    obtain ⟨a, ha, ha1, ha2⟩ := h.polygon.mem_fst_image_lineFrames.1 ⟨x, (hVA x hq).1 hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := (h.polygon.mem_fst_image_lineFrames
      (p := (PQ (0, YQ x.1.1), x.1.2))).2 ⟨a, ha, (h.polygon.snd_point _ (h0 _)).trans ha1, ha2⟩
    refine (U.existsUnique_states ⟨y, (hU y ?_).2 hy, hy'⟩ ?_).exists
    · rw [hy', h.polygon.fst_point _ (h0 _)]
      exact hδ
    · exact (h.polygon.boundary_iff _).2 (.inl (h.polygon.fst_point _ (h0 _)))
  choose ρ hρ using hst
  have hf := h.webPart_right_frames hσ hδ hσδ hU (L ρ).2
  refine ⟨L ρ, (L ρ).2, FramedWeb.ext hf (h.webPart_right_vertices hσ
    (fun x hx => hσδ x (by linarith)) hUv (L ρ).2) (funext fun k => Set.ext fun p => ?_)⟩
  by_cases hb : p.1 ∈ (𝓡∂ 2).boundary Q
  · rcases (h.polygon.boundary_iff _).1 hb with hp | hp
    · have hw : XQ (pr (j p.1)) = 1 / 2 := by rw [(h.pr_right _).1, hp, add_zero]
      have hq : (PQ (0, YQ (pr (j p.1))), p.2) = p := by
        rw [(h.pr_right _).2, ← hp, h.polygon.point_coord]
      have hmem : ∀ hc : Prod.map pr (id : ℝ → ℝ) (j p.1, p.2) ∈
          V.crossings {z | XQ z = 1 / 2}, p ∈ U.states (ρ ⟨_, hc⟩) := fun hc =>
        (iff_of_eq (congrArg (· ∈ U.states (ρ ⟨_, hc⟩)) hq)).1 (hρ ⟨_, hc⟩)
      rw [h.right.webPart_states]
      refine (hL ρ k (j p.1, p.2) hw).trans ⟨?_, fun hk => ?_⟩
      · rintro ⟨hc, rfl⟩
        exact hmem hc
      · have hp' : p ∈ (h.right.webPart (L ρ).1).carrier := by
          rw [FramedWeb.carrier, hf]
          exact (U.states_subset hk).1
        rw [h.right.webPart_carrier] at hp'
        have hc : Prod.map pr (id : ℝ → ℝ) (j p.1, p.2) ∈ V.crossings {z | XQ z = 1 / 2} :=
          ⟨(h.isCutMap.mem_carrier_of_mem_lifts (L ρ).2).1 hp', hw⟩
        exact ⟨hc, (U.existsUnique_states (U.states_subset hk).1 hb).unique (hmem hc) hk⟩
    · rw [h.mem_webPart_right_states (L ρ).2 hp, h.polygon.pushWeb_squeeze_states hσ]
  · exact iff_of_false (fun hk => hb (FramedWeb.states_subset _ hk).2)
      fun hk => hb (FramedWeb.states_subset _ hk).2

end IsStripCut

end FurtherTheorems.QuantumTraceNaturality
