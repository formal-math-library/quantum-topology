/-
Arcs across a strip in coordinates, as webs, and their deformations.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Lines
import Canon.Lemmas.Skein.SLnTriangle.ArcDrawing

/-!
# Arcs across a strip in coordinates

An arc from one edge of a strip to the other is given by its position `g` and its framing `φ` on
`[0, 1]`, both in the coordinates of the thickened strip.

## Main definitions

* `FurtherTheorems.QuantumTraceNaturality.IsStripArc x₀ M g φ`: the arc is an edge from the edge
  `{x₀} × ℝ` of the strip to the other edge.
* `FurtherTheorems.QuantumTraceNaturality.IsStripArc.stripWeb`: the web that it gives, with two states.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.isotopic_stripWeb`: a family of arcs gives an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein FurtherTheory.CornerGeneration

/-- The position `g` and the framing `φ` on `[0, 1]` draw an edge of the thickened strip from its
edge `{x₀} × ℝ`, `x₀ = 0` or `x₀ = 1`, to its other edge, with upward vertical framing there. -/
structure IsStripArc (x₀ : ℝ) (M : Set ℝ) (g φ : ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The position is smooth. -/
  smooth : ContDiffOn ℝ ∞ g (Icc 0 1)
  /-- The framing is continuous. -/
  continuous_framing : ContinuousOn φ (Icc 0 1)
  /-- The arc starts on the first edge. -/
  start : (g 0).1 = x₀
  /-- The arc ends on the other edge. -/
  stop : (g 1).1 = 1 - x₀
  /-- The other points lie between the edges. -/
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, (g t).1 ∈ Ioo (0 : ℝ) 1
  /-- The arc avoids the missing points. -/
  avoids : ∀ b, (g (endTime b)).1 = 1 → (g (endTime b)).2.1 ∉ M
  /-- The arc is embedded. -/
  injOn : InjOn g (Icc 0 1)
  /-- The framing is independent of the velocity. -/
  independent : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![derivWithin g (Icc 0 1) t, φ t]
  /-- At the ends the framing is upward vertical. -/
  upward : ∀ b, ∃ r : ℝ, 0 < r ∧ φ (endTime b) = (0, 0, r)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n : ℕ} {x₀ : ℝ} {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S} {g φ : ℝ → ℝ × ℝ × ℝ}

namespace IsStripArc

/-- The arc stays in the region of the coordinates. -/
theorem mapsTo (hA : IsStripArc x₀ M g φ) (hx : x₀ = 0 ∨ x₀ = 1) :
    MapsTo g (Icc 0 1) (spaceRegion M) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact ⟨by rw [hA.start]; rcases hx with rfl | rfl <;> simp, hA.avoids false⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact ⟨by rw [hA.stop]; rcases hx with rfl | rfl <;> simp, hA.avoids true⟩
  have h := hA.interior t ⟨h0, h1⟩
  exact ⟨Ioo_subset_Icc_self h, fun h' => absurd h' h.2.ne⟩

/-- The first coordinate of an end. -/
theorem fst_endTime (hA : IsStripArc x₀ M g φ) (b : Bool) :
    (g (endTime b)).1 = bif b then 1 - x₀ else x₀ := by
  cases b
  · exact hA.start
  · exact hA.stop

/-- The ends of the edge are over the boundary. -/
theorem endFrame_boundary (hA : IsStripArc x₀ M g φ) (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P)
    (x : Fin 1 × Bool) :
    (endFrame (fun _ : Fin 1 => fun t => frameAt M P (g t) (φ t)) x).proj.1 ∈
      (𝓡∂ 2).boundary S := by
  refine (h.boundary_iff _).2 ?_
  have h1 := h.fst_point _ (hA.mapsTo hx (endTime_mem_Icc x.2))
  have h2 := h1.trans (hA.fst_endTime x.2)
  rcases hx with rfl | rfl <;> obtain ⟨i, b⟩ := x <;> cases b
  exacts [.inl h2, .inr (h2.trans (sub_zero 1)), .inr h2, .inl (h2.trans (sub_self 1))]

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- An arc across a strip is an edge of a web. -/
theorem isWebParam (hA : IsStripArc x₀ M g φ) (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P)
    (hM : _root_.IsClosed M) (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (fun _ : Fin 1 => fun t => frameAt M P (g t) (φ t)) := by
  have hm := hA.mapsTo hx
  have hX : ∀ t ∈ Icc (0 : ℝ) 1, X (frameAt M P (g t) (φ t)).proj.1 = (g t).1 := fun t ht =>
    h.fst_point _ (hm ht)
  refine ⟨fun i => i.elim0, fun _ => ⟨h.isFramedCurve_frameAt hM (uniqueDiffOn_Icc zero_lt_one)
    hA.smooth hA.continuous_framing hm hA.independent, fun t ht => ?_⟩, fun i => i.elim0,
    fun i => i.elim0, fun j j' t ht t' ht' heq => .inl ⟨Subsingleton.elim _ _, ?_⟩,
    fun x _ => ?_, fun x y hx' hy' hc _ => ?_, fun x hx' => ?_⟩
  · rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.boundary_iff, hX t (Ioo_subset_Icc_self ht)]
    exact not_or.2 ⟨(hA.interior t ht).1.ne', (hA.interior t ht).2.ne⟩
  · refine hA.injOn ht ht' ?_
    rw [← h.coord_spacePoint (hm ht), ← h.coord_spacePoint (hm ht')]
    exact congrArg (coord X Y) heq
  · obtain ⟨r, hr, hφ⟩ := hA.upward x.2
    refine ⟨r, hr, ?_⟩
    have h1 := h.frameAt_vertical (hm (endTime_mem_Icc x.2)) r
    rw [← hφ] at h1
    exact congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h1
  · have h1 := isPreconnected_connectedComponentIn.constant_of_mapsTo (T := ({0, 1} : Set ℝ))
      (toFinite _).isDiscrete h.contMDiff_fst.continuous.continuousOn
      (fun z hz => (h.boundary_iff z).1 (connectedComponentIn_subset _ _ hz))
      (mem_connectedComponentIn hx') (hc ▸ mem_connectedComponentIn hy')
    have h2 : (bif x.2 then 1 - x₀ else x₀) = bif y.2 then 1 - x₀ else x₀ := by
      rw [← hA.fst_endTime, ← hA.fst_endTime, ← hX _ (endTime_mem_Icc _),
        ← hX _ (endTime_mem_Icc _)]
      exact h1
    refine Prod.ext (Subsingleton.elim _ _) ?_
    revert h2
    rcases hx with rfl | rfl <;> cases x.2 <;> cases y.2 <;> simp
  · exact absurd (hA.endFrame_boundary hx h x)
      (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx')

/-- The web of an arc across a strip, with the state `s` at its tail and `t` at its head. -/
def stripWeb (hA : IsStripArc x₀ M g φ) (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P)
    (hM : _root_.IsClosed M) {n : ℕ} (s t : Fin n) : FramedWeb (𝓡∂ 2) S n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => fun r => frameAt M P (g r) (φ r))
  vertices := webVertices (fun _ : Fin 1 => fun r => frameAt M P (g r) (φ r))
  states := webStates (fun _ : Fin 1 => fun r => frameAt M P (g r) (φ r)) fun _ b =>
    bif b then t else s
  exists_param := ⟨_, _, _, _, _, hA.isWebParam hx h hM n, rfl, rfl, rfl⟩

end IsStripArc

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- A family of arcs gives an isotopy between the webs of its first and of its last member. -/
theorem isotopic_stripWeb {G Φ : ℝ → ℝ → ℝ × ℝ × ℝ} (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P)
    (hM : _root_.IsClosed M)
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hΦ : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, IsStripArc x₀ M (G u) (Φ u)) (s t : Fin n) :
    ((hA 0 ⟨le_rfl, zero_le_one⟩).stripWeb hx h hM s t).Isotopic
      ((hA 1 ⟨zero_le_one, le_rfl⟩).stripWeb hx h hM s t) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hm : MapsTo (fun p : ℝ × ℝ => (σ p.1, p.2)) (univ ×ˢ Icc (0 : ℝ) 1)
      (Icc 0 1 ×ˢ Icc 0 1) := fun p hp => ⟨hσ p.1, hp.2⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hG' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G (σ p.1) p.2) (univ ×ˢ Icc 0 1) :=
    hG.comp hs.contDiffOn hm
  have hr : MapsTo (fun p : ℝ × ℝ => G (σ p.1) p.2) (univ ×ˢ Icc (0 : ℝ) 1) (spaceRegion M) :=
    fun p hp => (hA _ (hσ p.1)).mapsTo hx hp.2
  refine .rel _ _ ⟨0, 1, fun _ => Fin.elim0, fun u _ t => frameAt M P (G (σ u) t) (Φ (σ u) t),
    fun _ b => bif b then t else s, fun i => i.elim0, fun _ => ⟨?_, ?_⟩,
    fun u _ => (hA _ (hσ u)).isWebParam hx h hM n, ?_⟩
  · exact h.contMDiffOn_spacePoint.comp hG'.contMDiffOn hr
  · exact h.continuousOn_frameAt hM hG'.continuousOn (hΦ.comp hs.continuous.continuousOn hm) hr
  · simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A web which is drawn by an arc of a strip, with framings that differ by positive factors, is the
web of the arc. -/
theorem eq_stripWeb (hx : x₀ = 0 ∨ x₀ = 1) (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    (hA : IsStripArc x₀ M g φ) {V : FramedWeb (𝓡∂ 2) S n}
    {γ : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s t : Fin n}
    (hf : V.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ))
    (hv : V.vertices = webVertices (fun _ : Fin 1 => γ))
    (hs : V.states = webStates (fun _ : Fin 1 => γ) fun _ b => bif b then t else s)
    {b : ℝ → ℝ} (hb : ∀ r ∈ Icc (0 : ℝ) 1, 0 < b r)
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1, γ r = frameAt M P (g r) (b r • φ r)) :
    V = hA.stripWeb hx h hM s t := by
  have hp : ∀ r ∈ Icc (0 : ℝ) 1, (γ r).proj = (frameAt M P (g r) (φ r)).proj := fun r hr =>
    (congrArg Bundle.TotalSpace.proj (hγ r hr)).trans rfl
  have he : ∀ x, (endFrame (fun _ : Fin 1 => γ) x).proj =
      (endFrame (fun _ : Fin 1 => fun r => frameAt M P (g r) (φ r)) x).proj := fun x =>
    hp _ (endTime_mem_Icc x.2)
  refine FramedWeb.ext (hf.trans ?_) (hv.trans ?_) (hs.trans ?_)
  · refine congrArg (_ ∪ ·) (iUnion_congr fun _ =>
      framedPoints_eq_of_framing (a := fun _ => 0) hb hp fun r hr => ?_)
    refine Eq.trans ?_ ((congrArg (b r • (frameAt M P (g r) (φ r)).2 + ·) (zero_smul ℝ _)).trans
      (add_zero _)).symm
    have h1 := hγ r hr
    refine (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h1).trans ?_
    exact map_smul (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spacePoint P)
      (spaceRegion M) (g r)) (b r) (φ r)
  · exact Set.ext fun p => and_congr_right fun _ => exists_congr fun x => by rw [he]
  · exact funext fun k => Set.ext fun p => and_congr_right fun _ => exists_congr fun x => by rw [he]

end FurtherTheorems.QuantumTraceNaturality
