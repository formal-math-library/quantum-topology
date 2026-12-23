/-
Admissible winding frames of null-homologous knots.
-/
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.Frame
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingKnot
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingPeriodic
import Canon.Lemmas.HeegaardFloer.AnalyticOverDiagram
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedQuadrant

/-!
# Admissible winding frames

The lower circles of a winding frame of a null-homologous knot can be given fingers from a point
in the region of the basepoint `w`, so that the lower circles and the cores are an admissible
diagram at `w`.  With `z` this is a diagram of the knot, and over it lies a diagram with analytic
data that carries the frame.

## Main results

* `FurtherNotions.KnotFloer.isAdmissibleDiagram_of_hasFingers`: fingers prove admissibility.
* `FurtherNotions.KnotFloer.exists_admissible_tubeFrame`: the frame on the surface of a tube.
* `FurtherNotions.KnotFloer.exists_admissibleFrame`: the frame on a diagram with analytic data.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer FloerTheory.InfinityLarge

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **Fingers prove admissibility**: circles with fingers from a point inside a set that misses a
second system, which does not separate the surface, are an admissible diagram with it. -/
theorem isAdmissibleDiagram_of_hasFingers {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {n : ℕ} {a b : Fin n → Circle → S}
    (ha : CurveFamily.IsCurveFamily a)
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hab : CurveFamily.Crosses a b) (hbc : IsPreconnected (circleSet b)ᶜ) {p : S} {U T : Set S}
    (h : HasFingers a p U T) (hpa : p ∉ circleSet a) (hpU : p ∈ U)
    (hU : Disjoint U (circleSet b)) : IsAdmissibleDiagram univ a b {p} := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  obtain ⟨G, hG, hpath⟩ := h
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles hb hbd
  have hGu : G.union = circleSet a := iUnion_congr hG
  have hFu : F.union = circleSet b := iUnion_congr hF
  rw [← hGu] at hpa
  rw [← hFu] at hU hbc
  refine MOV.isAdmissibleDiagram_of_isWitness ha (isCurveFamily_of_isSmoothEmbedding hb hbd) hab
    hG hF (Q := (T ∩ U) \ G.union) (fun hm => hm.elim hpa (disjoint_left.1 hU hpU))
    (fun y hy hm => hm.elim hy.2 (disjoint_left.1 hU hy.1.2))
    (Isotopy.isWitness_of_crossing (fun i e he => ?_) fun x hx => ⟨p, rfl, ?_⟩)
  · obtain ⟨y, hy, hyU, hyG, γ, hγ, h1, h2⟩ := hpath i e he
    exact ⟨p, rfl, y, ⟨⟨hy, hyU⟩, hyG⟩, γ, fun τ => disjoint_left.1 hU (hγ τ), h1, h2⟩
  · exact (F.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨p, disjoint_left.1 hU hpU⟩, hbc⟩).joinedIn p (disjoint_left.1 hU hpU) x hx

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {t : ℕ} {φ : Fin t → E3 → Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The admissible frame** on the surface of a tube with a Seifert map. -/
theorem exists_admissible_tubeFrame (h : SurfaceCollar oY T φ oX C) (ho : T.PreservesOrientation oY)
    {u : C(↥K.complement, Circle)} (hu : IsSeifertMap T u) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ (F : WindingFrame S (t + 1)) (δ₀ : ℝ) (σ : ℝ × ℝ → ℝ),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ ∧
        IsAdmissibleDiagram univ F.lower F.core {F.wPoint} := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨ρ, G, A, H⟩ := h.exists_triangleCoordinates ho hφ hoS hΦ hδ hfeet hlong
  obtain ⟨B, hB, hBpos, hBd, hBl, hBoff, hBr⟩ := h.exists_frameBands ho hφ hoS Φ hΦ hδ hδ1 hfeet
  obtain ⟨c₀, hc₀, hc₀r, -⟩ := exists_longitude h hφ Φ hδ hδ1 hBl hlong
  have hcs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (hB j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  set E : Set S := circleSet fun j => graphCircle (B j) 0 with hE
  have hEc : IsClosed E := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hcs j).isEmbedding.continuous).isClosed
  -- the open quadrant misses the cores
  have hquad : ∀ x : ℝ × ℝ, 0 < x.1 → x.1 < ρ → -ρ < x.2 → x.2 < 0 → A x ∉ E := by
    intro x h1 h2 h3 h4 hm
    have hx : x ∈ cross ρ := mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos h1]
                                                        exact h2⟩)
    have hρ := H.lt_half
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hm
    obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (hB j) v
    have e : level C (Φ (B j (s, 0))) = torusPlane T a₀ θ₀ x :=
      (congrArg (level C ∘ Φ) (hs.symm.trans hv)).trans (H.level_torus x hx)
    induction j using Fin.lastCases with
    | cast i => exact hBoff i (s, 0) (by simp) (e ▸ torusPlane_mem_boundaryTorus T a₀ θ₀ x)
    | last =>
      rw [hBl, show bandPlane T a₀ δ (s, 0) = torusPlane T a₀ θ₀ ((s - θ₀) / (2 * π), 0) by
        rw [bandPlane, clampParam_of_abs_le (by simp)]
        simp only [torusPlane, torusCoord, mul_zero, sub_zero]
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', add_sub_cancel]] at e
      obtain ⟨-, n, hn⟩ := (torusPlane_eq_iff T a₀ θ₀).1 e
      simp only [zero_sub] at hn
      have a : (0 : ℝ) < n := by linarith
      have b : (n : ℝ) < 1 := by linarith
      have a' : 0 < n := by exact_mod_cast a
      have b' : n < 1 := by exact_mod_cast b
      omega
  -- lower circles with fingers
  set μ : Fin (t + 1) := Fin.last t
  set half : Fin (t + 1) × Bool → S := fun x =>
    B x.1 ((if x.1 = μ then θ₀ else 0) + (if x.2 then π else 0), 0)
  obtain ⟨α, hα, hαd, hαc, hαD, hhalf, hαP, hαt, T', -, -, hfing⟩ :=
    H.exists_lowerCircles_quadrant h hφ hH hEc.isOpen_compl hquad
      (b := fun o : Option (Fin (t + 1)) => o.elim c₀ fun j => graphCircle (B j) 0)
      (fun o => by cases o; exacts [hc₀.isSmoothEmbedding, hcs _]) (finite_range half)
  obtain ⟨B', δ', σ, Rb, hB'0⟩ := exists_radialBands Φ hδ hδ1 hfeet hlong hB hBpos hBd hBl hBoff
    hBr hc₀ hc₀r hα hαd (fun i j => hαt i (some j)) (fun i => hαt i none)
    (fun j i m hm => by
      obtain ⟨e, he⟩ := exists_halfTurn_eq (hB j) (if j = μ then θ₀ else 0) m
      rw [he] at hm
      exact disjoint_left.1 (hαP i) hm ⟨(j, e), rfl⟩)
  obtain ⟨F, hF, hlow, hs₀, hband⟩ := exists_tubeFrame_of_radialBands h hu hφ Φ hS Rb
    hαc.isPreconnected hαD zero_lt_one le_rfl
  have hcore : F.core = fun j => graphCircle (B j) 0 := funext fun j => by
    rw [WindingFrame.core, hband]
    exact graphCircle_zero_congr fun s => by simp [hB'0]
  refine ⟨F, _, _, hF, ?_⟩
  have hpa : A (quadrantPoint ρ) ∉ circleSet α := fun hm => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact hhalf _ (quadrantPoint_mem ρ) k hk
  have hρ := H.pos
  have hpE : A (quadrantPoint ρ) ∈ Eᶜ := hquad _ (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith)
  have hadm := isAdmissibleDiagram_of_hasFingers (F.isCurveFamily_lower) F.isSmoothEmbedding_core
    (fun i j hij => F.isCurveFamily_core.disjoint hij) F.crosses_lower_core F.core_isPreconnected
    (hlow.symm ▸ hfing) (hlow.symm ▸ hpa) hpE (hcore ▸ disjoint_compl_left)
  -- the basepoint is in the region of the point from which the fingers start
  obtain ⟨η, hη, hregion⟩ := exists_band_mem_quadrant h H Rb hhalf (E := E) hquad
    fun s _ v hv hm => by
      obtain ⟨j, x, hx⟩ := mem_iUnion.1 hm
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (hB j) x
      replace hx := (hB'0 j r).trans (hr.symm.trans hx)
      have hv' : |v| < 1 := abs_lt.2 ⟨hv.1, by linarith [hv.2]⟩
      obtain rfl := Rb.band_disjoint j μ (r, 0) (s, v) (by simp) hv' hx
      exact hv.2.ne ((Rb.isBand μ).injective (r, 0) (s, v) (by simp) hv' hx).1.symm
  set M := univ \ (circleSet F.lower ∪ circleSet F.core)
  have hMe : univ \ (circleSet α ∪ E) = M := by rw [hE, ← hlow, ← hcore]
  rw [hMe] at hregion
  have hMo : IsOpen M := by
    rw [← hMe, ← compl_eq_univ_sdiff]
    exact ((isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hα k).isEmbedding.continuous).isClosed).union hEc).isOpen_compl
  have hwM : F.wPoint ∈ M := ⟨trivial, fun hm => hm.elim (F.notMem_lower (by norm_num [abs_of_pos]))
    (F.notMem_core (by norm_num [abs_of_pos]) (by norm_num))⟩
  have hw : Tendsto (fun s => B' μ (s, -(1 / 4))) (𝓝[>] θ₀) (𝓝 F.wPoint) := by
    rw [WindingFrame.wPoint, hband, hs₀, hF.index_eq]
    exact (((Rb.isBand μ).contMDiff.continuous.comp (by fun_prop :
      Continuous fun s : ℝ => (s, -(1 / 4 : ℝ)))).tendsto' _ _ (by simp [μ])).mono_left
        nhdsWithin_le_nhds
  obtain ⟨s, hs, hsη⟩ := ((hw.eventually (hMo.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hwM))).and (Ioo_mem_nhdsGT (lt_add_of_pos_right θ₀ hη))).exists
  intro ψ hψ
  refine hadm ψ ⟨hψ.1, ?_, hψ.2.2⟩
  rintro _ rfl
  rw [← hψ.2.1 F.wPoint rfl, ← hψ.1 _ hwM _ hs]
  exact (hψ.1 _ (hMe.subset ⟨trivial, fun hm => hm.elim hpa hpE⟩) _
    (hregion s hsη _ ⟨by norm_num, by norm_num⟩)).symm

/-- **Admissible frames of null-homologous knots.**  The frame lies on the surface of an admissible
diagram with analytic data, whose circles are the lower circles and the cores, and the second
basepoint of the frame makes it a diagram of the knot. -/
theorem exists_admissibleFrame [CompactSpace Y] [ConnectedSpace Y] (ho : T.PreservesOrientation oY)
    {u : C(↥K.complement, Circle)} (hu : IsSeifertMap T u) :
    ∃ (D : AnalyticDiagram oY) (F : WindingFrame D.Surface (D.genus + 1 - 1)),
      F.lower = D.lower ∧ F.core = D.upper ∧ F.wPoint = D.basepoint ∧ D.IsAdmissible ∧
        IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
          (fun _ => D.inclusion F.zPoint) K := by
  obtain ⟨t, φ, a₀, δ, θ₀, hδ, -, hφ, hH, hfeet, hlong⟩ := exists_tunnelFrame oY T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ := exists_surfaceCollar oY hφ hH
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType ho hφ hH) oX (finite_empty (α := X))
  obtain ⟨F, δ₀, σ, W, hadm⟩ := exists_admissible_tubeFrame h ho hu hφ hH hoS Φ hΦ hS
    (lt_min hδ one_pos) (min_le_right δ 1)
    (fun a θ ha => hfeet a θ (ha.trans (by linarith [min_le_left δ 1]))) hlong
  obtain ⟨H₁, H₂, (ι : S → Y), hc, hk⟩ := W.isKnotDiagramOf_tripleW h ho hφ hH hoS hΦ 0 0
  have hc' : IsComplexHeegaardDiagram oY (t + 1) 1 H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.core i) (fun _ => ι F.wPoint) ι := hc
  have hk' : IsKnotDiagram (t + 1) 1 H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.core i) (fun _ => ι F.wPoint) (fun _ => ι F.zPoint) K := hk
  obtain ⟨D, e, hpos, rfl, h₁, h₂, hD, hz⟩ := hc'.exists_analyticDiagram_diffeomorph
  suffices hP : (fun s : (n : ℕ) × (Fin (n + 1 - 1) → Circle → D.Surface) ×
      (Fin (n + 1 - 1) → Circle → D.Surface) =>
        ∃ F : WindingFrame D.Surface (s.1 + 1 - 1), F.lower = s.2.1 ∧ F.core = s.2.2 ∧
          F.wPoint = D.basepoint ∧ IsAdmissibleDiagram univ s.2.1 s.2.2 {D.basepoint} ∧
          IsKnotDiagram s.1 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ s.2.1 i)
            (fun i => D.inclusion ∘ s.2.2 i) (fun _ => D.inclusion D.basepoint)
            (fun _ => D.inclusion F.zPoint) K) ⟨D.genus, D.lower, D.upper⟩ by
    obtain ⟨F', h1, h2, h3, h4, h5⟩ := hP
    have h6 := h4.image D.isDiagram.complexStructure.isEmbedding
    rw [image_univ, D.isDiagram.complexStructure.range_eq, image_singleton] at h6
    exact ⟨D, F', h1, h2, h3, h6, h5⟩
  have hadm' := hadm.image e.toHomeomorph.isEmbedding
  rw [image_univ, e.toHomeomorph.surjective.range_eq, image_singleton] at hadm'
  rw [hD, h₁, h₂, hz]
  exact ⟨F.transport e hpos, rfl, rfl, rfl, hadm', hk'⟩

end FurtherNotions.KnotFloer

end
