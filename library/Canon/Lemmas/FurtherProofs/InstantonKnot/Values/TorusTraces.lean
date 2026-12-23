/-
The numbers of the product of a twisted surface and a torus as traces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.SmoothData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleBand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.LineNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.CircleMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.JoinedTraces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.LongCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.NeckFibres
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedTraces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.JoinedTorus

/-!
# Traces from products with a torus

The numbers of the product of a twisted surface and a torus do not change if the second circle of
the torus becomes longer and longer.  Then they are traces on the homology of the product of the
surface and the first circle, if it has a frame.

## Main result

* `FurtherProofs.InstantonKnot.ClosedSum.IsProduct.eventually_areTwistedTraces`: the theorem.
-/

open scoped Manifold ContDiff Real Topology Quaternion NNReal
open Set Manifold Filter Module Function MeasureTheory InstantonFloer.Admissible
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Volume

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {s : L → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {T : MetricFrame I M 4}
  {j : OpenPartialHomeomorph L M} {τ : M → ℝ} {r : ℝ} {η κ : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {σ : ℝ} {ε : κ → ℝ}
  {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}

/-- A half of a closed manifold with a long neck is part of it up to the middle of the neck, so that
its volume there is at most that of the manifold. -/
private theorem volume_le (h : T'.IsNeckHalf T j s τ r) (hr : 0 < r)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {a : ℝ} (ha : a < 2 * r + 3) :
    T'.volume.real {x | W.time x ≤ a} ≤ T.volume.real univ := by
  have h1 : {x | W.time x ≤ a} ⊆ j.source := fun x hx =>
    h.source_eq.ge (hs.lt_of_lt (by linarith) (lt_of_le_of_lt hx ha))
  have h2 : T'.volume j.source ≤ T.volume univ := by
    have h3 := congrArg (fun μ => μ univ) h.map_restrict
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable .univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h3
    exact h3.trans_le (measure_mono (subset_univ _))
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono h1).trans h2)

end Volume

/-- Small numbers for which two inequalities hold. -/
private theorem exists_small (v w : ℝ) : ∃ ε > 0,
    (ε + ε) ^ 2 / 2 * (v + v) + 2 * (2 * ε) < π ^ 2 ∧ (ε + ε) ^ 2 * w < 1 := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, (ε + ε) ^ 2 / 2 * (v + v) + 2 * (2 * ε) < π ^ 2 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (by positivity)
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, (ε + ε) ^ 2 * w < 1 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos
  obtain ⟨ε, h3, hε⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ε, hε, h3⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- The metric in which the second circle of the torus is longer by a factor. -/
private theorem exists_circleStretch {T₂ : MetricFrame I B 2}
    {T₀ : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
    (hT₀ : T₀.frame = (T₂.prod squareTorus).frame) {v : ℝ} (hv : 0 < v) :
    ∃ (G : T₀.Stretch) (G' : (T₂.prod squareTorus).Stretch),
      (∀ x, G'.toFun x = Matrix.diagonal ![1, 1, 1, v]) ∧
        ((T₂.prod squareTorus).stretch G').IsIsometry (T₀.stretch G) (.refl _) := by
  have h1 {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
      (hT : T.frame = (T₂.prod squareTorus).frame) :
      ∃ G : T.Stretch, ∀ x, G.toFun x = Matrix.diagonal ![1, 1, 1, v] := by
    obtain ⟨G, -, hG⟩ := exists_isSmoothFamily_diagonal (Λ := ℝ) hT (v := fun _ => v⁻¹)
      contDiff_const (fun _ => inv_pos.2 hv) fun _ _ => rfl
    refine ⟨G 0, fun ⟨x, q⟩ => ?_⟩
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
    rw [hG, inv_inv]
  obtain ⟨G, hG⟩ := h1 hT₀
  obtain ⟨G', hG'⟩ := h1 rfl
  refine ⟨G, G', hG', (MetricFrame.isIdentification_refl_iff.2 (funext₂ fun i x => ?_)).isIsometry⟩
  show ∑ j, G'.toFun x i j • (T₂.prod squareTorus).frame j x = ∑ j, G.toFun x i j • T₀.frame j x
  rw [hG, hG', hT₀]

variable {o₀ : ∀ N : FloerSlice, N.datum.Signs} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
  (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
    ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r'))
  (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
    Official.IsCarried N.orientation d τ)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space B]
  [CompactSpace B] [ConnectedSpace B] {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ}
  {z₀ : FlatTorus 2} {Q : B → Matrix (Fin 2) (Fin 2) ℂ} {f : B → FlatTorus 2} {k : ℕ}
include ho₀ hσ hS

section Surface

variable [MeasurableSpace B] [BorelSpace B] {T₂ : MetricFrame I B 2}
  {T₀ : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {F₀ : QuaternionBundle T₀}
  {κ : B × FlatTorus 2 → ℝ} {α : ℝ × ℝ → B} {b : ℝ} {c : ℝ≥0}

/-- Numbers which do not depend on the length of the second circle of the torus, as long as it is
bounded, are traces. -/
private theorem areTwistedTraces (hk : IsTwistedSurface I Q f k) (hQ : IsLineField I Q)
    (hf : ContMDiff I (𝓡 2) ∞ f) (hg : IsLineOf (𝓡 2) {z₀} g)
    (hT₀ : T₀.frame = (T₂.prod squareTorus).frame) (hκ : T₀.HasPlaneFactor κ)
    (hF₀ : F₀.ConsistsOf fun p => tensorLine (Q p.1) (g (p.2 + f p.1))) (hα : T₂.IsBand α b c)
    (hF₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      F₀.IsOddTorus fun z => (α (s, z.1), FlatTorus.proj !₂[z.2, t])) (hq : F₀.charge 0 = 1 / 2)
    (hd : (0 : Perturbation F₀).problem.HasDimension ((), 0) 4) {L₀ : ℝ} (hL₀ : √π < L₀)
    (hL₀' : √π * (b ^ 2 * (c * (2 * π ^ 2))) < L₀) {p q : ℝ} (h : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      (∀ t, 0 < w t) → Periodic w 1 → 1 ≤ ∫ t in 0..1, w t → √π * ∫ t in 0..1, w t ≤ L₀ →
        ∀ G : T₀.Stretch,
          (∀ x y, G.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (w (y 1))⁻¹]) →
            (F₀.stretch G).HasNumbers
              (T₀.carryBivector (T₀.stretch G) fun _ => surfaceBivector (1 / π)) p q) :
    AreTwistedTraces k p q := by
  have hE : finrank ℝ E = 2 := T₂.finrank_eq
  have ha : (0 : ℝ) < 1 + 3 := by norm_num
  have hr (i : ℕ) : (2 : ℝ) ≤ i + 2 := by linarith [i.cast_nonneg (α := ℝ)]
  -- the metrics and the small numbers
  choose G G' hG' hG using fun i : ℕ =>
    exists_circleStretch hT₀ (v := √π / (4 * (i + 2 + (1 + 3)) + 16)) (by positivity)
  obtain ⟨ε, hε, hε₁, hε₂⟩ := exists_small ((T₀.stretch (G 0)).volume.real univ)
    (b ^ 2 * (c * (π * T₂.volume.real univ)))
  -- the bent cylinders
  obtain ⟨N, Φ, β, t₀, e, hN, hNε, hΦ, hθ, hl, he, he'⟩ :=
    hk.exists_slice hQ hf hg hE T₂ squareCircle hε
  obtain ⟨U, hU⟩ := hl.exists_isLineBy
  obtain ⟨u, hu, h1⟩ := hF₀.exists_joinsEnds_torus hΦ hU
  have hφ := SliceIso.hasSign_phase hU hu
  obtain ⟨m, m', W, W', hW, hW', h2⟩ :=
    h1 he (SliceIso.isIsometric_of_reflection hΦ he') (he.trans hφ)
  obtain ⟨P, hPs, hPR, hP, hPε, hPc⟩ := m.exists_isRegularUpTo one_pos hε
  obtain ⟨P', hPs', hPR', hP', hPε', hPc'⟩ := m'.exists_isRegularUpTo one_pos hε
  have h3 (k : Unit ⊕ Unit) : let K := (Sum.elim (fun _ => N) (fun _ => N) k).datum
      ∀ X, K.bundle.IsConnection X → ∀ y, ‖K.term.toFun X y‖ ≤ ε := by
    rcases k with _ | _ <;> exact fun X hX y => hNε.norm_toFun_le y hX
  have hPε₁ := hPε ε hε.le (Sum.rec (Sum.rec (fun i => i.elim) fun i => i.elim) h3)
  have hPε₁' := hPε' ε hε.le (Sum.rec h3 (Sum.rec (fun i => i.elim) fun i => i.elim))
  -- the closed manifolds
  obtain ⟨s₀, hs₀⟩ := W.isEndSystem.exists_isEndTime .inl
  obtain ⟨s₀', hs₀'⟩ := W'.isEndSystem.exists_isEndTime .inl
  obtain ⟨s, hs⟩ := (W.late ha.le).isEndSystem.exists_isEndTime .inl
  obtain ⟨s', hs'⟩ := (W'.late ha.le).isEndSystem.exists_isEndTime .inl
  choose T F X hX hX₁ hX₂ hX₃ using fun i : ℕ =>
    h2 (i + 2 + (1 + 3)) s₀ s₀' (by linarith [hr i]) hs₀ hs₀'
  choose V hV using fun i => (hX i).exists_hasOuterEnds
  have h3 (i : ℕ) := hX₃ i (F' := F₀.stretch (G i)) (hG' i) (hG i) fun k l x hx hk hl =>
    (MetricBundle.isIdentification_refl (F := F₀.toMetricBundle)).isCovered k l x hx hk hl
  have hv : (ε + ε) ^ 2 / 2 * (m.frame.volume.real {x | (W.late ha.le).time x ≤ 3} +
      m'.frame.volume.real {x | (W'.late ha.le).time x ≤ 3}) +
        2 * (Fintype.card (Unit ⊕ Unit) * ε) < π ^ 2 := by
    let Y := (X 0).later (two_pos.trans_le (hr 0)) ha.le ((hX 0).isEndTime_left.isLaterTime ha hs)
      ((hX 0).isEndTime_right.isLaterTime ha hs') hs.toIsNeckTime hs'.toIsNeckTime
    have h4 := volume_le Y.isNeckHalf_left Y.pos hs (a := 3) (by norm_num)
    have h5 := volume_le Y.isNeckHalf_right Y.pos hs' (a := 3) (by norm_num)
    rw [← (h3 0).1.volume_eq] at h4 h5
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity : 0 ≤ (ε + ε) ^ 2 / 2)
    simp only [Fintype.card_sum, Fintype.card_unit]
    push_cast
    linarith
  -- the numbers
  obtain ⟨𝓣, -, h𝓣, h𝓣'⟩ := N.exists_isSmoothTerm_detects
  obtain ⟨S, hS₁, hS₂, hS₃, hS₄, hS₅⟩ := LongNeck.exists_isStretching_hasNumbers hX hV
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) hr ha hs hs'
    (Bordism.exists_late_time_pos hW) (Bordism.exists_late_time_pos hW') (by simp) (by simp)
    (by simp) (hW.isCylindricalAfter hPc) (hW'.isCylindricalAfter hPc') one_pos
    (hW.isSlicedAfter hPR) (hW'.isSlicedAfter hPR') hPs hPs'
    (Bordism.isRegularUpTo_late hW hP ((hW.isCylindricalAfter hPc).late ha.le).isCylindrical)
    (Bordism.isRegularUpTo_late hW' hP' ((hW'.isCylindricalAfter hPc').late ha.le).isCylindrical)
    hT₀ hG' (fun i => by simpa using (hG i).trans (h3 i).1)
    (fun i => (h3 i).2.imp fun _ h => ⟨h.map_mul, fun k l x hx hk hl => h.isCovered k l x hx hk hl⟩)
    hα hF₁ hq hd (k := .inl ()) hΦ (t₀ := t₀) (fun i τ p hτ => (hX₁ i τ _ hτ).trans
      (congrArg (fun p => aroundTorus t₀ (_, p)) (Φ.symm_apply_apply p))) h𝓣' h𝓣 hPε₁ hPε₁'
    (Sum.rec (fun _ X Y hX hY => hNε.abs_function_sub_le hX hY) fun _ X Y hX hY =>
      hNε.abs_function_sub_le hX hY) hv (lt_of_eq_of_lt (by ring) hε₂) hL₀ hL₀'
    (hκ.isClosedBivector (1 / π)) h
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  refine ⟨N.marked, N.data, N.orientation, hN, SliceIso.hasTraces ho₀ hσ hS
    (hf := hφ) (SliceIso.isConjugate_phase_phase hU hu e) hW hW' ⟨1, one_pos, hPR⟩
    ⟨1, one_pos, hPR'⟩ hP hP' hPs hPs' (by simp [hE]) hS₁ hS₃ hS₂
    (fun i => ⟨0, (F i).isConnection_zero, hS₄ i 0 (F i).isConnection_zero⟩) hS₅
    N.marked.isCircleMap_surface fun a₁ => ?_⟩
  -- the surfaces
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (20 + 3 * max a₁ 3)] with i hi
  have h4 := le_max_right a₁ 3
  refine ((hX i).later (two_pos.trans_le (hr i)) ha hs hs').isNeckSurface hT₀ hκ
    (by simpa using (T₀.isPositive_stretch (G i)).symm.trans (h3 i).1.isPositive) (k := .inl ())
    Φ.surjective (ℓ := 4 * (i + 2 + (1 + 3)) + 16) (s₀ := y₀ - 5 / (4 * (i + 2 + (1 + 3)) + 16))
    (fun t p ht => ?_) (b := β) hθ h4 (le_max_left a₁ 3) (by linarith) (by linarith) (by linarith)
  refine (hX₁ i (t + 1 * (1 + 3)) (Φ p) (by linarith)).trans ?_
  rw [Φ.symm_apply_apply]
  exact congrArg (fun t : ℝ => (p.1, torusPoint p.2 (t : AddCircle (1 : ℝ)))) (by ring)

end Surface

variable {hg : IsLineField (𝓡 2) g} {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n}
  [MeasurableSpace (B × FlatTorus 2)] [BorelSpace (B × FlatTorus 2)]
  [MeasurableSpace (holedSurface c i × FlatTorus 2)] [BorelSpace (holedSurface c i × FlatTorus 2)]
  [MeasurableSpace (holedSurface d j × FlatTorus 2)] [BorelSpace (holedSurface d j × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg) (-1)}
  {Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R} {γ : ℝ × FlatTorus 1 → B} {p q : ℕ → ℝ}

/-- **The numbers of the product of a twisted surface and a torus** are traces on the homology of a
twisted product. -/
theorem ClosedSum.IsProduct.eventually_areTwistedTraces (hZ : Z.IsProduct γ Q f)
    (h4 : Z.HasIndexFour) (hb : Z.HasOddBand) (hg₀ : IsLineOf (𝓡 2) {z₀} g)
    (hk : IsTwistedSurface I Q f k) (h : Z.HasNumbers p q) :
    ∀ᶠ n in atTop, AreTwistedTraces k (p n) (q n) := by
  borelize B
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  obtain rfl : ‹MeasurableSpace (B × FlatTorus 2)› = Prod.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans
      (Prod.borelSpace (α := B) (β := FlatTorus 2)).measurable_eq.symm
  obtain ⟨α, b, c, hα⟩ := hb _ ‹_›
  obtain ⟨L₀, hL₀⟩ := exists_gt (max (√π) (√π * (b ^ 2 * (c * (2 * π ^ 2)))))
  filter_upwards [hZ.eventually_hasNumbers h4 hg₀ L₀, h] with n hn hpq
  obtain ⟨T, hT, -⟩ := hZ.exists_frame_eq n
  obtain ⟨κ, hκ⟩ := Z.exists_hasPlaneFactor n
  exact areTwistedTraces ho₀ hσ hS hk hZ.isLineField hZ.contMDiff hg₀ hT hκ (hZ.consistsOf n)
    ((hα n).1 T hT) (hα n).2 (h4.charge_eq (Z.bundle n).isConnection_zero)
    (h4.hasDimension (Z.bundle n).isConnection_zero) ((le_max_left _ _).trans_lt hL₀)
    ((le_max_right _ _).trans_lt hL₀) (hn _ (hκ.isClosedBivector (1 / π)) _ _ hpq)

end FurtherProofs.InstantonKnot
