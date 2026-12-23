/-
Sheet charts near the boundary points of a cut-open surface other than vertices.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CornerPush
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideTransition

/-!
# Edge charts

Near a boundary point other than a vertex a sheet chart shows the polyhedron, after exchanging the
first two coordinates if necessary, as a triple line along the second axis with the surface in the
half plane on the first.  The exchange does not affect straight pushes, so in either kind of
chart straight pushes are pushes off the sheet at every boundary point.

## Main definitions

* `HandleCalculus.LineField.IsEdgeChart`: such charts.
* `HandleCalculus.LineField.straightPair`, `HandleCalculus.LineField.arcPair`: pairs in a chart.

## Main results

* `HandleCalculus.LineField.IsSheetChart.exists_edgeChart`: edge charts from sheet charts.
* `HandleCalculus.LineField.IsEdgeChart.pushOff_arcs`: pairs along families of arcs.
* `HandleCalculus.LineField.IsSheetChart.pushOff_straight`: straight pairs.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The straight pushes to the two sides, in the chart `g`. -/
def straightPair {V : Type*} (g : (Fin 4 → ℝ) → E) (f : V → E) (z : V) (s : ℝ) : Sym2 E :=
  s(g (straightPush (cubeCoord g (f z)) s), g (sideFlip (straightPush (cubeCoord g (f z)) s)))

/-- The pushes along two families of arcs, in the chart `g`. -/
def arcPair {V : Type*} (g : (Fin 4 → ℝ) → E) (f : V → E) (c : ℝ × ℝ → ℝ)
    (ω : ℝ × ℝ → Fin 3 → ℝ) (c' : ℝ × ℝ → ℝ) (ω' : ℝ × ℝ → Fin 3 → ℝ) (z : V) (s : ℝ) : Sym2 E :=
  s(g (arcPush c ω (cubeCoord g (f z)) s), g (sideFlip (arcPush c' ω' (cubeCoord g (f z)) s)))

/-- The chart `g` shows `X` near the part `N` of the surface as a triple line, with the sheet of
the surface in the half plane on the first axis. -/
structure IsEdgeChart (W X : Set E) (C B : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (g : (Fin 4 → ℝ) → E) (ρ : ℝ) (N : Set (Fin k → ℝ)) : Prop where
  isPL : IsPLEmbeddingOn (Icc (-1) 1) g
  image_subset : g '' Icc (-1) 1 ⊆ W
  pos : 0 < ρ
  subset : N ⊆ C
  injOn : InjOn f N
  mem_nhds : ∀ z ∈ N, N ∈ 𝓝[C] z
  mem_nhds_image : ∀ z ∈ N, g '' Icc (-1) 1 ∈ 𝓝[W] f z
  mem_model : ∀ z ∈ N, ∀ q, ‖q - cubeCoord g (f z)‖ ≤ ρ →
    q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ (g q ∈ X ↔ q ∈ lineModel)
  sheet : ∀ z ∈ N, g (cubeCoord g (f z)) = f z ∧ cubeCoord g (f z) 2 = 0 ∧
    cubeCoord g (f z) 3 = 0 ∧ 0 ≤ cubeCoord g (f z) 0 ∧ (z ∈ B ↔ cubeCoord g (f z) 0 = 0)
  cover : ∀ z ∈ N, ∀ U ∈ 𝓝[C] z, ∀ᶠ q in 𝓝 (cubeCoord g (f z)),
    0 ≤ q 0 → q 2 = 0 → q 3 = 0 → ∃ w ∈ N ∩ U, g q = f w

variable {W X : Set E} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {g : (Fin 4 → ℝ) → E}
  {ρ : ℝ} {N : Set (Fin k → ℝ)} {P : (Fin k → ℝ) → ℝ → Sym2 E} {y : Fin k → ℝ}

namespace IsEdgeChart

/-- The coordinates of a point of the surface lie in the cube. -/
theorem coord_mem (h : IsEdgeChart W X C B f g ρ N) (hy : y ∈ N) :
    cubeCoord g (f y) ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
  (h.mem_model y hy _ (by simp [h.pos.le])).1

/-- A point of the surface lies in the image. -/
theorem mem_image (h : IsEdgeChart W X C B f g ρ N) (hy : y ∈ N) : f y ∈ g '' Icc (-1) 1 :=
  ⟨_, h.coord_mem hy, (h.sheet y hy).1⟩

/-- The coordinates are continuous. -/
theorem continuousOn_coord (h : IsEdgeChart W X C B f g ρ N) (hf : ContinuousOn f C) :
    ContinuousOn (fun z => cubeCoord g (f z)) N :=
  (h.isPL.continuousOn_invFunOn isCompact_Icc).comp (hf.mono h.subset) fun _ hz => h.mem_image hz

/-- The coordinates of a point of the sheet. -/
theorem coord_eq (h : IsEdgeChart W X C B f g ρ N) (hy : y ∈ N) :
    cubeCoord g (f y) = ![cubeCoord g (f y) 0, cubeCoord g (f y) 1, 0, 0] := by
  obtain ⟨-, h2, h3, -⟩ := h.sheet y hy
  ext i
  fin_cases i <;> simp [h2, h3]

/-- Pairs along two distinct families of arcs are pushes off the sheet at the points of the line. -/
theorem pushOff_arcs (h : IsEdgeChart W X C B f g ρ N) (hXW : X ⊆ W) (hB : IsClosed B)
    (hfc : ContinuousOn f C) (hfX : MapsTo f C X) (hy : y ∈ N) (hyB : y ∈ B)
    {c c' : ℝ × ℝ → ℝ} {ω ω' : ℝ × ℝ → Fin 3 → ℝ} (hω : IsArcFamily c ω)
    (hω' : IsArcFamily c' ω') (hd : AreDistinctArcs c ω c' ω') {M : Set (Fin k → ℝ)}
    (hM : M ∈ 𝓝[C] y) {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ z ∈ M, ∀ s ∈ Ioc 0 ε, P z s = arcPair g f c ω c' ω' z s) :
    IsPushOffAt W X C B f P y ∧ ∀ᶠ z in 𝓝[C] y, z ∉ B → HasPairs W X f C P z := by
  obtain ⟨hgy, h2, h3, -, hB0⟩ := h.sheet y hy
  refine pushOff_of_arcs (q₀ := cubeCoord g (f y)) (ρ := ρ / 2) (N := N ∩ M) hXW (h.subset hy) hB
    hfc hfX h.isPL h.image_subset (hB0.1 hyB) h2 h3 (half_pos h.pos)
    (fun q hq => h.mem_model y hy q (by linarith)) hgy (h.mem_nhds_image y hy)
    (inter_subset_left.trans h.subset) (inter_mem (h.mem_nhds y hy) hM)
    (h.injOn.mono inter_subset_left) (fun z hz => ?_) hω hω' hd hε fun z hz s hs => hP z hz.2 s hs
  obtain ⟨hgz, -, -, h0, hBz⟩ := h.sheet z hz.1
  exact ⟨_, _, h0, h.coord_eq hz.1 ▸ h.coord_mem hz.1, (congrArg g (h.coord_eq hz.1)).symm.trans
    hgz, hBz⟩

end IsEdgeChart

/-- The exchange of the two coordinates of the sheet. -/
def axesSwap (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 1, q 0, q 2, q 3]

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {ω : K.Orientation 4} {x₀ : E}
  {S : SimplicialComplex ℝ (Fin k → ℝ)} {κ : Fin 3} {O : Set E} {z : Fin k → ℝ}

/-- An exchange `φ` of coordinates after which a sheet chart shows a triple line near a point
gives an edge chart with the same straight pushes. -/
theorem IsSheetChart.edgeChart_comp (hc : IsSheetChart ω X S f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) S f) (hz : z ∈ N)
    {φ : (Fin 4 → ℝ) → Fin 4 → ℝ} (hφ : φ = id ∨ φ = axesSwap) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hkey : ∀ q, ‖q - cubeCoord g (f z)‖ ≤ 2 * ρ → (InModel κ q ↔ φ q ∈ lineModel) ∧
      (sideFun κ (planeCoord q) = 0 ↔ 0 ≤ φ q 0) ∧
        (planeCoord q ∈ sheetCore κ ↔ 0 < φ q 0)) :
    ∃ N', IsEdgeChart K.space X S.space (S.boundary 2).space f (g ∘ φ) ρ N' ∧ z ∈ N' ∧
      ∀ w ∈ N', ∀ s, straightPair (g ∘ φ) f w s = straightPair g f w s := by
  have hinv : ∀ q, φ (φ q) = q := fun q => by
    rcases hφ with rfl | rfl
    · rfl
    · ext i; fin_cases i <;> simp [axesSwap]
  have hnorm : ∀ q, ‖φ q‖ ≤ ‖q‖ := fun q => by
    rcases hφ with rfl | rfl
    · rfl
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      fin_cases i
      exacts [norm_le_pi_norm q 1, norm_le_pi_norm q 0, norm_le_pi_norm q 2, norm_le_pi_norm q 3]
  have hsub : ∀ q p, φ (q - p) = φ q - φ p := fun q p => by
    rcases hφ with rfl | rfl
    · rfl
    · ext i; fin_cases i <;> simp [axesSwap]
  have hdist : ∀ q p, ‖φ q - φ p‖ = ‖q - p‖ := fun q p => by
    rw [← hsub]
    exact le_antisymm (hnorm _) ((congrArg norm (hinv (q - p))).symm.le.trans (hnorm _))
  have hcube : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, φ q ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q hq => by
    rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff] at hq ⊢
    exact (hnorm q).trans hq
  have hpush : ∀ q s, φ (straightPush q s) = straightPush (φ q) s ∧
      φ (sideFlip q) = sideFlip (φ q) := fun q s => by
    rcases hφ with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · constructor <;> ext i <;> fin_cases i <;> simp [axesSwap, straightPush, sideFlip]
  have hcont : Continuous φ := by
    rcases hφ with rfl | rfl
    · exact continuous_id
    · exact continuous_pi fun i => by fin_cases i <;> simp [axesSwap] <;> fun_prop
  have hPL : IsPLEmbeddingOn (Icc (-1) 1) (g ∘ φ) := by
    rcases hφ with rfl | rfl
    · exact hc.patch.isPositive.1
    · let A : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ :=
        (LinearMap.funLeft ℝ ℝ (![1, 0, 2, 3] : Fin 4 → Fin 4)).toAffineMap
      have hA : ⇑A = axesSwap := by
        funext q i
        fin_cases i <;> rfl
      exact hc.patch.isPositive.1.comp (hA ▸ isPLEmbeddingOn_affine
        (isCompactPolyhedron_Icc _ _) A fun a _ b _ e => by
          rw [hA] at e
          rw [← hinv a, e, hinv]) hcube
  -- the coordinates in the new chart
  have hcoord : ∀ w ∈ N, cubeCoord (g ∘ φ) (f w) = φ (cubeCoord g (f w)) := fun w hw => by
    obtain ⟨hg, -, hq⟩ :=
      hc.patch.coord_spec ⟨(hc.mem w hw).1.1, hc.patch.subset (hc.mem w hw).1.2⟩
    refine (congrArg (cubeCoord (g ∘ φ)) ?_).trans
      (hPL.1.leftInvOn_invFunOn (hcube _ hq))
    rw [comp_apply, hinv, hg]
  have hqc : ContinuousOn (fun w => cubeCoord g (f w)) N :=
    hc.patch.continuousOn_coord.comp (h.continuousOn.mono hc.subset) fun w hw =>
      hc.patch.inter_subset_image ⟨(hc.mem w hw).1.1, hc.patch.subset (hc.mem w hw).1.2⟩
  set N' := N ∩ {w | ‖cubeCoord g (f w) - cubeCoord g (f z)‖ < ρ}
  have hN' : ∀ w ∈ N', N' ∈ 𝓝[S.space] w := fun w hw => inter_mem (hc.mem_nhds w hw.1)
    (nhdsWithin_le_of_mem (hc.mem_nhds w hw.1)
      (((hqc w hw.1).sub continuousWithinAt_const).norm.eventually_lt_const hw.2))
  have hnear : ∀ w ∈ N', ∀ q, ‖q - φ (cubeCoord g (f w))‖ ≤ ρ →
      ‖φ q - cubeCoord g (f z)‖ ≤ 2 * ρ ∧ q ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    intro w hw q hq
    have h1 : ‖φ q - cubeCoord g (f w)‖ ≤ ρ := by
      rwa [← hinv (cubeCoord g (f w)), hdist]
    have h2 : ‖cubeCoord g (f w)‖ ≤ 1 / 4 :=
      (hc.patch.coord_spec ⟨(hc.mem w hw.1).1.1, hc.patch.subset (hc.mem w hw.1).1.2⟩).2.1
    refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (by linarith [le_of_lt (show ‖cubeCoord g (f w) - cubeCoord g (f z)‖ < ρ from hw.2), h1] :
        ‖φ q - cubeCoord g (f w)‖ +
        ‖cubeCoord g (f w) - cubeCoord g (f z)‖ ≤ 2 * ρ), ?_⟩
    rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff, ← hinv q]
    linarith [hnorm (φ q), norm_le_insert' (φ q) (cubeCoord g (f w))]
  have hzN' : z ∈ N' := ⟨hz, by simpa using hρ⟩
  refine ⟨N', ⟨hPL, ?_, hρ, inter_subset_left.trans hc.subset,
    hc.injOn.mono inter_subset_left, hN', fun w hw => ?_, fun w hw q hq => ?_, fun w hw => ?_,
    fun w hw U hU => ?_⟩, hzN', fun w hw s => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hc.patch.image_subset (mem_image_of_mem g (hcube q hq))
  · have himg : g '' Icc (-1) 1 ⊆ (g ∘ φ) '' Icc (-1) 1 := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨φ q, hcube q hq, by rw [comp_apply, hinv]⟩
    exact mem_of_superset (mem_nhdsWithin.2 ⟨O, hc.patch.isOpen, (hc.mem w hw.1).1.1,
      hc.patch.inter_subset_image⟩) himg
  · rw [hcoord w hw.1] at hq
    obtain ⟨hq2, hqI⟩ := hnear w hw q hq
    refine ⟨hqI, ?_⟩
    rw [comp_apply, hc.patch.mem_iff _ (hcube q hqI)]
    exact (hkey _ hq2).1.trans (by rw [hinv])
  · obtain ⟨hS, hg, h0, -⟩ := hc.param_spec hw.1
    have hw2 : ‖cubeCoord g (f w) - cubeCoord g (f z)‖ < ρ := hw.2
    obtain ⟨-, hk2, hk3⟩ := hkey (cubeCoord g (f w)) (by linarith)
    rw [hS, planeCoord_sheetPoint] at hk2 hk3
    rw [hcoord w hw.1, hS, comp_apply, hinv, hg, hc.mem_boundary_iff h hw.1, hk3, not_lt]
    have hn := hk2.1 h0
    refine ⟨rfl, ?_, ?_, hn, fun h' => le_antisymm h' hn, fun h' => h'.le⟩ <;>
      rcases hφ with rfl | rfl <;> simp [axesSwap, sheetPoint]
  · obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hw.1 (inter_mem hU (hN' w hw))
    obtain ⟨hS, -⟩ := hc.param_spec hw.1
    rw [hcoord w hw.1]
    have h1 : ∀ᶠ q in 𝓝 (φ (cubeCoord g (f w))), planeCoord (φ q) ∈ ball (sheetParam g f w) r :=
      (continuous_planeCoord.comp hcont).continuousAt.eventually_mem (by
        rw [comp_apply, hinv, hS, planeCoord_sheetPoint]; exact ball_mem_nhds _ hr)
    filter_upwards [h1, closedBall_mem_nhds _ hρ] with q hq hq' h0 h2 h3
    obtain ⟨hq2, -⟩ := hnear w hw q (mem_closedBall_iff_norm.1 hq')
    have hside : sideFun κ (planeCoord (φ q)) = 0 := (hkey _ hq2).2.1.2 (by rwa [hinv])
    obtain ⟨w', ⟨hw'N, hw'U, hw'N'⟩, he⟩ := hcov _ hq hside
    refine ⟨w', ⟨hw'N', hw'U⟩, ?_⟩
    rw [comp_apply, ← (hc.param_spec hw'N).2.1, he]
    congr 1
    ext i
    rcases hφ with rfl | rfl <;> fin_cases i <;> simp [sheetPoint, planeCoord, axesSwap, h2, h3]
  · simp only [straightPair, hcoord w hw.1, comp_apply, ← (hpush _ s).1, ← (hpush _ s).2, hinv]

/-- Near a boundary point other than a vertex a sheet chart gives an edge chart. -/
theorem IsSheetChart.exists_edgeChart (hc : IsSheetChart ω X S f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) S f) (hz : z ∈ N) (hzB : z ∈ (S.boundary 2).space)
    (hv : κ = 2 → sheetParam g f z ≠ 0) :
    ∃ (g' : (Fin 4 → ℝ) → E) (ρ : ℝ) (N' : Set (Fin k → ℝ)),
      IsEdgeChart K.space X S.space (S.boundary 2).space f g' ρ N' ∧ z ∈ N' ∧
        ∀ w ∈ N', ∀ s, straightPair g' f w s = straightPair g f w s := by
  have hb := (hc.mem_boundary_iff h hz).1 hzB
  obtain ⟨hS, -, h0, hn⟩ := hc.param_spec hz
  rcases (sideFun_eq_zero_iff _ _).1 h0 with hκ | ⟨rfl, -⟩ | ⟨rfl, h1, h2⟩
  · exact absurd (Or.inl hκ) hb
  · obtain ⟨N', hN'⟩ := hc.edgeChart_comp h hz (φ := id) (ρ := 1 / 4) (.inl rfl) (by norm_num)
      le_rfl fun q _ => by
        refine ⟨?_, by simp [sideFun, planeCoord], by simp [sheetCore, planeCoord]⟩
        simp [InModel, sideModel, lineModel, sideFun, planePart, spacePart]
    exact ⟨_, _, N', hN'⟩
  · set u := sheetParam g f z
    obtain ⟨i, j, hij, φ, hφ, hφ0, hui, huj⟩ : ∃ (i j : Fin 4), (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧
        ∃ φ : (Fin 4 → ℝ) → Fin 4 → ℝ, (φ = id ∨ φ = axesSwap) ∧
          (∀ q, φ q 0 = q i ∧ φ q 2 = q 2 ∧ φ q 3 = q 3) ∧ sheetPoint u i = 0 ∧
            0 < sheetPoint u j := by
      rcases h1.eq_or_lt with e | e
      · refine ⟨0, 1, .inl ⟨rfl, rfl⟩, id, .inl rfl, fun q => ⟨rfl, rfl, rfl⟩, e.symm,
          h2.lt_of_ne fun e' => hv rfl (Complex.ext e.symm e'.symm)⟩
      · refine ⟨1, 0, .inr ⟨rfl, rfl⟩, axesSwap, .inr rfl, fun q => ⟨rfl, rfl, rfl⟩, ?_, e⟩
        show u.im = 0
        by_contra hne
        exact hb (.inr (.inr ⟨rfl, e, h2.lt_of_ne' hne⟩))
    have hjle : sheetPoint u j ≤ 1 / 4 :=
      ((le_abs_self _).trans (norm_le_pi_norm (sheetPoint u) j)).trans hn
    obtain ⟨N', hN'⟩ := hc.edgeChart_comp h hz hφ (ρ := sheetPoint u j / 4) (by linarith)
      (by linarith) fun q hq => by
        rw [hS] at hq
        have hi := abs_le.1 ((norm_le_pi_norm (q - sheetPoint u) i).trans hq)
        have hj := abs_le.1 ((norm_le_pi_norm (q - sheetPoint u) j).trans hq)
        simp only [Pi.sub_apply, hui, sub_zero] at hi hj
        have hlt : 0 < q j := by linarith
        have hle : q i ≤ q j := by linarith
        obtain ⟨e0, e2, e3⟩ := hφ0 q
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨?_, ?_, ?_⟩
          · simp only [InModel, lineModel, mem_ofPred_eq, sideModel, sideFun, planePart, spacePart,
              e0, e2, e3]
            simp [min_eq_left hle]
            intro _ h01 h'
            linarith [abs_nonneg (q 2)]
          · simp [sideFun, planeCoord, e0, hlt.le]
          · simp [sheetCore, planeCoord, e0, hlt]
        · refine ⟨?_, ?_, ?_⟩
          · simp only [InModel, lineModel, mem_ofPred_eq, sideModel, sideFun, planePart, spacePart,
              e0, e2, e3]
            simp [min_eq_right hle]
            intro _ h01 h'
            linarith [abs_nonneg (q 2)]
          · simp [sideFun, planeCoord, e0, hlt.le]
          · simp [sheetCore, planeCoord, e0, hlt]
    exact ⟨_, _, N', hN'⟩

/-- Straight pairs in a sheet chart are pushes off the sheet at the boundary points. -/
theorem IsSheetChart.pushOff_straight (hc : IsSheetChart ω X S f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) S f) (hB : IsClosed (S.boundary 2).space)
    (hy : y ∈ N) (hyB : y ∈ (S.boundary 2).space) {M : Set (Fin k → ℝ)}
    (hM : M ∈ 𝓝[S.space] y) {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ z ∈ M, ∀ s ∈ Ioc 0 ε, P z s = straightPair g f z s) :
    IsPushOffAt K.space X S.space (S.boundary 2).space f P y ∧
      ∀ᶠ z in 𝓝[S.space] y, z ∉ (S.boundary 2).space → HasPairs K.space X f S.space P z := by
  have hfX : MapsTo f S.space X := fun z hz => map_mem_of_mem_space h hz
  by_cases hv : κ = 2 → sheetParam g f y ≠ 0
  · obtain ⟨g', ρ, N', he, hyN', hst⟩ := hc.exists_edgeChart h hy hyB hv
    refine he.pushOff_arcs hc.patch.subset hB h.continuousOn hfX hyN' hyB isArcFamily_straight
      isArcFamily_straight areDistinctArcs_straight (inter_mem hM (he.mem_nhds y hyN')) hε
      fun z hz s hs => ?_
    rw [hP z hz.1 s hs, ← hst z hz.2 s]
    obtain ⟨-, -, -, h0, -⟩ := he.sheet z hz.2
    simp only [straightPair, arcPair, arcPush_straight h0 hs.1.le]
  · obtain ⟨rfl, hu⟩ := Classical.not_imp.1 hv
    replace hu := not_ne_iff.1 hu
    obtain ⟨-, hg, -, -⟩ := hc.param_spec hy
    have h0 : sheetPoint (0 : ℂ) = 0 := by ext i; fin_cases i <;> simp [sheetPoint]
    rw [hu, h0] at hg
    refine pushOff_of_corner hc.patch.subset (hc.subset hy) hB h.continuousOn hfX
      hc.patch.isPositive.1 hc.patch.image_subset one_pos le_rfl (fun q hq => ?_) hg
      (mem_nhdsWithin.2 ⟨O, hc.patch.isOpen, (hc.mem y hy).1.1, hc.patch.inter_subset_image⟩)
      (inter_subset_left.trans hc.subset) (inter_mem (hc.mem_nhds y hy) hM)
      (hc.injOn.mono inter_subset_left) (fun z hz => ?_) hε fun z hz s hs => hP z hz.2 s hs
    · exact (hc.patch.mem_iff q (mem_cube_of_norm_le hq)).trans
        (by simp [cornerModel, spacePart])
    · obtain ⟨-, hgz, hz0, hn⟩ := hc.param_spec hz.1
      obtain ⟨hr, ht⟩ : 0 ≤ (sheetParam g f z).re ∧ 0 ≤ (sheetParam g f z).im := by
        rcases (sideFun_eq_zero_iff _ _).1 hz0 with e | ⟨e, -⟩ | ⟨-, e⟩
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact e
      refine ⟨_, _, hr, ht, mem_cube_of_norm_le (hn.trans (by norm_num)), hgz, ?_⟩
      rw [hc.mem_boundary_iff h hz.1]
      refine ⟨fun hb => ?_, fun hm hb => ?_⟩
      · by_contra hne
        exact hb (.inr (.inr ⟨rfl, lt_min_iff.1 ((le_min hr ht).lt_of_ne' hne)⟩))
      · rcases hb with e | ⟨e, -⟩ | ⟨-, e⟩
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact (lt_min e.1 e.2).ne' hm

end HandleCalculus.LineField

end
