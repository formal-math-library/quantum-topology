/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeCrossings

/-!
# A part of a web pushed through an edge

What is above the port of an interior edge up to a level at which the web consists of straight
strands is squeezed into the port and pushed through it into the neighbouring face.  Afterwards the
web crosses the edge in these strands.

## Main definitions

* `FurtherTheorems.SLnInjective.levelMap`: the maps of space which move the levels and squeeze them.

## Main statement

* `FurtherTheorems.SLnInjective.exists_isotopic_sidePoints_lt`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.WebPicture FramedWeb Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The map of space which sends the level `z` to the level `σ z` and squeezes it towards the place
`P` with the factor `m z`. -/
def levelMap (P : ℝ) (σ m : ℝ → ℝ) (p : Space) : Space :=
  !₂[σ (p 0), P + m (p 0) * (p 1 - P), p 2]

section LevelMap

variable {P : ℝ} {σ m : ℝ → ℝ}

/-- The differentials of the map. -/
theorem fderiv_levelMap (hσ : Differentiable ℝ σ) (hm : Differentiable ℝ m) (p v : Space) :
    fderiv ℝ (levelMap P σ m) p v =
      !₂[deriv σ (p 0) * v 0, m (p 0) * v 1 + deriv m (p 0) * v 0 * (p 1 - P), v 2] := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun p : Space => p i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have h0 := (hσ (p 0)).hasDerivAt.comp_hasFDerivAt (f := fun p : Space => p 0) p (hp 0)
  have h1 := (((hm (p 0)).hasDerivAt.comp_hasFDerivAt (f := fun p : Space => p 0) p (hp 0)).mul
    ((hp 1).sub_const P)).const_add P
  have hd : HasFDerivAt (levelMap P σ m) (fderiv ℝ (levelMap P σ m) p) p := by
    refine DifferentiableAt.hasFDerivAt (differentiableAt_euclidean.2 fun i => ?_)
    fin_cases i
    exacts [h0.differentiableAt, h1.differentiableAt, (hp 2).differentiableAt]
  have hi := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd
  ext i
  fin_cases i
  · exact congrArg (fun L : Space →L[ℝ] ℝ => L v) ((hi 0).unique h0)
  · refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) ((hi 1).unique h1)).trans ?_
    simp
    ring
  · exact congrArg (fun L : Space →L[ℝ] ℝ => L v) ((hi 2).unique (hp 2))

/-- The differentials of the map are bijective. -/
theorem bijective_fderiv_levelMap (hσ : Differentiable ℝ σ) (hm : Differentiable ℝ m) {p : Space}
    (hσ' : deriv σ (p 0) ≠ 0) (hm' : m (p 0) ≠ 0) : Bijective (fderiv ℝ (levelMap P σ m) p) := by
  have hinj : Injective (fderiv ℝ (levelMap P σ m) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_levelMap hσ hm] at hv
    have h0 : deriv σ (p 0) * v 0 = 0 := congrArg (fun q : Space => q 0) hv
    have h1 : m (p 0) * v 1 + deriv m (p 0) * v 0 * (p 1 - P) = 0 :=
      congrArg (fun q : Space => q 1) hv
    have h2 : v 2 = 0 := congrArg (fun q : Space => q 2) hv
    have h0' := (mul_eq_zero.1 h0).resolve_left hσ'
    rw [h0', mul_zero, zero_mul, add_zero] at h1
    ext i
    fin_cases i
    exacts [h0', (mul_eq_zero.1 h1).resolve_left hm', h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (levelMap P σ m) p :
    Space →ₗ[ℝ] Space))).1 hinj⟩

/-- The map is injective. -/
theorem injective_levelMap (hσ : Injective σ) (hm : ∀ z, m z ≠ 0) :
    Injective (levelMap P σ m) := by
  intro p q h
  have h0 : p 0 = q 0 := hσ (congrArg (fun q : Space => q 0) h)
  have h1 : P + m (p 0) * (p 1 - P) = P + m (q 0) * (q 1 - P) := congrArg (fun q : Space => q 1) h
  have h2 : levelMap P σ m p 2 = levelMap P σ m q 2 := by rw [h]
  rw [h0] at h1
  ext i
  fin_cases i
  exacts [h0, sub_left_injective (mul_left_cancel₀ (hm (q 0)) (add_left_cancel h1)), h2]

end LevelMap

/-- There is a smooth increasing function which sends the level `c` to `0` and is the identity
outside a neighbourhood of the levels between `0` and `c`. -/
theorem exists_levelPush {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ t, 0 < deriv ρ t) ∧ (∀ t, t ≤ -(δ / 2) → ρ t = t) ∧ (∀ t, c + δ / 8 ≤ t → ρ t = t) ∧
      ρ c = 0 := by
  have hm : 0 < δ / (4 * c) := by positivity
  have hg : ∀ t, HasDerivAt (fun t => δ / (4 * c) * (t - c)) (δ / (4 * c)) t := fun t => by
    simpa using ((hasDerivAt_id t).sub_const c).const_mul (δ / (4 * c))
  obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue (f := fun t => t)
    (g := fun t => δ / (4 * c) * (t - c)) (a := -(δ / 2)) (b := 0) contDiff_id
    (contDiff_const.mul (contDiff_id.sub contDiff_const)) (fun t => by simp)
    (fun t => by rwa [(hg t).deriv]) (by linarith) (by
      have : δ / (4 * c) * (0 - c) = -(δ / 4) := by field_simp; ring
      rw [this]
      linarith)
  have hhc : h c = 0 := by rw [hr c hc.le, sub_self, mul_zero]
  obtain ⟨ρ, hρ, hρ', hl', hr'⟩ := RibbonGraphB.exists_smooth_increasing_glue (f := h)
    (g := fun t => t) (a := c) (b := c + δ / 8) hh contDiff_id hh' (fun t => by simp)
    (by linarith) (by rw [hhc]; linarith)
  exact ⟨ρ, hρ, hρ', fun t ht => (hl' t (by linarith)).trans (hl t ht), hr',
    (hl' c le_rfl).trans hhc⟩

/-- There is a smooth factor which squeezes the levels from `δ` to a bit more than `c`. -/
theorem exists_levelSqueeze {δ : ℝ} (hδ : 0 < δ) (c : ℝ) : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧
    (∀ t, 0 < μ t ∧ μ t ≤ 1) ∧ (∀ t, t ≤ δ / 2 → μ t = 1) ∧ (∀ t, c + δ / 2 ≤ t → μ t = 1) ∧
      ∀ t, δ ≤ t → t ≤ c + δ / 4 → μ t = 1 / 8 := by
  let g : ℝ → ℝ := fun t => smoothTransition (4 / δ * t - 2)
  let h : ℝ → ℝ := fun t => smoothTransition (4 / δ * (c - t) + 2)
  have hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hh : ∀ t, 0 ≤ h t ∧ h t ≤ 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hd : 0 < 4 / δ := by positivity
  refine ⟨fun t => 1 - 7 / 8 * (g t * h t), ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht ht' => ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const))))
  · have h1 := mul_nonneg (hg t).1 (hh t).1
    have h2 := mul_le_one₀ (hg t).2 (hh t).1 (hh t).2
    constructor <;> linarith
  · have : g t = 0 := smoothTransition.zero_of_nonpos (by
      have := mul_le_mul_of_nonneg_left ht hd.le
      have e : 4 / δ * (δ / 2) = 2 := by field_simp; ring
      linarith)
    simp [this]
  · have : h t = 0 := smoothTransition.zero_of_nonpos (by
      have := mul_le_mul_of_nonneg_left (show c - t ≤ -(δ / 2) by linarith) hd.le
      have e : 4 / δ * -(δ / 2) = -2 := by field_simp; ring
      linarith)
    simp [this]
  · have h1 : g t = 1 := smoothTransition.one_of_one_le (by
      have := mul_le_mul_of_nonneg_left ht hd.le
      have e : 4 / δ * δ = 4 := by field_simp
      linarith)
    have h2 : h t = 1 := smoothTransition.one_of_one_le (by
      have := mul_le_mul_of_nonneg_left (show -(δ / 4) ≤ c - t by linarith) hd.le
      have e : 4 / δ * -(δ / 4) = -1 := by field_simp
      linarith)
    simp only [h1, h2]
    norm_num

variable {S : Type*} [TopologicalSpace S]

/-- In the coordinates of a face the points of a compact set next to a port have bounded height. -/
theorem exists_height_bound {K : Set (S × ℝ)} (hK : IsCompact K)
    (c : EuclideanSpace ℝ (Fin 2) → S) (η : Fin 3 → ℝ) (k : Fin 3) : ∃ M : ℝ, ∀ p : Space,
      |p 1 - portPlace k| ≤ 3 / 2 → thickChart c η p ∈ K → |p 2| < M := by
  obtain ⟨H, hH⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := portPlace k - 3 / 2) (b := portPlace k + 3 / 2)
    ).exists_bound_of_continuousOn (contDiff_heightTilt η).continuous.continuousOn
  refine ⟨H + T + 1, fun p hp hpK => ?_⟩
  have h1 : |p 2 + heightTilt η (p 1)| ≤ H := hH _ (mem_image_of_mem _ hpK)
  have h2 : |heightTilt η (p 1)| ≤ T := hT (p 1) (by
    obtain ⟨h, h'⟩ := abs_le.1 hp
    constructor <;> linarith)
  have h3 := abs_sub (p 2 + heightTilt η (p 1)) (heightTilt η (p 1))
  rw [add_sub_cancel_right] at h3
  linarith

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {W : FramedWeb (𝓡∂ 2) S n}

namespace IsOrientedChart

variable {φ : Space → S × ℝ} {Q B V : Set Space} {A : Set (TangentPair (𝓡 3) Space)}
  {T : Fin n → Set Space}
  (hφ : IsOrientedChart o φ Q) (hB : B ⊆ Q)
include hφ hB

/-- The oriented framed points of a web in a picture. -/
theorem mem_frames_iff (h : W.HasPicture φ B A V T) {y : TangentPair (𝓡 3) Space} (hy : y.1 ∈ B) :
    tangentPairMap φ y ∈ W.frames ↔ y ∈ A := by
  constructor
  · intro hyW
    obtain ⟨⟨p, u, v⟩, ⟨hz, hzB⟩, hzy⟩ := h.1.subset ⟨hyW, mem_image_of_mem φ hy⟩
    obtain ⟨q, u', v'⟩ := y
    obtain rfl : p = q := hφ.injOn (hB hzB) (hB hy) (congrArg Sigma.fst hzy)
    exact tangentPairMap_injective (injective_mfderiv_of_preservesAt (hφ.preservesAt p (hB hy)))
      hzy ▸ hz
  · exact fun hyA => (h.1.symm.subset ⟨y, ⟨hyA, hy⟩, rfl⟩).1

/-- The vertices of a web in a picture. -/
theorem mem_vertices_iff (h : W.HasPicture φ B A V T) {p : Space} (hp : p ∈ B) :
    φ p ∈ W.vertices ↔ p ∈ V := by
  constructor
  · intro hpW
    obtain ⟨q, ⟨hq, hqB⟩, hqp⟩ := h.2.1.subset ⟨hpW, mem_image_of_mem φ hp⟩
    exact hφ.injOn (hB hqB) (hB hp) hqp ▸ hq
  · exact fun hpV => (h.2.1.symm.subset ⟨p, ⟨hpV, hp⟩, rfl⟩).1

/-- Every web has a picture in a chart. -/
theorem hasPicture (W : FramedWeb (𝓡∂ 2) S n) :
    W.HasPicture φ B {y : TangentPair (𝓡 3) Space | tangentPairMap φ y ∈ W.frames}
      (φ ⁻¹' W.vertices) fun _ => ∅ := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · ext ⟨x, u, v⟩
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      have hs := surjective_mfderiv_of_preservesAt (hφ.preservesAt p (hB hp))
      obtain ⟨u, rfl⟩ := hs u
      obtain ⟨v, rfl⟩ := hs v
      exact ⟨⟨p, u, v⟩, ⟨hx, hp⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyB⟩, h⟩
      exact h ▸ ⟨hy, mem_image_of_mem φ hyB⟩
  · rw [inter_comm, ← image_inter_preimage, inter_comm]
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨hx, p, hp, rfl⟩
    have hd := (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds (hB hp))).mdifferentiableAt
      (n := ∞) (by simp)
    have h := hd.isInteriorPoint_of_surjective_mfderiv
      (surjective_mfderiv_of_preservesAt (hφ.preservesAt p (hB hp)))
      BoundarylessManifold.isInteriorPoint
    have h' : φ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := h
    rw [ModelWithCorners.interior_prod] at h'
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) h'.1 (W.states_subset hx).2

end IsOrientedChart

variable {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {f : F} {k : Fin 3}

/-- **A part of a web pushed through an edge.**  Up to the level `c` let the web `W` be, above the
port of the interior side `k` of the face `f`, straight strands below `δ` and near the level `c`,
and anything between them which does not come near the lines at the distance `3/2` from the port.
Then `W` is isotopic to a web which crosses the side in the strands of the level `c`. -/
theorem exists_isotopic_crossesSide [T2Space S] (hk : IsFaceCharts o lam κ)
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {δ c : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hc : δ < c)
    (hcross : ∀ p ∈ W.carrier, p.1 ∈ lam.edgeSet (lam.side f k) →
      ∃ s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), p.1 = κ f !₂[0, portPlace k + s])
    (hport : ∀ p : Space, |p 0| < δ → |p 1 - portPlace k| < 3 / 2 →
      (p 0 ≤ 0 → |p 1 - portPlace k| < 3 / 8) → thickChart (κ f) (ε f) p ∈ W.carrier →
        |p 1 - portPlace k| ≤ 1 / 4)
    (hside : ∀ p : Space, p 0 ∈ Ioo 0 (c + δ) → thickChart (κ f) (ε f) p ∈ W.carrier →
      |p 1 - portPlace k| ∉ Icc (11 / 8 : ℝ) (3 / 2))
    {N : ℕ} {a : Fin N → ℝ} (ha : Injective a) (ha' : ∀ j, |a j - portPlace k| < 3 / 2)
    {b : Fin N → Bool} (htop : W.HasPicture (thickChart (κ f) (ε f))
      {p | |p 0 - c| < δ ∧ |p 1 - portPlace k| < 3 / 2} (⋃ j, oriented (b j) (upLine (a j))) ∅
        fun _ => ∅) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ (∀ i, W'.states i = W.states i) ∧
      CrossesSide lam κ ε W' f k N ∧ AgreeOutside (thickChart (κ f) (ε f) ''
        {p | !₂[p 0, p 1] ∈ edgeWindow k}) W W' := by
  obtain ⟨ρ, hρ, hρ', hρl, hρr, hρc⟩ := exists_levelPush hδ (hδ.trans hc)
  obtain ⟨μ, hμ, hμ', hμl, hμr, hμc⟩ := exists_levelSqueeze hδ c
  obtain ⟨M, hM⟩ := exists_height_bound (isCompact_carrier W) (κ f) (ε f) k
  set P := portPlace k with hP
  set φ := thickChart (κ f) (ε f) with hφ
  have hφQ := hk.isOrientedChart_edgeWindow hb (ε f)
  have hct : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  have hcP : Continuous fun p : Space => |p 1 - P| := ((hct 1).sub continuous_const).abs
  -- the motion
  let σ : ℝ → ℝ → ℝ := fun s t => t + smoothTransition (2 * s - 1) * (ρ t - t)
  let m : ℝ → ℝ → ℝ := fun s t => 1 + smoothTransition (2 * s) * (μ t - 1)
  let G : ℝ → Space → Space := fun s => levelMap P (σ s) (m s)
  let O : Set Space := {p | p 0 ∈ Ioo (-(7 * δ / 8)) (c + 7 * δ / 8) ∧ |p 2| < M + 1 ∧
    |p 1 - P| < 23 / 16 ∧ (δ / 8 < p 0 ∨ |p 1 - P| < 11 / 32)}
  let D : Set Space := {p | p 0 ∈ Icc (-(7 * δ / 8)) (c + 7 * δ / 8) ∧ |p 2| ≤ M + 1 ∧
    |p 1 - P| ≤ 23 / 16 ∧ (δ / 8 ≤ p 0 ∨ |p 1 - P| ≤ 11 / 32)}
  let C : Set Space := {p | p 0 ∈ Icc (-(3 * δ / 4)) (c + 3 * δ / 4) ∧ |p 2| ≤ M ∧
    |p 1 - P| ≤ 11 / 8 ∧ (δ / 4 ≤ p 0 ∨ |p 1 - P| ≤ 5 / 16)}
  let C' : Set Space := {p | p 0 ∈ Ioo (-(3 * δ / 4)) (c + 3 * δ / 4) ∧ |p 2| < M ∧
    |p 1 - P| < 11 / 8 ∧ (δ / 4 < p 0 ∨ |p 1 - P| < 5 / 16)}
  have hO : IsOpen O := (isOpen_Ioo.preimage (hct 0)).inter
    ((isOpen_lt (hct 2).abs continuous_const).inter ((isOpen_lt hcP continuous_const).inter
      ((isOpen_lt continuous_const (hct 0)).union (isOpen_lt hcP continuous_const))))
  have hD : _root_.IsClosed D := (isClosed_Icc.preimage (hct 0)).inter
    ((isClosed_le (hct 2).abs continuous_const).inter ((isClosed_le hcP continuous_const).inter
      ((isClosed_le continuous_const (hct 0)).union (isClosed_le hcP continuous_const))))
  have hC : _root_.IsClosed C := (isClosed_Icc.preimage (hct 0)).inter
    ((isClosed_le (hct 2).abs continuous_const).inter ((isClosed_le hcP continuous_const).inter
      ((isClosed_le continuous_const (hct 0)).union (isClosed_le hcP continuous_const))))
  have hC' : IsOpen C' := (isOpen_Ioo.preimage (hct 0)).inter
    ((isOpen_lt (hct 2).abs continuous_const).inter ((isOpen_lt hcP continuous_const).inter
      ((isOpen_lt continuous_const (hct 0)).union (isOpen_lt hcP continuous_const))))
  have hOD : closure O ⊆ D := closure_minimal (fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le,
    hp.2.2.1.le, hp.2.2.2.imp le_of_lt le_of_lt⟩) hD
  have hDQ : D ⊆ {p | !₂[p 0, p 1] ∈ edgeWindow k} := by
    rintro p ⟨⟨h1, h2⟩, -, h3, h4⟩
    by_cases h5 : 0 < p 0
    · exact Or.inl ⟨h5, h3.trans_lt (by norm_num)⟩
    · refine Or.inr ⟨?_, (h4.resolve_left fun h => h5 (by linarith)).trans_lt (by norm_num)⟩
      show |p 0| < 1 / 2
      rw [abs_lt]
      constructor <;> linarith
  have hCO : C ⊆ O := by
    rintro p ⟨⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, ?_⟩
    exact h5.imp (fun h => by linarith) fun h => by linarith
  have hOb : Bornology.IsBounded O := by
    have h1 : Bornology.IsBounded (Set.pi univ fun i : Fin 3 =>
        Icc (![-δ, P - 2, -(M + 1)] i) (![c + δ, P + 2, M + 1] i)) :=
      Bornology.IsBounded.pi fun i => Metric.isBounded_Icc _ _
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).antilipschitz.isBounded_preimage h1).subset ?_
    rintro p ⟨⟨h2, h3⟩, h4, h5, -⟩ i -
    rw [abs_lt] at h4 h5
    have h6 : p i ∈ Icc (![-δ, P - 2, -(M + 1)] i) (![c + δ, P + 2, M + 1] i) := by
      fin_cases i
      · exact ⟨show -δ ≤ p 0 by linarith, show p 0 ≤ c + δ by linarith⟩
      · exact ⟨show P - 2 ≤ p 1 by linarith, show p 1 ≤ P + 2 by linarith⟩
      · exact ⟨h4.1.le, h4.2.le⟩
    exact h6
  -- the points of the web in the region
  have hDW : ∀ p ∈ D, φ p ∈ W.carrier →
      (p 0 < δ → |p 1 - P| ≤ 1 / 4) ∧ |p 2| < M ∧ |p 1 - P| < 11 / 8 := by
    rintro p ⟨⟨h1, h2⟩, -, h3, h4⟩ hpW
    have h5 : p 0 < δ → |p 1 - P| ≤ 1 / 4 := fun h => hport p (abs_lt.2 ⟨by linarith, h⟩)
      (h3.trans_lt (by norm_num)) (fun h0 => (h4.resolve_left fun h => by linarith).trans_lt
        (by norm_num)) hpW
    refine ⟨h5, hM p (h3.trans (by norm_num)) hpW, ?_⟩
    by_contra h6
    by_cases h7 : p 0 < δ
    · linarith [h5 h7]
    · exact hside p ⟨by linarith, by linarith⟩ hpW ⟨by linarith, by linarith⟩
  let U : Set Space := C' ∪ ({p | p 0 < -(δ / 2)} ∪ {p | c + δ / 2 < p 0})
  have hU : IsOpen U := hC'.union ((isOpen_lt (hct 0) continuous_const).union
    (isOpen_lt continuous_const (hct 0)))
  have hDU : ∀ p ∈ D, φ p ∈ W.carrier → p ∈ U := fun p hp hpW => by
    obtain ⟨h1, h2, h3⟩ := hDW p hp hpW
    by_cases h4 : p 0 < -(δ / 2)
    · exact Or.inr (Or.inl h4)
    by_cases h5 : c + δ / 2 < p 0
    · exact Or.inr (Or.inr h5)
    refine Or.inl ⟨⟨by linarith, by linarith⟩, h2, h3, ?_⟩
    by_cases h6 : δ / 4 < p 0
    · exact Or.inl h6
    · exact Or.inr ((h1 (by linarith)).trans_lt (by norm_num))
  -- the functions of the motion
  have ht : ∀ x, 0 ≤ smoothTransition x ∧ smoothTransition x ≤ 1 := fun x =>
    ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩
  have hσd : ∀ s t, HasDerivAt (σ s) (1 + smoothTransition (2 * s - 1) * (deriv ρ t - 1)) t :=
    fun s t => (hasDerivAt_id t).add
      (((hρ.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul _)
  have hσ' : ∀ s t, 0 < deriv (σ s) t := fun s t => by
    rw [(hσd s t).deriv]
    have h1 := mul_nonneg (ht (2 * s - 1)).1 (hρ' t).le
    rcases (ht (2 * s - 1)).2.eq_or_lt with h2 | h2
    · rw [h2]
      linarith [hρ' t]
    · linarith
  have hσ : ∀ s, ContDiff ℝ ∞ (σ s) := fun s =>
    contDiff_id.add (contDiff_const.mul (hρ.sub contDiff_id))
  have hm : ∀ s, ContDiff ℝ ∞ (m s) := fun s =>
    contDiff_const.add (contDiff_const.mul (hμ.sub contDiff_const))
  have hm' : ∀ s t, 0 < m s t ∧ m s t ≤ 1 := fun s t => by
    have h1 := mul_nonneg (ht (2 * s)).1 (hμ' t).1.le
    have h3 := mul_nonneg (ht (2 * s)).1 (sub_nonneg.2 (hμ' t).2)
    refine ⟨?_, by simp only [m]; linarith⟩
    rcases (ht (2 * s)).2.eq_or_lt with h2 | h2
    · simp only [m, h2]
      linarith [(hμ' t).1]
    · simp only [m]
      linarith
  have hGid : ∀ s p, p 0 ≤ -(δ / 2) ∨ c + δ / 2 ≤ p 0 → G s p = p := fun s p hp => by
    have h1 : ρ (p 0) = p 0 := hp.elim (hρl _) fun h => hρr _ (by linarith)
    have h2 : μ (p 0) = 1 := hp.elim (fun h => hμl _ (by linarith)) (hμr _)
    ext i
    fin_cases i
    · show p 0 + smoothTransition (2 * s - 1) * (ρ (p 0) - p 0) = p 0
      rw [h1, sub_self, mul_zero, add_zero]
    · show P + (1 + smoothTransition (2 * s) * (μ (p 0) - 1)) * (p 1 - P) = p 1
      rw [h2, sub_self, mul_zero, add_zero, one_mul, add_sub_cancel]
    · rfl
  have hG : ContDiff ℝ ∞ (uncurry G) := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hp 0).add ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
        contDiff_const)).mul ((hρ.comp (hp 0)).sub (hp 0)))
    · exact contDiff_const.add ((contDiff_const.add ((smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_fst)).mul ((hμ.comp (hp 0)).sub contDiff_const))).mul
          ((hp 1).sub contDiff_const))
    · exact hp 2
  classical
  let g : ℝ → Space → Space := fun s p => if p ∈ C then G s p else p
  have hgU : ∀ s, ∀ p ∈ U, g s p = G s p := fun s p hp => by
    by_cases hpC : p ∈ C
    · exact if_pos hpC
    · refine (if_neg hpC).trans (hGid s p ?_).symm
      rcases hp with hp | hp | hp
      · exact absurd ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.1.le,
          hp.2.2.2.imp le_of_lt le_of_lt⟩ hpC
      · exact Or.inl (le_of_lt hp)
      · exact Or.inr (le_of_lt hp)
  have hgev : ∀ s, ∀ p ∈ U, g s =ᶠ[𝓝 p] G s := fun s p hp => by
    filter_upwards [hU.mem_nhds hp] with q hq using hgU s q hq
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ C, φ p ∈ W.carrier → g s p ∈ O := by
    intro s hs p hpC hpW
    have hpD := hOD (subset_closure (hCO hpC))
    obtain ⟨h1, h2, h3⟩ := hDW p hpD hpW
    rw [hgU s p (hDU p hpD hpW)]
    obtain ⟨⟨h4, h5⟩, -⟩ := hpC
    have hmono := strictMono_of_deriv_pos hρ'
    have h6 : -(3 * δ / 4) ≤ ρ (p 0) := (hρl (-(3 * δ / 4)) (by linarith)).symm.le.trans
      (hmono.monotone h4)
    have h7 : ρ (p 0) ≤ c + 3 * δ / 4 := (hmono.monotone h5).trans
      (hρr (c + 3 * δ / 4) (by linarith)).le
    have e0 : G s p 0 = (1 - smoothTransition (2 * s - 1)) * p 0 +
        smoothTransition (2 * s - 1) * ρ (p 0) := by
      show p 0 + smoothTransition (2 * s - 1) * (ρ (p 0) - p 0) = _
      ring
    have e1 : |G s p 1 - P| = m s (p 0) * |p 1 - P| := by
      show |P + m s (p 0) * (p 1 - P) - P| = _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (hm' s (p 0)).1]
    have e1' : |G s p 1 - P| ≤ |p 1 - P| := e1 ▸ mul_le_of_le_one_left (abs_nonneg _) (hm' s _).2
    refine ⟨?_, h2.trans (by linarith), e1'.trans_lt (by linarith), ?_⟩
    · obtain ⟨h8, h9⟩ := ht (2 * s - 1)
      have h10 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h9)
      have h11 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 h9)
      have h12 := mul_le_mul_of_nonneg_left h6 h8
      have h13 := mul_le_mul_of_nonneg_left h7 h8
      rw [e0]
      constructor <;> linarith
    · by_cases h8 : p 0 < δ
      · exact Or.inr (e1'.trans_lt ((h1 h8).trans_lt (by norm_num)))
      rw [not_lt] at h8
      rcases le_total (2 * s) 1 with h9 | h9
      · rw [e0, smoothTransition.zero_of_nonpos (by linarith)]
        exact Or.inl (by linarith)
      by_cases h10 : p 0 ≤ c + δ / 4
      · right
        rw [e1]
        simp only [m]
        rw [smoothTransition.one_of_one_le h9, hμc _ h8 h10]
        linarith
      · rw [e0, hρr _ (by linarith)]
        exact Or.inl (by linarith)
  obtain ⟨W', h1, h2, h3, h4⟩ := exists_isotopic_germ hφQ hO hOb (hOD.trans hDQ) hC hCO W hU
    (fun p hp => hDU p (hOD hp)) (f := g)
    (hG.contDiffOn.congr fun q hq => hgU q.1 q.2 hq.2)
    (fun p hp => by
      rw [hgU 0 p hp]
      have e1 : smoothTransition (2 * 0 - 1) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
      have e2 : smoothTransition (2 * 0) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
      ext i
      fin_cases i
      · show p 0 + smoothTransition (2 * 0 - 1) * (ρ (p 0) - p 0) = p 0
        rw [e1, zero_mul, add_zero]
      · show P + (1 + smoothTransition (2 * 0) * (μ (p 0) - 1)) * (p 1 - P) = p 1
        rw [e2, zero_mul, add_zero, one_mul, add_sub_cancel]
      · rfl)
    (fun s p hp => if_neg hp)
    (fun s _ p hp q hq hpq => by
      rw [hgU s p (hDU p (hOD hp.1) hp.2), hgU s q (hDU q (hOD hq.1) hq.2)] at hpq
      exact injective_levelMap (strictMono_of_deriv_pos (hσ' s)).injective
        (fun z => (hm' s z).1.ne') hpq)
    (fun s _ p hp hpW => by
      rw [(hgev s p (hDU p (hOD (subset_closure (hCO hp))) hpW)).fderiv_eq]
      exact bijective_fderiv_levelMap ((hσ s).differentiable (by simp))
        ((hm s).differentiable (by simp)) (hσ' s _).ne' (hm' s _).1.ne')
    hmaps
  refine ⟨W', h1, h2, ?_, agreeOutside_mono h3 (image_mono (subset_closure.trans (hOD.trans hDQ)))⟩
  have hOQ : O ⊆ {p | !₂[p 0, p 1] ∈ edgeWindow k} := subset_closure.trans (hOD.trans hDQ)
  have hpic := h4 O subset_rfl hOQ _ _ (hφQ.hasPicture hOQ W)
  -- the points of the webs on the side
  have hOe : ∀ p ∈ O, (φ p).1 ∈ lam.edgeSet (lam.side f k) ↔ p 0 = 0 := fun p hp =>
    (hk.mem_edgeSet_iff hb (hOQ hp)).trans (and_iff_left rfl)
  have hWe : ∀ p ∈ W.carrier, p.1 ∈ lam.edgeSet (lam.side f k) → p ∈ φ '' O := by
    intro p hp hpe
    obtain ⟨s, hs, hps⟩ := hcross p hp hpe
    let q : Space := !₂[0, P + s, p.2 - heightTilt (ε f) (P + s)]
    have hqp : φ q = p := Prod.ext hps.symm (sub_add_cancel _ _)
    have hqs : |q 1 - P| = |s| := congrArg abs (add_sub_cancel_left P s)
    have hs' := abs_lt.2 hs
    have h5 : |q 1 - P| ≤ 1 / 4 := hport q (abs_zero.trans_lt hδ) (hqs ▸ hs'.trans (by norm_num))
      (fun _ => hqs ▸ hs') (hqp ▸ hp)
    refine ⟨q, ⟨⟨show -(7 * δ / 8) < 0 by linarith, show 0 < c + 7 * δ / 8 by linarith⟩, ?_,
      h5.trans_lt (by norm_num), Or.inr (h5.trans_lt (by norm_num))⟩, hqp⟩
    exact (hM q (h5.trans (by norm_num)) (hqp ▸ hp)).trans (by linarith)
  have hWe' : ∀ p ∈ W'.carrier, p.1 ∈ lam.edgeSet (lam.side f k) → p ∈ φ '' O := by
    rintro _ ⟨x, hx, rfl⟩ hxe
    by_contra hxO
    exact hxO (hWe x.1 (mem_image_of_mem _ (h3.1.symm.subset ⟨hx, hxO⟩).1) hxe)
  have hT : {p : Space | |p 0 - c| < δ ∧ |p 1 - P| < 3 / 2} ⊆ {p | !₂[p 0, p 1] ∈ edgeWindow k} :=
    fun p hp => Or.inl ⟨show 0 < p 0 by linarith [(abs_lt.1 hp.1).1], hp.2⟩
  have e1 : smoothTransition (2 * 1 - 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have e2 : smoothTransition (2 * 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hσ1 : ∀ t, σ 1 t = ρ t := fun t => by
    simp only [σ, e1]
    ring
  have hm1 : ∀ t, m 1 t = μ t := fun t => by
    simp only [m, e2]
    ring
  have hlevel : ∀ p ∈ O, φ p ∈ W.carrier → g 1 p 0 = 0 → |p 0 - c| < δ ∧ |p 1 - P| < 3 / 2 := by
    intro p hp hpW hp0
    have hpD := hOD (subset_closure hp)
    rw [hgU 1 p (hDU p hpD hpW)] at hp0
    have h5 : p 0 = c := (strictMono_of_deriv_pos hρ').injective
      ((hσ1 (p 0)).symm.trans (hp0.trans hρc.symm))
    exact ⟨by rwa [h5, sub_self, abs_zero], hp.2.2.1.trans (by norm_num)⟩
  -- the strands at the level `c`
  have hq : ∀ j, φ !₂[c, a j, 0] ∈ W.carrier ∧ (!₂[c, a j, 0] : Space) ∈ O := by
    intro j
    obtain ⟨y, hy⟩ := upRay_nonempty !₂[c, a j, 0] (dirSign (b j) • !₂[1, 0, 0])
    have hy1 := fst_of_mem_upRay hy
    have hyT : y.1 ∈ {p : Space | |p 0 - c| < δ ∧ |p 1 - P| < 3 / 2} := by
      rw [hy1]
      exact ⟨show |c - c| < δ by rwa [sub_self, abs_zero], ha' j⟩
    have hyW := (hφQ.mem_frames_iff hT htop hyT).2 (mem_iUnion.2 ⟨j, by
      rw [oriented_upLine]
      exact mem_iUnion.2 ⟨c, hy⟩⟩)
    have hqW : φ !₂[c, a j, 0] ∈ W.carrier := hy1 ▸ mem_image_of_mem Sigma.fst hyW
    have h5 : |a j - P| < 11 / 8 := by
      by_contra h5
      exact hside !₂[c, a j, 0] ⟨hδ.trans hc, show c < c + δ by linarith⟩ hqW
        ⟨not_lt.1 h5, (ha' j).le⟩
    have h6 := hM !₂[c, a j, 0] (ha' j).le hqW
    exact ⟨hqW, ⟨show -(7 * δ / 8) < c by linarith, show c < c + 7 * δ / 8 by linarith⟩,
      h6.trans (by linarith), h5.trans (by norm_num), Or.inl (show δ / 8 < c by linarith)⟩
  have hray : ∀ j, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (g 1) ''
      upRay !₂[c, a j, 0] (dirSign (b j) • !₂[1, 0, 0]) =
        upRay !₂[0, P + (a j - P) / 8, 0] (dirSign (b j) • !₂[1, 0, 0]) := by
    intro j
    have hqU := hDU _ (hOD (subset_closure (hq j).2)) (hq j).1
    have hσs := (hσ 1).differentiable (by simp)
    have hms := (hm 1).differentiable (by simp)
    have hmc : deriv (m 1) c = 0 := by
      have : m 1 =ᶠ[𝓝 c] fun _ => 1 / 8 := by
        filter_upwards [Ioo_mem_nhds hc (show c < c + δ / 4 by linarith)] with t ht
        rw [hm1, hμc t ht.1.le ht.2.le]
      rw [this.deriv_eq, deriv_const]
    have e3 : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (g 1) ''
        upRay !₂[c, a j, 0] (dirSign (b j) • !₂[1, 0, 0]) = tangentPairMap (G 1) ''
          upRay !₂[c, a j, 0] (dirSign (b j) • !₂[1, 0, 0]) := image_congr fun y hy =>
      tangentPairMap_congr (fst_of_mem_upRay hy ▸ hgev 1 _ hqU)
    rw [e3, tangentPairMap_image_upRay one_pos (c := 0) (by
      rw [fderiv_levelMap hσs hms]
      ext i
      fin_cases i <;> simp)]
    have e4 : G 1 !₂[c, a j, 0] = !₂[0, P + (a j - P) / 8, 0] := by
      have h5 : μ c = 1 / 8 := hμc c hc.le (by linarith)
      ext i
      fin_cases i
      · exact (hσ1 c).trans hρc
      · show P + m 1 c * (a j - P) = P + (a j - P) / 8
        rw [hm1, h5]
        ring
      · rfl
    have e5 : fderiv ℝ (G 1) !₂[c, a j, 0] (dirSign (b j) • !₂[1, 0, 0]) =
        deriv (σ 1) c • dirSign (b j) • (!₂[1, 0, 0] : Space) := by
      rw [fderiv_levelMap hσs hms]
      ext i
      fin_cases i <;> simp [hmc]
    rw [e4, e5, upRay_smul _ _ (hσ' 1 c)]
  refine ⟨fun p hp hpe => ?_, fun j => (a j - P) / 8, b, fun i j hij => ha ?_, fun j => ?_, ?_⟩
  · obtain ⟨_, ⟨⟨q, ⟨hq, hqO⟩, rfl⟩, hqO'⟩, rfl⟩ :=
      hpic.2.1.subset ⟨hp, hWe' p (W'.vertices_subset_carrier hp) hpe⟩
    exact (hφQ.mem_vertices_iff hT htop (hlevel q hqO (W.vertices_subset_carrier hq)
      ((hOe _ hqO').1 hpe))).1 hq
  · linarith [show (a i - P) / 8 = (a j - P) / 8 from hij]
  · rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
    linarith [ha' j]
  · ext x
    constructor
    · rintro ⟨hx, hxe⟩
      obtain ⟨_, ⟨⟨y, ⟨hy, hyO⟩, rfl⟩, hyO'⟩, rfl⟩ :=
        hpic.1.subset ⟨hx, hWe' x.1 (mem_image_of_mem _ hx) hxe⟩
      have hyW : φ y.1 ∈ W.carrier := ⟨_, hy, rfl⟩
      have hy0 := (hOe _ hyO').1 hxe
      obtain ⟨j, hj⟩ := mem_iUnion.1
        ((hφQ.mem_frames_iff hT htop (hlevel y.1 hyO hyW hy0)).1 hy)
      rw [oriented_upLine] at hj
      obtain ⟨t, ht⟩ := mem_iUnion.1 hj
      have hyt := fst_of_mem_upRay ht
      have hgy := hgU 1 y.1 (hDU _ (hOD (subset_closure hyO)) hyW)
      have hty : t = c := by
        have h5 : g 1 y.1 0 = 0 := hy0
        rw [hgy, hyt] at h5
        exact (strictMono_of_deriv_pos hρ').injective ((hσ1 t).symm.trans (h5.trans hρc.symm))
      rw [hty] at ht
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨j, hray j ▸ mem_image_of_mem _ ht⟩)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      have hz0 : z.1 0 = 0 := by rw [fst_of_mem_upRay hj]; rfl
      rw [← hray j] at hj
      obtain ⟨y, hy, rfl⟩ := hj
      have hy1 := fst_of_mem_upRay hy
      have hyT : y.1 ∈ {p : Space | |p 0 - c| < δ ∧ |p 1 - P| < 3 / 2} := by
        rw [hy1]
        exact ⟨show |c - c| < δ by rwa [sub_self, abs_zero], ha' j⟩
      have hyW := (hφQ.mem_frames_iff hT htop hyT).2 (mem_iUnion.2 ⟨j, by
        rw [oriented_upLine]
        exact mem_iUnion.2 ⟨c, hy⟩⟩)
      have hyO : y.1 ∈ O := hy1 ▸ (hq j).2
      have hgO : g 1 y.1 ∈ O := by
        by_cases hyC : y.1 ∈ C
        · exact hmaps 1 (by simp) y.1 hyC (mem_image_of_mem Sigma.fst hyW)
        · rwa [show g 1 y.1 = y.1 from if_neg hyC]
      exact ⟨(hpic.1.symm.subset ⟨_, ⟨⟨y, ⟨hyW, hyO⟩, rfl⟩, hgO⟩, rfl⟩).1, (hOe _ hgO).2 hz0⟩

/-- **A part of a web pushed through an edge makes fewer points.**  Let the web `W` be in standard
position at the interior edges and, above the port of the interior side `k` of the face `f`,
anything up to a level `c` at which it consists of straight strands.  If these are fewer than the
strands through the port, then `W` is isotopic to a web with fewer points on the edges. -/
theorem exists_isotopic_sidePoints_lt [T2Space S] [Fintype F] (hk : IsFaceCharts o lam κ)
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) (hε : ∀ g l, ε g l ≠ 0) {w : F → Fin 3 → List Bool}
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hW : HasInteriorPorts lam κ ε w δ W)
    (hbot : ∀ p : Space, p 0 ∈ Ioo 0 δ → thickChart (κ f) (ε f) p ∈ W.carrier →
      ∃ l, |p 1 - portPlace l| < 3 / 8) {c : ℝ} (hc : δ < c)
    (hside : ∀ p : Space, p 0 ∈ Ioo 0 (c + δ) → thickChart (κ f) (ε f) p ∈ W.carrier →
      |p 1 - portPlace k| ∉ Icc (11 / 8 : ℝ) (3 / 2))
    {N : ℕ} {a : Fin N → ℝ} (ha : Injective a) (ha' : ∀ j, |a j - portPlace k| < 3 / 2)
    {b : Fin N → Bool} (htop : W.HasPicture (thickChart (κ f) (ε f))
      {p | |p 0 - c| < δ ∧ |p 1 - portPlace k| < 3 / 2} (⋃ j, oriented (b j) (upLine (a j))) ∅
        fun _ => ∅) (hN : N < (w f k).length) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ W'.IsTransverse lam.interiorEdgeSet ∧
      (∀ i, W'.states i = W.states i) ∧ sidePoints lam W' < sidePoints lam W := by
  have hport : ∀ p : Space, |p 0| < δ → |p 1 - portPlace k| < 3 / 2 →
      (p 0 ≤ 0 → |p 1 - portPlace k| < 3 / 8) → thickChart (κ f) (ε f) p ∈ W.carrier →
        |p 1 - portPlace k| ≤ 1 / 4 := by
    intro p hp0 hp1 hp2 hpW
    have h1 : |p 1 - portPlace k| < 3 / 8 := by
      by_cases h0 : p 0 ≤ 0
      · exact hp2 h0
      obtain ⟨l, hl⟩ := hbot p ⟨not_le.1 h0, (abs_lt.1 hp0).2⟩ hpW
      by_cases hkl : k = l
      · exact hkl ▸ hl
      rw [abs_lt] at hp1 hl
      exfalso
      fin_cases k <;> fin_cases l <;> first
        | exact hkl rfl
        | (norm_num [portPlace] at hp1 hl; linarith [hp1.1, hp1.2, hl.1, hl.2])
    obtain ⟨x, hx, hxp⟩ := hpW
    obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := (hW.picture f k hb).1.subset
      ⟨hx, (⟨p, ⟨hp0, h1⟩, hxp.symm⟩ : x.1 ∈ thickChart (κ f) (ε f) ''
        {p | !₂[p 0, p 1] ∈ portWindow k δ})⟩
    have hsub : portWindow k δ ⊆ edgeWindow k := fun q hq =>
      Or.inr ⟨hq.1.trans hδ', hq.2.trans (by norm_num)⟩
    obtain rfl : y.1 = p := (hk.isOrientedChart_edgeWindow hb (ε f)).injOn (hsub hyB)
      (hsub ⟨hp0, h1⟩) hxp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [oriented_upLine] at hj
    obtain ⟨t, ht⟩ := mem_iUnion.1 hj
    rw [fst_of_mem_upRay ht]
    simpa [strandPlace] using abs_strandPos_div_le j
  obtain ⟨W', h1, h2, h3, h4⟩ := exists_isotopic_crossesSide hk hb hδ hδ' hc
    (fun p hp => hW.exists_eq_port hk hb hp) hport hside ha ha' htop
  -- the other edges
  have hoff : ∀ {e p}, lam.side f k ≠ e → p ∈ thickChart (κ f) (ε f) ''
      {p : Space | !₂[p 0, p 1] ∈ edgeWindow k} → p.1 ∉ lam.edgeSet e := by
    rintro e _ he ⟨p, hp, rfl⟩ hpe
    exact he ((hk.mem_edgeSet_iff hb hp).1 hpe).2
  have hframes : ∀ e, lam.side f k ≠ e →
      W'.frames ∩ {x | x.1.1 ∈ lam.edgeSet e} = W.frames ∩ {x | x.1.1 ∈ lam.edgeSet e} := by
    intro e he
    ext x
    constructor
    · rintro ⟨hx, hxe⟩
      exact ⟨(h4.1.symm.subset ⟨hx, fun h => hoff he h hxe⟩).1, hxe⟩
    · rintro ⟨hx, hxe⟩
      exact ⟨(h4.1.subset ⟨hx, fun h => hoff he h hxe⟩).1, hxe⟩
  have hcard : ∀ e, lam.side f k ≠ e → {z ∈ W'.carrier | z.1 ∈ lam.edgeSet e} =
      {z ∈ W.carrier | z.1 ∈ lam.edgeSet e} := by
    have key : ∀ (V : FramedWeb (𝓡∂ 2) S n) (e : E), {z ∈ V.carrier | z.1 ∈ lam.edgeSet e} =
        Sigma.fst '' (V.frames ∩ {x | x.1.1 ∈ lam.edgeSet e}) := fun V e => by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxe⟩
        exact ⟨x, ⟨hx, hxe⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hxe⟩
    intro e he
    rw [key, key, hframes e he]
  refine ⟨W', h1, isTransverse_of_crossesSide hk hε fun e he => ?_, h2, ?_⟩
  · by_cases hfe : lam.side f k = e
    · exact ⟨f, k, N, hfe, h3⟩
    · obtain ⟨g, l, rfl⟩ := lam.side_surjective e
      exact ⟨g, l, _, rfl, (hW.crossesSide hk he hδ hδ').congr (fun p hp hpe =>
        (h4.2.1.symm.subset ⟨hp, fun h => hoff hfe h hpe⟩).1) (hframes _ hfe)⟩
  · have hle : ∀ g l, {z ∈ W'.carrier | z.1 ∈ lam.edgeSet (lam.side g l)}.ncard ≤
        {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side g l)}.ncard := fun g l => by
      by_cases hfe : lam.side f k = lam.side g l
      · rw [← hfe, h3.ncard_eq hk, (hW.crossesSide hk hb hδ hδ').ncard_eq hk]
        exact hN.le
      · rw [hcard _ hfe]
    refine Finset.sum_lt_sum (fun g _ => Finset.sum_le_sum fun l _ => hle g l)
      ⟨f, Finset.mem_univ f, Finset.sum_lt_sum (fun l _ => hle f l) ⟨k, Finset.mem_univ k, ?_⟩⟩
    rw [h3.ncard_eq hk, (hW.crossesSide hk hb hδ hδ').ncard_eq hk]
    exact hN

end FurtherTheorems.SLnInjective
