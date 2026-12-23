/-
Layers of loops from coordinates.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Layer
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Layers of loops from coordinates

A part of a framed manifold may have coordinates in which the frame is constant.  If they are
periodic in the direction of one of the fields, the lines in this direction are the loops of a
layer.

## Main definitions

* `FurtherProofs.PropertyP.IsLoopCoordinates q e c D b k r`: coordinates of this kind.
* `FurtherProofs.PropertyP.IsLoopWeight G c D v K W`: weights in coordinates.
* `FurtherProofs.PropertyP.IsLoopCoordinates.loopLayer`: the layer.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map `c` on the open set `D` gives coordinates in which the fields `e` are the constant
vectors `b`.  The lines in the direction of `b k` are mapped to the orbits of a motion, and after
the time `r` their points return up to an element of the group which does not turn the fibres. -/
structure IsLoopCoordinates (q : G → ℍ[ℝ]) (e : Fin 3 → (x : N) → TangentSpace I x) (c : F → N)
    (D : Set F) (b : Fin 3 → F) (k : Fin 3) (r : ℝ) : Prop where
  isOpen : IsOpen D
  isLocalDiffeomorphAt (x : F) : x ∈ D → IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ c x
  mfderiv_eq (x : F) (i : Fin 3) : x ∈ D → mfderiv 𝓘(ℝ, F) I c x (b i) = e i (c x)
  add_mem (x : F) (s : ℝ) : x ∈ D → x + s • b k ∈ D
  smul_add (g : G) (x y : F) (s : ℝ) : x ∈ D → y ∈ D → g • c x = c y →
    g • c (x + s • b k) = c (y + s • b k)
  exists_add_period (x : F) : x ∈ D →
    ∃ g : G, c (x + r • b k) = g • c x ∧ ∀ y : ℍ[ℝ], Commute (q g) y

namespace IsLoopCoordinates

variable {q : G → ℍ[ℝ]} {e : Fin 3 → (x : N) → TangentSpace I x} {c : F → N} {D : Set F}
  {b : Fin 3 → F} {k : Fin 3} {r : ℝ}

/-- The points with coordinates, and their translates. -/
def region (G : Type*) [Group G] [MulAction G N] (c : F → N) (D : Set F) : Set N :=
  {p | ∃ g : G, ∃ x ∈ D, g • c x = p}

/-- The motion in the direction of the vector `v` of the coordinates. -/
def motion (G : Type*) [Group G] [MulAction G N] (c : F → N) (D : Set F) (v : F) (s : ℝ) (p : N) :
    N := by
  classical
  exact if h : ∃ z : G × F, z.2 ∈ D ∧ z.1 • c z.2 = p then
    h.choose.1 • c (h.choose.2 + s • v) else p

variable (h : IsLoopCoordinates q e c D b k r)
include h

theorem smul_add_eq {g g' : G} {x y : F} (hx : x ∈ D) (hy : y ∈ D) (he : g • c x = g' • c y)
    (s : ℝ) : g • c (x + s • b k) = g' • c (y + s • b k) := by
  have h1 := h.smul_add (g'⁻¹ * g) x y s hx hy (by rw [mul_smul, he, inv_smul_smul])
  rw [← h1, mul_smul, smul_inv_smul]

theorem motion_smul (g : G) {x : F} (hx : x ∈ D) (s : ℝ) :
    motion G c D (b k) s (g • c x) = g • c (x + s • b k) := by
  have h1 : ∃ z : G × F, z.2 ∈ D ∧ z.1 • c z.2 = g • c x := ⟨(g, x), hx, rfl⟩
  rw [motion, dif_pos h1]
  exact h.smul_add_eq h1.choose_spec.1 hx h1.choose_spec.2 s

/-- Coordinates of the points near a point. -/
theorem exists_inverse (ht : IsTwist e q) (g : G) {x : F} (hx : x ∈ D) :
    ∃ σ : N → F, ContMDiffAt I 𝓘(ℝ, F) ∞ σ (g • c x) ∧ σ (g • c x) = x ∧
      ∀ᶠ p in 𝓝 (g • c x), σ p ∈ D ∧ g • c (σ p) = p := by
  have hc := h.isLocalDiffeomorphAt x hx
  have hg : ContMDiffAt I I ∞ (fun p : N => g⁻¹ • p) (g • c x) := (ht.contMDiff_smul g⁻¹) _
  have h0 : g⁻¹ • g • c x = c x := inv_smul_smul _ _
  have hσ : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun p => hc.localInverse (g⁻¹ • p)) (g • c x) :=
    hc.localInverse_contMDiffAt.comp_of_eq hg h0
  have h1 : hc.localInverse (g⁻¹ • g • c x) = x := by
    rw [h0]
    exact hc.localInverse_left_inv hc.localInverse_mem_target
  refine ⟨fun p => hc.localInverse (g⁻¹ • p), hσ, h1, ?_⟩
  have hg' : Tendsto (fun p : N => g⁻¹ • p) (𝓝 (g • c x)) (𝓝 (c x)) := by
    have := hg.continuousAt
    rwa [ContinuousAt, h0] at this
  have hσ' : Tendsto (fun p : N => hc.localInverse (g⁻¹ • p)) (𝓝 (g • c x)) (𝓝 x) := by
    have := hσ.continuousAt
    rwa [ContinuousAt, h1] at this
  have h2 : ∀ᶠ z in 𝓝 (c x), c (hc.localInverse z) = z := hc.localInverse_eventuallyEq_right
  filter_upwards [hg'.eventually h2, hσ' (h.isOpen.mem_nhds hx)] with p hp hp'
  exact ⟨hp', by rw [hp, smul_inv_smul]⟩

theorem eventually_motion_eq (ht : IsTwist e q) (g : G) {x : F} (hx : x ∈ D) :
    ∃ σ : N → F, ContMDiffAt I 𝓘(ℝ, F) ∞ σ (g • c x) ∧ σ (g • c x) = x ∧
      ∀ᶠ p in 𝓝 (g • c x), σ p ∈ D ∧ ∀ s, motion G c D (b k) s p = g • c (σ p + s • b k) := by
  obtain ⟨σ, hσ, hσx, hp⟩ := h.exists_inverse ht g hx
  refine ⟨σ, hσ, hσx, hp.mono fun p hp => ⟨hp.1, fun s => ?_⟩⟩
  conv_lhs => rw [← hp.2]
  exact h.motion_smul g hp.1 s

theorem isOpen_region (ht : IsTwist e q) : IsOpen (region G c D) :=
  isOpen_iff_mem_nhds.2 fun p ⟨g, x, hx, hp⟩ => by
    obtain ⟨σ, -, -, hσ⟩ := h.exists_inverse ht g hx
    rw [← hp]
    exact hσ.mono fun z hz => ⟨g, σ z, hz⟩

/-- The motion is smooth. -/
theorem contMDiffAt_motion (ht : IsTwist e q) {p : N} (hp : p ∈ region G c D) (s : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × N => motion G c D (b k) z.1 z.2) (s, p) := by
  obtain ⟨g, x, hx, rfl⟩ := hp
  obtain ⟨σ, hσ, hσx, hm⟩ := h.eventually_motion_eq ht g hx
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ (fun z : ℝ × N => σ z.2 + z.1 • b k)
      (s, g • c x) := by
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ (fun z : ℝ × N => σ z.2) (s, g • c x) :=
      hσ.comp_of_eq contMDiffAt_snd rfl
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ fun z : ℝ × N => z.1 • b k :=
      (ContinuousLinearMap.toSpanSingleton ℝ (b k)).contMDiff.comp contMDiff_fst
    exact h2.add (h3 _)
  have h4 : ContMDiffAt 𝓘(ℝ, F) I ∞ (fun y => g • c y) (x + s • b k) :=
    (ht.contMDiff_smul g).contMDiffAt.comp _
      (h.isLocalDiffeomorphAt _ (h.add_mem x s hx)).contMDiffAt
  refine (h4.comp_of_eq h1 (by rw [hσx])).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (s, g • c x)).eventually hm] with z hz using hz.2 z.1

/-- The motion preserves the frame. -/
theorem mfderiv_motion (ht : IsTwist e q) {p : N} (hp : p ∈ region G c D) (s : ℝ) (i : Fin 3) :
    mfderiv I I (motion G c D (b k) s) p (e i p) = e i (motion G c D (b k) s p) := by
  obtain ⟨g, x, hx, rfl⟩ := hp
  have hm : MDifferentiableAt I I (motion G c D (b k) s) (g • c x) :=
    ((h.contMDiffAt_motion ht ⟨g, x, hx, rfl⟩ s).comp (g • c x)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hg : ∀ y ∈ D, MDifferentiableAt 𝓘(ℝ, F) I (fun y => g • c y) y ∧
      mfderiv 𝓘(ℝ, F) I (fun y => g • c y) y (b i) = e i (g • c y) := fun y hy => by
    have h1 := (h.isLocalDiffeomorphAt y hy).mdifferentiableAt (by simp)
    have h2 := ((ht.contMDiff_smul g) (c y)).mdifferentiableAt (by simp)
    refine ⟨h2.comp y h1, ?_⟩
    refine (congrArg (fun T : F →L[ℝ] E => T (b i)) (mfderiv_comp y h2 h1)).trans ?_
    exact (congrArg (mfderiv I I (fun p : N => g • p) (c y)) (h.mfderiv_eq y i hy)).trans
      (ht.mfderiv_smul g i (c y))
  have h3 : motion G c D (b k) s ∘ (fun y => g • c y) =ᶠ[𝓝 x] fun y => g • c (y + s • b k) := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.motion_smul g hy s
  have h4 := mfderiv_comp x hm (hg x hx).1
  rw [h3.mfderiv_eq] at h4
  have h5 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun y => y + s • b k) x (ContinuousLinearMap.id ℝ F) :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (s • b k)).hasMFDerivAt
  have h6 := ((hg _ (h.add_mem x s hx)).1.hasMFDerivAt.comp x h5).mfderiv
  have h7 := congrArg (fun T : F →L[ℝ] E => T (b i)) (h4.symm.trans h6)
  refine (congrArg (mfderiv I I (motion G c D (b k) s) (g • c x)) (hg x hx).2.symm).trans
    (h7.trans ((hg _ (h.add_mem x s hx)).2.trans ?_))
  rw [h.motion_smul g hx]

/-- The velocity of the motion. -/
theorem mfderiv_motion_time (ht : IsTwist e q) {p : N} (hp : p ∈ region G c D) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => motion G c D (b k) s p) 0 (1 : ℝ) = e k p := by
  obtain ⟨g, x, hx, rfl⟩ := hp
  have h1 := (h.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)
  have h2 := ((ht.contMDiff_smul g) (c x)).mdifferentiableAt (by simp)
  have h3 : HasFDerivAt (fun s : ℝ => x + s • b k)
      (ContinuousLinearMap.toSpanSingleton ℝ (b k)) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ (b k)).hasFDerivAt.const_add x
  have h0 : x + (0 : ℝ) • b k = x := by rw [zero_smul, add_zero]
  have h4 : MDifferentiableAt 𝓘(ℝ, F) I (fun y => g • c y) (x + (0 : ℝ) • b k) := by
    rw [h0]
    exact h2.comp x h1
  have h5 := (h4.hasMFDerivAt.comp (0 : ℝ) h3.hasMFDerivAt).mfderiv
  have h6 : (fun s => motion G c D (b k) s (g • c x)) =
      (fun y => g • c y) ∘ fun s : ℝ => x + s • b k := funext fun s => h.motion_smul g hx s
  rw [h6]
  refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) h5).trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, F) I (fun y => g • c y) (x + (0 : ℝ) • b k))
    (one_smul ℝ (b k))).trans ?_
  refine (congrArg (fun y => (mfderiv 𝓘(ℝ, F) I (fun y => g • c y) y : F → E) (b k)) h0).trans ?_
  refine (congrArg (fun T : F →L[ℝ] E => T (b k)) (mfderiv_comp x h2 h1)).trans ?_
  exact (congrArg (mfderiv I I (fun p : N => g • p) (c x)) (h.mfderiv_eq x k hx)).trans
    (ht.mfderiv_smul g k (c x))

/-- The fields have no divergence. -/
theorem frameDivergence_eq_zero [IsManifold I ∞ N] [FiniteDimensional ℝ E]
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {p : N} (hp : p ∈ region G c D)
    (i : Fin 3) : frameDivergence he i p = 0 := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨g, x, hx, rfl⟩ := hp
  rw [ht.frameDivergence_smul]
  let L : (Fin 3 → ℝ) →L[ℝ] F := ∑ i, (ContinuousLinearMap.proj i).smulRight (b i)
  have hL : ∀ i, L (Pi.single i 1) = b i := fun i => by
    simp [L, Pi.single_apply]
  have hd : ∀ y : Fin 3 → ℝ, HasFDerivAt (fun y => x + L y) L y := fun y =>
    L.hasFDerivAt.const_add x
  have h0 : x + L 0 = x := by rw [map_zero, add_zero]
  have hD : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), x + L y ∈ D := by
    have h1 := (hd 0).continuousAt
    rw [ContinuousAt, h0] at h1
    exact h1 (h.isOpen.mem_nhds hx)
  have h1 : ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ (fun y => c (x + L y)) 0 :=
    (h.isLocalDiffeomorphAt x hx).contMDiffAt.comp_of_eq
      (contDiff_const.add L.contDiff).contMDiff.contMDiffAt h0
  have h2 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), ∀ i, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun y => c (x + L y)) y
      (stdFrame i y) = e i (c (x + L y)) := hD.mono fun y hy i => by
    have h3 := (h.isLocalDiffeomorphAt _ hy).mdifferentiableAt (by simp)
    refine (congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] E => T (stdFrame i y))
      (h3.hasMFDerivAt.comp y (hd y).hasMFDerivAt).mfderiv).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, F) I c (x + L y)) ?_).trans (h.mfderiv_eq _ i hy)
    exact (congrArg L (one_smul ℝ (Pi.single i (1 : ℝ)))).trans (hL i)
  have h3 := fun i j l => structureFunction_eq_of_mfderiv he isLocalFrameOn_stdFrame h1 h2 i j l
  have h4 := frameDivergence_stdFrame_eq_zero i 0
  simp only [frameDivergence, h3, h0] at h4
  exact h4

end IsLoopCoordinates

/-- The function `W` of the coordinates is a smooth weight of the loops with support in the
translates of the compact set `K`. -/
structure IsLoopWeight (G : Type*) [Group G] [MulAction G N] (c : F → N) (D : Set F) (v : F)
    (K : Set F) (W : F → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ W D
  add_smul (x : F) (s : ℝ) : x ∈ D → W (x + s • v) = W x
  eq_of_smul_eq (g : G) (x y : F) : x ∈ D → y ∈ D → g • c x = c y → W x = W y
  isCompact : IsCompact K
  subset : K ⊆ D
  exists_of_ne_zero (x : F) : x ∈ D → W x ≠ 0 → ∃ g : G, ∃ y ∈ K, g • c y = c x

/-- The function of the points with the values `W`. -/
def coordinateWeight (G : Type*) [Group G] [MulAction G N] (c : F → N) (D : Set F) (W : F → ℝ)
    (p : N) : ℝ := by
  classical
  exact if h : ∃ z : G × F, z.2 ∈ D ∧ z.1 • c z.2 = p then W h.choose.2 else 0

section Weight

variable {q : G → ℍ[ℝ]} {e : Fin 3 → (x : N) → TangentSpace I x} {c : F → N} {D K : Set F}
  {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {v : F} {W : F → ℝ} (hW : IsLoopWeight G c D v K W)
include hW

omit [TopologicalSpace N] in
theorem IsLoopWeight.weight_smul (g : G) {x : F} (hx : x ∈ D) :
    coordinateWeight G c D W (g • c x) = W x := by
  have h1 : ∃ z : G × F, z.2 ∈ D ∧ z.1 • c z.2 = g • c x := ⟨(g, x), hx, rfl⟩
  rw [coordinateWeight, dif_pos h1]
  exact hW.eq_of_smul_eq (g⁻¹ * h1.choose.1) _ _ h1.choose_spec.1 hx
    (by rw [mul_smul, h1.choose_spec.2, inv_smul_smul])

omit [TopologicalSpace N] [NormedAddCommGroup F] [NormedSpace ℝ F] hW in
theorem coordinateWeight_eq_zero {p : N} (hp : p ∉ IsLoopCoordinates.region G c D) :
    coordinateWeight G c D W p = 0 := by
  rw [coordinateWeight, dif_neg]
  rintro ⟨z, hz, rfl⟩
  exact hp ⟨z.1, z.2, hz, rfl⟩

variable [Finite G] [T2Space N]

theorem IsLoopWeight.tsupport_subset (h : IsLoopCoordinates q e c D b k r) (ht : IsTwist e q) :
    tsupport (coordinateWeight G c D W) ⊆ IsLoopCoordinates.region G c D := by
  have hK : IsCompact (⋃ g : G, (fun x => g • c x) '' K) := isCompact_iUnion fun g =>
    hW.isCompact.image_of_continuousOn fun x hx =>
      ((ht.contMDiff_smul g).continuous.continuousAt.comp
        (h.isLocalDiffeomorphAt x (hW.subset hx)).contMDiffAt.continuousAt).continuousWithinAt
  refine (closure_minimal (fun p hp => ?_) hK.isClosed).trans (iUnion_subset fun g => ?_)
  · by_cases hp' : p ∈ IsLoopCoordinates.region G c D
    · obtain ⟨g, x, hx, rfl⟩ := hp'
      obtain ⟨g', y, hy, h1⟩ := hW.exists_of_ne_zero x hx (by rwa [← hW.weight_smul g hx])
      exact mem_iUnion.2 ⟨g * g', y, hy, (mul_smul g g' (c y)).trans (by rw [h1])⟩
    · exact absurd (coordinateWeight_eq_zero hp') hp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨g, x, hW.subset hx, rfl⟩

theorem IsLoopWeight.contMDiff (h : IsLoopCoordinates q e c D b k r) (ht : IsTwist e q) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (coordinateWeight G c D W) := fun p => by
  by_cases hp : p ∈ IsLoopCoordinates.region G c D
  · obtain ⟨g, x, hx, rfl⟩ := hp
    obtain ⟨σ, hσ, hσx, hm⟩ := h.exists_inverse ht g hx
    have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ W x :=
      (hW.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).contMDiffAt
    refine (h1.comp_of_eq hσ hσx).congr_of_eventuallyEq ?_
    filter_upwards [hm] with z hz
    conv_lhs => rw [← hz.2]
    exact hW.weight_smul g hz.1
  · refine contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun h1 => hp (hW.tsupport_subset h ht h1))

end Weight

variable {q : G → ℍ[ℝ]} {e : Fin 3 → (x : N) → TangentSpace I x} {c : F → N} {D K : Set F}
  {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {W : F → ℝ} [Finite G] [T2Space N] [IsManifold I ∞ N]
  [FiniteDimensional ℝ E]

/-- **The layer of loops** in the direction of the coordinate `k`. -/
def IsLoopCoordinates.loopLayer (h : IsLoopCoordinates q e c D b k r)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hW : IsLoopWeight G c D (b k) K W) :
    LoopLayer he q where
  region := region G c D
  flow s := motion G c D (b k) (r * s)
  direction := k
  speed := r
  weight := coordinateWeight G c D W
  isOpen_region := h.isOpen_region ht
  contMDiffOn_flow z hz :=
    ((h.contMDiffAt_motion ht hz.2 (r * z.1)).comp z (f := fun z : ℝ × N => (r * z.1, z.2))
      (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffAt).contMDiffWithinAt
  flow_mem s p hp := by
    obtain ⟨g, x, hx, rfl⟩ := hp
    rw [h.motion_smul g hx]
    exact ⟨g, _, h.add_mem x _ hx, rfl⟩
  flow_zero hp := by
    obtain ⟨g, x, hx, rfl⟩ := hp
    rw [h.motion_smul g hx, mul_zero, zero_smul, add_zero]
  flow_add s t p hp := by
    obtain ⟨g, x, hx, rfl⟩ := hp
    rw [h.motion_smul g hx, h.motion_smul g hx, h.motion_smul g (h.add_mem x _ hx), mul_add,
      add_smul, add_assoc, add_comm ((r * t) • b k)]
  exists_flow_one hp := by
    obtain ⟨g, x, hx, rfl⟩ := hp
    obtain ⟨g', hg', hc⟩ := h.exists_add_period x hx
    refine ⟨g * g' * g⁻¹, ?_, ht.commute_conj hc g⟩
    rw [h.motion_smul g hx, mul_one, hg', mul_smul, inv_smul_smul, mul_smul]
  smul_mem g p hp := by
    obtain ⟨g', x, hx, rfl⟩ := hp
    exact ⟨g * g', x, hx, mul_smul _ _ _⟩
  flow_smul g s p hp := by
    obtain ⟨g', x, hx, rfl⟩ := hp
    rw [← mul_smul, h.motion_smul _ hx, h.motion_smul g' hx, mul_smul]
  mfderiv_flow s i p hp := h.mfderiv_motion ht hp (r * s) i
  mfderiv_time {p} hp := by
    refine (mfderiv_comp_mul (((h.contMDiffAt_motion ht hp 0).comp (0 : ℝ)
      (f := fun s : ℝ => (s, p)) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
        (by simp)) r).trans ?_
    exact congrArg (fun v : E => r • v) (h.mfderiv_motion_time ht hp)
  frameDivergence_eq_zero hp := h.frameDivergence_eq_zero he ht hp k
  contMDiff_weight := hW.contMDiff h ht
  tsupport_weight_subset := hW.tsupport_subset h ht
  weight_flow s p hp := by
    obtain ⟨g, x, hx, rfl⟩ := hp
    rw [h.motion_smul g hx, hW.weight_smul g (h.add_mem x _ hx), hW.weight_smul g hx,
      hW.add_smul x _ hx]
  weight_smul g p := by
    by_cases hp : p ∈ region G c D
    · obtain ⟨g', x, hx, rfl⟩ := hp
      rw [← mul_smul, hW.weight_smul _ hx, hW.weight_smul _ hx]
    · rw [coordinateWeight_eq_zero hp, coordinateWeight_eq_zero]
      rintro ⟨g', x, hx, h1⟩
      exact hp ⟨g⁻¹ * g', x, hx, by rw [mul_smul, h1, inv_smul_smul]⟩

variable (h : IsLoopCoordinates q e c D b k r) (he : IsLocalFrameOn I E ∞ e univ)
  (ht : IsTwist e q) (hW : IsLoopWeight G c D (b k) K W)

theorem IsLoopCoordinates.loopLayer_flow (g : G) {x : F} (hx : x ∈ D) (s : ℝ) :
    (h.loopLayer he ht hW).flow s (g • c x) = g • c (x + (r * s) • b k) :=
  h.motion_smul g hx (r * s)

theorem IsLoopCoordinates.loopLayer_weight (g : G) {x : F} (hx : x ∈ D) :
    (h.loopLayer he ht hW).weight (g • c x) = W x :=
  hW.weight_smul g hx

end FurtherProofs.PropertyP
