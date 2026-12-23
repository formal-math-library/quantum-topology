/-
Loosely presented framings are led to each other near the singular point.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedRotation
import Mathlib.Topology.TietzeExtension

/-!
# Loosely presented framings near the singular point

In the balls in which the fans start, the first vector of a loosely presented framing is prescribed,
and the vertical direction of the chart is normal to the surface. So any two such framings are
joined there by a path of such framings: the scalar products in which they are orthonormal form a
segment, and then one frame is turned about the first vector to the other one.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isPinnedHomotopic_startSet`: one framing is led to the
  other one near the singular point.
* `FurtherProofs.KuperbergFramed.exists_isSideHomotopic_startBall`: the same for the circles of
  one side.
* `FurtherProofs.KuperbergFramed.exists_isPinnedHomotopic_of_eqOn`: it is kept on the surface, if
  the two framings are the same there.
-/

open Set Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (modelCombing)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

/-- A rotation that keeps the first coordinate vector keeps the first coordinates. -/
theorem apply_zero_of_inner {B : EndThree} (hB : ∀ u v, inner ℝ (B u) (B v) = inner ℝ u v)
    (h0 : B (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) (v : VecThree) :
    B v 0 = v 0 := by
  have h := hB (EuclideanSpace.single 0 1) v
  rw [h0] at h
  simpa [EuclideanSpace.inner_single_left] using h

/-- A rotation that keeps the first coordinate vector is a turn in the plane of the last two. -/
theorem planeTurn_eq_of_inner {B : EndThree} (hdet : 0 < B.det)
    (hB : ∀ u v, inner ℝ (B u) (B v) = inner ℝ u v)
    (h0 : B (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) {a : ℝ}
    (h1 : B (EuclideanSpace.single 1 1) 1 = Real.cos (2 * π * a))
    (h2 : B (EuclideanSpace.single 1 1) 2 = Real.sin (2 * π * a)) (v : VecThree) :
    planeTurn a v = B v := by
  have hx := apply_zero_of_inner hB h0
  have h3 := hB (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have h4 := hB (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)
  rw [PiLp.inner_apply, PiLp.inner_apply] at h3 h4
  rw [det_eq_basis_det, Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp [Fin.sum_univ_three, hx, h0, h1, h2, Module.Basis.toMatrix_apply] at h3 h4 hdet
  have hcs := Real.cos_sq_add_sin_sq (2 * π * a)
  set C := Real.cos (2 * π * a)
  set S := Real.sin (2 * π * a)
  set y := B (EuclideanSpace.single 2 1)
  have hd : C * y 2 - y 1 * S = 1 := by
    have : (C * y 2 - y 1 * S) ^ 2 = 1 := by
      linear_combination (C ^ 2 + S ^ 2) * h4 - (y 1 * C + y 2 * S) * h3 + hcs
    nlinarith
  have hy1 : y 1 = -S := by linear_combination C * h3 - S * hd - y 1 * hcs
  have hy2 : y 2 = C := by linear_combination S * h3 + C * hd - y 2 * hcs
  have hv : B v = v 0 • B (EuclideanSpace.single 0 1) + v 1 • B (EuclideanSpace.single 1 1) +
      v 2 • y := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hv, planeTurn_apply]
  ext i
  fin_cases i
  · have hy0 : y 0 = 0 := (hx _).trans (by simp)
    simp [h0, hx, hy0]
  · simp [h0, h1, hy1]
    ring
  · simp [h0, h2, hy2]
    ring

/-- The balls in which the fans start meet at the singular point. -/
theorem zero_mem_startBall {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ startBall σ := by
  rcases hσ with rfl | rfl <;>
    simp [startBall, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs, abs_div]

/-- The balls in which the fans start are star-shaped. -/
theorem starConvex_startBall : StarConvex ℝ 0 (startBall 1 ∪ startBall (-1)) :=
  .union ((convex_closedBall _ _).starConvex (zero_mem_startBall (.inl rfl)))
    ((convex_closedBall _ _).starConvex (zero_mem_startBall (.inr rfl)))

/-- A map of a star-shaped set to the circle has a continuous angle. -/
theorem exists_circleExp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : StarConvex ℝ 0 K) {f : K → Circle} (hf : Continuous f) :
    ∃ a : K → ℝ, Continuous a ∧ ∀ v, Circle.exp (a v) = f v := by
  let H : C(unitInterval × K, Circle) :=
    ⟨fun z => f ⟨(z.1 : ℝ) • (z.2 : E), hK.smul_mem z.2.2 z.1.2.1 z.1.2.2⟩, by fun_prop⟩
  rcases isEmpty_or_nonempty K with hE | ⟨⟨x⟩⟩
  · exact ⟨fun v => 0, continuous_const, fun v => hE.elim v⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (H (0, x))
  have h0 (v : K) : H (0, v) = Circle.exp (ContinuousMap.const K θ v) := by
    rw [ContinuousMap.const_apply, hθ]
    simp [H]
  refine ⟨fun v => Circle.isCoveringMap_exp.liftHomotopy H (.const K θ) h0 (1, v), by fun_prop,
    fun v => ?_⟩
  have h1 := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (.const K θ) h0) (1, v)
  exact h1.trans (by simp [H])

section

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

omit [IsManifold I ∞ M] in
/-- The image of a vector under the differential of a chart, in the frame. -/
theorem symm_mfderiv_eq_sum (v w : EuclideanSpace ℝ (Fin 3)) :
    (F (χ v)).symm (mfderiv (𝓡 3) I χ v w) = ∑ k, w k • frameColumn F χ k v := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (χ v)).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) I χ v).toLinearMap
  have h1 : L w = ∑ k, w k • L (EuclideanSpace.single k 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
    simp
  exact h1

/-- **The zeros of the combing near the singular point** are those of the model. -/
theorem frameColumn_apply_zero_iff (hF : IsFraming o F) (hχ : IsSurfaceChart o h χ)
    {v : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (hm : F (χ v) (EuclideanSpace.single 0 1) = c • mfderiv (𝓡 3) I χ v (modelCombing v))
    (hv : ∀ i ≠ 2, inner ℝ (frameColumn F χ 2 v) (frameColumn F χ i v) = 0) :
    (frameColumn F χ 0 v 0 = 0 ∧ frameColumn F χ 1 v 0 = 0) ↔
      modelCombing v 0 = 0 ∧ modelCombing v 1 = 0 := by
  have e : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
      c • ∑ k, modelCombing v k • frameColumn F χ k v := by
    rw [← symm_mfderiv_eq_sum, ← map_smul, ← hm, LinearEquiv.symm_apply_apply]
  have key (k : Fin 3) (hk : k ≠ 2) : frameColumn F χ k v 0 = c * inner ℝ
      (modelCombing v 0 • frameColumn F χ 0 v + modelCombing v 1 • frameColumn F χ 1 v)
      (frameColumn F χ k v) := by
    have h1 : frameColumn F χ k v 0 = inner ℝ (EuclideanSpace.single 0 1) (frameColumn F χ k v) :=
      by simp [EuclideanSpace.inner_single_left]
    rw [h1, e, real_inner_smul_left, Fin.sum_univ_three, inner_add_left _ (modelCombing v 2 • _),
      real_inner_smul_left (frameColumn F χ 2 v), hv k hk, mul_zero, add_zero]
  refine ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => by simp [key, h0, h1]⟩
  set w := modelCombing v 0 • frameColumn F χ 0 v + modelCombing v 1 • frameColumn F χ 1 v with hw
  have hw0 : w = 0 := by
    rw [key 0 (by decide)] at h0
    rw [key 1 (by decide)] at h1
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [hw]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      (mul_eq_zero.1 h0).resolve_left hc.ne', (mul_eq_zero.1 h1).resolve_left hc.ne']
    simp
  have hd := (det_frameColumn_pos hF hχ v).ne'
  have hi (i) : modelCombing v 0 * frameColumn F χ 0 v i +
      modelCombing v 1 * frameColumn F χ 1 v i = 0 := congrArg (· i) hw0
  set f := fun k => frameColumn F χ k v
  constructor <;> refine (mul_eq_zero.1 ?_).resolve_right hd
  · linear_combination (f 1 1 * f 2 2 - f 1 2 * f 2 1) * hi 0 +
      (f 2 0 * f 1 2 - f 1 0 * f 2 2) * hi 1 + (f 1 0 * f 2 1 - f 2 0 * f 1 1) * hi 2
  · linear_combination (f 0 2 * f 2 1 - f 0 1 * f 2 2) * hi 0 +
      (f 0 0 * f 2 2 - f 2 0 * f 0 2) * hi 1 + (f 2 0 * f 0 1 - f 0 0 * f 2 1) * hi 2

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {δ : ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A loosely presented framing may be turned about its first vector. -/
theorem isPinnedHomotopic_twistFrame (hF : IsFraming o F) (hδ : 0 < δ)
    (hl : IsSidePinned h (-1) α χ δ F) (hu : IsSidePinned h 1 β χ δ F) {r : M → ℝ}
    (hr : Continuous r) : IsPinnedHomotopic o h α β χ F (twistFrame F r) := by
  refine ⟨δ, hδ, fun s => twistFrame F fun p => s * r p, ?_, ?_, by simp, fun s =>
    ⟨isFraming_twistFrame hF (continuous_const.mul hr), hl.twist _, hu.twist _⟩⟩
  · exact hF.1.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_planeTurn
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (hr.comp (continuous_snd.comp continuous_fst))) continuous_snd))
  · refine funext fun p => LinearEquiv.ext fun v => congrArg (F p) ?_
    simp [planeTurn_zero]

/-- **The first step** for some of the sides of the surface, each with its circles: in the balls in
which their fans start the framing `F'` is made orthonormal for `F`, with the same first vector. It
is kept where it is equal to `F`. -/
theorem exists_framingPath_inner [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι] {σ : ι → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {γ : ι → Fin g → Circle → M} (hγ : ∀ i j, Continuous (γ i j))
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ i j z, χ v ≠ γ i j z)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hF : IsFraming o F) (hF' : IsFraming o F')
    (hp : ∀ i, IsSidePinned h (σ i) (γ i) χ δ F) {δ' : ℝ}
    (hp' : ∀ i, IsSidePinned h (σ i) (γ i) χ δ' F') :
    ∃ K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (Continuous fun q : (unitInterval × M) × VecThree =>
        (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧ K 0 = F' ∧
      (∀ t, IsFraming o (K t) ∧ ∀ i, IsSidePinned h (σ i) (γ i) χ δ' (K t)) ∧
      (∀ p ∈ χ '' ⋃ i, startBall (σ i),
        frameRatio (K 1) F p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
          ∀ u v, inner ℝ (frameRatio (K 1) F p u) (frameRatio (K 1) F p v) = inner ℝ u v) ∧
      ∀ p, F' p = F p → K 1 p = F p := by
  have hdet (p) : 0 < (frameRatio F F' p).det := det_frameRatio_pos (hF.2 p) (hF'.2 p)
  obtain ⟨T, hT, hTdet, hTi, hT0, -, hT1⟩ := exists_gramSchmidt_path
    (EuclideanSpace.basisFun (Fin 3) ℝ) (continuous_frameRatio_of_isFraming hF hF') hdet
  -- the frames for the scalar products between those of the two framings
  let E : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun s =>
    frameMul F' fun p => T (s, p)
  have hE (s p v) : E s p v = F' p (T (s, p) v) :=
    frameMul_apply F' _ (bijective_of_det_pos (hTdet (s, p))) v
  have hEs (s p) (w : TangentSpace (𝓡 3) p) : T (s, p) ((E s p).symm w) = (F' p).symm w := by
    rw [LinearEquiv.eq_symm_apply, ← hE, LinearEquiv.apply_symm_apply]
  have hEi (s : unitInterval) (p) (a b : TangentSpace (𝓡 3) p) :
      inner ℝ ((E s p).symm a) ((E s p).symm b) =
        (1 - (s : ℝ)) * inner ℝ ((F' p).symm a) ((F' p).symm b) +
          s * inner ℝ ((F p).symm a) ((F p).symm b) := by
    rw [← hTi (s, p)]
    simp only [hEs, frameRatio_apply, LinearEquiv.apply_symm_apply]
  have hEm (s v) (hv : v ∈ ⋃ i, startBall (σ i)) : ∃ c : ℝ, 0 < c ∧
      E s (χ v) (EuclideanSpace.single 0 1) = c • mfderiv (𝓡 3) (𝓡 3) χ v (modelCombing v) := by
    obtain ⟨c, hc, h1⟩ := hT0 (s, χ v)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    obtain ⟨c', hc', h2⟩ := (hp' i).model v hi
    refine ⟨c * c', mul_pos hc hc', ?_⟩
    rw [EuclideanSpace.basisFun_apply] at h1
    rw [hE, h1, map_smul, h2, smul_smul]
  have hEv (s v) (hv : v ∈ ⋃ i, startBall (σ i)) (hv2 : v 2 = 0) (k : Fin 3) (hk : k ≠ 2) :
      inner ℝ (frameColumn (E s) χ 2 v) (frameColumn (E s) χ k v) = 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    refine (hEi s (χ v) _ _).trans ?_
    rw [(hp' i).vertical v hi hv2 k hk, (hp i).vertical v hi hv2 k hk, mul_zero, mul_zero, add_zero]
  have hEf (s) : IsFraming o (E s) :=
    isFraming_frameMul hF' (hT.comp (Continuous.prodMk_right s)) fun p => hTdet _
  have hEz (s v) (hv : v ∈ ⋃ i, startBall (σ i)) (hv2 : v 2 = 0) :
      (frameColumn (E s) χ 0 v 0 = 0 ∧ frameColumn (E s) χ 1 v 0 = 0) ↔
        modelCombing v 0 = 0 ∧ modelCombing v 1 = 0 := by
    obtain ⟨c, hc, h1⟩ := hEm s v hv
    exact frameColumn_apply_zero_iff (hEf s) hχ hc h1 (hEv s v hv hv2)
  have hE0 : E 0 = F' := funext fun p => frameMul_eq_self (hT1 (0, p) (.inl rfl))
  have hEc (k) : Continuous fun z : unitInterval × VecThree => frameColumn (E z.1) χ k z.2 := by
    have h1 : Continuous fun z : unitInterval × VecThree =>
        Ring.inverse (T (z.1, χ z.2)) (frameColumn F' χ k z.2) :=
      ((continuous_ringInverse hT hTdet).comp
        (continuous_fst.prodMk (hχ.1.continuous.comp continuous_snd))).clm_apply
        ((continuous_frameColumn hF' hχ.1 k).comp continuous_snd)
    refine h1.congr fun z => ?_
    rw [frameColumn, ← hEs z.1]
    exact ringInverse_apply (isUnit_of_det_pos (hTdet _)) _
  -- near the balls there are no other zeros
  let Z : Set (unitInterval × VecThree) := {z | z.2 2 = 0 ∧ (frameColumn (E z.1) χ 0 z.2 0 = 0 ∧
    frameColumn (E z.1) χ 1 z.2 0 = 0) ∧ z.2 ∉ interior (⋃ i, startBall (σ i))}
  have hZ : IsClosed (Prod.snd '' Z) := by
    have h1 (k) : Continuous fun z : unitInterval × VecThree => frameColumn (E z.1) χ k z.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp (hEc k)
    exact isClosedMap_snd_of_compactSpace _ <| (isClosed_eq (by fun_prop) continuous_const).inter <|
      ((isClosed_eq (h1 0) continuous_const).inter (isClosed_eq (h1 1) continuous_const)).inter
        (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have hZK (v) (hv : v ∈ ⋃ i, startBall (σ i)) : v ∉ Prod.snd '' Z := by
    rintro ⟨⟨s, w⟩, ⟨hw2, h1, h2⟩, rfl⟩
    obtain ⟨h3, h4⟩ := (hEz s w hv hw2).1 h1
    replace hw2 : w 2 = 0 := hw2
    simp [modelCombing, hw2] at h3 h4
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    have hw0 : w 0 = 0 := h4.resolve_right fun h => by
      rw [h] at h3
      nlinarith [sq_nonneg (w 0)]
    have h5 : (w 1 - 1 / 2) * (w 1 - -1 / 2) = 0 := by
      rw [hw0] at h3
      linear_combination h3
    have h6 : |w 1 - σ i / 2| ≤ 1 / 2 :=
      (PiLp.norm_apply_le (w - !₂[0, σ i / 2, 0]) 1).trans (mem_closedBall_iff_norm.1 hi)
    have h7 : w 1 = σ i / 2 := by
      rcases mul_eq_zero.1 h5 with h | h <;> rcases hσ i with h' | h' <;>
        rw [h', sub_eq_zero.1 h] at h6 <;> norm_num [abs_le] at h6 <;> rw [h', sub_eq_zero.1 h]
    have hw : w = !₂[0, σ i / 2, 0] := by
      ext k
      fin_cases k <;> simp [hw0, hw2, h7]
    refine h2 (interior_mono (subset_iUnion _ i) (Metric.ball_subset_interior_closedBall ?_))
    rw [hw]
    exact Metric.mem_ball_self (by norm_num)
  let C : Set M := (χ '' (Prod.snd '' Z)ᶜ)ᶜ ∪ ⋃ i, ⋃ j, range (γ i j)
  have hγC (i j z) : γ i j z ∈ C := .inr (mem_iUnion₂.2 ⟨i, j, z, rfl⟩)
  have hC : IsClosed C := by
    refine (IsOpen.isClosed_compl ?_).union ?_
    · exact (hχ.2.2.1.isLocalDiffeomorph hχ.1).isOpenMap _ hZ.isOpen_compl
    · exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        (isCompact_range (hγ i j)).isClosed
  have hCK : Disjoint C (χ '' ⋃ i, startBall (σ i)) := by
    refine disjoint_left.2 ?_
    rintro _ hp ⟨v, hv, rfl⟩
    rcases hp with hp | hp
    · exact hp ⟨v, hZK v hv, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      obtain ⟨i', j, z, hz⟩ := mem_iUnion₂.1 hp
      exact hoff v (norm_le_one_of_mem_startBall (hσ i) hi) i' j z hz.symm
  have hK : IsClosed (χ '' ⋃ i, startBall (σ i)) :=
    ((isCompact_iUnion fun i => isCompact_closedBall _ _).image hχ.1.continuous).isClosed
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_continuous_zero_one_of_isClosed hC hK hCK
  let r : M → unitInterval := fun p => ⟨ρ p, hρ p⟩
  have hr : Continuous r := ρ.continuous.subtype_mk _
  have hr0 (p) (hp : p ∈ C) : r p = 0 := Subtype.ext (hρ0 hp)
  have hr1 (p) (hp : p ∈ χ '' ⋃ i, startBall (σ i)) : r p = 1 := Subtype.ext (hρ1 hp)
  let K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F' fun p => T (t * r p, p)
  have hKE (t p) : K t p = E (t * r p) p := rfl
  have hTr : Continuous fun q : unitInterval × M => T (q.1 * r q.2, q.2) :=
    hT.comp (f := fun q : unitInterval × M => (q.1 * r q.2, q.2)) (by fun_prop)
  have hK0 (t) (p) (hp : p ∈ C) : K t p = F' p := by
    rw [hKE, hr0 p hp, mul_zero, hE0]
  have hpin (i t) : IsSidePinned h (σ i) (γ i) χ δ' (K t) := by
    refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hEm _ v (mem_iUnion_of_mem i hv),
      fun v hv => hEv _ v (mem_iUnion_of_mem i hv), fun p hp0 hz hpos => ?_⟩
    · simpa only [IsCombingZero, frameGradient, hK0 t _ (hγC i j 1)] using (hp' i).zero j
    · rw [frameVelocity_congr (F := F') .rfl (hK0 t _ (hγC i j _)),
        frameVelocity_congr (F := F') .rfl (hK0 t _ (hγC i j _))]
      exact (hp' i).leaves j τ hτ
    · by_cases hpC : p ∈ C
      · simp only [IsCombingZero, frameGradient, hK0 t p hpC] at hz hpos
        exact (hp' i).mem p hp0 hz hpos
      obtain ⟨v, hv, rfl⟩ := not_not.1 fun h => hpC (.inl h)
      have hv2 : v 2 = 0 := by
        rwa [← sign_eq_zero_iff, ← hχ.2.2.2, sign_eq_zero_iff]
      have hcol (k : Fin 3) (hk : k ≠ 2) : frameColumn (E (t * r (χ v))) χ k v 0 = 0 := by
        have h1 := sum_frameColumn_mul_frameGradient (F := K t) hh hχ hv2 hk
        rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_right (right_ne_zero_of_mul hpos.ne')
      have hvK : v ∈ ⋃ i, startBall (σ i) := interior_subset <| not_not.1 fun h =>
        hv ⟨(t * r (χ v), v), ⟨hv2, ⟨hcol 0 (by decide), hcol 1 (by decide)⟩, h⟩, rfl⟩
      obtain ⟨h0, h1⟩ := (hEz 0 v hvK hv2).2
        ((hEz _ v hvK hv2).1 ⟨hcol 0 (by decide), hcol 1 (by decide)⟩)
      rw [hE0] at h0 h1
      refine (hp' i).mem _ hp0 (isCombingZero_of_frameColumn_eq_zero hF' hh hχ hv2 h0 h1) ?_
      obtain ⟨c, hc, h2⟩ := hT0 (t * r (χ v), χ v)
      rw [EuclideanSpace.basisFun_apply] at h2
      have h3 : frameGradient (K t) h (χ v) 0 = c * frameGradient F' h (χ v) 0 := by
        rw [frameGradient, hKE, hE, h2, map_smul, map_smul]
        rfl
      rw [h3, mul_left_comm] at hpos
      exact (mul_pos_iff_of_pos_left hc).1 hpos
  refine ⟨K, continuous_frameMul_family (k := fun t p => T (t * r p, p)) hF' hTr fun t p => hTdet _,
    funext fun p => by rw [hKE, zero_mul, hE0], fun t => ⟨isFraming_frameMul hF' (hTr.comp
      (Continuous.prodMk_right t)) fun p => hTdet _, (hpin · t)⟩, fun p hpK => ?_, fun p hpF => ?_⟩
  · have h1 (u v) : inner ℝ (frameRatio (K 1) F p u) (frameRatio (K 1) F p v) = inner ℝ u v := by
      refine (hEi _ p (F p u) (F p v)).trans ?_
      simp [hr1 p hpK]
    refine ⟨?_, h1⟩
    obtain ⟨v, hv, rfl⟩ := hpK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    obtain ⟨c, hc, h2⟩ := hEm (1 * r (χ v)) v hv
    obtain ⟨c', hc', h3⟩ := (hp i).model v hi
    have h4 : frameRatio (K 1) F (χ v) (EuclideanSpace.single 0 1) =
        (c' * c⁻¹) • EuclideanSpace.single 0 1 := by
      rw [frameRatio_apply, LinearEquiv.symm_apply_eq, map_smul, hKE, h2, h3, smul_smul,
        inv_mul_cancel_right₀ hc.ne']
    have h5 := h1 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [h4, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      PiLp.norm_single, norm_one, one_pow, mul_one] at h5
    have h6 : 0 < c' * c⁻¹ := mul_pos hc' (inv_pos.2 hc)
    rw [h4, (by nlinarith : c' * c⁻¹ = 1), one_smul]
  · have h1 : K 1 p = F' p := frameMul_eq_self (hT1 (1 * r p, p) (.inr fun u v => by
      simp [frameRatio_apply, hpF]))
    exact h1.trans hpF

/-- **The first step**: near the singular point the framing `F'` is made orthonormal for `F`, with
the same first vector. It is kept where it is equal to `F`. -/
theorem exists_isPinnedHomotopic_inner [T2Space M] [CompactSpace M]
    (hF : IsLooselyPresented o F h α β χ) (hF' : IsLooselyPresented o F' h α β χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hα : ∀ i, Continuous (α i)) (hβ : ∀ j, Continuous (β j)) :
    ∃ G, IsPinnedHomotopic o h α β χ F' G ∧ (∀ p ∈ startSet χ,
      frameRatio G F p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
        ∀ u v, inner ℝ (frameRatio G F p u) (frameRatio G F p v) = inner ℝ u v) ∧
      ∀ p, F' p = F p → G p = F p := by
  obtain ⟨δ, -, hFf, hl, hu⟩ := hF.exists_isFraming_isSidePinned
  obtain ⟨δ', hδ', hFf', hl', hu'⟩ := hF'.exists_isFraming_isSidePinned
  obtain ⟨K, hK, hK0, hK1, hKF, hKe⟩ := exists_framingPath_inner (ι := Bool)
    (σ := fun b => cond b 1 (-1)) (by simp) (γ := fun b => cond b β α) (by simp [hα, hβ]) hF.chart
    (fun v hv => Bool.forall_bool.2 ⟨fun i z => (hF.off v hv i z).1, fun i z =>
      (hF.off v hv i z).2⟩) hh hFf hFf' (Bool.forall_bool.2 ⟨hl, hu⟩)
    (Bool.forall_bool.2 ⟨hl', hu'⟩)
  refine ⟨K 1, ⟨δ', hδ', K, hK, hK0, rfl, fun t => ⟨(hK1 t).1, (hK1 t).2 false, (hK1 t).2 true⟩⟩,
    fun p hp => hKF p ?_, hKe⟩
  obtain ⟨v, hv, rfl⟩ := hp
  exact ⟨v, mem_iUnion.2 (Bool.exists_bool.2 hv.symm), rfl⟩

/-- **The second step**: in a star-shaped set of the chart the framing `E` is orthonormal for `F`,
with the same first vector, and it is turned about this vector to `F`. It is kept on a closed set
`S` on which it is equal to `F`, if `S` meets the star-shaped set in a connected set. -/
theorem exists_twistFrame_eq [T2Space M] [CompactSpace M]
    {E : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hE : IsFraming o E) (hF : IsFraming o F)
    (hχ : Continuous χ) (hχi : Function.Injective χ) {K : Set VecThree} (hK : IsCompact K)
    (hK0 : StarConvex ℝ 0 K) (hEF : ∀ p ∈ χ '' K,
      frameRatio E F p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
        ∀ u v, inner ℝ (frameRatio E F p u) (frameRatio E F p v) = inner ℝ u v)
    {S : Set M} (hS : IsClosed S)
    (hc : IsPreconnected (K ∩ χ ⁻¹' S)) (hES : ∀ p ∈ S, E p = F p) :
    ∃ r : M → ℝ, Continuous r ∧ (∀ p ∈ χ '' K, twistFrame E r p = F p) ∧ ∀ p ∈ S, r p = 0 := by
  classical
  have hN := continuous_frameRatio_of_isFraming hE hF
  have hEχ (v : K) := hEF (χ v) ⟨v, v.2, rfl⟩
  -- the angle between the second vectors
  let z : K → ℂ := fun v => ⟨frameRatio E F (χ v) (EuclideanSpace.single 1 1) 1,
    frameRatio E F (χ v) (EuclideanSpace.single 1 1) 2⟩
  have hz (v) : ‖z v‖ = 1 := by
    have h1 := (hEχ v).2 (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [PiLp.inner_apply, PiLp.inner_apply] at h1
    simp [Fin.sum_univ_three, apply_zero_of_inner (hEχ v).2 (hEχ v).1] at h1
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    linarith
  have hχK : Continuous fun v : K => χ v := hχ.comp continuous_subtype_val
  have hzc : Continuous z := by
    have h1 (i : Fin 3) : Continuous fun v : K =>
        frameRatio E F (χ v) (EuclideanSpace.single 1 1) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hN.comp hχK).clm_apply continuous_const)
    exact continuous_complex_mk (h1 1) (h1 2)
  obtain ⟨a, ha, hexp⟩ := exists_circleExp_eq hK0
    (f := fun v => ⟨z v, mem_sphere_zero_iff_norm.2 (hz v)⟩) (hzc.subtype_mk _)
  -- over the closed set it is a number of full turns
  have hmaps : MapsTo (fun v => a v / (2 * π)) {v : K | χ v ∈ S} (range ((↑) : ℤ → ℝ)) := by
    intro v hv
    have h1 : frameRatio E F (χ v) (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      rw [frameRatio_apply, hES _ hv, LinearEquiv.symm_apply_apply]
    have h2 : Circle.exp (a v) = Circle.exp 0 := by
      rw [hexp, Circle.exp_zero]
      ext
      simp [z, h1, Complex.ext_iff]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    exact ⟨m, by dsimp only; rw [hm]; field_simp; ring⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := IsPreconnected.eqOn_const_of_mapsTo
    (Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [← Subtype.image_preimage_coe] at hc))
    (isDiscrete_iff_discreteTopology.2
      Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology)
    (by fun_prop) hmaps (range_nonempty _)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb := hχK.isClosedEmbedding (hχi.comp Subtype.val_injective)
  obtain ⟨r₀, hr₀⟩ := ContinuousMap.exists_extension' hemb ⟨fun v => a v / (2 * π) - n, by fun_prop⟩
  have hr₀ (v : K) : r₀ (χ v) = a v / (2 * π) - n := congrFun hr₀ v
  have hχK' : IsClosed (χ '' K) := (hK.image hχ).isClosed
  have hr₁ (p) (hp : p ∈ χ '' K) : (if p ∈ S then (0 : ℝ) else r₀ p) = r₀ p := by
    obtain ⟨v, hv, rfl⟩ := hp
    split_ifs with h
    · exact ((hr₀ ⟨v, hv⟩).trans (sub_eq_zero.2 (hn (x := ⟨v, hv⟩) h))).symm
    · rfl
  obtain ⟨r, hr⟩ := ContinuousMap.exists_restrict_eq (hχK'.union hS)
    ⟨(χ '' K ∪ S).domRestrict fun p => if p ∈ S then (0 : ℝ) else r₀ p,
      continuousOn_iff_continuous_domRestrict.1 <| .union_of_isClosed
        (r₀.continuous.continuousOn.congr hr₁) (continuousOn_const.congr fun p hp => if_pos hp)
        hχK' hS⟩
  have hr (p) (hp : p ∈ χ '' K ∪ S) : r p = if p ∈ S then 0 else r₀ p :=
    DFunLike.congr_fun hr ⟨p, hp⟩
  refine ⟨r, r.continuous, ?_, fun p hp => (hr p (.inr hp)).trans (if_pos hp)⟩
  rintro _ ⟨v, hv, rfl⟩
  have hav : 2 * π * r (χ v) = a ⟨v, hv⟩ - n * (2 * π) := by
    rw [hr _ (.inl ⟨v, hv, rfl⟩), hr₁ _ ⟨v, hv, rfl⟩, hr₀ ⟨v, hv⟩]
    field_simp
  have hzv : Complex.exp (a ⟨v, hv⟩ * Complex.I) = z ⟨v, hv⟩ := by
    rw [← Circle.coe_exp, hexp]
  refine LinearEquiv.ext fun w => ?_
  have h1 := planeTurn_eq_of_inner (a := r (χ v)) (det_frameRatio_pos (hE.2 _) (hF.2 _))
    (hEχ ⟨v, hv⟩).2 (hEχ ⟨v, hv⟩).1 (by
      rw [hav, Real.cos_sub_int_mul_two_pi, ← Complex.exp_ofReal_mul_I_re, hzv]) (by
      rw [hav, Real.sin_sub_int_mul_two_pi, ← Complex.exp_ofReal_mul_I_im, hzv]) w
  exact (congrArg (E (χ v)) h1).trans ((E (χ v)).apply_symm_apply _)

/-- The balls in which the fans start are compact. -/
theorem isCompact_startBall : IsCompact (startBall 1 ∪ startBall (-1)) :=
  (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

/-- **Near the singular point one framing is led to another one**, for the circles of one side. -/
theorem exists_isSideHomotopic_startBall [T2Space M] [CompactSpace M] {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {γ : Fin g → Circle → M} (hγ : ∀ j, Continuous (γ j))
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hF : IsFraming o F) (hF' : IsFraming o F')
    (hp : IsSidePinned h σ γ χ δ F) {δ' : ℝ} (hδ' : 0 < δ') (hp' : IsSidePinned h σ γ χ δ' F') :
    ∃ G, IsSideHomotopic o h σ γ χ F' G ∧ ∀ p ∈ χ '' startBall σ, G p = F p := by
  obtain ⟨K, hK, hK0, hK1, hKF, -⟩ := exists_framingPath_inner (ι := Unit) (fun _ => hσ)
    (fun _ => hγ) hχ (fun v hv _ => hoff v hv) hh hF hF' (fun _ => hp) (fun _ => hp')
  rw [iUnion_const] at hKF
  obtain ⟨r, hr, hr1, -⟩ := exists_twistFrame_eq (hK1 1).1 hF hχ.1.continuous hχ.2.1
    (isCompact_closedBall _ _) ((convex_closedBall _ _).starConvex (zero_mem_startBall hσ)) hKF
    isClosed_empty (by simp [isPreconnected_empty]) (by simp)
  exact ⟨_, .trans ⟨δ', hδ', K, hK, hK0, rfl, fun t => ⟨(hK1 t).1, (hK1 t).2 ()⟩⟩
    (isSideHomotopic_twistFrame (hK1 1).1 hδ' ((hK1 1).2 ()) hr).symm, hr1⟩

/-- **Near the singular point one loosely presented framing is led to another one.** -/
theorem exists_isPinnedHomotopic_startSet [T2Space M] [CompactSpace M]
    (hF : IsLooselyPresented o F h α β χ) (hF' : IsLooselyPresented o F' h α β χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hα : ∀ i, Continuous (α i)) (hβ : ∀ j, Continuous (β j)) :
    ∃ G, IsPinnedHomotopic o h α β χ F' G ∧ ∀ p ∈ startSet χ, G p = F p := by
  obtain ⟨E, hE, hEF, -⟩ := exists_isPinnedHomotopic_inner hF hF' hh hα hβ
  obtain ⟨δ, hδ, hEf, hl, hu⟩ := (hE.isLooselyPresented hF').exists_isFraming_isSidePinned
  obtain ⟨-, -, hFf, -⟩ := hF.exists_isFraming_isSidePinned
  obtain ⟨r, hr, hr1, -⟩ := exists_twistFrame_eq hEf hFf hF.chart.1.continuous hF.chart.2.1
    isCompact_startBall starConvex_startBall hEF isClosed_empty (by simp [isPreconnected_empty])
    (by simp)
  exact ⟨_, hE.trans (isPinnedHomotopic_twistFrame hEf hδ hl hu hr), hr1⟩

/-- **Near the singular point a loosely presented framing is led to another one which is the same on
the surface**, and it is kept on the surface. -/
theorem exists_isPinnedHomotopic_of_eqOn [T2Space M] [CompactSpace M]
    (hF : IsLooselyPresented o F h α β χ) (hF' : IsLooselyPresented o F' h α β χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hα : ∀ i, Continuous (α i)) (hβ : ∀ j, Continuous (β j))
    (hFF' : ∀ p, h p = 0 → F' p = F p) :
    ∃ G, IsPinnedHomotopic o h α β χ F' G ∧ ∀ p, h p = 0 ∨ p ∈ startSet χ → G p = F p := by
  obtain ⟨E, hE, hEF, hE1⟩ := exists_isPinnedHomotopic_inner hF hF' hh hα hβ
  obtain ⟨δ, hδ, hEf, hl, hu⟩ := (hE.isLooselyPresented hF').exists_isFraming_isSidePinned
  obtain ⟨-, -, hFf, -⟩ := hF.exists_isFraming_isSidePinned
  have hK : IsPreconnected ((startBall 1 ∪ startBall (-1)) ∩ χ ⁻¹' {p | h p = 0}) := by
    have h1 : χ ⁻¹' {p | h p = 0} = {v | v 2 = 0} := by
      ext v
      rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← sign_eq_zero_iff, hF.chart.2.2.2,
        sign_eq_zero_iff]
    have h2 : Convex ℝ {v : VecThree | v 2 = 0} :=
      convex_hyperplane (EuclideanSpace.proj (𝕜 := ℝ) 2).isLinear 0
    rw [h1]
    exact ((starConvex_startBall.inter (h2.starConvex (by simp))).isPathConnected
      ⟨.inl (zero_mem_startBall (.inl rfl)), by simp⟩).isConnected.isPreconnected
  obtain ⟨r, hr, hr1, hr0⟩ := exists_twistFrame_eq hEf hFf hF.chart.1.continuous hF.chart.2.1
    isCompact_startBall starConvex_startBall hEF (S := {p | h p = 0})
    (isClosed_eq hh.continuous continuous_const) hK fun p hp => hE1 p (hFF' p hp)
  refine ⟨_, hE.trans (isPinnedHomotopic_twistFrame hEf hδ hl hu hr), fun p hp => ?_⟩
  rcases hp with hp | hp
  · have h1 : twistFrame E r p = E p := LinearEquiv.ext fun v => congrArg (E p) (by
      rw [hr0 p hp, planeTurn_zero]
      rfl)
    exact h1.trans (hE1 p (hFF' p hp))
  · exact hr1 p hp

end FurtherProofs.KuperbergFramed
