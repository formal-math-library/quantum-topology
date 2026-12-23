import Canon.Lemmas.HigherFusion.Ribbon.Framings.BentMatrices
import Canon.Lemmas.HigherFusion.Ribbon.Framings.FrameValues

/-!
# Bending a framing to a solid one

A framing of the spaces of frames of a constructible bundle is continuous along the walls, but in
their normal direction it may have no limit.  A solid framing has one.  Every framing is bent to a
solid one: near the walls it is pushed, in the direction in which it leaves the tangent planes of
the walls, to a map of rank two.

## Main definitions

* `HigherFusion.WalledBundle.IsBend φ κ h`: the maps `κ` of rank two bend the framing `φ`.
* `HigherFusion.WalledBundle.IsBent φ κ h F`: the solid framing to which they bend it.

## Main results

* `HigherFusion.WalledBundle.IsBend.exists_isBent`: every framing is bent to a solid framing.
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q : ParameterSpace} {n m : ℕ}

/-- Matrices converge if their products with vectors do. -/
theorem tendsto_matrix_of_mulVec {Y : Type*} {l : Filter Y} {a b : ℕ}
    {M : Y → Matrix (Fin a) (Fin b) ℝ} {M₀ : Matrix (Fin a) (Fin b) ℝ}
    (h : ∀ u, Tendsto (fun y => M y *ᵥ u) l (𝓝 (M₀ *ᵥ u))) : Tendsto M l (𝓝 M₀) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => by
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      tendsto_pi_nhds.1 (h (Pi.single k 1)) i

/-- Products of matrices depend continuously on them as frames. -/
theorem tendsto_columns_mul {Y X : Type*} [TopologicalSpace X] {l : Filter Y} {a b c : ℕ}
    {f : Y → X} {K : Y → Matrix (Fin a) (Fin b) ℝ} {x₀ : X} {K₀ : Matrix (Fin a) (Fin b) ℝ}
    (hK : Tendsto (fun y => (f y, K y)) l (𝓝 (x₀, K₀))) {U₀ : Matrix (Fin b) (Fin c) ℝ} :
    Tendsto (fun z : Y × Matrix (Fin b) (Fin c) ℝ => (f z.1, columns (K z.1 * z.2))) (l ×ˢ 𝓝 U₀)
      (𝓝 (x₀, columns (K₀ * U₀))) := by
  have hm : Continuous fun z : (X × Matrix (Fin a) (Fin b) ℝ) × Matrix (Fin b) (Fin c) ℝ =>
      (z.1.1, columns (z.1.2 * z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_columns.comp
      ((continuous_snd.comp continuous_fst).matrix_mul continuous_snd))
  exact (hm.tendsto ((x₀, K₀), U₀)).comp ((hK.comp tendsto_fst).prodMk_nhds tendsto_snd)

/-- A family of matrices gives a continuous map of the tangent vectors if it is continuous on
local frames. -/
theorem WalledFamily.IsManifold.isTangentMap {W : WalledFamily Q} {B : Set Q.Point}
    (hW : W.IsManifold B) {M : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ}
    (hM : ∀ (w₀ : W.space) (d : ℕ), d = 2 ∨ d = 3 →
      ∀ K : Q.Points W.dim → Matrix (Fin W.dim) (Fin d) ℝ, ContinuousAt K w₀ →
        (∀ᶠ z : W.space in 𝓝 w₀, W.IsBasis z (K z)) →
          ContinuousAt (fun w : W.space => M w * K w) w₀) :
    W.IsTangentMap (W.tangents.indicator fun x => M x.1 *ᵥ x.2) where
  eq_zero _ hx := indicator_of_notMem hx _
  exists_matrix w := ⟨M w, fun _ hv => indicator_of_mem hv _⟩
  continuousOn := by
    rintro ⟨w₀, v₀⟩ hv₀
    obtain ⟨d, hd, K, hK, hKT⟩ := hW.exists_tangentMatrix hv₀.1
    have h0 : ContinuousWithinAt (fun w => M w * K w) W.space w₀ :=
      (continuousWithinAt_iff_continuousAt_domRestrict _ hv₀.1).2 (hM ⟨w₀, hv₀.1⟩ d hd K hK
        (by rwa [nhdsWithin_eq_map_subtype_coe hv₀.1, eventually_map] at hKT))
    have h1 := continuousWithinAt_coordinates h0 hK.continuousWithinAt
      (hKT.self_of_nhdsWithin hv₀.1).1
    have hf : Tendsto Prod.fst (𝓝[W.tangents] (w₀, v₀)) (𝓝[W.space] w₀) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ hx => hx.1⟩
    have hv : Continuous fun z : Matrix (Fin 3) (Fin W.dim) ℝ × (Fin W.dim → ℝ) => z.1 *ᵥ z.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    have h2 := (hv.tendsto _).comp ((h1.tendsto.comp hf).prodMk_nhds
      (continuous_snd.continuousWithinAt (s := W.tangents) (x := (w₀, v₀))).tendsto)
    refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem h2 ?_ hv₀
    filter_upwards [hf.eventually hKT, eventually_mem_nhdsWithin] with x hx hx'
    obtain ⟨u, hu⟩ := hx.2.ge hx'.2
    have e := (Matrix.mulVec_mulVec u (M x.1) (K x.1)).trans (coordinates_mul hx.1 u).symm
    rw [show K x.1 *ᵥ u = x.2 from hu] at e
    exact (indicator_of_mem hx' _).trans e

namespace WalledBundle

variable {B : WalledBundle P n} {i j : Fin (n + 1)}

/-- The maps `κ` of the tangent spaces to planes in `ℝ³` and the heights `h` bend the framing `φ`:
the maps are compatible with the link maps, over the walls they are the framing, and the heights
vanish exactly there. -/
structure IsBend (φ : B.frames.Framing 3)
    (κ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) →
      Fin 3 → ℝ) (h : B.TotalSpace → ℝ) : Prop where
  isTangentMap : ∀ j, (B.unzip j).IsTangentMap (κ j)
  link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ (B.unzip j).tangents, x.1.2.2 ∈ face i j →
    ∀ L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ),
      HasFDerivWithinAt (fun y => B.link i j h (y, x.1.2)) L {y | (y, x.1.2) ∈ (B.unzip j).space}
        x.1.1 → κ j x = κ i ((B.link i j h x.1, x.1.2.1, lower h x.1.2.2), L x.2)
  exists_normal : ∀ j, ∀ w ∈ (B.unzip j).space, ∃ q : Fin 3 → ℝ, q ≠ 0 ∧
    ∀ v, (w, v) ∈ (B.unzip j).tangents → q ⬝ᵥ κ j (w, v) = 0
  wall : ∀ {m : ℕ} (y : B.TangentFrame m), y.frame.1.1 ∈ (B.unzip y.stratum).wall → ∀ u,
    (φ.map m y).1 u = WithLp.toLp 2 (κ y.stratum (y.frame.1.1, y.frame.1.2 u))
  continuous : Continuous h
  nonneg : ∀ z, 0 ≤ h z
  eq_zero_iff : ∀ z, h z = 0 ↔ z ∈ B.walls

/-- The matrices `M` bend the framing with the matrices `V`: over the walls they are the maps
`κ`. -/
structure IsBentMatrix (V M : (P.prod (cube j)).Points (B.unzip j).dim →
    Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ)
    (κ : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ)
    (h : B.TotalSpace → ℝ) : Prop where
  wall : ∀ w : (B.unzip j).space, toTotal w ∈ B.walls → ∀ v, (w.1, v) ∈ (B.unzip j).tangents →
    M w *ᵥ v = κ (w, v)
  off : ∀ w : (B.unzip j).space, toTotal w ∉ B.walls → ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ v, (w.1, v) ∈ (B.unzip j).tangents → κ (w, v) = D *ᵥ (V w *ᵥ v)) →
      ∀ v, (w.1, v) ∈ (B.unzip j).tangents →
        M w *ᵥ v = V w *ᵥ v - bending D (h (toTotal w)) *ᵥ (V w *ᵥ v - κ (w, v))

variable {φ : B.frames.Framing 3} {V : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}
  {κ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) →
    Fin 3 → ℝ} {h : B.TotalSpace → ℝ}

/-- Over a point of the walls there is a frame of the wall, on which the framing is the map to the
plane. -/
theorem IsBend.exists_frame (H : IsBend φ κ h) {w : (B.unzip j).space} (hw : toTotal w ∈ B.walls) :
    ∃ x : (B.unzip j).TangentFrame 2, x.1.1 = w ∧ ∃ y, B.IsImage x y ∧
      ∀ u, (φ.map 2 y).1 u = WithLp.toLp 2 (κ j (w, x.1.2 u)) := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip w
  rw [toTotal_eq h hg] at hw
  have hm := linkPoint_mem h.1 w.2 h.2
  have hp : B.linkPoint i j w = (B.toUnzip i j ⟨w, h⟩).1 := linkPoint_of_le h.1 _
  have hw' : B.linkPoint i j w ∈ (B.unzip i).wall := hp ▸ hw
  obtain ⟨L, hL, hLt⟩ := (B.isLinkMap i j h.1).submersion w w.2 h.2
  obtain ⟨K, hK, hKt⟩ := (B.isManifold i).exists_plane_subset hm
  obtain ⟨m, x, hx, hT⟩ := (B.isManifold j).exists_tangentFrame w.2
  have key (v : Fin 3 → ℝ) (hv : v 2 = 0) : ∃ a, L (x.1.2 a) = K v := by
    rw [linkPoint_of_le h.1] at hKt
    obtain ⟨u, hu, hu'⟩ := hLt (hKt v hv)
    obtain ⟨a, rfl⟩ := hT u hu
    exact ⟨a, hu'⟩
  obtain ⟨a₀, h₀⟩ := key (Pi.single 0 1) rfl
  obtain ⟨a₁, h₁⟩ := key (Pi.single 1 1) rfl
  let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.proj 0).smulRight a₀ + (EuclideanSpace.proj 1).smulRight a₁
  have hf (a : EuclideanSpace ℝ (Fin 2)) : L (x.1.2 (f a)) = K ![a 0, a 1, 0] := by
    have e : f a = a 0 • a₀ + a 1 • a₁ := rfl
    rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h₀, h₁, ← map_smul, ← map_smul,
      ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  have hi : Function.Injective fun a => L (x.1.2 (f a)) := fun a a' e => by
    simp only [hf] at e
    have e := hK e
    ext k
    fin_cases k
    exacts [congrFun e 0, congrFun e 1]
  let x' : (B.unzip j).TangentFrame 2 := ⟨(w, x.1.2.comp f), w.2, fun a a' e => hi (congrArg L e),
    fun a => (congrArg (x.1.2 (f a) ∈ (B.unzip j).tangent ·) hx).mp (x.2.2.2 _)⟩
  have hT' (a : EuclideanSpace ℝ (Fin 2)) :
      L (x.1.2 (f a)) ∈ (B.unzip i).tangent (B.linkPoint i j w) := by
    rw [hf]
    exact hKt _ rfl
  have hg' : (B.linkPoint i j w).2 ∈ overStratum P i := by
    rw [hp]
    exact hg
  let y : B.TangentFrame 2 := ⟨i, ⟨(B.linkPoint i j w, L.comp (x.1.2.comp f)), hm, hi, hT'⟩, hg'⟩
  refine ⟨x', rfl, y, ⟨h.1, h.2, linkPoint_of_le h.1 _, L, hL, rfl⟩, fun u => ?_⟩
  have e := H.link i j h.1 (w, x'.1.2 u) (x'.mem_tangents u) h.2 L hL
  rw [← linkPoint_of_le h.1] at e
  exact (H.wall y hw' u).trans (congrArg (WithLp.toLp 2) e.symm)

/-- Off the walls a framing is continuous on local frames. -/
theorem IsFramingMatrix.tendsto_mul (hV : IsFramingMatrix φ V) {w₀ : (B.unzip j).space}
    (hw₀ : toTotal w₀ ∉ B.walls)
    {K : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ}
    (hK : Tendsto (fun w : (B.unzip j).space => K w) (𝓝 w₀) (𝓝 (K w₀)))
    (hKT : ∀ᶠ z : (B.unzip j).space in 𝓝 w₀, (B.unzip j).IsBasis z (K z)) :
    Tendsto (fun w : (B.unzip j).space => V j w * K w) (𝓝 w₀) (𝓝 (V j w₀ * K w₀)) := by
  have himage (z : (B.unzip j).space) (hz : toTotal z ∉ B.walls)
      (hK : (B.unzip j).IsBasis z (K z)) :=
    exists_isImage (z.1, columns (K z)) z.2
      (hK.1.comp (EuclideanSpace.equiv (Fin 3) ℝ).injective) (fun u => hK.2.le ⟨u, rfl⟩) hz
  obtain ⟨x₀, hx₀, hy⟩ := himage w₀ hw₀ hKT.self_of_nhds
  refine tendsto_matrix_of_mulVec fun u => ?_
  have h1 := hV.tendsto hy (f := fun z : (B.unzip j).space => (z.1, columns (K z))) (l := 𝓝 w₀)
    (hx₀ ▸ continuous_subtype_val.continuousAt.prodMk_nhds
      ((continuous_columns.tendsto _).comp hK)) (by
        filter_upwards [hKT, (B.isClosed_walls.preimage continuous_toTotal).isOpen_compl.mem_nhds
          hw₀] with z hz hz'
        exact himage z hz' hz) (WithLp.toLp 2 u)
  simp only [hx₀] at h1
  simpa only [← Matrix.mulVec_mulVec, columns_toLp] using h1

section

variable {M A : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}
  (hA : ∀ w v, (w, v) ∈ (B.unzip j).tangents → κ j (w, v) = A w *ᵥ v)
include hA

/-- Over the walls the bent matrices are the maps of rank two. -/
theorem IsBentMatrix.mul_eq_of_mem (hM : IsBentMatrix (V j) M (κ j) h) {w : (B.unzip j).space}
    (hw : toTotal w ∈ B.walls) {d : ℕ} {K : Matrix (Fin (B.unzip j).dim) (Fin d) ℝ}
    (hK : (B.unzip j).IsBasis w K) : M w * K = A w * K :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by
    have hu : (w.1, K *ᵥ u) ∈ (B.unzip j).tangents := ⟨w.2, hK.2.le ⟨u, rfl⟩⟩
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA _ _ hu] using hM.wall w hw _ hu)

/-- Off the walls the bent matrices are given by a formula. -/
theorem IsBentMatrix.mul_eq (hV : IsFramingMatrix φ V) (hM : IsBentMatrix (V j) M (κ j) h)
    {w : (B.unzip j).space} (hw : toTotal w ∉ B.walls)
    {K : Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ} (hK : (B.unzip j).IsBasis w K) :
    M w * K = V j w * K -
      bending (A w * K * (V j w * K)⁻¹) (h (toTotal w)) * (V j w * K - A w * K) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  have hu : (w.1, K *ᵥ u) ∈ (B.unzip j).tangents := ⟨w.2, hK.2.le ⟨u, rfl⟩⟩
  have h1 := hM.off w hw (A w * K * (V j w * K)⁻¹) (fun v hv =>
    (hA _ _ hv).trans (hV.mulVec_eq hw hK (A w) hv)) _ hu
  rw [hA _ _ hu] at h1
  simpa only [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mul_sub, Matrix.mul_assoc] using h1

/-- The maps of rank two are singular. -/
theorem IsBend.det_eq_zero (H : IsBend φ κ h) {w : (B.unzip j).space}
    {K : Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ} (hK : (B.unzip j).IsBasis w K) :
    (A w * K).det = 0 := by
  obtain ⟨q, hq, hq'⟩ := H.exists_normal j w w.2
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨q, hq, dotProduct_eq_zero _ fun u => ?_⟩
  have hu : (w.1, K *ᵥ u) ∈ (B.unzip j).tangents := ⟨w.2, hK.2.le ⟨u, rfl⟩⟩
  rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← hA _ _ hu, hq' _ hu]

/-- Near a point of the walls the framing is almost the map of rank two on some plane. -/
theorem IsBend.exists_plane (H : IsBend φ κ h) (hV : IsFramingMatrix φ V) {w₀ : (B.unzip j).space}
    (hw₀ : toTotal w₀ ∈ B.walls)
    {K : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ}
    (hK : Tendsto (fun w : (B.unzip j).space => K w) (𝓝 w₀) (𝓝 (K w₀)))
    (hKT : ∀ᶠ z : (B.unzip j).space in 𝓝 w₀, (B.unzip j).IsBasis z (K z)) :
    ∃ U₀ : Matrix (Fin 3) (Fin 2) ℝ, Function.Injective ((A w₀ * K w₀ * U₀) *ᵥ ·) ∧
      Tendsto (fun z : (B.unzip j).space × Matrix (Fin 3) (Fin 2) ℝ => V j z.1 * K z.1 * z.2)
        (𝓝[(toTotal ⁻¹' B.walls)ᶜ] w₀ ×ˢ 𝓝 U₀) (𝓝 (A w₀ * K w₀ * U₀)) := by
  have h₀ := hKT.self_of_nhds
  obtain ⟨x₀, hx₀, y, hy, hφ⟩ := H.exists_frame hw₀
  have hx (u : EuclideanSpace ℝ (Fin 2)) : (w₀.1, x₀.1.2 u) ∈ (B.unzip j).tangents := by
    have h2 := x₀.mem_tangents u
    rwa [hx₀] at h2
  have hVx (u : EuclideanSpace ℝ (Fin 2)) : V j w₀ *ᵥ x₀.1.2 u = A w₀ *ᵥ x₀.1.2 u := by
    have h1 := hV 2 ⟨j, x₀, y, hy⟩ u
    rw [(isImage_image (B := B) ⟨j, x₀, y, hy⟩).unique hy, hφ] at h1
    simp only [hx₀] at h1
    rw [hA _ _ (hx u)] at h1
    exact (WithLp.toLp_injective 2 h1).symm
  have hVi : Function.Injective fun u => A w₀ *ᵥ x₀.1.2 u := fun u u' e => (φ.map 2 y).2 (by
    rw [hφ, hφ, hA _ _ (hx u), hA _ _ (hx u')]
    exact congrArg (WithLp.toLp 2) e)
  obtain ⟨G, hG⟩ := (K w₀).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h₀.1)
  let U₀ : Matrix (Fin 3) (Fin 2) ℝ := LinearMap.toMatrix' (G ∘ₗ x₀.1.2.toLinearMap ∘ₗ
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap)
  have hU₀ : columns (K w₀ * U₀) = x₀.1.2 := by
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨a, ha⟩ := h₀.2.ge (hx u).2
    have h2 : columns U₀ u = a := (LinearMap.toMatrix'_mulVec _ (WithLp.ofLp u)).trans
      ((congrArg G ha.symm).trans (LinearMap.congr_fun hG a))
    rw [columns_mul, h2]
    exact ha
  have hUi : Function.Injective (columns U₀) := fun u u' e => x₀.2.2.1 (by
    rw [← hU₀, columns_mul, columns_mul, e])
  refine ⟨U₀, fun u u' e => WithLp.toLp_injective 2 (hVi ?_),
    tendsto_matrix_of_mulVec fun u => ?_⟩
  · simp only [← hU₀, columns_toLp]
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using e
  have hKU : Tendsto (fun z : (B.unzip j).space × Matrix (Fin 3) (Fin 2) ℝ =>
      (z.1.1, columns (K z.1 * z.2))) (𝓝[(toTotal ⁻¹' B.walls)ᶜ] w₀ ×ˢ 𝓝 U₀) (𝓝 x₀.1) := by
    have h1 := ((continuous_subtype_val.tendsto w₀).prodMk_nhds hK)
    rw [← Prod.mk.eta (p := x₀.1), hx₀, ← hU₀]
    exact tendsto_columns_mul (h1.mono_left nhdsWithin_le_nhds)
  have h1 := hV.tendsto ⟨y, hy⟩ hKU (by
    filter_upwards [((hKT.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin).prod_mk
      ((ContinuousLinearMap.isOpen_injective.preimage continuous_columns).mem_nhds hUi)] with z hz
    obtain ⟨⟨hz, hz'⟩, hzU⟩ := hz
    refine exists_isImage (z.1.1, columns (K z.1 * z.2)) z.1.2 (fun u u' e => hzU (hz.1 ?_))
      (fun u => hz.2.le ⟨columns z.2 u, (columns_mul _ _ _).symm⟩) hz'
    exact (columns_mul _ _ _).symm.trans (e.trans (columns_mul _ _ _))) (WithLp.toLp 2 u)
  rw [hx₀, hVx, ← hU₀] at h1
  simpa only [columns_toLp, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h1

/-- The bent matrices are continuous on local frames. -/
theorem IsBentMatrix.tendsto_mul (H : IsBend φ κ h) (hV : IsFramingMatrix φ V)
    (hM : IsBentMatrix (V j) M (κ j) h) {w₀ : (B.unzip j).space}
    {K : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ}
    (hK : Tendsto (fun w : (B.unzip j).space => K w) (𝓝 w₀) (𝓝 (K w₀)))
    (hKT : ∀ᶠ z : (B.unzip j).space in 𝓝 w₀, (B.unzip j).IsBasis z (K z))
    (hC : Tendsto (fun w : (B.unzip j).space => A w * K w) (𝓝 w₀) (𝓝 (A w₀ * K w₀))) :
    Tendsto (fun w : (B.unzip j).space => M w * K w) (𝓝 w₀) (𝓝 (M w₀ * K w₀)) := by
  have hh : Tendsto (fun w : (B.unzip j).space => h (toTotal w)) (𝓝 w₀) (𝓝 (h (toTotal w₀))) :=
    (H.continuous.comp continuous_toTotal).tendsto w₀
  have h₀ := hKT.self_of_nhds
  by_cases hw₀ : toTotal w₀ ∈ B.walls
  · obtain ⟨U₀, hi, hU⟩ := H.exists_plane hA hV hw₀ hK hKT
    have h1 : Tendsto (fun w : (B.unzip j).space => M w * K w) (𝓝[toTotal ⁻¹' B.walls] w₀)
        (𝓝 (A w₀ * K w₀)) := by
      refine (hC.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hKT.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with z hz hz'
      exact (hM.mul_eq_of_mem hA hz' hz).symm
    have h2 : Tendsto (fun w : (B.unzip j).space => M w * K w) (𝓝[(toTotal ⁻¹' B.walls)ᶜ] w₀)
        (𝓝 (A w₀ * K w₀)) := by
      have hKT' := (hKT.filter_mono (nhdsWithin_le_nhds (s := (toTotal ⁻¹' B.walls)ᶜ))).and
        eventually_mem_nhdsWithin
      refine Tendsto.congr' ?_ (tendsto_bending (h := fun w => h (toTotal w))
        (A := fun w : (B.unzip j).space => V j w * K w) (C := fun w => A w * K w) ?_ ?_
          (hC.mono_left nhdsWithin_le_nhds) hU hi (.of_forall fun _ => H.nonneg _) ?_)
      · exact hKT'.mono fun z hz => (hM.mul_eq hA hV hz.2 hz.1).symm
      · exact hKT'.mono fun z hz => hV.det_ne_zero hz.2 hz.1
      · exact hKT'.mono fun z hz => H.det_eq_zero hA hz.1
      · rw [← (H.eq_zero_iff _).2 hw₀]
        exact hh.mono_left nhdsWithin_le_nhds
    have h3 := h1.sup h2
    rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at h3
    rwa [hM.mul_eq_of_mem hA hw₀ h₀]
  · have hB := hV.tendsto_mul hw₀ hK hKT
    have hpos : 0 < h (toTotal w₀) := (H.nonneg _).lt_of_ne' fun e => hw₀ ((H.eq_zero_iff _).1 e)
    have h2 := tendsto_bending_of_pos hB hC (hV.det_ne_zero hw₀ h₀) hh hpos
    refine Tendsto.congr' ?_ ((hM.mul_eq hA hV hw₀ h₀).symm ▸ h2)
    filter_upwards [hKT, (B.isClosed_walls.preimage continuous_toTotal).isOpen_compl.mem_nhds hw₀]
      with z hz hz'
    exact (hM.mul_eq hA hV hz' hz).symm

end

/-- The framing is bent by matrices. -/
theorem IsBend.exists_isBentMatrix (H : IsBend φ κ h) (hV : IsFramingMatrix φ V) (j : Fin (n + 1)) :
    ∃ M, IsBentMatrix (V j) M (κ j) h := by
  choose A hA using (H.isTangentMap j).exists_matrix
  have key (w : (P.prod (cube j)).Points (B.unzip j).dim) :
      ∃ M : Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ, ∀ hw : w ∈ (B.unzip j).space,
        (toTotal ⟨w, hw⟩ ∈ B.walls → ∀ v, (w, v) ∈ (B.unzip j).tangents → M *ᵥ v = κ j (w, v)) ∧
        (toTotal ⟨w, hw⟩ ∉ B.walls → ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
          (∀ v, (w, v) ∈ (B.unzip j).tangents → κ j (w, v) = D *ᵥ (V j w *ᵥ v)) →
            ∀ v, (w, v) ∈ (B.unzip j).tangents → M *ᵥ v =
              V j w *ᵥ v - bending D (h (toTotal ⟨w, hw⟩)) *ᵥ (V j w *ᵥ v - κ j (w, v))) := by
    by_cases hw : w ∈ (B.unzip j).space
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    by_cases hz : toTotal ⟨w, hw⟩ ∈ B.walls
    · exact ⟨A w, fun _ => ⟨fun _ v hv => (hA w v hv).symm, fun h => absurd hz h⟩⟩
    obtain ⟨K, hK⟩ := (B.isManifold j).exists_isBasis hw fun hw' =>
      hz (toTotal_mem_walls (x := ⟨w, hw⟩) hw')
    refine ⟨V j w - bending (A w * K * (V j w * K)⁻¹) (h (toTotal ⟨w, hw⟩)) * (V j w - A w),
      fun _ => ⟨fun h => absurd h hz, fun _ D hD v hv => ?_⟩⟩
    have e : D = A w * K * (V j w * K)⁻¹ := by
      have h1 : D * (V j w * K) = A w * K := Matrix.toLin'.injective (LinearMap.ext fun u => by
        have hu : (w, K *ᵥ u) ∈ (B.unzip j).tangents := ⟨hw, hK.2.le ⟨u, rfl⟩⟩
        have h2 := hD _ hu
        rw [hA _ _ hu] at h2
        simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h2.symm)
      rw [← h1, Matrix.mul_nonsing_inv_cancel_right _ _
        (hV.det_ne_zero (w := ⟨w, hw⟩) hz hK).isUnit]
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← hA _ _ hv, e]
  choose M hM using key
  exact ⟨M, fun w => (hM w w.2).1, fun w => (hM w w.2).2⟩

/-- The bent maps are continuous. -/
theorem IsBentMatrix.isTangentMap (H : IsBend φ κ h) (hV : IsFramingMatrix φ V)
    {M : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}
    (hM : IsBentMatrix (V j) M (κ j) h) :
    (B.unzip j).IsTangentMap ((B.unzip j).tangents.indicator fun x => M x.1 *ᵥ x.2) := by
  choose A hA using (H.isTangentMap j).exists_matrix
  refine (B.isManifold j).isTangentMap fun w₀ d hd K hK hKT => ?_
  have hK' : Tendsto (fun w : (B.unzip j).space => K w) (𝓝 w₀) (𝓝 (K w₀)) :=
    hK.tendsto.comp continuous_subtype_val.continuousAt
  have hC : Tendsto (fun w : (B.unzip j).space => A w * K w) (𝓝 w₀) (𝓝 (A w₀ * K w₀)) :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ w₀.2).1
      ((H.isTangentMap j).continuousWithinAt_mul w₀.2 hA hK (by
        rw [nhdsWithin_eq_map_subtype_coe w₀.2, eventually_map]
        exact hKT.mono fun z hz => hz.2))
  rcases hd with rfl | rfl
  · have hE : ∀ᶠ z : (B.unzip j).space in 𝓝 w₀, toTotal z ∈ B.walls := by
      filter_upwards [hKT] with z hz
      by_contra hz'
      obtain ⟨K', hK'⟩ := (B.isManifold j).exists_isBasis z.2 fun hw => hz' (toTotal_mem_walls hw)
      exact absurd (hz.card_eq hK') (by decide)
    rw [ContinuousAt, hM.mul_eq_of_mem hA hE.self_of_nhds hKT.self_of_nhds]
    refine hC.congr' ?_
    filter_upwards [hE, hKT] with z hz hz'
    exact (hM.mul_eq_of_mem hA hz hz').symm
  · exact hM.tendsto_mul hA H hV hK' hKT hC

/-- Off the walls the maps of rank two are multiples of the framing. -/
theorem IsBend.exists_mul (H : IsBend φ κ h) (hV : IsFramingMatrix φ V) {w : (B.unzip j).space}
    (hw : toTotal w ∉ B.walls) : ∃ D : Matrix (Fin 3) (Fin 3) ℝ, D.det = 0 ∧
      ∀ v, (w.1, v) ∈ (B.unzip j).tangents → κ j (w, v) = D *ᵥ (V j w *ᵥ v) := by
  choose A hA using (H.isTangentMap j).exists_matrix
  obtain ⟨K, hK⟩ := (B.isManifold j).exists_isBasis w.2 fun hw' => hw (toTotal_mem_walls hw')
  exact ⟨_, by rw [Matrix.det_mul, H.det_eq_zero hA hK, zero_mul], fun v hv =>
    (hA _ _ hv).trans (hV.mulVec_eq hw hK (A w) hv)⟩

/-- On the way from the framing to the bent matrices nothing tends to zero. -/
theorem IsBentMatrix.eq_zero (H : IsBend φ κ h) (hV : IsFramingMatrix φ V)
    {M : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}
    (hM : IsBentMatrix (V j) M (κ j) h) {w : (B.unzip j).space} (hw : toTotal w ∉ B.walls)
    {v : Fin (B.unzip j).dim → ℝ} (hv : (w.1, v) ∈ (B.unzip j).tangents) {t : ℝ} (ht : t ∈ Icc 0 1)
    (e : V j w *ᵥ v - t • (V j w *ᵥ v - M w *ᵥ v) = 0) : v = 0 := by
  obtain ⟨D, hd, hD⟩ := H.exists_mul hV hw
  rw [hM.off w hw _ hD v hv, sub_sub_cancel, hD v hv] at e
  have h1 := eq_zero_of_bending hd
    ((H.nonneg _).lt_of_ne' fun e => hw ((H.eq_zero_iff _).1 e)) ht e
  obtain ⟨K, hK⟩ := (B.isManifold j).exists_isBasis w.2 fun hw' => hw (toTotal_mem_walls hw')
  obtain ⟨u, rfl⟩ := hK.2.ge hv.2
  have h2 : (V j w * K) *ᵥ u = 0 := (Matrix.mulVec_mulVec u (V j w) K).symm.trans h1
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero (hV.det_ne_zero hw hK) h2
  exact (congrArg (K *ᵥ ·) h3).trans (Matrix.mulVec_zero K)

/-- A frame of the bundle is its own image. -/
theorem image_toUnzip (y : B.TangentFrame m) : image y.toUnzip = y :=
  (isImage_image y.toUnzip).unique (isImage_self y)

/-- A framing in terms of its matrices. -/
theorem IsFramingMatrix.apply (hV : IsFramingMatrix φ V) (y : B.TangentFrame m)
    (u : EuclideanSpace ℝ (Fin m)) :
    (φ.map m y).1 u = WithLp.toLp 2 (V y.stratum y.frame.1.1 *ᵥ y.frame.1.2 u) := by
  have h1 := hV m y.toUnzip u
  rwa [image_toUnzip] at h1

/-- The framing `φ` is bent to the solid framing `F`: on every frame that spans the tangent space of
the stratum it is given by the formula. -/
def IsBent (φ : B.frames.Framing 3)
    (κ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) →
      Fin 3 → ℝ) (h : B.TotalSpace → ℝ) (F : B.SolidFraming) : Prop :=
  ∀ {m : ℕ} (y : B.TangentFrame m), y.IsFull → ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ u, κ y.stratum (y.frame.1.1, y.frame.1.2 u) = D *ᵥ (φ.map m y).1 u) →
      ∀ u, F.map y.stratum (y.frame.1.1, y.frame.1.2 u) = (φ.map m y).1 u -
        bending D (h y.point) *ᵥ ((φ.map m y).1 u - κ y.stratum (y.frame.1.1, y.frame.1.2 u))

/-- **Every framing is bent to a solid framing.** -/
theorem IsBend.exists_isBent (H : IsBend φ κ h) : ∃ F, IsBent φ κ h F := by
  obtain ⟨V, hV⟩ := exists_isFramingMatrix φ
  choose M hM using H.exists_isBentMatrix hV
  refine ⟨⟨fun j => (B.unzip j).tangents.indicator fun x => M j x.1 *ᵥ x.2,
    fun j => (hM j).isTangentMap H hV, fun j w hw hP v hv v' hv' e => ?_,
      fun i j h x hx hi L hL => ?_⟩, fun y hy D hD u => ?_⟩
  · have hv₁ : (w, v) ∈ (B.unzip j).tangents := ⟨hw, WalledFamily.tangent_subset w hv⟩
    have hv₂ : (w, v') ∈ (B.unzip j).tangents := ⟨hw, WalledFamily.tangent_subset w hv'⟩
    simp only [indicator_of_mem hv₁, indicator_of_mem hv₂] at e
    have hz : toTotal ⟨w, hw⟩ = totalPoint ⟨w, hw⟩ hP := toTotal_eq_totalPoint (x := ⟨w, hw⟩) hP
    by_cases hw' : w ∈ (B.unzip j).wall
    · obtain ⟨m, x, rfl, hT⟩ := (B.isManifold j).exists_tangentFrame hw
      obtain ⟨u, rfl⟩ := hT v hv
      obtain ⟨u', rfl⟩ := hT v' hv'
      have hz' : toTotal ⟨x.1.1, hw⟩ ∈ B.walls := toTotal_mem_walls hw'
      rw [(hM j).wall ⟨_, hw⟩ hz' _ hv₁, (hM j).wall ⟨_, hw⟩ hz' _ hv₂] at e
      have h1 := H.wall ⟨j, x, hP⟩ hw'
      rw [(φ.map m ⟨j, x, hP⟩).2 ((h1 u).trans ((congrArg (WithLp.toLp 2) e).trans (h1 u').symm))]
    · have hz' : toTotal ⟨w, hw⟩ ∉ B.walls := hz ▸ hw'
      obtain ⟨K, hK⟩ := (B.isManifold j).exists_isBasis hw hw'
      have hv₃ : (w, v - v') ∈ (B.unzip j).tangents := by
        obtain ⟨u, rfl⟩ := hK.2.ge hv₁.2
        obtain ⟨u', rfl⟩ := hK.2.ge hv₂.2
        exact ⟨hw, hK.2.le ⟨u - u', Matrix.mulVec_sub K u u'⟩⟩
      refine sub_eq_zero.1 ((hM j).eq_zero H hV (w := ⟨w, hw⟩) hz' hv₃ (t := 1)
        ⟨zero_le_one, le_rfl⟩ ?_)
      rw [one_smul, sub_sub_cancel, Matrix.mulVec_sub, e, sub_self]
  · have hx' := B.link_mem_tangents h hx hi hL
    have hz := toTotal_linkPoint h ⟨x.1, hx.1⟩ hi
    have hL' : L x.2 = B.linkDeriv i j x.1 x.2 :=
      hL.unique_on (hasFDerivWithinAt_linkDeriv h hx.1 hi) hx.2
    have hκ (v) (hv : (x.1, v) ∈ (B.unzip j).tangents) :
        κ j (x.1, v) = κ i (B.linkPoint i j x.1, B.linkDeriv i j x.1 v) := by
      rw [linkPoint_of_le h]
      exact H.link i j h (x.1, v) hv hi _ (hasFDerivWithinAt_linkDeriv h hx.1 hi)
    simp only [indicator_of_mem hx, indicator_of_mem hx']
    rw [hL'] at hx' ⊢
    rw [← linkPoint_of_le h] at hx' ⊢
    by_cases hw : toTotal ⟨x.1, hx.1⟩ ∈ B.walls
    · rw [(hM j).wall ⟨_, hx.1⟩ hw _ hx, hκ _ hx]
      exact ((hM i).wall ⟨_, hx'.1⟩ (hz ▸ hw) _ hx').symm
    · have hw' : toTotal ⟨B.linkPoint i j x.1, hx'.1⟩ ∉ B.walls := hz ▸ hw
      obtain ⟨D, -, hD⟩ := H.exists_mul hV hw'
      have hl (v) (hv : (x.1, v) ∈ (B.unzip j).tangents) := hV.link h hw hi hv.2
      have hD' (v) (hv : (x.1, v) ∈ (B.unzip j).tangents) :
          κ j (x.1, v) = D *ᵥ (V j x.1 *ᵥ v) := by
        rw [hκ _ hv, hl _ hv]
        exact hD _ ⟨hx'.1, linkDeriv_mem h hx.1 hi hv.2⟩
      rw [(hM j).off ⟨_, hx.1⟩ hw D hD' _ hx, hκ _ hx, hl _ hx, ← hz]
      exact ((hM i).off ⟨_, hx'.1⟩ hw' D hD _ hx').symm
  · have hu := y.frame.mem_tangents u
    have hz : toTotal ⟨y.frame.1.1, y.frame.2.1⟩ = y.point :=
      toTotal_eq_totalPoint (x := ⟨y.frame.1.1, y.frame.2.1⟩) y.mem_overStratum
    refine (indicator_of_mem hu fun x => M y.stratum x.1 *ᵥ x.2).trans ?_
    by_cases hw : y.frame.1.1 ∈ (B.unzip y.stratum).wall
    · rw [H.wall y hw, sub_self, Matrix.mulVec_zero, sub_zero]
      exact (hM _).wall ⟨_, y.frame.2.1⟩ (toTotal_mem_walls hw) _ hu
    · have hw' : toTotal ⟨y.frame.1.1, y.frame.2.1⟩ ∉ B.walls := hz ▸ hw
      rw [hV.apply, ← hz]
      refine (hM _).off ⟨_, y.frame.2.1⟩ hw' D (fun v hv => ?_) _ hu
      obtain ⟨u, rfl⟩ := hy v (((B.isManifold _).tangent_of_notMem hv.1 hw).ge hv.2)
      rw [hD u, hV.apply]

end WalledBundle

end HigherFusion
