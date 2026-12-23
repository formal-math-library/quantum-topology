import Canon.Lemmas.HigherFusion.Ribbon.Framings.ExitPaths
import Canon.Lemmas.HigherFusion.Ribbon.Framings.UnzipDiagram

/-!
# The values of a framing on tangent vectors

A framing of the spaces of frames of a constructible bundle is given by a matrix at every point of
the unzips.  Off the walls of the total space the link maps are local diffeomorphisms, so there all
frames of the unzips have images, and the matrices are invertible on the tangent spaces.

## Main definitions

* `HigherFusion.WalledBundle.IsFramingMatrix φ V`: the matrices of a framing.

## Main results

* `HigherFusion.WalledBundle.exists_isFramingMatrix`
* `HigherFusion.WalledBundle.IsFramingMatrix.det_ne_zero`
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q : ParameterSpace} {n m k : ℕ}

/-- A matrix as a frame. -/
def columns {d m : ℕ} (K : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin d → ℝ) :=
  K.mulVecLin.toContinuousLinearMap ∘L (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap

theorem columns_toLp {d m : ℕ} (K : Matrix (Fin d) (Fin m) ℝ) (u : Fin m → ℝ) :
    columns K (WithLp.toLp 2 u) = K *ᵥ u :=
  rfl

theorem columns_mul {d m l : ℕ} (K : Matrix (Fin d) (Fin m) ℝ) (U : Matrix (Fin m) (Fin l) ℝ)
    (u : EuclideanSpace ℝ (Fin l)) : columns (K * U) u = K *ᵥ columns U u :=
  (Matrix.mulVec_mulVec (WithLp.ofLp u) K U).symm

theorem continuous_columns {d m : ℕ} : Continuous (columns (d := d) (m := m)) :=
  continuous_clm_apply.2 fun _ => continuous_id.matrix_mulVec continuous_const

/-- The columns of the matrix `K` are a basis of the tangent space of the manifold at `w`. -/
def WalledFamily.IsBasis (W : WalledFamily Q) (w : Q.Points W.dim) {d : ℕ}
    (K : Matrix (Fin W.dim) (Fin d) ℝ) : Prop :=
  Function.Injective (K *ᵥ ·) ∧ range (K *ᵥ ·) = tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1

/-- All bases of a tangent space have the same number of elements. -/
theorem WalledFamily.IsBasis.card_eq {W : WalledFamily Q} {w : Q.Points W.dim} {d d' : ℕ}
    {K : Matrix (Fin W.dim) (Fin d) ℝ} {K' : Matrix (Fin W.dim) (Fin d') ℝ} (hK : W.IsBasis w K)
    (hK' : W.IsBasis w K') : d = d' := by
  have h1 : LinearMap.range K.mulVecLin = LinearMap.range K'.mulVecLin :=
    SetLike.coe_injective (hK.2.trans hK'.2.symm)
  have h2 := LinearMap.finrank_range_of_inj (f := K.mulVecLin) hK.1
  rwa [h1, LinearMap.finrank_range_of_inj (f := K'.mulVecLin) hK'.1, Module.finrank_fin_fun,
    Module.finrank_fin_fun, eq_comm] at h2

/-- Off the walls the tangent spaces have dimension three. -/
theorem WalledFamily.IsManifold.exists_isBasis {W : WalledFamily Q} {B : Set Q.Point}
    (hW : W.IsManifold B) {w : Q.Points W.dim} (hw : w ∈ W.space) (hw' : w ∉ W.wall) :
    ∃ K : Matrix (Fin W.dim) (Fin 3) ℝ, W.IsBasis w K := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  have hm : m.1 ≠ {0} := fun hm => hw' <| h.mem_wall.self_of_nhds.2 ⟨hw, by
    have h0 := hm.le (h.mem_space.self_of_nhds.1 hw).2.1
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hm.le (mem_univ 1)) one_ne_zero
    all_goals exact h0⟩
  obtain ⟨hi, ht⟩ := h.tangent_eq.self_of_nhdsWithin hw
  let K : (Fin 3 → ℝ) →ₗ[ℝ] (Fin W.dim → ℝ) :=
    ((fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).comp (.inl ℝ _ _)).toLinearMap
  have hK : (LinearMap.toMatrix' K *ᵥ ·) = K := funext fun v => LinearMap.toMatrix'_mulVec _ v
  refine ⟨LinearMap.toMatrix' K, hK ▸ hi, hK ▸ ?_⟩
  refine Eq.trans ?_ ht.symm
  have e : {v : Fin 3 → ℝ | m.1 = {0} → v 2 = 0} = univ :=
    eq_univ_of_forall fun v h => absurd h hm
  rw [e, image_univ]
  rfl

namespace WalledBundle

variable {B : WalledBundle P n} {i j : Fin (n + 1)}

/-- Where a link map does not lead to the walls its derivative is injective. -/
theorem injOn_linkDeriv (h : i ≤ j) {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hi : w.2.2 ∈ face i j)
    (hz : B.linkPoint i j w ∉ (B.unzip i).wall) :
    InjOn (B.linkDeriv i j w) (tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1) := by
  have hm := linkPoint_mem h hw hi
  obtain ⟨K, hK, hKT⟩ := (B.isManifold i).exists_isBasis hm hz
  obtain ⟨d, hd, K', hKT'⟩ : ∃ d, (d = 2 ∨ d = 3) ∧ ∃ K' : Matrix (Fin (B.unzip j).dim) (Fin d) ℝ,
      range (K' *ᵥ ·) = tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1 :=
    have ⟨d, hd, K', _, hK'⟩ := (B.isManifold j).exists_tangentMatrix hw
    ⟨d, hd, K' w, (hK'.self_of_nhdsWithin hw).2⟩
  obtain ⟨G, hG⟩ := K.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hK)
  have hG (v : Fin 3 → ℝ) : G (K *ᵥ v) = v := LinearMap.congr_fun hG v
  obtain ⟨L, hL, hLs⟩ := (B.isLinkMap i j h).submersion w hw hi
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := G ∘ₗ (B.linkDeriv i j w).toLinearMap ∘ₗ K'.mulVecLin
  have hf : Function.Surjective f := fun v => by
    have hv : K *ᵥ v ∈ (B.unzip i).tangent (B.linkPoint i j w) :=
      ((B.isManifold i).tangent_of_notMem hm hz).ge (hKT.le ⟨v, rfl⟩)
    rw [linkPoint_of_le h] at hv
    obtain ⟨v', hv', e⟩ := hLs hv
    have hv'' := WalledFamily.tangent_subset w hv'
    obtain ⟨u, rfl⟩ := hKT'.ge hv''
    refine ⟨u, (congrArg G ?_).trans (hG v)⟩
    exact ((hasFDerivWithinAt_linkDeriv h hw hi).unique_on hL hv'').trans e
  have hd3 : d = 3 := by
    have h1 := LinearMap.finrank_le_finrank_of_surjective hf
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    omega
  subst hd3
  have hf := LinearMap.injective_iff_surjective.2 hf
  rintro v hv v' hv' e
  obtain ⟨u, rfl⟩ := hKT'.ge hv
  obtain ⟨u', rfl⟩ := hKT'.ge hv'
  exact congrArg (K' *ᵥ ·) (hf (congrArg G e))

/-- Frames of an unzip over points off the walls of the total space are injective on the tangent
space of the manifold and have images. -/
theorem exists_isImage (x : (P.prod (cube j)).Points (B.unzip j).dim ×
    (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin (B.unzip j).dim → ℝ))) (hx : x.1 ∈ (B.unzip j).space)
    (hi : Function.Injective x.2)
    (hT : ∀ u, x.2 u ∈ tangentConeAt ℝ {y | (y, x.1.2) ∈ (B.unzip j).space} x.1.1)
    (hz : toTotal ⟨x.1, hx⟩ ∉ B.walls) :
    ∃ x' : (B.unzip j).TangentFrame m, x'.1 = x ∧ ∃ y, B.IsImage x' y := by
  have hw : x.1 ∉ (B.unzip j).wall := fun hw => hz (toTotal_mem_walls hw)
  refine ⟨⟨x, hx, hi, fun u => ((B.isManifold j).tangent_of_notMem hx hw).ge (hT u)⟩, rfl, ?_⟩
  obtain ⟨i, h, hg⟩ := exists_toUnzip ⟨x.1, hx⟩
  rw [toTotal_eq h hg] at hz
  have hz' : B.linkPoint i j x.1 ∉ (B.unzip i).wall := by
    rw [linkPoint_of_le h.1]
    exact hz
  have hm := linkPoint_mem h.1 hx h.2
  refine ⟨⟨i, ⟨(B.linkPoint i j x.1, (B.linkDeriv i j x.1).comp x.2), hm,
    fun u u' e => hi (injOn_linkDeriv h.1 hx h.2 hz' (hT u) (hT u') e), fun u =>
      ((B.isManifold i).tangent_of_notMem hm hz').ge (linkDeriv_mem h.1 hx h.2 (hT u))⟩, ?_⟩,
        h.1, h.2, linkPoint_of_le h.1 _, _, hasFDerivWithinAt_linkDeriv h.1 hx h.2, rfl⟩
  exact (congrArg (fun z : (P.prod (cube i)).Points (B.unzip i).dim => z.2 ∈ overStratum P i)
    (linkPoint_of_le h.1 x.1)).mpr hg

/-- A framing is given by a matrix at a point of an unzip. -/
theorem exists_framingMatrix_at (φ : B.frames.Framing k)
    (w : (P.prod (cube j)).Points (B.unzip j).dim) :
    ∃ V : Matrix (Fin k) (Fin (B.unzip j).dim) ℝ, ∀ (m : ℕ) (x : (B.unzip j).TangentFrame m)
      (hx : ∃ y, B.IsImage x y) (u : EuclideanSpace ℝ (Fin m)), x.1.1 = w →
        (φ.map m (image ⟨j, x, hx⟩)).1 u = WithLp.toLp 2 (V *ᵥ x.1.2 u) := by
  by_cases hw : w ∈ (B.unzip j).space
  swap
  · exact ⟨0, fun m x hx u e => absurd (e ▸ x.2.1) hw⟩
  obtain ⟨i, h, hg⟩ := exists_toUnzip ⟨w, hw⟩
  have hm := linkPoint_mem h.1 hw h.2
  obtain ⟨m₀, x₀, hx₀, hT⟩ := (B.isManifold i).exists_tangentFrame hm
  have hg' : x₀.1.1.2 ∈ overStratum P i := by
    rw [hx₀, linkPoint_of_le h.1]
    exact hg
  obtain ⟨G, hG⟩ := x₀.1.2.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 x₀.2.2.1)
  let y₀ : B.TangentFrame m₀ := ⟨i, x₀, hg'⟩
  let f : (Fin (B.unzip j).dim → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    (EuclideanSpace.equiv (Fin k) ℝ).toLinearMap ∘ₗ (φ.map m₀ y₀).1.toLinearMap ∘ₗ G ∘ₗ
      (B.linkDeriv i j w).toLinearMap
  refine ⟨LinearMap.toMatrix' f, fun m x hx u e => ?_⟩
  subst e
  rw [LinearMap.toMatrix'_mulVec]
  have hy := isImage_image (B := B) ⟨j, x, hx⟩
  generalize image (B := B) ⟨j, x, hx⟩ = y at hy ⊢
  obtain ⟨i', ⟨⟨z, A⟩, hy'⟩, hy''⟩ := y
  obtain ⟨h', hf, hp, L, hL, hA⟩ := hy
  dsimp only at hp hL hA
  have hz : z.2 ∈ overStratum P i' := hy''
  rw [hp] at hz
  obtain rfl : i' = i := eq_of_toUnzip_mem ⟨h', hf⟩ h hz hg
  have hz' : z = x₀.1.1 := by rw [hx₀, linkPoint_of_le h.1, hp]
  have hxA (v : EuclideanSpace ℝ (Fin m)) :
      x₀.1.2 (G (B.linkDeriv i' j x.1.1 (x.1.2 v))) = A v := by
    have h1 : B.linkDeriv i' j x.1.1 (x.1.2 v) = A v := by
      rw [hA]
      exact (hasFDerivWithinAt_linkDeriv h.1 x.2.1 h.2).unique_on hL (x.mem_tangents v).2
    obtain ⟨u', hu'⟩ := hT (A v) (hx₀ ▸ hz' ▸ hy'.2.2 v)
    rw [h1, ← hu']
    exact congrArg x₀.1.2 (LinearMap.congr_fun hG u')
  let g : VectInj.Framed.Inj m m₀ := ⟨LinearMap.toContinuousLinearMap
    (G ∘ₗ (B.linkDeriv i' j x.1.1).toLinearMap ∘ₗ x.1.2.toLinearMap), fun v v' e =>
      hy'.2.1 ((hxA v).symm.trans ((congrArg x₀.1.2 e).trans (hxA v')))⟩
  have e : (⟨i', ⟨(z, A), hy'⟩, hy''⟩ : B.TangentFrame m) = y₀.restrict g :=
    TangentFrame.ext rfl (heq_of_eq (Subtype.ext (Prod.ext hz'
      (ContinuousLinearMap.ext fun v => (hxA v).symm))))
  rw [e]
  exact congrArg (fun F => F.1 u) (φ.map_restrict g y₀)

/-- The matrices `V` at the points of the unzips give the framing `φ`. -/
def IsFramingMatrix (φ : B.frames.Framing k) (V : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin k) (Fin (B.unzip j).dim) ℝ) : Prop :=
  ∀ (m : ℕ) (x : B.UnzipFrame m) (u : EuclideanSpace ℝ (Fin m)),
    (φ.map m (image x)).1 u = WithLp.toLp 2 (V x.1 x.2.1.1.1 *ᵥ x.2.1.1.2 u)

/-- **The matrices of a framing** at the points of the unzips. -/
theorem exists_isFramingMatrix (φ : B.frames.Framing k) : ∃ V, IsFramingMatrix φ V := by
  choose V hV using fun j => exists_framingMatrix_at (j := j) φ
  exact ⟨V, fun m x u => hV x.1 _ m x.2.1 x.2.2 u rfl⟩

/-- The image of the image of a frame of an unzip in a lower unzip is its image. -/
theorem IsImage.of_linkPoint (h : i ≤ j) {x : (B.unzip j).TangentFrame m}
    (hi : x.1.1.2.2 ∈ face i j) {x' : (B.unzip i).TangentFrame m}
    (e : x'.1 = (B.linkPoint i j x.1.1, (B.linkDeriv i j x.1.1).comp x.1.2)) {y : B.TangentFrame m}
    (hy : B.IsImage x' y) : B.IsImage x y := by
  obtain ⟨⟨w', A'⟩, hx'⟩ := x'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  obtain ⟨h', hf, hp, L, hL, hA⟩ := hy
  dsimp only at hf hp hL hA
  have hf' : x.1.1.2.2 ∈ face y.stratum j := by
    refine ⟨hi.1, fun hij => ?_⟩
    rcases h'.lt_or_eq with hlt | e
    · rw [linkPoint_of_le h] at hf
      exact hf.2 hlt
    · simp only [e] at hij ⊢
      exact hi.2 hij
  refine ⟨h'.trans h, hf', ?_, _, hasFDerivWithinAt_comp_linkDeriv h' h x.2.1 hf' hi, ?_⟩
  · rw [hp, ← linkPoint_of_le h', linkPoint_linkPoint h' h x.2.1 hf' hi, linkPoint_of_le]
  · rw [hA]
    refine ContinuousLinearMap.ext fun u => ?_
    exact hL.unique_on (hasFDerivWithinAt_linkDeriv h' hx'.1 hf)
      (WalledFamily.tangent_subset _ (hx'.2.2 u))

/-- The link maps preserve the points of the total space. -/
theorem toTotal_linkPoint (h : i ≤ j) (w : (B.unzip j).space) (hi : w.1.2.2 ∈ face i j) :
    toTotal ⟨B.linkPoint i j w, linkPoint_mem h w.2 hi⟩ = toTotal w :=
  (congrArg toTotal (Subtype.ext (linkPoint_of_le h w.1))).trans
    (toTotal_toUnzip (i := i) (x := w) ⟨h, hi⟩)

namespace IsFramingMatrix

/-- The values of a framing on frames of an unzip converge if the frames do. -/
theorem tendsto {φ : B.frames.Framing k} {V : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin k) (Fin (B.unzip j).dim) ℝ}
    (hV : IsFramingMatrix φ V) {x₀ : (B.unzip j).TangentFrame m} (hx₀ : ∃ y, B.IsImage x₀ y)
    {Y : Type*} {l : Filter Y} {f : Y → (P.prod (cube j)).Points (B.unzip j).dim ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin (B.unzip j).dim → ℝ))} (hf : Tendsto f l (𝓝 x₀.1))
    (he : ∀ᶠ y in l, ∃ x : (B.unzip j).TangentFrame m, x.1 = f y ∧ ∃ z, B.IsImage x z)
    (u : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun y => V j (f y).1 *ᵥ (f y).2 u) l (𝓝 (V j x₀.1.1 *ᵥ x₀.1.2 u)) := by
  classical
  let F (y : Y) : {x : (B.unzip j).TangentFrame m // ∃ z, B.IsImage x z} :=
    if h : ∃ x : (B.unzip j).TangentFrame m, x.1 = f y ∧ ∃ z, B.IsImage x z then
      ⟨h.choose, h.choose_spec.2⟩ else ⟨x₀, hx₀⟩
  have hF : ∀ᶠ y in l, (F y).1.1 = f y := he.mono fun y h => by
    simp only [F, dif_pos h]
    exact h.choose_spec.1
  have hF' : Tendsto F l (𝓝 ⟨x₀, hx₀⟩) :=
    tendsto_subtype_rng.2 (tendsto_subtype_rng.2 (hf.congr' (hF.mono fun y h => h.symm)))
  have hc : Continuous fun x : {x : (B.unzip j).TangentFrame m // ∃ z, B.IsImage x z} =>
      WithLp.ofLp ((φ.map m (image ⟨j, x⟩)).1 u) :=
    (PiLp.continuous_ofLp 2 _).comp ((continuous_subtype_val.comp ((φ.map m).continuous.comp
      (isQuotientMap_image.continuous.comp continuous_sigmaMk))).clm_apply continuous_const)
  have h1 := (hc.tendsto ⟨x₀, hx₀⟩).comp hF'
  simp only [Function.comp_def, hV m] at h1
  exact h1.congr' (hF.mono fun y h => by rw [h])

variable {φ : B.frames.Framing 3} {V : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}

/-- Off the walls the matrices of a framing are invertible on the tangent spaces. -/
theorem det_ne_zero (hV : IsFramingMatrix φ V) {w : (B.unzip j).space} (hw : toTotal w ∉ B.walls)
    {K : Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ} (hK : (B.unzip j).IsBasis w K) :
    (V j w * K).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨x, hx, hx'⟩ := exists_isImage (w.1, columns K) w.2
    (hK.1.comp (EuclideanSpace.equiv (Fin 3) ℝ).injective) (fun u => hK.2.le ⟨u, rfl⟩) hw
  have h1 := hV 3 ⟨j, x, hx'⟩ (WithLp.toLp 2 u)
  simp only [hx, columns_toLp, Matrix.mulVec_mulVec, hu'] at h1
  exact hu (WithLp.toLp_injective 2 ((φ.map 3 (image ⟨j, x, hx'⟩)).2 (h1.trans (map_zero _).symm)))

/-- Off the walls the matrices of a framing are compatible with the derivatives of the link maps. -/
theorem link (hV : IsFramingMatrix φ V) (h : i ≤ j) {w : (B.unzip j).space}
    (hw : toTotal w ∉ B.walls) (hi : w.1.2.2 ∈ face i j) {v : Fin (B.unzip j).dim → ℝ}
    (hv : v ∈ tangentConeAt ℝ {y | (y, w.1.2) ∈ (B.unzip j).space} w.1.1) :
    V j w *ᵥ v = V i (B.linkPoint i j w) *ᵥ B.linkDeriv i j w v := by
  have hz' := hw
  rw [← toTotal_linkPoint h w hi] at hz'
  obtain ⟨K, hK, hKT⟩ := (B.isManifold j).exists_isBasis w.2 fun hw' => hw (toTotal_mem_walls hw')
  have hT (u) : columns K u ∈ tangentConeAt ℝ {y | (y, w.1.2) ∈ (B.unzip j).space} w.1.1 :=
    hKT.le ⟨_, rfl⟩
  have hK' : Function.Injective (columns K) := hK.comp (EuclideanSpace.equiv (Fin 3) ℝ).injective
  obtain ⟨x, hx, hxy⟩ := exists_isImage (w.1, columns K) w.2 hK' hT hw
  obtain ⟨x', hx', y, hy⟩ := exists_isImage
    (B.linkPoint i j w, (B.linkDeriv i j w).comp (columns K)) (linkPoint_mem h w.2 hi)
      (fun u u' e => hK' (injOn_linkDeriv h w.2 hi (fun hw' => hz' (toTotal_mem_walls hw')) (hT u)
        (hT u') e)) (fun u => linkDeriv_mem h w.2 hi (hT u)) hz'
  obtain ⟨u, rfl⟩ := hKT.ge hv
  have e : image ⟨j, x, hxy⟩ = image ⟨i, x', y, hy⟩ := by
    refine (isImage_image ⟨j, x, hxy⟩).unique (IsImage.of_linkPoint h ?_ ?_ (isImage_image
      ⟨i, x', y, hy⟩))
    · rw [hx]
      exact hi
    · rw [hx', hx]
  have h1 := hV 3 ⟨j, x, hxy⟩ (WithLp.toLp 2 u)
  have h2 := hV 3 ⟨i, x', y, hy⟩ (WithLp.toLp 2 u)
  simp only [hx] at h1
  simp only [hx'] at h2
  rw [e, h2] at h1
  exact (WithLp.toLp_injective 2 h1).symm

/-- Off the walls a linear map of the tangent space is a multiple of the framing. -/
theorem mulVec_eq (hV : IsFramingMatrix φ V) {w : (B.unzip j).space} (hw : toTotal w ∉ B.walls)
    {K : Matrix (Fin (B.unzip j).dim) (Fin 3) ℝ} (hK : (B.unzip j).IsBasis w K)
    (A : Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ) {v : Fin (B.unzip j).dim → ℝ}
    (hv : (w.1, v) ∈ (B.unzip j).tangents) :
    A *ᵥ v = (A * K * (V j w * K)⁻¹) *ᵥ (V j w *ᵥ v) := by
  obtain ⟨u, rfl⟩ := hK.2.ge hv.2
  change A *ᵥ (K *ᵥ u) = _ *ᵥ (V j w *ᵥ (K *ᵥ u))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul_cancel_right _ _ (hV.det_ne_zero hw hK).isUnit]

end IsFramingMatrix

end WalledBundle

end HigherFusion
