/-
One fixed small push makes every sphere of a compact family of diffeomorphisms generic for the
height.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.CriticalPairs
import Canon.Lemmas.HandleCalculus.Gamma4.CubicCritical
import Canon.Lemmas.HandleCalculus.Gamma4.GenericPairs
import Canon.Lemmas.HandleCalculus.Gamma4.SlabForm
import Canon.Lemmas.HandleCalculus.Gamma4.SmallPush
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Generic families of spheres

The images of the unit sphere under a compact family of diffeomorphisms of three-space are the
zero sets of smooth functions. After one small vertical push each has finitely many tangencies,
at most two at every level, and near each the sphere is the graph of a function with a cubic
critical point. Only at finitely many times do two tangencies share a level, and then both are
non-degenerate.

## Main result

* `HandleCalculus.Gamma4.exists_generic_family`
-/

noncomputable section

open Set Function Filter Module
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

/-- The equation of the image of the unit sphere, pulled back by `k`. -/
def sphereFun (k : ℂ × ℝ → Space) (q : ℂ × ℝ) : ℝ := ‖k q‖ ^ 2 - 1

/-- The chart of the unit sphere away from one pole, for `s = ±1`. -/
def spherePoint (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : Space :=
  (‖v‖ ^ 2 + 1)⁻¹ • !₂[2 * v 0, 2 * v 1, s * (‖v‖ ^ 2 - 1)]

/-- The inverse of the chart away from one pole. -/
def spherePlane (s : ℝ) (x : Space) : EuclideanSpace ℝ (Fin 2) :=
  (1 - s * x 2)⁻¹ • !₂[x 0, x 1]

/-- The chart is smooth. -/
theorem contDiff_spherePoint (s : ℝ) : ContDiff ℝ ∞ (spherePoint s) := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2 := contDiff_norm_sq ℝ
  have hp : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ((h1.add contDiff_const).inv fun v => by positivity).smul (contDiff_euclidean.2 fun i =>
      ?_)
  fin_cases i
  · simpa using contDiff_const.mul (hp 0)
  · simpa using contDiff_const.mul (hp 1)
  · simpa using contDiff_const.mul (h1.sub contDiff_const)

/-- The squared length in the plane. -/
theorem norm_sq_plane (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The squared length in space. -/
theorem norm_sq_space (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The chart takes values in the unit sphere. -/
theorem norm_sq_spherePoint {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖spherePoint s v‖ ^ 2 = 1 := by
  rw [norm_sq_space, spherePoint]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  have := norm_sq_plane v
  field_simp
  linear_combination (‖v‖ ^ 2 - 1) ^ 2 * hs - 4 * this

/-- The denominator of the inverse chart on the image of the chart. -/
theorem one_sub_mul_spherePoint {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    1 - s * spherePoint s v 2 = 2 / (‖v‖ ^ 2 + 1) := by
  simp only [spherePoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  field_simp
  linear_combination -(‖v‖ ^ 2 - 1) * hs

/-- The inverse undoes the chart. -/
theorem spherePlane_spherePoint {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    spherePlane s (spherePoint s v) = v := by
  rw [spherePlane, one_sub_mul_spherePoint hs]
  ext i
  fin_cases i <;> simp [spherePoint] <;> field_simp

/-- The squared length of the inverse chart at a point of the sphere. -/
theorem norm_sq_spherePlane {s : ℝ} (hs : s ^ 2 = 1) {x : Space} (hx : ‖x‖ ^ 2 = 1)
    (hne : s * x 2 ≠ 1) : ‖spherePlane s x‖ ^ 2 = (1 + s * x 2) / (1 - s * x 2) := by
  have hd : (1 - s * x 2) ≠ 0 := sub_ne_zero.2 hne.symm
  rw [norm_sq_space] at hx
  rw [norm_sq_plane, spherePlane]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  field_simp
  linear_combination hx + (x 2) ^ 2 * hs

/-- The chart undoes its inverse at a point of the sphere away from the pole. -/
theorem spherePoint_spherePlane {s : ℝ} (hs : s ^ 2 = 1) {x : Space} (hx : ‖x‖ ^ 2 = 1)
    (hne : s * x 2 ≠ 1) : spherePoint s (spherePlane s x) = x := by
  have hd : (1 - s * x 2) ≠ 0 := sub_ne_zero.2 hne.symm
  rw [spherePoint, norm_sq_spherePlane hs hx hne]
  ext i
  fin_cases i <;> simp [spherePlane] <;> field_simp <;> ring_nf
  linear_combination 2 * (x 2) * hs

/-- Every point of the sphere lies in the closed unit disc of one of the two charts. -/
theorem exists_spherePoint_eq {x : Space} (hx : ‖x‖ ^ 2 = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ v, ‖v‖ ≤ 1 ∧ spherePoint s v = x := by
  have key : ∀ s : ℝ, s ^ 2 = 1 → s * x 2 ≤ 0 → ∃ v, ‖v‖ ≤ 1 ∧ spherePoint s v = x := by
    intro s hs hle
    have hne : s * x 2 ≠ 1 := by linarith
    refine ⟨_, (sq_le_one_iff₀ (norm_nonneg _)).1 ?_, spherePoint_spherePlane hs hx hne⟩
    rw [norm_sq_spherePlane hs hx hne, div_le_one (by linarith)]
    linarith
  rcases le_total (x 2) 0 with h | h
  · exact ⟨1, .inl rfl, key 1 (one_pow _) (by linarith)⟩
  · exact ⟨-1, .inr rfl, key (-1) (by norm_num) (by linarith)⟩

/-- The inverse chart is smooth away from the pole. -/
theorem contDiffAt_spherePlane {s : ℝ} {x : Space} (hne : 1 - s * x 2 ≠ 0) :
    ContDiffAt ℝ 1 (spherePlane s) x := by
  have hp : ∀ i, ContDiff ℝ 1 fun x : Space => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ((contDiff_const.sub (contDiff_const.mul (hp 2))).contDiffAt.inv hne).smul
    (contDiff_euclidean.2 fun i => ?_).contDiffAt
  fin_cases i
  · simpa using hp 0
  · simpa using hp 1

/-- A differentiable left inverse makes a differential injective. -/
theorem injective_fderiv_of_leftInv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {K : G → E} {p : E}
    (hK : DifferentiableAt ℝ K (f p)) (hf : DifferentiableAt ℝ f p) (h : ∀ x, K (f x) = x) :
    Injective (fderiv ℝ f p) := by
  have e := fderiv_comp p hK hf
  rw [show K ∘ f = id from funext h, fderiv_id] at e
  exact LeftInverse.injective (g := fderiv ℝ K (f p)) fun u => (DFunLike.congr_fun e u).symm

/-- The differential of the chart is injective. -/
theorem injective_fderiv_spherePoint {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ (spherePoint s) v) := by
  have hd : DifferentiableAt ℝ (spherePlane s) (spherePoint s v) :=
    (contDiffAt_spherePlane (by rw [one_sub_mul_spherePoint hs]; positivity)).differentiableAt
      one_ne_zero
  exact injective_fderiv_of_leftInv hd ((contDiff_spherePoint s).differentiable (by simp) v)
    (spherePlane_spherePoint hs)

/-- Near a point with nonzero vertical derivative two zeros over one point coincide. -/
theorem eventually_root_unique {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {x : ℂ} {φ : ℂ → ℝ}
    (hv : vertDeriv F (x, φ x) ≠ 0) (hφ : ContinuousAt φ x)
    (hroot : ∀ᶠ y in 𝓝 x, F (y, φ y) = 0) :
    ∀ᶠ p in 𝓝 (x, φ x), F p = 0 → p.2 = φ p.1 := by
  have hc : Continuous (vertDeriv F) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne hv)
  have h1 : ∀ᶠ p : ℂ × ℝ in 𝓝 (x, φ x), dist (p.1, φ p.1) (x, φ x) < r :=
    (continuousAt_fst.prodMk (hφ.comp (f := Prod.fst) (x := (x, φ x)) continuousAt_fst)).eventually
      (Metric.ball_mem_nhds _ hr)
  filter_upwards [h1, Metric.ball_mem_nhds (x, φ x) hr,
    continuousAt_fst.eventually hroot] with p hp hp' hz h0
  by_contra hne
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Ioo (min p.2 (φ p.1)) (max p.2 (φ p.1)),
      vertDeriv F (p.1, u) = 0 := by
    refine exists_hasDerivAt_eq_zero (f := fun u => F (p.1, u))
      (min_lt_max.2 hne)
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
      fun u _ => hasDerivAt_vertical (hF.differentiable (by simp) _)
    rcases le_total p.2 (φ p.1) with h | h <;> simp [h, h0, hz]
  refine hball ?_ hu0
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt, Metric.mem_ball] at hp hp' ⊢
  refine ⟨hp.1, ?_, ?_⟩ <;>
    rcases le_total p.2 (φ p.1) with h | h <;> simp only [min_eq_left, max_eq_right, min_eq_right,
      max_eq_left, h, mem_Ioo] at hu <;> linarith [hu.1, hu.2]

/-- A curve of points of a zero set through a point of tangency has critical height there. -/
theorem fderiv_snd_eq_zero_of_tangency {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℂ × ℝ} {v : E}
    (hP : DifferentiableAt ℝ P v) (h0 : ∀ w, F (P w) = 0) (hh : horizDeriv F (P v) = 0)
    (hv : vertDeriv F (P v) ≠ 0) : fderiv ℝ (fun w => (P w).2) v = 0 := by
  have h := (hF.differentiable (by simp) (P v)).hasFDerivAt.comp v hP.hasFDerivAt
  have hz : (fderiv ℝ F (P v)).comp (fderiv ℝ P v) = 0 :=
    h.unique ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq (.of_forall h0))
  have hs : fderiv ℝ (fun w => (P w).2) v =
      (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ P v) :=
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp v hP.hasFDerivAt).fderiv
  ext w
  have hw := DFunLike.congr_fun hz w
  set d := fderiv ℝ P v w with hd
  have e : fderiv ℝ F (P v) d = horizDeriv F (P v) d.1 + d.2 * vertDeriv F (P v) := by
    simp only [horizDeriv, vertDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp [Prod.smul_mk]
  simp only [ContinuousLinearMap.comp_apply, ← hd, _root_.zero_apply] at hw
  rw [e, hh] at hw
  simpa [hs, hv, ← hd] using hw

/-- The Hessian of a slice has no kernel if the equations of a kernel direction fail. -/
theorem slice_hessian_injective {k : Param → ℝ} {O : Set Param} (hO : IsOpen O)
    (hk : ContDiffOn ℝ ∞ k O) {q : Param} (hq : q ∈ O)
    (h : ∀ j, ∀ m : ℝ, (cubicJet j k (q, m)).2.1 ≠ 0) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ b, fderiv ℝ (fderiv ℝ fun u => k (q.1, u)) q.2 w b = 0) : w = 0 := by
  by_contra hw0
  have hOs : IsOpen {u : EuclideanSpace ℝ (Fin 2) | (q.1, u) ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  have hκ : ContDiffAt ℝ ∞ (fun u => k (q.1, u)) q.2 :=
    (hk.contDiffAt (hO.mem_nhds hq)).comp (f := fun u => (q.1, u)) q.2
      (contDiffAt_const.prodMk contDiffAt_id)
  have e : ∀ a l, dirDeriv (dirDeriv k (sliceDir a)) (sliceDir l) q =
      fderiv ℝ (fderiv ℝ fun u => k (q.1, u)) q.2 (EuclideanSpace.single a 1)
        (EuclideanSpace.single l 1) := fun a l => by
    rw [fderiv_fderiv_symm hκ, ← dirDeriv_dirDeriv_eq hκ]
    exact ((congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T (EuclideanSpace.single l 1))
      (EventuallyEq.fderiv_eq (eventually_of_mem (hOs.mem_nhds hq) fun u hu =>
        dirDeriv_slice ((hk.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hu))
            _))).trans
      (dirDeriv_slice (((contDiffOn_dirDeriv_infty hO hk _).differentiableOn (by simp))
        |>.differentiableAt (hO.mem_nhds hq)) _)).symm
  obtain ⟨i, c, hc, m, hwm⟩ : ∃ (i : Fin 2) (c : ℝ), c ≠ 0 ∧ ∃ m : ℝ,
      w = c • ∑ a, kernelCoeff i m a • EuclideanSpace.single a (1 : ℝ) := by
    by_cases h0 : w 0 = 0
    · refine ⟨1, w 1, fun h1 => hw0 ?_, 0, ?_⟩
      · ext k; fin_cases k <;> simp [h0, h1]
      · ext k; fin_cases k <;> simp [kernelCoeff, h0]
    · refine ⟨0, w 0, h0, w 1 / w 0, ?_⟩
      ext k
      fin_cases k <;> simp [Fin.sum_univ_two, kernelCoeff]
      field_simp
  refine h i m (funext fun l => ?_)
  have hl := hw (EuclideanSpace.single l 1)
  rw [hwm, map_smul, _root_.smul_apply, smul_eq_mul, mul_eq_zero] at hl
  have hl' := hl.resolve_left hc
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul] at hl'
  simpa [cubicJet, e] using hl'

/-- A compact set on which a property holds only at isolated points has finitely many of them. -/
theorem finite_of_isolated {X : Type*} [TopologicalSpace X] {K S : Set X} (hK : IsCompact K)
    (hSK : S ⊆ K) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | y ≠ x → y ∉ S})
    fun x hx => eventually_nhdsWithin_iff.1 (h x hx)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (hSK hy))
  by_contra hne
  exact hyx (fun e => hne (e ▸ hx)) hy

/-- A vector killed by the differential and, on horizontal vectors, by the second differential of
`F` at a tangency comes from a vector killed by the Hessian of the height in a chart of the
surface. -/
theorem exists_fderiv_eq_of_immersed {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {P : EuclideanSpace ℝ (Fin 2) → ℂ × ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hP : ContDiffAt ℝ ∞ P v) (h0 : ∀ u, F (P u) = 0) (hinj : Injective (fderiv ℝ P v))
    (hd : fderiv ℝ (fun u => (P u).2) v = 0) (hv : vertDeriv F (P v) ≠ 0) {w : ℂ × ℝ}
    (hw : fderiv ℝ F (P v) w = 0)
    (hH : ∀ z : ℂ, fderiv ℝ (fderiv ℝ F) (P v) w (z, 0) = 0) :
    ∃ b, fderiv ℝ P v b = w ∧
      ∀ b', fderiv ℝ (fderiv ℝ fun u => (P u).2) v b b' = 0 := by
  set D := fderiv ℝ P v
  have hsnd : ∀ b, (D b).2 = 0 := fun b => by
    have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp v
      (hP.differentiableAt (by simp)).hasFDerivAt
    exact (DFunLike.congr_fun h.fderiv b).symm.trans (DFunLike.congr_fun hd b)
  have hsurj : Surjective ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp D).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 fun b b' e =>
        hinj (Prod.ext e ((hsnd b).trans (hsnd b').symm))
  have hhor : ∀ z : ℂ, fderiv ℝ F (P v) (z, 0) = 0 := fun z => by
    obtain ⟨b, hb⟩ := hsurj z
    have e : (z, (0 : ℝ)) = D b := Prod.ext hb.symm (hsnd b).symm
    have h := (hF.differentiable (by simp) (P v)).hasFDerivAt.comp v
      (hP.differentiableAt (by simp)).hasFDerivAt
    rw [e]
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
      (.of_forall h0))) b
  have e : ∀ u : ℂ × ℝ, fderiv ℝ F (P v) u = u.2 * vertDeriv F (P v) := fun u => by
    rw [show u = (u.1, 0) + u.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hhor]
    simp [vertDeriv]
  have hw2 : w.2 = 0 := (mul_eq_zero.1 ((e w).symm.trans hw)).resolve_right hv
  obtain ⟨b, hb⟩ := hsurj w.1
  have hbw : D b = w := Prod.ext hb ((hsnd b).trans hw2.symm)
  refine ⟨b, hbw, fun b' => ?_⟩
  -- `F` less the height times its vertical derivative is critical at the point
  set k := vertDeriv F (P v)
  set l : ℂ × ℝ →L[ℝ] ℝ := k • ContinuousLinearMap.snd ℝ ℂ ℝ
  set G : ℂ × ℝ → ℝ := fun p => F p - l p
  have hG : ContDiff ℝ ∞ G := hF.sub l.contDiff
  have hG1 : fderiv ℝ G = fun p => fderiv ℝ F p - l := funext fun p =>
    ((hF.differentiable (by simp) p).hasFDerivAt.fun_sub l.hasFDerivAt).fderiv
  have hG0 : fderiv ℝ G (P v) = 0 := ContinuousLinearMap.ext fun u => by
    simp [hG1, l, e, mul_comm]
  have hG2 : fderiv ℝ (fderiv ℝ G) (P v) = fderiv ℝ (fderiv ℝ F) (P v) := by
    rw [hG1]
    exact fderiv_sub_const l
  have hGP : G ∘ P = fun u => (-k) * (P u).2 := funext fun u => by
    simp [G, l, h0]
  have h := fderiv_fderiv_comp hG.contDiffAt hP hG0 b b'
  rw [hG2, hGP, hbw, show fderiv ℝ P v b' = ((D b').1, 0) from Prod.ext rfl (hsnd b'), hH] at h
  have hQ : ContDiffAt ℝ ∞ (fun u => (P u).2) v := contDiffAt_snd.comp v hP
  have h1 : fderiv ℝ (fun u => -k * (P u).2) =ᶠ[𝓝 v]
      (-k) • fderiv ℝ fun u => (P u).2 :=
    (eventually_hasFDerivAt hQ).mono fun u hu => (hu.const_mul (-k)).fderiv
  rw [h1.fderiv_eq, fderiv_const_smul ((hQ.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp))] at h
  simpa [hv, k] using h

/-- **One push makes a family generic.** -/
theorem exists_generic_family {h hi : ℝ → Space → Space}
    (hh : ContDiff ℝ ∞ fun q : ℝ × Space => h q.1 q.2)
    (hhi : ContDiff ℝ ∞ fun q : ℝ × Space => hi q.1 q.2) (hl : ∀ t p, hi t (h t p) = p)
    (hr : ∀ t p, h t (hi t p) = p) (L : Space ≃L[ℝ] ℂ × ℝ) (hL : ∀ p, (L p).2 = p 2) :
    ∃ Θ Θi : Space → Space, ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Θi ∧ (∀ p, Θi (Θ p) = p) ∧
      (∀ p, Θ (Θi p) = p) ∧ (∃ K, IsCompact K ∧ ∀ p ∉ K, Θ p = p) ∧
      {t ∈ Icc (0 : ℝ) 1 | ∃ c : ℝ,
        (tangencies (sphereFun fun q => hi t (Θi (L.symm q))) c).Nontrivial}.Finite ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        {p : ℂ × ℝ | p.1 ∈ tangencies (sphereFun fun q => hi t (Θi (L.symm q))) p.2}.Finite) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
        let F := sphereFun fun q => hi t (Θi (L.symm q))
        (∀ x ∈ tangencies F c, vertDeriv F (x, c) ≠ 0) ∧
        (∀ x ∈ tangencies F c, ∀ y ∈ tangencies F c, ∀ z ∈ tangencies F c,
          x = y ∨ x = z ∨ y = z) ∧
        (∀ x ∈ tangencies F c, ∀ φ : ℂ → ℝ, ContDiffAt ℝ ∞ φ x → φ x = c →
          (∀ᶠ y in 𝓝 x, F (y, φ y) = 0) → IsCubicCritical φ x) ∧
        ∀ x ∈ tangencies F c, ∀ y ∈ tangencies F c, x ≠ y → ∀ w : ℂ × ℝ,
          fderiv ℝ F (x, c) w = 0 → (∀ v : ℂ, fderiv ℝ (fderiv ℝ F) (x, c) w (v, 0) = 0) →
            w = 0 := by
  set T := (fun q : ℝ × Space => h q.1 q.2) '' (Icc (-1 : ℝ) 2 ×ˢ Metric.sphere 0 1) with hT
  have hTc : IsCompact T := (isCompact_Icc.prod (isCompact_sphere _ _)).image hh.continuous
  obtain ⟨U, hU, hTU, -⟩ := exists_compact_between hTc isOpen_univ (subset_univ _)
  obtain ⟨χ, hχ, -, hχ1, C, hC, -, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hTc isOpen_interior hTU
  have hχc : HasCompactSupport χ := HasCompactSupport.intro hC hχ0
  obtain ⟨ε, hε, hpush⟩ := exists_smallPush hχ hχc
  let O : Set Param := Ioo (-1 : ℝ) 2 ×ˢ univ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  let sign : Fin 2 → ℝ := ![1, -1]
  have hsign : ∀ i, sign i ^ 2 = 1 := fun i => by fin_cases i <;> norm_num [sign]
  let W : Fin 2 → Param → Space := fun i q => h q.1 (spherePoint (sign i) q.2)
  have hW : ∀ i, ContDiff ℝ ∞ (W i) := fun i =>
    hh.comp (contDiff_fst.prodMk ((contDiff_spherePoint _).comp contDiff_snd))
  have hWT : ∀ i, ∀ q ∈ O, W i q ∈ T := fun i q hq => by
    have hn : ‖spherePoint (sign i) q.2‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero).1 (norm_sq_spherePoint (hsign i) q.2)
    exact ⟨(q.1, spherePoint (sign i) q.2), ⟨Ioo_subset_Icc_self hq.1,
      mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
  have hslice : ∀ t, ContDiff ℝ ∞ (h t) := fun t => hh.comp (contDiff_const.prodMk contDiff_id)
  have hslicei : ∀ t, ContDiff ℝ ∞ (hi t) := fun t => hhi.comp (contDiff_const.prodMk contDiff_id)
  have hWs : ∀ i (q : Param), fderiv ℝ (fun v => W i (q.1, v)) q.2 =
      (fderiv ℝ (W i) q).comp (ContinuousLinearMap.inr ℝ ℝ _) := fun i q =>
    (((hW i).differentiable (by simp) q).hasFDerivAt.comp (f := fun v => (q.1, v)) q.2
      (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  have hWinj : ∀ i (q : Param), Injective (fderiv ℝ (fun v => W i (q.1, v)) q.2) := fun i q => by
    rw [show (fun v => W i (q.1, v)) = h q.1 ∘ spherePoint (sign i) from rfl,
      fderiv_comp q.2 ((hslice _).differentiable (by simp) _)
        ((contDiff_spherePoint _).differentiable (by simp) _)]
    exact (injective_fderiv_of_leftInv ((hslicei q.1).differentiable (by simp) _)
      ((hslice q.1).differentiable (by simp) _) (hl q.1)).comp
        (injective_fderiv_spherePoint (hsign i) q.2)
  have himm : ∀ i, ∀ q ∈ O, LinearIndependent ℝ fun k => dirDeriv (W i) (sliceDir k) q := by
    intro i q _
    have h1 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ (fun v => W i (q.1, v)) q.2).toLinearMap (LinearMap.ker_eq_bot.2 (hWinj i q))
    have e : (fun k => dirDeriv (W i) (sliceDir k) q) = fun k => fderiv ℝ (fun v => W i (q.1, v))
        q.2
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k) := funext fun k => by
      simp [dirDeriv, sliceDir, hWs, EuclideanSpace.basisFun_apply]
    rw [e]
    exact h1
  obtain ⟨a, ha, g2, g3, gt, gp⟩ := exists_generic_perturbation_pairs
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (fun _ => hO)
    (fun i => (hW i).contDiffOn) himm hε
  obtain ⟨Θi, hΘi, hΘl, hΘr, hΘsupp⟩ := hpush a ha
  have hΘ := contDiff_verticalPush hχ a
  let F : ℝ → ℂ × ℝ → ℝ := fun t => sphereFun fun q => hi t (Θi (L.symm q))
  let G : Fin 2 → Param → ℝ := fun i =>
    height (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (W i) a
  let P : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ × ℝ := fun t i v =>
    L (verticalPush χ a (W i (t, v)))
  have hk : ∀ i, ContDiffOn ℝ ∞ (G i) O := fun i =>
    contDiffOn_height_slice (EuclideanSpace.proj (𝕜 := ℝ) _).contDiff (hW i).contDiffOn a
  have htO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, (t, v) ∈ O :=
    fun t ht v => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
  have hF : ∀ t, ContDiff ℝ ∞ (F t) := fun t =>
    ((hslicei t).comp (hΘi.comp L.symm.contDiff)).norm_sq ℝ |>.sub contDiff_const
  have hP : ∀ t i, ContDiff ℝ ∞ (P t i) := fun t i =>
    L.contDiff.comp (hΘ.comp ((hW i).comp (contDiff_const.prodMk contDiff_id)))
  have hP0 : ∀ t i v, F t (P t i v) = 0 := fun t i v => by
    simp [F, P, W, sphereFun, hΘl, hl, norm_sq_spherePoint (hsign i) v]
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i v, (P t i v).2 = G i (t, v) := fun t ht i v => by
    have hq : W i (t, v) ∈ T := hWT i _ (htO t ht v)
    simp [G, P, hL, verticalPush_apply_two, height, hχ1.self_of_nhdsSet _ hq]
  have hcover : ∀ t p, F t p = 0 → ∃ i v, ‖v‖ ≤ 1 ∧ P t i v = p := fun t p hp => by
    obtain ⟨s, hs, v, hv1, hv⟩ :=
      exists_spherePoint_eq (x := hi t (Θi (L.symm p))) (sub_eq_zero.1 hp)
    obtain ⟨i, rfl⟩ : ∃ i, sign i = s := by
      rcases hs with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    exact ⟨i, v, hv1, by simp [P, W, hv, hr, hΘr]⟩
  have hreg : ∀ t c, ∀ x ∈ tangencies (F t) c, vertDeriv (F t) (x, c) ≠ 0 := by
    rintro t c x ⟨h0, hh0⟩ hv
    set k : ℂ × ℝ → Space := fun q => hi t (Θi (L.symm q))
    let y := k (x, c)
    have hy : ‖y‖ ^ 2 = 1 := sub_eq_zero.1 h0
    set m : Space → ℂ × ℝ := fun u => L (verticalPush χ a (h t u))
    have hm : ContDiff ℝ ∞ m := L.contDiff.comp (hΘ.comp (hslice t))
    have hmy : m y = (x, c) := by simp [m, y, k, hr, hΘr]
    have hFm : (fun u => F t (m u)) = fun u => ‖u‖ ^ 2 - 1 :=
      funext fun u => by simp [F, m, sphereFun, hΘl, hl]
    have hd := ((hF t).differentiable (by simp) (m y)).hasFDerivAt.comp y
      (hm.differentiable (by simp) y).hasFDerivAt
    have hd' := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1
    have he := hd.unique (by simpa only [Function.comp_def, hFm] using hd')
    have hz : fderiv ℝ (F t) (m y) = 0 := by
      refine ContinuousLinearMap.prod_ext ?_ (ContinuousLinearMap.ext_ring ?_)
      · simpa [hmy, horizDeriv] using hh0
      · simpa [hmy, vertDeriv] using hv
    have := DFunLike.congr_fun he y
    simp [hz, hy] at this
  have hchart : ∀ t c, ∀ x ∈ tangencies (F t) c, ∃ i v, ‖v‖ ≤ 1 ∧ P t i v = (x, c) ∧
      fderiv ℝ (fun w => (P t i w).2) v = 0 := by
    rintro t c x hx
    obtain ⟨i, v, hv1, hv⟩ := hcover t _ hx.1
    exact ⟨i, v, hv1, hv, fderiv_snd_eq_zero_of_tangency (hF t) ((hP t i).differentiable (by simp)
        v)
      (hP0 t i) (hv ▸ hx.2) (hv ▸ hreg t c x hx)⟩
  have hcrit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i v, fderiv ℝ (fun w => (P t i w).2) v = 0 →
      fderiv ℝ (fun u => G i (t, u)) v = 0 := fun t ht i v hd => by
    simpa only [hheight t ht] using hd
  have hcubic : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i v, fderiv ℝ (fun u => G i (t, u)) v = 0 →
      IsCubicCritical (fun u => G i (t, u)) v := fun t ht i v hd =>
    isCubicCritical_slice (q := (t, v)) hO (hk i) (htO t ht v) hd (g2 i _ (htO t ht v))
      (fun j => g3 i j _ (htO t ht v))
  have hdir : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i v (b : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun u => G i (t, u)) v b = fderiv ℝ (G i) (t, v) (0, b) := fun t ht i v b =>
    dirDeriv_slice (q := (t, v)) (((hk i).differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (htO t ht v))) b
  have hjet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (i : Fin 2 → Fin 2) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      pairJet (fun k => G (i k)) (t, v) = 0 ↔ G (i 0) (t, v 0) = G (i 1) (t, v 1) ∧
        ∀ k, fderiv ℝ (fun u => G (i k) (t, u)) (v k) = 0 := by
    intro t ht i v
    constructor
    · intro h0
      refine ⟨sub_eq_zero.1 (congrArg Prod.fst h0), fun k => ?_⟩
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun j => ?_)
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (hdir t ht _ _ _).trans (congrFun (congrFun (congrArg Prod.snd h0) k) j)
    · rintro ⟨h0, h1⟩
      refine Prod.ext (sub_eq_zero.2 h0) (funext fun k => funext fun j => ?_)
      change fderiv ℝ (G (i k)) (t, v k) (0, EuclideanSpace.single j 1) = 0
      rw [← hdir t ht, h1]
      rfl
  have hWeq : ∀ t i₀ v₀ i₁ v₁, W i₀ (t, v₀) = W i₁ (t, v₁) ↔ P t i₀ v₀ = P t i₁ v₁ :=
    fun t i₀ v₀ i₁ v₁ => ⟨fun e => by simp only [P, e], fun e => by
      have := congrArg Θi (L.injective e)
      rwa [hΘl, hΘl] at this⟩
  have hpairs : ∀ i : Fin 2 → Fin 2, {q : PairParam | q.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ k, ‖q.2 k‖ ≤ 1) ∧
      pairJet (fun k => G (i k)) q = 0 ∧ W (i 0) (pairPoint 0 q) ≠ W (i 1) (pairPoint 1 q)}.Finite
          := by
    intro i
    refine finite_of_isolated (K := Icc (0 : ℝ) 1 ×ˢ univ.pi fun _ => Metric.closedBall 0 1)
      (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _))
      (fun q hq => ⟨hq.1, fun k _ => by simpa using hq.2.1 k⟩) ?_
    rintro ⟨t, v⟩ ⟨ht, -⟩
    by_cases hne : W (i 0) (t, v 0) = W (i 1) (t, v 1)
    · -- no pair near a point of the diagonal
      have hx : spherePoint (sign (i 0)) (v 0) = spherePoint (sign (i 1)) (v 1) := by
        have := congrArg (hi t) hne
        simpa [W, hl] using this
      by_cases hd : fderiv ℝ (fun u => G (i 0) (t, u)) (v 0) = 0
      · obtain ⟨N, hN, hNp⟩ := eventually_not_pair hO (hk (i 0)) (q₀ := (t, v 0))
          (htO t ht _) (hcubic t ht _ _ hd)
        have hden : sign (i 0) * spherePoint (sign (i 1)) (v 1) 2 ≠ 1 := by
          rw [← hx]
          intro e
          have := one_sub_mul_spherePoint (hsign (i 0)) (v 0)
          rw [e, sub_self] at this
          exact (div_pos two_pos (by positivity)).ne' this.symm
        let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u =>
          spherePlane (sign (i 0)) (spherePoint (sign (i 1)) u)
        have hψ : ContinuousAt ψ (v 1) :=
          (contDiffAt_spherePlane (sub_ne_zero.2 hden.symm)).continuousAt.comp
            (contDiff_spherePoint _).continuous.continuousAt
        have hψv : ψ (v 1) = v 0 := by
          simp only [ψ]
          rw [← hx, spherePlane_spherePoint (hsign _)]
        have hm0 : Tendsto (fun q : PairParam => (q.1, q.2 0)) (𝓝 (t, v)) (𝓝 (t, v 0)) :=
          (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).continuousAt
        have hm1 : Tendsto (fun q : PairParam => (q.1, ψ (q.2 1))) (𝓝 (t, v)) (𝓝 (t, v 0)) := by
          rw [← hψv]
          exact continuousAt_fst.prodMk (hψ.comp (f := fun q : PairParam => q.2 1) (x := (t, v))
            ((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousAt)
        have hden' : ∀ᶠ q : PairParam in 𝓝 (t, v),
            sign (i 0) * spherePoint (sign (i 1)) (q.2 1) 2 ≠ 1 :=
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            ((contDiff_spherePoint _).continuous.comp ((continuous_apply (1 : Fin 2)).comp
              continuous_snd)))).continuousAt (x := ((t, v) : PairParam))).eventually_ne hden
        filter_upwards [nhdsWithin_le_nhds (hm0.eventually hN),
          nhdsWithin_le_nhds (hm1.eventually hN), nhdsWithin_le_nhds hden']
          with ⟨t', v'⟩ h0 h1 h2 ⟨ht', _, hj, hne'⟩
        refine hne' ?_
        change W (i 0) (t', v' 0) = W (i 1) (t', v' 1)
        obtain ⟨hval, hd'⟩ := (hjet t' ht' i v').1 hj
        have hsp : spherePoint (sign (i 0)) (ψ (v' 1)) = spherePoint (sign (i 1)) (v' 1) :=
          spherePoint_spherePlane (hsign _) (norm_sq_spherePoint (hsign _) _) h2
        have hW' : W (i 0) (t', ψ (v' 1)) = W (i 1) (t', v' 1) := congrArg (h t') hsp
        have hG1 : G (i 0) (t', ψ (v' 1)) = G (i 1) (t', v' 1) := by
          rw [← hheight t' ht', ← hheight t' ht', (hWeq t' _ _ _ _).1 hW']
        -- the other chart carries criticality over
        set χ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u =>
          spherePlane (sign (i 1)) (spherePoint (sign (i 0)) u)
        have hden1 : 1 - sign (i 1) * spherePoint (sign (i 0)) (ψ (v' 1)) 2 ≠ 0 := by
          rw [hsp, one_sub_mul_spherePoint (hsign _)]
          positivity
        have hχv : χ₁ (ψ (v' 1)) = v' 1 := by
          simp only [χ₁]
          rw [hsp, spherePlane_spherePoint (hsign _)]
        have hev : (fun u => G (i 0) (t', u)) =ᶠ[𝓝 (ψ (v' 1))]
            (fun u => G (i 1) (t', u)) ∘ χ₁ := by
          filter_upwards [((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ)
            (2 : Fin 3)).continuous.comp (contDiff_spherePoint _).continuous)).continuousAt
              (x := ψ (v' 1))).eventually_ne (sub_ne_zero.1 hden1).symm] with u hu
          have hWu : W (i 0) (t', u) = W (i 1) (t', χ₁ u) := congrArg (h t')
            (spherePoint_spherePlane (hsign _) (norm_sq_spherePoint (hsign _) u) hu).symm
          show G (i 0) (t', u) = G (i 1) (t', χ₁ u)
          rw [← hheight t' ht', ← hheight t' ht', (hWeq t' _ _ _ _).1 hWu]
        have hd1 : fderiv ℝ (fun u => G (i 0) (t', u)) (ψ (v' 1)) = 0 := by
          have hg : DifferentiableAt ℝ (fun u => G (i 1) (t', u)) (χ₁ (ψ (v' 1))) :=
            (((hk (i 1)).differentiableOn (by simp)).differentiableAt
              (hO.mem_nhds (htO t' ht' _))).comp _ (differentiableAt_const t' |>.prodMk
                  differentiableAt_id)
          rw [hev.fderiv_eq, fderiv_comp _ hg (((contDiffAt_spherePlane hden1).differentiableAt
            one_ne_zero).comp _ ((contDiff_spherePoint _).differentiable (by simp) _)), hχv, hd' 1]
          simp
        have := hNp t' (v' 0) (ψ (v' 1)) h0 h1
          (fun b => by rw [← hdir t' ht', hd' 0]; rfl)
          (fun b => by rw [← hdir t' ht', hd1]; rfl) (hval.trans hG1.symm)
        rw [this, hW']
      · -- the first point is not critical
        obtain ⟨b, hb⟩ : ∃ b, fderiv ℝ (G (i 0)) (t, v 0) (0, b) ≠ 0 := by
          by_contra! h0
          exact hd (ContinuousLinearMap.ext fun b => (hdir t ht _ _ b).trans (h0 b))
        have hc : ContinuousAt (fun q : PairParam => fderiv ℝ (G (i 0)) (q.1, q.2 0) (0, b))
            (t, v) :=
          ((((hk (i 0)).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
            (hO.mem_nhds (htO t ht (v 0)))).comp (f := fun q : PairParam => (q.1, q.2 0))
              (x := (t, v)) (continuous_fst.prodMk ((continuous_apply 0).comp
                continuous_snd)).continuousAt).clm_apply continuousAt_const
        filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne hb)] with ⟨t', v'⟩ hne' ⟨ht', _, hj, _⟩
        exact hne' (by rw [← hdir t' ht', ((hjet t' ht' i v').1 hj).2 0]; rfl)
    · by_cases hj : pairJet (fun k => G (i k)) (t, v) = 0
      · filter_upwards [(gp i (t, v) (fun k => htO t ht _) hne hj).1] with q hq hqS
        exact hq hqS.2.2.1
      · have hc : ContinuousAt (pairJet fun k => G (i k)) (t, v) := by
          have hm : ∀ k, ContinuousAt (fun q : PairParam => pairPoint k q) (t, v) := fun k =>
            (pairPoint k).continuous.continuousAt
          have hg : ∀ k, ContinuousAt (fun q => G (i k) (pairPoint k q)) (t, v) := fun k =>
            ((hk (i k)).continuousOn.continuousAt (hO.mem_nhds (htO t ht (v k)))).comp
              (f := fun q : PairParam => pairPoint k q) (x := (t, v)) (hm k)
          refine ((hg 0).sub (hg 1)).prodMk (continuousAt_pi.2 fun k => continuousAt_pi.2 fun j =>
              ?_)
          exact ((((hk (i k)).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
            (hO.mem_nhds (htO t ht (v k)))).comp (f := fun q : PairParam => pairPoint k q)
            (x := (t, v)) (hm k)).clm_apply continuousAt_const
        filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne hj)] with q hq hqS
        exact hq hqS.2.2.1
  refine ⟨verticalPush χ a, Θi, hΘ, hΘi, hΘl, hΘr, ⟨_, hχc, fun p hp => (hΘsupp p hp).1⟩,
    ?_, fun t ht => ?_, fun t ht c => ?_⟩
  · refine ((finite_iUnion fun i : Fin 2 → Fin 2 => (hpairs i).image Prod.fst)).subset ?_
    rintro t ⟨ht, c, x, hx, y, hy, hxy⟩
    obtain ⟨i₀, v₀, n₀, e₀, d₀⟩ := hchart t c x hx
    obtain ⟨i₁, v₁, n₁, e₁, d₁⟩ := hchart t c y hy
    refine mem_iUnion.2 ⟨![i₀, i₁], (t, ![v₀, v₁]), ⟨ht, ?_, ?_, ?_⟩, rfl⟩
    · intro k; fin_cases k <;> simp [n₀, n₁]
    · refine (hjet t ht _ _).2 ⟨?_, fun k => ?_⟩
      · simp [← hheight t ht, e₀, e₁]
      · fin_cases k
        exacts [hcrit t ht _ _ d₀, hcrit t ht _ _ d₁]
    · intro e
      have := (hWeq t i₀ v₀ i₁ v₁).1 e
      rw [e₀, e₁] at this
      exact hxy (Prod.ext_iff.1 this).1
  · refine ((finite_iUnion fun i : Fin 2 => ?_).subset (s := ⋃ i : Fin 2, P t i ''
      {v | ‖v‖ ≤ 1 ∧ fderiv ℝ (fun u => G i (t, u)) v = 0})) ?_
    · refine (finite_of_isolated (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun v hv => by simpa using hv.1) fun v _ => ?_).image _
      by_cases hd : fderiv ℝ (fun u => G i (t, u)) v = 0
      · filter_upwards [eventually_slice_fderiv_ne_zero hO (hk i) (q₀ := (t, v)) (htO t ht v)
          (hcubic t ht i v hd)] with u ⟨b, hb⟩ hu
        exact hb (by rw [← hdir t ht, hu.2]; rfl)
      · obtain ⟨b, hb⟩ : ∃ b, fderiv ℝ (G i) (t, v) (0, b) ≠ 0 := by
          by_contra! h0
          exact hd (ContinuousLinearMap.ext fun b => (hdir t ht _ _ b).trans (h0 b))
        have hc : ContinuousAt (fun u => fderiv ℝ (G i) (t, u) (0, b)) v :=
          ((((hk i).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
            (hO.mem_nhds (htO t ht v))).comp (f := fun u => (t, u)) (x := v)
              (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
        filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne hb)] with u hu hu'
        exact hu (by rw [← hdir t ht, hu'.2]; rfl)
    · rintro ⟨x, c⟩ hx
      obtain ⟨i, v, hv1, hv, hd⟩ := hchart t c x hx
      exact mem_iUnion.2 ⟨i, v, ⟨hv1, hcrit t ht i v hd⟩, hv⟩
  intro F'
  refine ⟨hreg t c, fun x hx y hy z hz => ?_, fun x hx φ hφ hφc hroot => ?_,
    fun x hx y hy hxy w hw hH => ?_⟩
  · by_contra! hne
    obtain ⟨i₀, v₀, -, e₀, d₀⟩ := hchart t c x hx
    obtain ⟨i₁, v₁, -, e₁, d₁⟩ := hchart t c y hy
    obtain ⟨i₂, v₂, -, e₂, d₂⟩ := hchart t c z hz
    let i : Fin 3 → Fin 2 := ![i₀, i₁, i₂]
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂]
    have he : ∀ k, P t (i k) (v k) = (![x, y, z] k, c) ∧
        fderiv ℝ (fun w => (P t (i k) w).2) (v k) = 0 := fun k => by
      fin_cases k <;> simp [i, v, e₀, e₁, e₂, d₀, d₁, d₂]
    have hinj : Injective fun k => W (i k) (triplePoint k (t, v)) := by
      intro k l hkl
      have : (![x, y, z] k, c) = (![x, y, z] l, c) := by
        rw [← (he k).1, ← (he l).1]
        simp only [triplePoint, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply] at hkl
        simp only [P, hkl]
      have h' := (Prod.ext_iff.1 this).1
      revert h'
      fin_cases k <;> fin_cases l <;> simp [hne.1, hne.2.1, hne.2.2, Ne.symm hne.1,
        Ne.symm hne.2.1, Ne.symm hne.2.2]
    have hval : ∀ k, G (i k) (triplePoint k (t, v)) = c := fun k => by
      rw [show triplePoint k (t, v) = (t, v k) from rfl, ← hheight t ht, (he k).1]
    obtain ⟨k, hk'⟩ := gt i (t, v) (fun k => htO t ht _) hinj fun k j => by
      rw [show triplePoint k (t, v) = (t, v k) from rfl, sliceDir,
        ← dirDeriv_slice (((hk _).differentiableOn (by simp)).differentiableAt
          (hO.mem_nhds (htO t ht _))), dirDeriv]
      simp only [← hheight t ht, (he k).2, _root_.zero_apply]
    exact hk' ((hval k).trans (hval 0).symm)
  · obtain ⟨i, v, -, hv, hd⟩ := hchart t c x hx
    let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun w => (P t i w).1
    have hψ : ContDiff ℝ ∞ ψ := contDiff_fst.comp (hP t i)
    have hψv : ψ v = x := by simp [ψ, hv]
    have hψd : HasFDerivAt ψ ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (P t i) v)) v :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp v
        ((hP t i).differentiable (by simp) v).hasFDerivAt
    have hsd : fderiv ℝ (fun w => (P t i w).2) v =
        (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ (P t i) v) :=
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp v
        ((hP t i).differentiable (by simp) v).hasFDerivAt).fderiv
    have hPinj : Injective (fderiv ℝ (P t i) v) := by
      have e : P t i = (fun u => L (verticalPush χ a u)) ∘ fun w => W i (t, w) := rfl
      have h1 : DifferentiableAt ℝ (fun u => L (verticalPush χ a u)) (W i (t, v)) :=
        (L.contDiff.comp hΘ).differentiable (by simp) _
      have h2 : DifferentiableAt ℝ (fun w => W i (t, w)) v :=
        ((hW i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v
      rw [e, fderiv_comp v h1 h2]
      exact (injective_fderiv_of_leftInv ((hΘi.comp L.symm.contDiff).differentiable (by simp) _)
        ((L.contDiff.comp hΘ).differentiable (by simp) _)
        (fun u => by simp [hΘl])).comp (hWinj i (t, v))
    have hsurj : Surjective (fderiv ℝ ψ v) := by
      rw [hψd.fderiv]
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (P t i) v)).toLinearMap)
        (by simp [Complex.finrank_real_complex])).1 fun w w' hww => hPinj ?_
      exact Prod.ext hww ((DFunLike.congr_fun (hsd.symm.trans hd) w).trans
        (DFunLike.congr_fun (hsd.symm.trans hd) w').symm)
    have hev : (φ ∘ ψ) =ᶠ[𝓝 v] fun w => (P t i w).2 := by
      have hu := eventually_root_unique (hF t) (φ := φ) (by rw [hφc]; exact hreg t c x hx)
        hφ.continuousAt hroot
      filter_upwards [(hP t i).continuous.continuousAt.eventually
        (show ∀ᶠ p in 𝓝 (P t i v), F t p = 0 → p.2 = φ p.1 by rw [hv, ← hφc]; exact hu)] with w hw
      exact (hw (hP0 t i w)).symm
    rw [← hψv]
    refine IsCubicCritical.of_comp (by rwa [hψv]) hψ.contDiffAt hsurj ?_
    refine (IsCubicCritical.congr ?_ hev)
    simp only [hheight t ht]
    refine isCubicCritical_slice hO (hk i) (htO t ht v) ?_ (g2 i _ (htO t ht v)) (fun j => g3 i j _
        (htO t ht v))
    simpa only [← hheight t ht] using hd
  · obtain ⟨i, v, -, hv, hd⟩ := hchart t c x hx
    obtain ⟨i₁, v₁, -, hv₁, hd₁⟩ := hchart t c y hy
    have hne : W i (t, v) ≠ W i₁ (t, v₁) := fun e => by
      have := (hWeq t i v i₁ v₁).1 e
      rw [hv, hv₁] at this
      exact hxy (Prod.ext_iff.1 this).1
    have hj : pairJet (fun k => G (![i, i₁] k)) (t, ![v, v₁]) = 0 := by
      refine (hjet t ht _ _).2 ⟨?_, fun k => ?_⟩
      · simp [← hheight t ht, hv, hv₁]
      · fin_cases k
        exacts [hcrit t ht _ _ hd, hcrit t ht _ _ hd₁]
    have hker := (gp ![i, i₁] (t, ![v, v₁]) (fun k => htO t ht _) hne hj).2
    obtain ⟨b, hb, hbH⟩ := exists_fderiv_eq_of_immersed (hF t) ((hP t i).contDiffAt (x := v))
      (hP0 t i) (by
        have e : P t i = (fun u => L (verticalPush χ a u)) ∘ fun w => W i (t, w) := rfl
        have h1 : DifferentiableAt ℝ (fun u => L (verticalPush χ a u)) (W i (t, v)) :=
          (L.contDiff.comp hΘ).differentiable (by simp) _
        have h2 : DifferentiableAt ℝ (fun w => W i (t, w)) v :=
          ((hW i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v
        rw [e, fderiv_comp v h1 h2]
        exact (injective_fderiv_of_leftInv ((hΘi.comp L.symm.contDiff).differentiable (by simp) _)
          ((L.contDiff.comp hΘ).differentiable (by simp) _)
          (fun u => by simp [hΘl])).comp (hWinj i (t, v)))
      hd (hv ▸ hreg t c x hx) (hv ▸ hw) (fun v' => hv ▸ hH v')
    have hb0 : b = 0 := slice_hessian_injective hO (hk i) (htO t ht v) hker
      (fun b' => by simpa only [hheight t ht] using hbH b')
    simpa [hb0] using hb.symm

end HandleCalculus.Gamma4
