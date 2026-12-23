/-
The sphere without a disc fills the hole of a surface without a disc.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Trisection.SphereDiagram
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Filling a hole by the sphere

The two stereographic charts of the sphere at the poles are matched by `z ↦ z⁻¹`, so the sphere
without a small disc about one pole is a disc, which fills the hole of a surface without a disc.

## Main results

* `HandleCalculus.DiagramModels.exists_sphere_filling`.
-/

open Set Metric Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The two-sphere. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The stereographic chart of the sphere centred at the pole `(0, 0, s)`, in space. -/
def planePoleVal (s : ℝ) (w : ℂ) : E3 :=
  (1 + w.re ^ 2 + w.im ^ 2)⁻¹ •
    !₂[2 * w.re, s * (2 * w.im), s * (1 - w.re ^ 2 - w.im ^ 2)]

/-- The stereographic chart lies on the sphere. -/
theorem planePoleVal_mem {s : ℝ} (hs : s ^ 2 = 1) (w : ℂ) : planePoleVal s w ∈ S2 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h : 0 < 1 + w.re ^ 2 + w.im ^ 2 := by positivity
  simp [planePoleVal]
  field_simp
  linear_combination (4 * w.im ^ 2 + (1 - w.re ^ 2 - w.im ^ 2) ^ 2) * hs

/-- The stereographic chart of the sphere centred at the pole `(0, 0, s)`. -/
def planePole (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ) : S2 :=
  ⟨planePoleVal s w, planePoleVal_mem hs w⟩

/-- The stereographic projection from the pole `(0, 0, -s)`. -/
def planePoleInv (s : ℝ) (p : S2) : ℂ :=
  ⟨(1 + s * (p : E3) 2)⁻¹ * (p : E3) 0, (1 + s * (p : E3) 2)⁻¹ * (s * (p : E3) 1)⟩

/-- The chart misses the opposite pole. -/
theorem one_add_planePole {s : ℝ} (hs : s ^ 2 = 1) (w : ℂ) :
    1 + s * (planePole s hs w : E3) 2 = 2 / (1 + w.re ^ 2 + w.im ^ 2) := by
  have h : 0 < 1 + w.re ^ 2 + w.im ^ 2 := by positivity
  simp [planePole, planePoleVal]
  field_simp
  linear_combination (1 - w.re ^ 2 - w.im ^ 2) * hs

/-- The projection undoes the chart. -/
theorem planePoleInv_planePole {s : ℝ} (hs : s ^ 2 = 1) (w : ℂ) :
    planePoleInv s (planePole s hs w) = w := by
  have h : 0 < 1 + w.re ^ 2 + w.im ^ 2 := by positivity
  rw [planePoleInv, one_add_planePole, inv_div]
  apply Complex.ext <;> simp [planePole, planePoleVal] <;> field_simp
  linear_combination w.im * hs

/-- The chart undoes the projection off the opposite pole. -/
theorem planePole_planePoleInv {s : ℝ} (hs : s ^ 2 = 1) {p : S2}
    (hp : 0 < 1 + s * (p : E3) 2) : planePole s hs (planePoleInv s p) = p := by
  have h : (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 := by
    have hn := p.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn
    simpa using hn
  have hden : 1 + (planePoleInv s p).re ^ 2 + (planePoleInv s p).im ^ 2 =
      2 / (1 + s * (p : E3) 2) := by
    simp [planePoleInv]
    field_simp
    linear_combination h + ((p : E3) 1 ^ 2 + (p : E3) 2 ^ 2) * hs
  refine Subtype.ext ?_
  change planePoleVal s _ = _
  rw [planePoleVal, hden, inv_div]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planePoleInv] <;> field_simp
  · linear_combination (p : E3) 1 * hs
  · linear_combination (-s) * h +
      (2 * (p : E3) 2 + s * (p : E3) 2 ^ 2 - s * (p : E3) 1 ^ 2) * hs

/-- The chart as a partial diffeomorphism. -/
def planePoleDiffeo (s : ℝ) (hs : s ^ 2 = 1) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ S2 ∞ where
  toFun := planePole s hs
  invFun := planePoleInv s
  source := univ
  target := {p | 0 < 1 + s * (p : E3) 2}
  map_source' w _ := by
    rw [mem_ofPred_eq, one_add_planePole]
    positivity
  map_target' _ _ := mem_univ _
  left_inv' w _ := planePoleInv_planePole hs w
  right_inv' _ hp := planePole_planePoleInv hs hp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn_toFun := by
    have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
    have h : ContDiff ℝ ∞ (planePoleVal s) := by
      refine (((contDiff_const.add (hre.pow 2)).add (him.pow 2)).inv fun w => by positivity).smul
        (contDiff_piLp' 2 fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact (h.contMDiff.codRestrict_sphere (n := 2) (planePoleVal_mem hs)).contMDiffOn
  contMDiffOn_invFun := fun p hp => by
    rw [mem_ofPred_eq] at hp
    have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hd : ContDiffAt ℝ ∞ (fun v : E3 => 1 + s * v 2) (p : E3) := by fun_prop
    have hn : ContDiffAt ℝ ∞
        (fun v : E3 => (⟨(1 + s * v 2)⁻¹ * v 0, (1 + s * v 2)⁻¹ * (s * v 1)⟩ : ℂ)) (p : E3) :=
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (p : E3)
        (((hd.inv hp.ne').mul
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt).prodMk
          ((hd.inv hp.ne').mul (contDiffAt_const.mul
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt)))
    exact (hn.contMDiffAt.comp p (contMDiff_coe_sphere (n := 2) p)).contMDiffWithinAt

/-- The chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_planePole {s : ℝ} (hs : s ^ 2 = 1) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planePole s hs) :=
  fun _ => ⟨planePoleDiffeo s hs, mem_univ _, fun _ _ => rfl⟩

/-- The chart is an open embedding. -/
theorem isOpenEmbedding_planePole {s : ℝ} (hs : s ^ 2 = 1) :
    Topology.IsOpenEmbedding (planePole s hs) :=
  (isLocalDiffeomorph_planePole hs).isLocalHomeomorph.isOpenEmbedding_of_injective fun v w h => by
    rw [← planePoleInv_planePole hs v, h, planePoleInv_planePole hs w]

/-- The charts at the two poles are matched by the inversion. -/
theorem planePole_inv {z : ℂ} (hz : z ≠ 0) :
    planePole 1 (one_pow 2) z⁻¹ = planePole (-1) (by norm_num) z := by
  set N := Complex.normSq z with hN
  have h : 0 < N := Complex.normSq_pos.2 hz
  have hsum : z.re ^ 2 + z.im ^ 2 = N := by rw [hN, Complex.normSq_apply]; ring
  have hden : 1 + (z⁻¹).re ^ 2 + (z⁻¹).im ^ 2 = (N + 1) / N := by
    rw [Complex.inv_re, Complex.inv_im, ← hN]
    field_simp
    linear_combination hsum
  have h1 : 0 < N + 1 := by linarith
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have hden' : 1 + z.re ^ 2 + z.im ^ 2 = N + 1 := by linarith
  simp only [planePole, planePoleVal, hden, hden', inv_div]
  fin_cases i <;> simp [Complex.inv_re, Complex.inv_im, ← hN] <;> field_simp
  linear_combination (-(N + 1)) * hsum

/-- **The sphere fills a hole.** For each disc chart of an oriented surface, composed with the
conjugation if need be, the sphere without a disc is glued by the inversion into the surface without
the disc, and the result is the surface. -/
theorem exists_sphere_filling (S : Manifold.OrientedManifold.{0} (𝓡 2)) {d : ℂ → S.carrier}
    (hd : Topology.IsOpenEmbedding d) (hd' : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) :
    ∃ (e : ℂ → S2) (e₀ : ℂ → S.carrier) (f : S2 → S.carrier),
      Topology.IsOpenEmbedding e ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      Topology.IsOpenEmbedding e₀ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀ ∧
      (∀ r, e₀ '' closedBall 0 r = d '' closedBall 0 r) ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f (e '' closedBall 0 (1 / 2))ᶜ ∧
      (∀ x ∉ e '' closedBall 0 (1 / 2),
        (Manifold.sphereOrientation 2).PreservesAt S.orientation f x) ∧
      InjOn f (e '' closedBall 0 (1 / 2))ᶜ ∧
      e₀ '' closedBall 0 (1 / 2) ⊆ f '' (e '' closedBall 0 (1 / 2))ᶜ ∧
      (∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 2 → f (e z) = e₀ z⁻¹) ∧
      ∀ x ∉ e '' closedBall 0 (1 / 2), f x ∉ e₀ '' closedBall 0 (1 / 2) →
        ∃ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 ∧ e z = x ∧ e₀ z⁻¹ = f x := by
  set q := planePole 1 (one_pow 2) with hq
  have hs : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hL : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
      {g : ℂ → M}, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ g →
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (g ∘ L.symm) := fun {M} _ _ _ hg y =>
    IsLocalDiffeomorphAt.comp (𝓡 2) M (L.symm.toDiffeomorph.isLocalDiffeomorph y) (hg _)
  have hqL := hL (isLocalDiffeomorph_planePole (one_pow 2))
  obtain ⟨w, hw⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    hqL (Manifold.sphereOrientation 2)
  obtain ⟨e₀, he₀, he₀', hball, hor⟩ : ∃ e₀ : ℂ → S.carrier, Topology.IsOpenEmbedding e₀ ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀ ∧
      (∀ r, e₀ '' closedBall 0 r = d '' closedBall 0 r) ∧
      (Manifold.Orientation.ofModel (𝓡 2) w).Preserves S.orientation (e₀ ∘ L.symm) := by
    obtain ⟨v, hv⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) (hL hd')
      S.orientation
    rcases _root_.Orientation.eq_or_eq_neg v w (Fintype.card_fin _) with rfl | rfl
    · exact ⟨d, hd, hd', fun _ => rfl, hv⟩
    have hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (d ∘ Complex.conjCLE) := fun x =>
      IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier
        (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph x) (hd' _)
    refine ⟨d ∘ Complex.conjCLE, hd.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding, hc,
      fun r => ?_, fun z => ?_⟩
    · have : Complex.conjCLE '' closedBall 0 r = closedBall 0 r :=
        (Complex.conjLIE.image_closedBall 0 r).trans (by rw [map_zero])
      rw [image_comp, this]
    · set R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        L.symm.trans (Complex.conjCLE.trans L)
      have hflip : (Manifold.Orientation.ofModel (𝓡 2) w).Preserves
          (-(Manifold.Orientation.ofModel (𝓡 2) w)) R := by
        rw [Manifold.Orientation.preserves_iff]
        intro x
        refine ⟨R.toLinearEquiv, fun u => ?_, ?_⟩
        · rw [mfderiv_eq_fderiv, R.fderiv]
          rfl
        · refine (_root_.Orientation.map_eq_neg_iff_det_neg w _ (Fintype.card_fin _)).2 ?_
          exact ((LinearMap.det_conj _ L.toLinearEquiv).trans Complex.det_conjAe).trans_lt
            (by norm_num)
      rw [← Manifold.Orientation.neg_ofModel] at hv
      rw [show (d ∘ Complex.conjCLE) ∘ L.symm = (d ∘ L.symm) ∘ R from funext fun x => by simp [R]]
      exact Manifold.Orientation.PreservesAt.comp (hv _) (hflip z)
        ((hL hd').contMDiff.mdifferentiableAt (by simp)) (R.differentiableAt.mdifferentiableAt)
  set e := planePole (-1) hs with he
  set κ := planePoleInv 1
  have hmem : ∀ x : S2, x ∉ e '' closedBall 0 (1 / 2) → 0 < 1 + 1 * (x : E3) 2 := fun x hx => by
    by_contra hle
    refine hx ⟨0, mem_closedBall_self (by norm_num), ?_⟩
    have hn := x.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn
    simp only [one_pow] at hn
    have h2 : (x : E3) 2 = -1 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
    rw [h2] at hn
    have h0 : (x : E3) 0 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
    have h1 : (x : E3) 1 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [he, planePole, planePoleVal, h0, h1, h2]
  have hqκ : ∀ x : S2, x ∉ e '' closedBall 0 (1 / 2) → q (κ x) = x := fun x hx =>
    planePole_planePoleInv (one_pow 2) (hmem x hx)
  have hκq : ∀ v, κ (q v) = v := planePoleInv_planePole (one_pow 2)
  have hκ : ∀ x : S2, x ∉ e '' closedBall 0 (1 / 2) →
      IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ κ x := fun x hx =>
    (planePoleDiffeo 1 (one_pow 2)).symm.isLocalDiffeomorphAt _ _ _ (hmem x hx)
  have hκe : ∀ z : ℂ, z ≠ 0 → κ (e z) = z⁻¹ := fun z hz => by
    rw [he, ← planePole_inv hz]
    exact hκq _
  refine ⟨e, e₀, fun x => e₀ (κ x), isOpenEmbedding_planePole hs, isLocalDiffeomorph_planePole hs,
    he₀, he₀', hball, fun x => IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier (hκ x.1 x.2) (he₀' _),
    fun x hx => ?_, fun x hx y hy hxy => ?_, ?_, fun z hz _ => ?_, fun x hx hy => ?_⟩
  · have hx' : (q ∘ L.symm) (L (κ x)) = x :=
      (congrArg q (L.symm_apply_apply _)).trans (hqκ x hx)
    have hcomp : (Manifold.Orientation.ofModel (𝓡 2) w).PreservesAt S.orientation
        ((fun x => e₀ (κ x)) ∘ q ∘ L.symm) (L (κ x)) := by
      rw [show (fun x => e₀ (κ x)) ∘ q ∘ L.symm = e₀ ∘ L.symm from funext fun v => by simp [hκq]]
      exact hor _
    have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun x => e₀ (κ x)) ((q ∘ L.symm) (L (κ x))) := by
      rw [hx']
      exact (he₀'.contMDiff.mdifferentiableAt (by simp)).comp x
        ((hκ x hx).contMDiffAt.mdifferentiableAt (by simp))
    have hfin := Manifold.Orientation.PreservesAt.of_comp_right (hw (L (κ x))) hcomp hmd
      (hqL.contMDiff.mdifferentiableAt (by simp))
    rwa [hx'] at hfin
  · exact (hqκ x hx).symm.trans ((congrArg q (he₀.injective hxy)).trans (hqκ y hy))
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨q v, ?_, congrArg e₀ (hκq v)⟩
    rintro ⟨z, hz, hzv⟩
    rw [mem_closedBall_zero_iff] at hz hv
    rcases eq_or_ne z 0 with rfl | hz0
    · have h1 := one_add_planePole (one_pow 2) v
      rw [← hq, ← hzv, he] at h1
      simp [planePole, planePoleVal] at h1
      have : 0 < 2 / (1 + v.re ^ 2 + v.im ^ 2) := by positivity
      linarith
    · have h1 : z⁻¹ = v := by rw [← hκe z hz0, hzv, hκq]
      have h2 : ‖z‖⁻¹ ≤ 1 / 2 := by rw [← norm_inv, h1]; exact hv
      have h3 : (1 / 2 : ℝ)⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ (norm_pos_iff.2 hz0) hz
      norm_num at h3
      linarith
  · change e₀ (κ (e z)) = e₀ z⁻¹
    rw [hκe z (norm_pos_iff.1 (by linarith))]
  · have hx1 : 1 / 2 < ‖κ x‖ := by
      by_contra hle
      exact hy ⟨κ x, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
    have hz : κ x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hez : e (κ x)⁻¹ = x := by
      rw [he, ← planePole_inv (inv_ne_zero hz), inv_inv]
      exact hqκ x hx
    have hx2 : ‖κ x‖ < 2 := by
      by_contra hle
      refine hx ⟨(κ x)⁻¹, ?_, hez⟩
      rw [mem_closedBall_zero_iff, norm_inv, one_div]
      exact inv_anti₀ two_pos (not_lt.1 hle)
    refine ⟨(κ x)⁻¹, ?_, ?_, hez, by rw [inv_inv]⟩
    · rw [norm_inv, one_div]
      exact inv_strictAnti₀ (norm_pos_iff.2 hz) hx2
    · rw [norm_inv, show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hx1

end HandleCalculus.DiagramModels

end
