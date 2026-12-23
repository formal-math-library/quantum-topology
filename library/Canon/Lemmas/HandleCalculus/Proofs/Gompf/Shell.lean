/-
The link of an axis on which half-sheets end.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HalfPlanes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The link of an axis on which half-sheets end

Finitely many surfaces end on an axis of space and leave it in different directions.  A thin shell
about a short piece of the axis is a product of a disc and a sphere in such a way that each of
the surfaces meets it in the product of the disc and a point.

## Main definitions

* `HandleCalculus.Gompf.shell`: the round shell.
* `HandleCalculus.Gompf.IsHalfSheet`: the surfaces.

## Main results

* `HandleCalculus.Gompf.exists_linkShell`: the shell.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (squash norm_squash_lt injective_squash isLocalDiffeomorph_squash)
open scoped Manifold ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace HandleCalculus.Gompf

/-- A map whose composite with a differentiable map has an injective differential has one. -/
theorem injective_fderiv_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : Injective (fderiv ℝ (g ∘ f) x)) : Injective (fderiv ℝ f x) := by
  rw [fderiv_comp x hg hf] at h
  exact Injective.of_comp h

/-- The sphere of space is the line of complex numbers with a point at infinity, and given points
of it are near the origin. -/
theorem exists_sphereChart {ι : Type*} [Finite ι] {e : ι → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ i, ‖e i‖ = 1) :
    ∃ S : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContDiff ℝ ∞ (fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ z : ℂ, Injective (fderiv ℝ (fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3))) z)) ∧
      ∀ i, ∃ y : ℂ, ‖y‖ < 1 / 8 ∧ (S y : EuclideanSpace ℝ (Fin 3)) = e i := by
  cases nonempty_fintype ι
  obtain ⟨v, hv, hve⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ∀ i, e i ≠ v := by
    have h1 : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Infinite :=
      (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
        norm_num) 0 1).infinite_of_nontrivial
        ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 1 1, by simp, fun h => by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h⟩
    obtain ⟨v, hv, hve⟩ := (h1.sdiff (finite_range e)).nonempty
    exact ⟨v, mem_sphere_zero_iff_norm.1 hv, fun i hi => hve ⟨i, hi⟩⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let L : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Complex.finrank_real_complex, Submodule.finrank_orthogonal_span_singleton (n := 2)
      (norm_ne_zero_iff.1 (hv ▸ one_ne_zero))])
  let w : ι → ℂ := fun i => L.symm (stereoToFun v (e i))
  obtain ⟨r, hr, hw⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, ‖w i‖ < r / 8 := by
    refine ⟨8 * (∑ i, ‖w i‖ + 1), by positivity, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  let A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ := (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')).trans L
  let S := A.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)
  have hS : ∀ z : ℂ, S z = stereoInvFun hv (A z) := fun _ => rfl
  have hd : ContDiff ℝ ∞ fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_stereoInvFunAux.comp ((ℝ ∙ v)ᗮ.subtypeL ∘L (A : ℂ →L[ℝ] (ℝ ∙ v)ᗮ)).contDiff
  have hne : ∀ z : ℂ, innerSL ℝ v (S z : EuclideanSpace ℝ (Fin 3)) ≠ 1 := fun z h => by
    refine stereoInvFun_ne_north_pole hv (A z) (Subtype.ext ?_)
    exact ((inner_eq_one_iff_of_norm_eq_one hv (by simp)).1 h).symm
  refine ⟨S, hd, fun z => ?_, fun i => ⟨r⁻¹ • w i, ?_, ?_⟩⟩
  · refine injective_fderiv_of_comp (g := stereoToFun v) (hd.differentiable (by simp) z) ?_ ?_
    · exact (contDiffOn_stereoToFun.contDiffAt ((isOpen_ne_fun (innerSL ℝ v).continuous
        continuous_const).mem_nhds (hne z))).differentiableAt one_ne_zero
    · have h1 : (stereoToFun v ∘ fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3))) = A :=
        funext fun z => by
          rw [comp_apply, hS, stereo_right_inv]
      rw [h1, ContinuousLinearEquiv.fderiv]
      exact A.injective
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr]
    linarith [hw i]
  · have h1 : A (r⁻¹ • w i) = stereoToFun v (e i) := by
      show L (r • r⁻¹ • w i) = _
      rw [smul_inv_smul₀ hr.ne']
      exact L.apply_symm_apply _
    rw [hS, h1]
    exact congrArg Subtype.val (stereo_left_inv hv (x := ⟨e i, by simp [he]⟩) (hve i))

/-- The line as a coordinate space. -/
def axisEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- The coordinates of a shell about the axis in the half-planes. -/
def shellCoords (x : ℂ) : EuclideanSpace ℝ (Fin 1) × ℝ :=
  (axisEquiv (squash (1 / 8) x).re, Real.exp (squash (1 / 8) x).im)

/-- A shell about the axis. -/
def shell (S : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : ℂ × OnePoint ℂ) :
    CellModel 1 3 :=
  halfPlane (S p.2) (shellCoords p.1)

/-- The shell is close to the unit sphere bundle of a short piece of the axis. -/
theorem norm_shellCoords_le (x : ℂ) :
    ‖(shellCoords x).1‖ ≤ 1 / 8 ∧ (shellCoords x).2 ∈ Icc (7 / 8 : ℝ) (8 / 7) := by
  have h1 := (norm_squash_lt (r := 1 / 8) (by norm_num) x).le
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
  refine ⟨?_, ?_, ?_⟩
  · exact (axisEquiv.norm_map _).trans_le ((Complex.abs_re_le_norm _).trans h1)
  · show 7 / 8 ≤ Real.exp _
    linarith [Real.add_one_le_exp (squash (1 / 8) x).im]
  · show Real.exp _ ≤ _
    have h3 := Real.add_one_le_exp (-(squash (1 / 8) x).im)
    rw [Real.exp_neg] at h3
    have h4 : 7 / 8 ≤ (Real.exp (squash (1 / 8) x).im)⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h4
    exact h4.trans (by norm_num)

/-- The shell is a product of a disc and a sphere. -/
theorem isOpenEmbedding_shell (S : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsOpenEmbedding (shell S) := by
  have hs := isLocalDiffeomorph_squash (E := ℂ) (r := 1 / 8) (by norm_num)
  have h1 : IsOpenEmbedding (squash (1 / 8) : ℂ → ℂ) := .of_continuous_injective_isOpenMap
    hs.contMDiff.continuous (injective_squash (by norm_num)) hs.isOpenMap
  let H : ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      EuclideanSpace ℝ (Fin 1) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    ((Complex.equivRealProdCLM.toHomeomorph.trans (axisEquiv.toHomeomorph.prodCongr
      Real.expOrderIso.toHomeomorph)).prodCongr (Homeomorph.refl _)).trans
      ((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr
        ((Homeomorph.prodComm _ _).trans (homeomorphUnitSphereProd _).symm)))
  exact (IsOpenEmbedding.id.prodMap isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
    (H.isOpenEmbedding.comp (h1.prodMap S.isOpenEmbedding))

/-- The shell is smooth. -/
theorem contDiff_shell {S : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hS : ContDiff ℝ ∞ fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3))) :
    ContDiff ℝ ∞ fun p : ℂ × ℂ => shell S (p.1, p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (squash (1 / 8) p.1 : ℂ) :=
    (isLocalDiffeomorph_squash (by norm_num)).contMDiff.contDiff.comp contDiff_fst
  exact (axisEquiv.contDiff.comp (Complex.reCLM.contDiff.comp h1)).prodMk
    ((Complex.imCLM.contDiff.comp h1).exp.smul (hS.comp contDiff_snd))

/-- The differentials of the shell are injective. -/
theorem injective_fderiv_shell {S : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hS : ContDiff ℝ ∞ fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3)))
    (hS' : ∀ z : ℂ, Injective (fderiv ℝ (fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3))) z))
    (p : ℂ × ℂ) : Injective (fderiv ℝ (fun p : ℂ × ℂ => shell S (p.1, p.2)) p) := by
  let g : CellModel 1 3 → ℂ × EuclideanSpace ℝ (Fin 3) := fun v =>
    (Complex.equivRealProdCLM.symm (axisEquiv.symm v.1, Real.log ‖v.2‖), ‖v.2‖⁻¹ • v.2)
  have hn : ∀ p : ℂ × ℂ, ‖(shell S (p.1, p.2)).2‖ = (shellCoords p.1).2 := fun p => by
    show ‖(shellCoords p.1).2 • (S p.2 : EuclideanSpace ℝ (Fin 3))‖ = _
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  have hn0 : (shell S (p.1, p.2)).2 ≠ 0 := norm_ne_zero_iff.1 ((hn p).trans_ne (Real.exp_pos _).ne')
  have hg : DifferentiableAt ℝ g (shell S (p.1, p.2)) := by
    have h1 : DifferentiableAt ℝ (fun v : CellModel 1 3 => ‖v.2‖) (shell S (p.1, p.2)) :=
      differentiableAt_snd.norm ℝ hn0
    exact (Complex.equivRealProdCLM.symm.differentiableAt.comp _
      ((axisEquiv.symm.differentiableAt.comp _ differentiableAt_fst).prodMk
        (h1.log (norm_ne_zero_iff.2 hn0)))).prodMk
      ((h1.inv (norm_ne_zero_iff.2 hn0)).smul differentiableAt_snd)
  refine injective_fderiv_of_comp ((contDiff_shell hS).differentiable (by simp) p) hg ?_
  have h1 : (g ∘ fun p : ℂ × ℂ => shell S (p.1, p.2)) =
      Prod.map (squash (1 / 8)) fun z : ℂ => (S z : EuclideanSpace ℝ (Fin 3)) := funext fun p => by
    refine Prod.ext ?_ ?_
    · show Complex.equivRealProdCLM.symm (axisEquiv.symm (shellCoords p.1).1, Real.log _) = _
      rw [hn]
      show Complex.equivRealProdCLM.symm (axisEquiv.symm (axisEquiv _), Real.log (Real.exp _)) = _
      rw [axisEquiv.symm_apply_apply, Real.log_exp]
      rfl
    · show ‖(shell S (p.1, p.2)).2‖⁻¹ • (shellCoords p.1).2 • (S p.2 : EuclideanSpace ℝ (Fin 3)) = _
      rw [hn]
      exact inv_smul_smul₀ (Real.exp_pos _).ne' _
  have h2 := isLocalDiffeomorph_squash (E := ℂ) (r := 1 / 8) (by norm_num)
  have h3 : Injective (fderiv ℝ (squash (1 / 8) : ℂ → ℂ) p.1) := by
    rw [← mfderiv_eq_fderiv]
    exact ((h2 p.1).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [h1, ((h2.contMDiff.contDiff.differentiable (by simp) p.1).hasFDerivAt.prodMap p
    (hS.differentiable (by simp) p.2).hasFDerivAt).fderiv]
  exact h3.prodMap (hS' p.2)

/-- Near the origin `X` is a surface with an edge through the origin, parametrised by `F`, which is
tangent there to the half-plane that leaves the axis in the direction `e`.  The edge touches the
axis at the origin and need not stay on it. -/
structure IsHalfSheet (X : Set (CellModel 1 3)) (e : EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3) : Prop where
  norm_eq : ‖e‖ = 1
  map_zero : F 0 = 0
  exists_lipschitzOnWith : ∀ c : ℝ≥0, 0 < c → ∃ δ > 0,
    LipschitzOnWith c (fun q => F q - halfPlane e q) (ball 0 δ ∩ {q | 0 ≤ q.2})
  contDiffAt : ∀ᶠ q in 𝓝 0, 0 < q.2 → ContDiffAt ℝ ∞ F q
  mem : ∀ᶠ q in 𝓝 0, 0 ≤ q.2 → F q ∈ X
  exists_eq : ∀ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1) × ℝ),
    ∀ᶠ v in 𝓝 0, v ∈ X → ∃ q ∈ U, 0 ≤ q.2 ∧ F q = v

namespace IsHalfSheet

variable {X : Set (CellModel 1 3)} {e : EuclideanSpace ℝ (Fin 3)}
  {F : EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3}

/-- A half-sheet is close to its half-plane. -/
theorem norm_sub_le (h : IsHalfSheet X e F) {c : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hc : LipschitzOnWith c (fun q => F q - halfPlane e q) (ball 0 δ ∩ {q | 0 ≤ q.2}))
    {q : EuclideanSpace ℝ (Fin 1) × ℝ} (hq : q ∈ ball 0 δ) (hq0 : 0 ≤ q.2) :
    ‖F q - halfPlane e q‖ ≤ c * ‖q‖ := by
  have h1 := hc.norm_sub_le (x := q) ⟨hq, hq0⟩ (y := 0) ⟨mem_ball_self hδ, le_refl (0 : ℝ)⟩
  simpa [h.map_zero] using h1

/-- The points of a half-sheet near the origin have small coordinates. -/
theorem exists_norm_le (h : IsHalfSheet X e F) :
    ∀ᶠ v in 𝓝 0, v ∈ X → ∃ q, ‖q‖ ≤ 2 * ‖v‖ ∧ 0 ≤ q.2 ∧ F q = v := by
  obtain ⟨δ, hδ, hc⟩ := h.exists_lipschitzOnWith (1 / 2) (by norm_num)
  filter_upwards [h.exists_eq _ (ball_mem_nhds 0 hδ)] with v hv hvX
  obtain ⟨q, hq, hq0, rfl⟩ := hv hvX
  refine ⟨q, ?_, hq0, rfl⟩
  have h1 := h.norm_sub_le hδ hc hq hq0
  have h2 : ‖q‖ ≤ ‖halfPlane e q‖ := by
    conv_lhs => rw [← planeCoords_halfPlane h.norm_eq q]
    exact norm_planeCoords_le h.norm_eq _
  have h3 := norm_sub_norm_le (halfPlane e q) (F q)
  rw [norm_sub_rev] at h3
  have h4 : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  rw [h4] at h1
  linarith

end IsHalfSheet

/-- **The link of an axis with half-sheets.** -/
theorem exists_linkShell {ι : Type*} [Finite ι] {X : ι → Set (CellModel 1 3)}
    {e : ι → EuclideanSpace ℝ (Fin 3)} {F : ι → EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3}
    (h : ∀ i, IsHalfSheet (X i) (e i) (F i)) (hi : Injective e) {O : Set (CellModel 1 3)}
    (hO : O ∈ 𝓝 0) :
    ∃ κ : ℂ × OnePoint ℂ → CellModel 1 3, IsOpenEmbedding κ ∧ range κ ⊆ O ∧
      (∀ p, (κ p).2 ≠ 0) ∧ ContDiff ℝ ∞ (fun p : ℂ × ℂ => κ (p.1, p.2)) ∧
      (∀ p, Injective (fderiv ℝ (fun p : ℂ × ℂ => κ (p.1, p.2)) p)) ∧
      ∀ i, ∃ y : ℂ, ‖y‖ < 1 / 8 ∧ ∀ x z, κ (x, z) ∈ X i ↔ z = y := by
  obtain ⟨S, hS, hS', hSe⟩ := exists_sphereChart fun i => (h i).norm_eq
  obtain ⟨c, hc, hΘ⟩ := exists_homeomorph_halfPlanes (fun i => (h i).norm_eq) hi
  choose δ hδ hF using fun i => (h i).exists_lipschitzOnWith (min c (1 / 32)) (by positivity)
  choose r hr hrF using fun i => Metric.eventually_nhds_iff_ball.1 ((h i).contDiffAt.and (h i).mem)
  choose ε hε hεF using fun i => Metric.eventually_nhds_iff_ball.1 (h i).exists_norm_le
  obtain ⟨η, hη, hηO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l ∈ Ioc 0 (η / 4) ∧
      ∀ i, l ∈ Ioc 0 (δ i / 4) ∧ l ∈ Ioc 0 (r i / 4) ∧ l ∈ Ioc 0 (ε i / 4) :=
    (Eventually.and (Ioc_mem_nhdsGT (by positivity)) (eventually_all.2 fun i =>
      Eventually.and (Ioc_mem_nhdsGT (div_pos (hδ i) four_pos)) (Eventually.and
        (Ioc_mem_nhdsGT (div_pos (hr i) four_pos))
        (Ioc_mem_nhdsGT (div_pos (hε i) four_pos))))).exists
  have hl0 : 0 < l := hl.1.1
  have hlq : ∀ q : EuclideanSpace ℝ (Fin 1) × ℝ, 0 ≤ q.2 → 0 ≤ (l • q).2 := fun q hq =>
    mul_nonneg hl0.le hq
  have hlb : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ℝ} {q : E}, l ≤ ρ / 4 →
      q ∈ ball 0 4 → l • q ∈ ball 0 ρ := fun {E} _ _ {ρ} {q} hρ hq => by
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    calc l * ‖q‖ < l * 4 := by gcongr
      _ ≤ ρ := by linarith
  -- the scaled half-sheets
  let F' : ι → EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3 := fun i q => l⁻¹ • F i (l • q)
  have hF'L : ∀ i q, F' i q - halfPlane (e i) q = l⁻¹ • (F i (l • q) - halfPlane (e i) (l • q)) :=
    fun i q => by
      rw [smul_sub, map_smul, inv_smul_smul₀ hl0.ne']
  have hF'c : ∀ i, LipschitzOnWith (min c (1 / 32)) (fun q => F' i q - halfPlane (e i) q)
      (ball 0 4 ∩ {q | 0 ≤ q.2}) := fun i => LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => by
    rw [dist_eq_norm, dist_eq_norm, hF'L, hF'L, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_le_iff₀ hl0]
    refine ((hF i).norm_sub_le ⟨hlb (hl.2 i).1.2 hq.1, hlq q hq.2⟩
      ⟨hlb (hl.2 i).1.2 hq'.1, hlq q' hq'.2⟩).trans_eq ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl0.le]
    ring
  obtain ⟨Θ, hΘ8, hΘs, hΘi, hΘF⟩ := hΘ F' (fun i => by simp [F', (h i).map_zero])
    (fun i => (hF'c i).weaken (min_le_left _ _)) fun i q hq hq0 => by
      have h1 := (hrF i _ (hlb (hl.2 i).2.1.2 hq)).1 (mul_pos hl0 hq0)
      exact (h1.comp q (contDiff_const_smul l).contDiffAt).const_smul l⁻¹
  have hs2 : ∀ p, ‖(shell S p).2‖ = (shellCoords p.1).2 := fun p => by
    show ‖(shellCoords p.1).2 • (S p.2 : EuclideanSpace ℝ (Fin 3))‖ = _
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  have hΘn : ∀ p, ‖Θ (shell S p)‖ ≤ 3 / 2 := fun p => by
    have h1 : ‖shell S p‖ ≤ 8 / 7 := max_le ((norm_shellCoords_le p.1).1.trans (by norm_num))
      ((hs2 p).trans_le (norm_shellCoords_le p.1).2.2)
    have h2 := norm_sub_norm_le (Θ (shell S p)) (shell S p)
    linarith [hΘ8 (shell S p)]
  have hd := contDiff_shell hS
  refine ⟨fun p => l • Θ (shell S p), (Homeomorph.smulOfNeZero l hl0.ne').isOpenEmbedding.comp
    (Θ.isOpenEmbedding.comp (isOpenEmbedding_shell S)), ?_, fun p h0 => ?_,
    (hΘs.comp hd).const_smul l, fun p => ?_, fun i => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hηO (hlb hl.1.2 (mem_ball_zero_iff.2 ((hΘn p).trans_lt (by norm_num))))
  · have h1 : (Θ (shell S p)).2 = 0 := (smul_eq_zero_iff_right hl0.ne').1 h0
    have h2 := (norm_snd_le _).trans (hΘ8 (shell S p))
    rw [Prod.snd_sub, h1, zero_sub, norm_neg, hs2] at h2
    linarith [(norm_shellCoords_le p.1).2.1]
  · have h1 : HasFDerivAt (fun p : ℂ × ℂ => l • Θ (shell S (p.1, p.2))) _ p :=
      ((hΘs.differentiable (by simp) _).hasFDerivAt.comp p
        (hd.differentiable (by simp) p).hasFDerivAt).const_smul l
    rw [h1.fderiv]
    exact (smul_right_injective _ hl0.ne').comp ((hΘi _).comp (injective_fderiv_shell hS hS' p))
  · obtain ⟨y, hy, hye⟩ := hSe i
    refine ⟨y, hy, fun x z => ⟨fun hz => ?_, ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := norm_shellCoords_le x
      obtain ⟨q', hq', hq0', hqF⟩ := hεF i _ (hlb (hl.2 i).2.2.2
        (mem_ball_zero_iff.2 ((hΘn (x, z)).trans_lt (by norm_num)))) hz
      obtain ⟨q, rfl⟩ : ∃ q, q' = l • q := ⟨l⁻¹ • q', (smul_inv_smul₀ hl0.ne' q').symm⟩
      have hq0 : 0 ≤ q.2 := nonneg_of_mul_nonneg_right hq0' hl0
      have hq : ‖q‖ ≤ 3 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hl0.le, mul_left_comm] at hq'
        linarith [le_of_mul_le_mul_left hq' hl0, hΘn (x, z)]
      have hF'q : F' i q = Θ (shell S (x, z)) := by
        show l⁻¹ • F i (l • q) = _
        rw [hqF, inv_smul_smul₀ hl0.ne']
      have h4 : ‖F' i q - halfPlane (e i) q‖ ≤ 1 / 32 * 3 := by
        have h5 := (hF'c i).norm_sub_le (x := q)
          ⟨mem_ball_zero_iff.2 (hq.trans_lt (by norm_num)), hq0⟩ (y := 0)
          ⟨mem_ball_self four_pos, le_refl (0 : ℝ)⟩
        have h6 : F' i 0 = 0 := by simp [F', (h i).map_zero]
        rw [h6, map_zero, sub_zero, sub_zero, sub_zero] at h5
        refine h5.trans (mul_le_mul ?_ hq (norm_nonneg _) (by norm_num))
        exact_mod_cast min_le_right c (1 / 32)
      have h5 : ‖halfPlane (e i) q - shell S (x, z)‖ ≤ 1 / 4 := by
        have h6 := norm_sub_le_norm_sub_add_norm_sub (halfPlane (e i) q) (F' i q) (shell S (x, z))
        rw [norm_sub_rev] at h4
        rw [hF'q] at h6 h4
        linarith [hΘ8 (shell S (x, z))]
      have h6 : ‖q.1‖ ≤ 1 / 2 := by
        have h7 : ‖q.1 - (shellCoords x).1‖ ≤ 1 / 4 := (norm_fst_le _).trans h5
        linarith [norm_sub_norm_le q.1 (shellCoords x).1]
      have h8 : |q.2 - (shellCoords x).2| ≤ 1 / 4 := by
        have h9 : ‖q.2 • e i - (shell S (x, z)).2‖ ≤ 1 / 4 := (norm_snd_le _).trans h5
        have h10 := (abs_norm_sub_norm_le _ _).trans h9
        rwa [norm_smul, (h i).norm_eq, mul_one, hs2, Real.norm_of_nonneg hq0] at h10
      rw [abs_le] at h8
      have h9 : halfPlane (e i) q = shell S (x, z) := Θ.injective (by
        rw [hΘF i q h6 ⟨by linarith, by linarith⟩, hF'q])
      have h10 : q.2 • e i = (shellCoords x).2 • (S z : EuclideanSpace ℝ (Fin 3)) :=
        congrArg Prod.snd h9
      have h11 : q.2 = (shellCoords x).2 := by
        have := congrArg norm h10
        rwa [norm_smul, norm_smul, (h i).norm_eq, norm_eq_of_mem_sphere, mul_one, mul_one,
          Real.norm_of_nonneg hq0, Real.norm_of_nonneg (by linarith)] at this
      rw [h11, ← hye] at h10
      exact S.injective (Subtype.ext (smul_right_injective _ (by linarith : (shellCoords x).2 ≠ 0)
        h10.symm))
    · rintro rfl
      obtain ⟨h1, h2, h3⟩ := norm_shellCoords_le x
      have h4 : shell S (x, y) = halfPlane (e i) (shellCoords x) := by
        rw [← hye]
        rfl
      have h5 : Θ (shell S (x, y)) = F' i (shellCoords x) := by
        rw [h4]
        exact hΘF i _ (h1.trans (by norm_num)) ⟨by linarith, by linarith⟩
      show l • Θ (shell S (x, y)) ∈ X i
      rw [h5]
      show l • l⁻¹ • F i (l • shellCoords x) ∈ X i
      rw [smul_inv_smul₀ hl0.ne']
      refine (hrF i _ (hlb (hl.2 i).2.1.2 (mem_ball_zero_iff.2 (max_lt ?_ ?_)))).2 (hlq _ ?_)
      · linarith
      · rw [Real.norm_of_nonneg (by linarith)]
        linarith
      · linarith

end HandleCalculus.Gompf
