/-
The bundle over the sphere which consists of two discs.
-/
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallBundle

/-!
# The sphere of two discs and the wall

The unit sphere consists of two discs.  A line over its product with the torus which turns once in
the second disc gives the bundle of the wall.  The isomorphism lies over an isometry of the sphere
which takes the third axis to the first one.

## Main definitions

* `FurtherProofs.InstantonKnot.poleTurn`: the isometry.
* `FurtherProofs.InstantonKnot.wallTurn`: its product with the torus.

## Main results

* `FurtherProofs.InstantonKnot.IsTwoDiscs.isPositive_wallTurn`: it keeps the orientation.
* `FurtherProofs.InstantonKnot.IsTwoDiscs.exists_isCovered_wallTurn`: the isomorphism of the
  bundles.
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Manifold Metric Filter
open Manifold (FlatTorus)
open SphereFourDiscs

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {K : Type*} [TopologicalSpace K] [ChartedSpace H'' K]
  [IsManifold I'' ∞ K] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {T'' : MetricFrame I'' K n}

/-- A map keeps the orientation if its composite with another one does so. -/
private theorem exists_matrix_of_comp {k : OpenPartialHomeomorph N M} (hk : T'.IsPositive T k)
    {x : N} (hx : x ∈ k.source) {f : M → K} (hf : MDifferentiableAt I I'' f (k x))
    {g : N → K} (hg : f ∘ k =ᶠ[𝓝 x] g) {C : Matrix (Fin n) (Fin n) ℝ} (hC : 0 < C.det)
    (h : ∀ i, mfderiv I' I'' g x (T'.frame i x) = ∑ l, C i l • T''.frame l (g x)) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
      ∀ i, mfderiv I I'' f (k x) (T.frame i (k x)) = ∑ l, B i l • T''.frame l (f (k x)) := by
  obtain ⟨B, hB, hB'⟩ := hk.exists_matrix x hx
  have h1 := mfderiv_comp x hf ((hk.contMDiffAt hx).mdifferentiableAt (by simp))
  have h' (i) : mfderiv I' I'' (f ∘ k) x (T'.frame i x) = ∑ l, C i l • T''.frame l (f (k x)) := by
    rw [hg.mfderiv_eq, show f (k x) = g x from hg.self_of_nhds]
    exact h i
  refine ⟨B⁻¹ * C, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.2 hB) hC
  · have h2 : T.frame i (k x) = ∑ m, B⁻¹ i m • mfderiv I' I k x (T'.frame m x) := by
      simp only [hB']
      rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ hB.ne'.isUnit]
      simp [Matrix.one_apply]
    rw [h2, map_sum, sum_mul_smul]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·)
      ((congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I'' (f (k x)) => L (T'.frame m x))
        h1).symm.trans (h' m)))

end General

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- The unit sphere. -/
private abbrev Sph : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The isometry `(x₀, x₁, x₂) ↦ (x₂, x₀, -x₁)` of space. -/
def poleTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.toLinearIsometryEquiv ⟨{
    toFun := fun x => !₂[x 2, x 0, -x 1]
    map_add' := fun x y => by
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := fun c x => by
      ext i
      fin_cases i <;> simp }, fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
        ring_nf⟩ rfl

theorem poleTurn_apply (x : EuclideanSpace ℝ (Fin 3)) : poleTurn x = !₂[x 2, x 0, -x 1] := rfl

/-- The isometry as a diffeomorphism of the sphere. -/
private def turn : Sph ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sph :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  { toEquiv := sphereEquiv poleTurn
    contMDiff_toFun := (contMDiff_sphereEquiv (n := 2) poleTurn).of_le le_top
    contMDiff_invFun := (contMDiff_sphereEquiv (n := 2) poleTurn.symm).of_le le_top }

/-- The isometry of the sphere, times the torus. -/
def wallTurn : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :=
  turn.toHomeomorph.toOpenPartialHomeomorph.prod (.refl _)

theorem wallTurn_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    wallTurn p = (sphereEquiv poleTurn p.1, p.2) := rfl

theorem source_wallTurn : wallTurn.source = univ := univ_prod_univ

private theorem contMDiff_wallTurn :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ wallTurn :=
  turn.contMDiff.prodMap contMDiff_id

private theorem contMDiff_wallTurn_symm :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ wallTurn.symm :=
  turn.symm.contMDiff.prodMap contMDiff_id

variable {r : ℝ} {S : HoledMetric oneDisc 0 r 1} {S' : HoledMetric oneDisc 0 r (-1)}
  {a a' : holedSurface oneDisc 0 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {γ : ℝ × FlatTorus 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : IsTwoDiscs S S' a a' γ)
include h

/-- The first disc in the coordinate of the projective line. -/
private theorem exists_matrix_left (hr : 0 < r) {p : ℝ × FlatTorus 1} (hp : -2 < p.1) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ, 0 < C.det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun x => turn (a x)) (S.map p) (S.frame.frame i (S.map p)) =
        ∑ l, C i l • roundSphere.frame l (turn (a (S.map p))) := by
  obtain ⟨φ, c, -, hφ, -, hφ', hφ'', -⟩ := exists_hopfCoordinate
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  let g (t : ℝ) : ℝ := -(r * holeRadius t)
  let ρ (q : ℝ × FlatTorus 1) : ℂ := ringPoint (-1) (g q.1, q.2)
  have h1 {q : ℝ × FlatTorus 1} (hq : -2 < q.1) : turn (a (S.map q)) = φ (ρ q) := by
    obtain ⟨t, y⟩ := q
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    refine Subtype.ext ?_
    show poleTurn (a (S.map (t, FlatTorus.proj y))).1 = _
    have h2 : ρ (t, FlatTorus.proj y) =
        Complex.exp (g t + (2 * Real.pi * y 0 : ℝ) * Complex.I) :=
      (ringPoint_proj hε _ _).trans (congrArg Complex.exp (by push_cast; ring))
    have h3 : ‖Complex.exp (g t + (2 * Real.pi * y 0 : ℝ) * Complex.I)‖ = Real.exp (g t) := by
      simp [Complex.norm_exp]
    rw [h.left_apply t y hq, hφ', h2, h3, Complex.exp_re, Complex.exp_im, poleTurn_apply, mercator,
      Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    have h4 := Real.exp_pos (g t)
    ext j
    fin_cases j <;> simp [g, Real.exp_neg] <;> field_simp
  set z := ρ p
  have hS : p ∈ S.map.source := (S.mem_source p).2 (by linarith)
  have hg (t : ℝ) : HasDerivAt g (-(r * deriv holeRadius t)) t :=
    (((contDiff_holeRadius.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul r).neg
  have hρ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ρ p :=
    ((contMDiff_ringPoint hε).mdifferentiableAt (by simp)).comp p
      (((hg p.1).differentiableAt.mdifferentiableAt.comp p mdifferentiableAt_fst).prodMk
        mdifferentiableAt_snd)
  obtain ⟨h2, h3⟩ := frameDeriv_ringPoint_comp hε (hg p.1).differentiableAt hρ
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun x => turn (a x)) (S.map p) :=
    (h.isLocalDiffeomorph_left _).comp _ _ (turn.isLocalDiffeomorph _)
  let w (i : Fin 2) : ℂ := c z * frameDeriv (unitTorus 1).cylinder.frame i ρ p
  have h4 (i : Fin 2) : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun x => turn (a x)) (S.map p)
      (S.frame.frame i (S.map p)) = (w i).re • roundSphere.frame 0 (turn (a (S.map p))) +
        (w i).im • roundSphere.frame 1 (turn (a (S.map p))) := by
    have h5 : (fun x => turn (a x)) ∘ S.map =ᶠ[𝓝 p] φ ∘ ρ := by
      filter_upwards [S.map.open_source.mem_nhds hS] with q hq
      exact h1 (by simpa using (S.mem_source q).1 hq)
    have h6 := mfderiv_comp p (hψ.mdifferentiableAt (by simp))
      ((S.isIdentification.contMDiffAt hS).mdifferentiableAt (by simp))
    have h7 := mfderiv_comp p (hφ.mdifferentiableAt (by simp)) hρ
    rw [h5.mfderiv_eq, h7] at h6
    rw [← S.isIdentification.mfderiv_frame i p hS, h1 hp]
    exact (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      L ((unitTorus 1).cylinder.frame i p)) h6).symm.trans (hφ'' _ _)
  have h5 : w 0 = (-(r * deriv holeRadius p.1) : ℝ) * (c z * z) := by
    rw [← (hg p.1).deriv]
    exact (congrArg (c z * ·) h2).trans (mul_left_comm _ _ _)
  have h6 : w 1 = (2 * Real.pi : ℝ) * Complex.I * (c z * z) := by
    refine (congrArg (c z * ·) h3).trans ((mul_left_comm _ _ _).trans ?_)
    push_cast
    ring
  have h7 : c z * z ≠ 0 := fun h7 => by
    obtain ⟨b, hb⟩ := S.frame.exists_basis_eq_frame (S.map p)
    have h8 := h4 0
    rw [h5, h7, mul_zero, ← hb] at h8
    refine b.ne_zero 0 ((hψ.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1
      (h8.trans ?_))
    rw [Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero]
  refine ⟨.of fun i => ![(w i).re, (w i).im], ?_, fun i => (h4 i).trans ?_⟩
  · have h8 : 0 < -(r * deriv holeRadius p.1) := by
      have := mul_pos_of_neg_of_neg (deriv_holeRadius_neg p.1) (neg_lt_zero.2 hr)
      linarith
    have h9 := mul_pos (mul_pos h8 Real.two_pi_pos) (Complex.normSq_pos.2 h7)
    rw [Complex.normSq_apply] at h9
    rw [Matrix.det_fin_two]
    generalize c z * z = u at *
    simp [h5, h6]
    linarith
  · rw [Fin.sum_univ_two]
    rfl

omit h in
/-- The same, times the torus. -/
private theorem exists_matrix_prod {f : holedSurface oneDisc 0 → Sph} {x : holedSurface oneDisc 0}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) f x) {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : ∀ i, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f x (S.frame.frame i x) =
      ∑ l, C i l • roundSphere.frame l (f x)) (q : FlatTorus 2) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (Prod.map f id) (x, q)
      ((S.frame.prod squareTorus).frame i (x, q)) =
        ∑ l, productTurn C (1 : Matrix (Fin 2) (Fin 2) ℝ) i l • wallFrame.frame l (f x, q) := by
  have h1 : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (Prod.map f id) (x, q) =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f x).prodMap (mfderiv (𝓡 2) (𝓡 2) id q) :=
    mfderiv_prodMap hf mdifferentiableAt_id
  rw [mfderiv_id] at h1
  refine (congrArg (fun A : TangentSpace (𝓘(ℝ, ℂ).prod (𝓡 2)) (x, q) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      A ((S.frame.prod squareTorus).frame i (x, q))) h1).trans (Eq.trans ?_
        (sum_smul_productFrame (e := roundSphere.frame) (e' := squareTorus.frame) _ (f x, q)).symm)
  refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i
  · refine (congrArg _ (productFrame_castAdd S.frame.frame squareTorus.frame i (x, q))).trans ?_
    simp only [productTurn_castAdd_castAdd, productTurn_castAdd_natAdd]
    refine Prod.ext (hC i) ?_
    show (0 : EuclideanSpace ℝ (Fin 2)) = ∑ j, (0 : ℝ) • (squareTorus.frame j q : _)
    exact (Finset.sum_eq_zero fun j _ => zero_smul ℝ _).symm
  · refine (congrArg _ (productFrame_natAdd S.frame.frame squareTorus.frame i (x, q))).trans ?_
    simp only [productTurn_natAdd_castAdd, productTurn_natAdd_natAdd]
    refine Prod.ext ((map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f x)).trans ?_) ?_
    · show (0 : EuclideanSpace ℝ (Fin 2)) = ∑ l, (0 : ℝ) • (roundSphere.frame l (f x) : _)
      exact (Finset.sum_eq_zero fun l _ => zero_smul ℝ _).symm
    · show (squareTorus.frame i q : EuclideanSpace ℝ (Fin 2)) =
        ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j • (squareTorus.frame j q : _)
      simp [Matrix.one_apply, ite_smul]

/-- **The isometry keeps the orientation** if the first disc has the orientation of its metric. -/
theorem IsTwoDiscs.isPositive_wallTurn (hr : 0 < r)
    {T' : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface oneDisc 0 × FlatTorus 2) 4}
    (hT' : T'.frame = (S.frame.prod squareTorus).frame)
    {T : MetricFrame ((𝓡 2).prod (𝓡 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) 4}
    {k : OpenPartialHomeomorph (holedSurface oneDisc 0 × FlatTorus 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)} (hk : T'.IsPositive T k)
    (hk' : ∀ p, p.1 ∉ S.map '' {p | 0 < p.1} → p ∈ k.source ∧ k p = (a p.1, p.2)) (s : ℝ) :
    T.IsPositive (wallMetric s) wallTurn := by
  have := isConnected_iff_connectedSpace.1 (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  let p : ℝ × FlatTorus 1 := (-1, 0)
  have hp : p ∈ S.map.source := (S.mem_source p).2 (by norm_num [p])
  have h1 : ∀ᶠ x in 𝓝 (S.map p), x ∉ S.map '' {p | 0 < p.1} := by
    have h1 : IsOpen (S.map '' (S.map.source ∩ {p | p.1 < 0})) :=
      S.map.isOpen_image_of_subset_source
        (S.map.open_source.inter (isOpen_lt continuous_fst continuous_const)) inter_subset_left
    filter_upwards [h1.mem_nhds ⟨p, ⟨hp, by norm_num [p]⟩, rfl⟩]
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩ ⟨q', hq'' : 0 < q'.1, h2⟩
    rw [S.map.injOn ((S.mem_source q').2 (by linarith)) hq h2] at hq''
    exact hq''.not_gt hq'
  have h2 : ∀ᶠ x in 𝓝 (S.map p, (0 : FlatTorus 2)), x ∈ k.source ∧ k x = (a x.1, x.2) :=
    (continuous_fst.tendsto (S.map p, (0 : FlatTorus 2))).eventually h1 |>.mono fun x => hk' x
  have hx := h2.self_of_nhds.1
  obtain ⟨C, hC, hC'⟩ := exists_matrix_left h hr (p := p) (by norm_num [p])
  have hψ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (fun x => turn (a x)) (S.map p) :=
    ((h.isLocalDiffeomorph_left _).comp _ _ (turn.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
  have h3 : wallTurn ∘ k =ᶠ[𝓝 (S.map p, 0)] Prod.map (fun x => turn (a x)) id :=
    h2.mono fun x hx => congrArg wallTurn hx.2
  have h4 : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧ ∀ i,
      mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) wallTurn (k (S.map p, 0))
        (T.frame i (k (S.map p, 0))) =
          ∑ l, B i l • wallFrame.frame l (wallTurn (k (S.map p, 0))) := by
    refine exists_matrix_of_comp hk hx (contMDiff_wallTurn.mdifferentiable (by simp) _) h3
      (C := productTurn C (1 : Matrix (Fin 2) (Fin 2) ℝ)) ?_ fun i => ?_
    · rwa [productTurn, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        mul_one]
    · rw [hT']
      exact exists_matrix_prod hψ hC' 0 i
  have h6 : T.IsPositive wallFrame wallTurn :=
    MetricFrame.isPositive_of_preconnectedSpace contMDiff_wallTurn
      contMDiff_wallTurn_symm.contMDiffOn source_wallTurn h4
  have h7 := h6.trans (wallFrame.isPositive_stretch (wallStretch s)).symm
  rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h7

omit h in
/-- The lines which are not the opposite ones. -/
private theorem mul_sphereLine_ne_zero {x : Sph} {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : (P = .single 0 0 1 ∧ 0 ≤ x.1 2) ∨ (P = .single 1 1 1 ∧ x.1 2 ≤ 0) ∨
      ∃ α ∈ Icc 0 (Real.pi / 2), ∃ ρ y : ℝ, x.1 = mercator ρ y ∧
        ProjectsOnto P ![Real.cos α, Complex.exp (2 * Real.pi * y * Complex.I) * Real.sin α]) :
    P * sphereLine (sphereEquiv poleTurn x) ≠ 0 := by
  have h1 : sphereLine (sphereEquiv poleTurn x) =
      (!![(1 + x.1 2) / 2, (x.1 0 + x.1 1 * Complex.I) / 2;
        (x.1 0 - x.1 1 * Complex.I) / 2, (1 - x.1 2) / 2] : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [sphereLine, poleTurn_apply, sub_eq_add_neg]
  intro h0
  have h2 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.trace.re) h0
  rw [h1] at h2
  rcases hP with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨α, hα, ρ, y, hx, hP⟩
  · simp [Matrix.trace_fin_two, Matrix.mul_apply] at h2
    linarith
  · simp [Matrix.trace_fin_two, Matrix.mul_apply] at h2
    linarith
  · have h3 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have h5 := Real.sin_sq_add_cos_sq α
    have h6 := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
    have h7 := Real.cosh_pos ρ
    have h8 := Real.neg_one_lt_tanh ρ
    have h9 := Real.tanh_lt_one ρ
    have h10 : Complex.exp (2 * Real.pi * y * Complex.I) = (Real.cos (2 * Real.pi * y) : ℝ) +
        (Real.sin (2 * Real.pi * y) : ℝ) * Complex.I := by
      rw [Complex.exp_mul_I]
      push_cast
      ring
    rw [h10] at hP
    rw [hx, mercator] at h2
    generalize Real.cos α = c at *
    generalize Real.sin α = s at *
    generalize Real.cos (2 * Real.pi * y) = c' at *
    generalize Real.sin (2 * Real.pi * y) = s' at *
    generalize Real.cosh ρ = d at *
    generalize Real.tanh ρ = t at *
    simp [Matrix.trace_fin_two, Matrix.mul_apply, hP.apply_eq, -Complex.ofReal_div] at h2
    have h11 : c ^ 2 * (1 + t) + s ^ 2 * (1 - t) + 2 * (c * s / d) = 0 := by
      linear_combination 2 * h2 - (2 * (c * s / d) + s ^ 2 * (1 - t)) * h6
    have h12 : 0 ≤ c * s / d := by positivity
    rcases le_total 0 t with ht | ht
    · nlinarith [mul_nonneg (sq_nonneg c) ht]
    · nlinarith [mul_nonneg (sq_nonneg s) (neg_nonneg.2 ht)]

/-- **The bundle over the sphere of two discs is that of the wall**, if its line is the first axis
over the first disc and the line of a collar over the second one. -/
theorem IsTwoDiscs.exists_isCovered_wallTurn {m : ℕ} {f : Fin m → FlatTorus 2 → ℂ}
    (hf : ∀ i, squareLine.toMetricBundle.IsSmooth (f i)) (hf' : ∀ y, ∑ i, ‖f i y‖ ^ 2 = 1)
    {u : holedSurface oneDisc 0 → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x ∉ S'.map.target, u x = .single 1 1 1)
    (hu' : ∀ t, -2 < -1 * t → ∃ α ∈ Icc 0 (Real.pi / 2), ∀ y,
      ProjectsOnto (u (S'.map (t, FlatTorus.proj y)))
        ![Real.cos α, Complex.exp (2 * Real.pi * y 0 * Complex.I) * Real.sin α])
    {Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ x, Q (a x) = .single 0 0 1) (hQ' : ∀ x, Q (a' x) = u x)
    (hQ'' : ∀ y, Q (γ (0, y)) = .single 0 0 1)
    {T : MetricFrame ((𝓡 2).prod (𝓡 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) 4}
    {F : QuaternionBundle T} (hF : F.IsOfLine fun p => tensorLine (Q p.1) (lineOf f p.2)) (s : ℝ) :
    ∃ U : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
        F.IsCovered (wallLine s).toQuaternionBundle.toMetricBundle wallTurn U := by
  refine exists_isCovered_wallLine s hf hf' hF contMDiff_wallTurn.contMDiffOn (fun _ _ => rfl)
    (A := 1) fun p _ => ?_
  rw [mul_one, wallTurn_apply]
  refine mul_sphereLine_ne_zero ?_
  generalize p.1 = x
  by_cases hx : x ∈ range a ∪ range a'
  · rcases hx with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact .inl ⟨hQ x, (h.pos_left x).le⟩
    · by_cases hx : x ∈ S'.map.target
      · obtain ⟨⟨t, y⟩, hy, rfl⟩ : ∃ q ∈ S'.map.source, S'.map q = x :=
          ⟨_, S'.map.map_target hx, S'.map.right_inv hx⟩
        obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
        have ht := (S'.mem_source _).1 hy
        obtain ⟨α, hα, hP⟩ := hu' t ht
        exact .inr (.inr ⟨α, hα, _, _, h.right_apply t y (by linarith), (hQ' _) ▸ hP y⟩)
      · exact .inr (.inl ⟨(hQ' x).trans (hu x hx), (h.neg_right x).le⟩)
  · obtain ⟨_, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hx)
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    refine .inl ⟨hQ'' _, ?_⟩
    show 0 ≤ (γ (0, FlatTorus.proj y)).1 2
    rw [h.neck_apply]
    simp [mercator]

end FurtherProofs.InstantonKnot
