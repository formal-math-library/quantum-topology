/-
Barrels: spheres of revolution in a hyperplane as framed oriented surfaces of `ℝ⁴`.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.Twist.Neck.Profile
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.RadialFunction
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere

/-!
# Barrels

The barrel of half length `l` is the sphere of revolution in the hyperplane `x₃ = 0` with the
profile `Lasagna.TubeNeck.profile l` about the axis `x₀`.  It is star-shaped about the origin, so it
is a surface; with the field `e₃` and outward orientation its positive bases are those on which the
outward gradient makes a positive triple.

## Main definitions and results

* `Lasagna.TubeNeck.barrel`, `Lasagna.TubeNeck.barrelFrames`: the barrels.
* `Lasagna.TubeNeck.exists_barrelRadius`: they are radial graphs.
* `Lasagna.TubeNeck.exists_barrelSurface`: they are surfaces.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Module Filter Function

noncomputable section

namespace Lasagna.TubeNeck

/-- Four-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The inclusion of three-space as the hyperplane `x₃ = 0`. -/
def flat : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, y 1, y 2, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem flat_apply (y : EuclideanSpace ℝ (Fin 3)) :
    flat y 0 = y 0 ∧ flat y 1 = y 1 ∧ flat y 2 = y 2 ∧ flat y 3 = 0 := by simp [flat]

theorem norm_flat (y : EuclideanSpace ℝ (Fin 3)) : ‖flat y‖ = ‖y‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three, flat]

theorem inner_flat (x y : EuclideanSpace ℝ (Fin 3)) : ⟪flat x, flat y⟫ = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three, flat]

theorem exists_flat_eq {x : Space} (hx : x 3 = 0) : ∃ y, flat y = x :=
  ⟨!₂[x 0, x 1, x 2], by ext i; fin_cases i <;> simp [flat, hx]⟩

/-- The triple product of the first three coordinates. -/
def triple (a u v : Space) : ℝ :=
  a 0 * (u 1 * v 2 - u 2 * v 1) + a 1 * (u 2 * v 0 - u 0 * v 2) + a 2 * (u 0 * v 1 - u 1 * v 0)

/-- The equation of the hypersurface of revolution with the profile. -/
def level (l : ℝ) (x : Space) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - profile l (x 0)

/-- The hypersurface of revolution with the profile. -/
def hyperBarrel (l : ℝ) : Set Space := {x | level l x = 0}

/-- The barrel of half length `l`. -/
def barrel (l : ℝ) : Set Space := {x | x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = profile l (x 0)}

/-- The outward gradient of a barrel. -/
def outward (l : ℝ) (x : Space) : Space :=
  !₂[-deriv (profile l) (x 0), 2 * x 1, 2 * x 2, 0]

/-- The vectors `u`, `v` are a positive basis of the barrel at `x`. -/
def IsBarrelBasis (l : ℝ) (x u v : Space) : Prop :=
  u 3 = 0 ∧ v 3 = 0 ∧ ⟪outward l x, u⟫ = 0 ∧ ⟪outward l x, v⟫ = 0 ∧ 0 < triple (outward l x) u v

/-- The positive bases of the barrel of half length `l` moved by `x ↦ c + s x`. -/
def barrelFrames (l : ℝ) (c : Space) (s : ℝ) :
    Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) :=
  {q | q.2.proj = q.1.proj ∧
    ∃ x ∈ barrel l, q.1.proj = c + s • x ∧ IsBarrelBasis l x q.1.2 q.2.2}

theorem mem_hyperBarrel_iff {l : ℝ} {x : Space} :
    x ∈ hyperBarrel l ↔ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = profile l (x 0) :=
  sub_eq_zero

theorem barrel_eq (l : ℝ) : barrel l = hyperBarrel l ∩ {x | x 3 = 0} := by
  ext x
  rw [mem_inter_iff, mem_hyperBarrel_iff]
  constructor
  · rintro ⟨h3, h⟩
    exact ⟨by rw [h3]; simpa using h, h3⟩
  · rintro ⟨h, h3⟩
    refine ⟨h3, ?_⟩
    rw [show x 3 = 0 from h3] at h
    simpa using h

theorem contDiff_level (l : ℝ) : ContDiff ℝ ∞ (level l) := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  exact ((((h 1).pow 2).add ((h 2).pow 2)).add ((h 3).pow 2)).sub ((contDiff_profile l).comp (h 0))

theorem fderiv_level (l : ℝ) (x u : Space) :
    fderiv ℝ (level l) x u =
      2 * x 1 * u 1 + 2 * x 2 * u 2 + 2 * x 3 * u 3 - deriv (profile l) (x 0) * u 0 := by
  have h := fun i : Fin 4 => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hP := (((contDiff_profile l).differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x
    (h 0)
  have key := ((((h 1).pow 2).add ((h 2).pow 2)).add ((h 3).pow 2)).sub hP
  rw [(show HasFDerivAt (level l) _ x from key).fderiv]
  simp [two_mul]

theorem inner_outward (l : ℝ) (x : Space) {u : Space} (hu : u 3 = 0) :
    ⟪outward l x, u⟫ = fderiv ℝ (level l) x u := by
  rw [fderiv_level, hu]
  simp [outward, PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- Rays leave the inside of the hypersurface transversely. -/
theorem fderiv_level_self_pos {l : ℝ} (hl : 0 ≤ l) {x : Space} (hx : x ∈ hyperBarrel l) :
    0 < fderiv ℝ (level l) x x := by
  obtain ⟨d, hd, hxd, hlt⟩ := exists_hasDerivAt_profile hl (x 0)
  rw [fderiv_level, hd.deriv]
  have hx' := mem_hyperBarrel_iff.1 hx
  rcases lt_or_ge l |x 0| with h | h
  · nlinarith [hlt h, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · rw [profile_of_abs_le hl h] at hx'
    nlinarith

theorem zero_notMem_hyperBarrel {l : ℝ} (hl : 0 ≤ l) : (0 : Space) ∉ hyperBarrel l := by
  rw [mem_hyperBarrel_iff, profile_of_abs_le hl (by simpa using hl)]
  norm_num

/-- The barrel fits in a ball. -/
theorem norm_sq_le_of_mem_hyperBarrel {l : ℝ} (hl : 0 ≤ l) {x : Space} (hx : x ∈ hyperBarrel l) :
    ‖x‖ ^ 2 ≤ (l + 1 / 2) ^ 2 + 9 / 25 := by
  have hx' := mem_hyperBarrel_iff.1 hx
  have h0 := abs_le_of_profile_nonneg hl (x := x 0) (by rw [← hx']; positivity)
  have h9 := profile_le l (x 0)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (x 0), abs_nonneg (x 0)]

theorem norm_le_of_mem_hyperBarrel {l : ℝ} (hl : 0 ≤ l) {x : Space} (hx : x ∈ hyperBarrel l) :
    ‖x‖ ≤ l + 11 / 10 :=
  le_of_pow_le_pow_left₀ two_ne_zero (by linarith)
    ((norm_sq_le_of_mem_hyperBarrel hl hx).trans (by nlinarith))

theorem isCompact_hyperBarrel {l : ℝ} (hl : 0 ≤ l) : IsCompact (hyperBarrel l) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (contDiff_level l).continuous continuous_const)
    ((isBounded_closedBall (x := 0) (r := l + 11 / 10)).subset fun _ hx =>
      mem_closedBall_zero_iff.2 (norm_le_of_mem_hyperBarrel hl hx))

/-- Every ray meets the hypersurface once. -/
theorem existsUnique_smul_mem {l : ℝ} (hl : 0 ≤ l) {y : Space} (hy : y ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ s • y ∈ hyperBarrel l := by
  set Q := y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 with hQ
  have hlev : ∀ s : ℝ, level l (s • y) = s ^ 2 * Q - profile l (s * y 0) := fun s => by
    simp [level, hQ]
    ring
  have hmono : ∀ s t : ℝ, 0 < s → s < t → level l (s • y) = 0 → 0 < level l (t • y) := by
    intro s t hs hst h0
    rw [hlev] at h0 ⊢
    have hP : profile l (t * y 0) ≤ profile l (s * y 0) :=
      profile_le_profile hl (by
        rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (hs.trans hst)]
        exact mul_le_mul_of_nonneg_right hst.le (abs_nonneg _))
    have hQ0 : 0 ≤ Q := by positivity
    rcases hQ0.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_sub, neg_eq_zero] at h0
      have hsq := And.intro (sq_nonneg (y 1)) (And.intro (sq_nonneg (y 2)) (sq_nonneg (y 3)))
      have hy0 : y 0 ≠ 0 := fun e => hy (by
        have e1 : y 1 = 0 := sq_eq_zero_iff.1 (by linarith)
        have e2 : y 2 = 0 := sq_eq_zero_iff.1 (by linarith)
        have e3 : y 3 = 0 := sq_eq_zero_iff.1 (by linarith)
        ext i
        fin_cases i <;> simp [e, e1, e2, e3])
      have h1 : l + 1 / 2 ≤ |s * y 0| := le_of_not_gt fun hlt => (profile_pos hl hlt).ne' h0
      have h2 : l + 1 / 2 < |t * y 0| := by
        rw [abs_mul, abs_of_pos (hs.trans hst)]
        rw [abs_mul, abs_of_pos hs] at h1
        nlinarith [abs_pos.2 hy0]
      rw [← h, mul_zero, zero_sub, neg_pos]
      exact lt_of_not_ge fun hge => absurd (abs_le_of_profile_nonneg hl hge) (not_le.2 h2)
    · nlinarith [mul_pos (sub_pos.2 (pow_lt_pow_left₀ hst hs.le two_ne_zero)) h]
  have hcont : Continuous fun s : ℝ => level l (s • y) :=
    (contDiff_level l).continuous.comp (continuous_id.smul continuous_const)
  set B := (l + 2) / ‖y‖ with hB
  have hn := norm_pos_iff.2 hy
  have hB0 : 0 < B := div_pos (by linarith) hn
  have hlow : level l ((0 : ℝ) • y) < 0 := by
    rw [hlev, zero_mul, profile_of_abs_le hl (by simpa using hl)]
    norm_num
  have hhigh : 0 ≤ level l (B • y) := by
    by_contra hneg
    rw [not_le, level, sub_neg] at hneg
    have h0 := abs_le_of_profile_nonneg hl (le_trans (by positivity) hneg.le)
    have h9 := profile_le l ((B • y) 0)
    have e : ‖B • y‖ = l + 2 := by
      rw [norm_smul, Real.norm_of_nonneg hB0.le, hB, div_mul_cancel₀ _ hn.ne']
    have hsq : ‖B • y‖ ^ 2 < (l + 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs ((B • y) 0), abs_nonneg ((B • y) 0)]
    rw [e] at hsq
    exact lt_irrefl _ hsq
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hB0.le hcont.continuousOn ⟨hlow.le, hhigh⟩
  have hspos : 0 < s := hs.1.lt_of_ne fun e => hlow.ne (by subst e; exact hs0)
  refine ⟨s, ⟨hspos, hs0⟩, fun t ⟨ht, htm⟩ => ?_⟩
  rcases lt_trichotomy t s with h | h | h
  · exact absurd hs0 (hmono t s ht h htm).ne'
  · exact h
  · exact absurd htm (hmono s t hspos h hs0).ne'

/-- **The radial function of a barrel.** -/
theorem exists_barrelRadius {l : ℝ} (hl : 0 ≤ l) :
    ∃ τ : Space → ℝ, (∀ y, y ≠ 0 → ContDiffAt ℝ ∞ τ y) ∧
      (∀ (y : Space) (c : ℝ), 0 < c → τ (c • y) = τ y) ∧
      (∀ y, y ≠ 0 → 0 < τ y ∧ (τ y / ‖y‖) • y ∈ hyperBarrel l) ∧
      (∀ x ∈ hyperBarrel l, τ x = ‖x‖) := by
  obtain ⟨τ, h1, h2, h3, h4, -⟩ := Manifold.exists_radialFunction (isCompact_hyperBarrel hl)
    (zero_notMem_hyperBarrel hl) (fun y hy => existsUnique_smul_mem hl hy) fun x hx =>
      ⟨level l, (contDiff_level l).contDiffAt, Eventually.of_forall fun _ hz => hz,
        (fderiv_level_self_pos hl hx).ne'⟩
  exact ⟨τ, h1, h2, h3, h4⟩

open Manifold in
/-- A map of three-space that immerses the unit sphere injectively is a surface of four-space,
framed by any vector that is nowhere tangent to it. -/
theorem exists_sphereSurface {f : EuclideanSpace ℝ (Fin 3) → Space}
    (hf : ContDiffOn ℝ ∞ f {y | y ≠ 0}) (hinj : InjOn f (sphere 0 1))
    (himm : ∀ p w : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → ⟪p, w⟫ = 0 → fderiv ℝ f p w = 0 → w = 0)
    (e : Space) (he : ∀ p w : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → fderiv ℝ f p w ≠ e) :
    ∃ S : Surface (𝓡 4) Space, S.carrier = f '' sphere 0 1 ∧ S.boundary = ∅ ∧
      S.normal = (fun x => (⟨x, e⟩ : TangentBundle (𝓡 4) Space)) '' S.carrier ∧
      S.frames = {q | ∃ p w w' : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧ ⟪p, w⟫ = 0 ∧ ⟪p, w'⟫ = 0 ∧
        0 < triple (flat p) (flat w) (flat w') ∧
        q = (⟨f p, fderiv ℝ f p w⟩, ⟨f p, fderiv ℝ f p w'⟩)} := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let M := OverHalfSpace 2 S2
  let D := OverHalfSpace.diffeomorph 2 S2 ∞
  have hne : ∀ p : S2, (p : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun p h => by
    have := mem_sphere_zero_iff_norm.1 p.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y ≠ 0} := isOpen_ne
  have hfd : ∀ p : S2, DifferentiableAt ℝ f (p : EuclideanSpace ℝ (Fin 3)) := fun p =>
    (hf.contDiffAt (hopen.mem_nhds (hne p))).differentiableAt (by simp)
  have hiota : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun s : M => f (D.symm s : EuclideanSpace ℝ (Fin 3)) :=
    (hf.contMDiffOn.comp_contMDiff contMDiff_coe_sphere fun p => hne p).comp D.symm.contMDiff
  -- the vector in three-space of a tangent vector
  let amb : ∀ s : M, TangentSpace (𝓡∂ 2) s → EuclideanSpace ℝ (Fin 3) := fun s u =>
    mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) (D.symm s)
      (mfderiv (𝓡∂ 2) (𝓡 2) D.symm s u)
  have hamb : ∀ s u, ⟪(D.symm s : EuclideanSpace ℝ (Fin 3)), amb s u⟫ = 0 := fun s u => by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    rw [← range_mvfderiv_subtypeVal (n := 2)]
    exact LinearMap.mem_range_self _ _
  have hd : ∀ s u, mfderiv (𝓡∂ 2) (𝓡 4) (fun s : M => f (D.symm s : EuclideanSpace ℝ (Fin 3))) s u =
      fderiv ℝ f (D.symm s : EuclideanSpace ℝ (Fin 3)) (amb s u) := fun s u => by
    have hv := (contMDiff_coe_sphere (m := ∞) (n := 2) (D.symm s)).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have h1 := mfderiv_comp (D.symm s) (hfd (D.symm s)).mdifferentiableAt hv
    have h2 := mfderiv_comp s ((hfd (D.symm s)).mdifferentiableAt.comp (D.symm s) hv)
      (D.symm.mdifferentiable (by simp) s)
    rw [show (fun s : M => f (D.symm s : EuclideanSpace ℝ (Fin 3))) =
      (f ∘ Subtype.val) ∘ D.symm from rfl, h2, h1, mfderiv_eq_fderiv]
    rfl
  have hambinj : ∀ s, Injective (amb s) := fun s =>
    (injective_mvfderiv_subtypeVal_sphere (n := 2) (D.symm s)).comp
      (D.symm.mfderivToContinuousLinearEquiv (by simp) s).injective
  refine ⟨{
    carrier := f '' sphere 0 1
    boundary := ∅
    frames := {q | ∃ p w w' : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧ ⟪p, w⟫ = 0 ∧ ⟪p, w'⟫ = 0 ∧
      0 < triple (flat p) (flat w) (flat w') ∧
      q = (⟨f p, fderiv ℝ f p w⟩, ⟨f p, fderiv ℝ f p w'⟩)}
    normal := (fun x => (⟨x, e⟩ : TangentBundle (𝓡 4) Space)) '' (f '' sphere 0 1)
    exists_parametrization' := ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, OverHalfSpace.orientation 2 (sphereOrientation 2),
      fun s => f (D.symm s : EuclideanSpace ℝ (Fin 3)),
      fun s => (⟨f (D.symm s : EuclideanSpace ℝ (Fin 3)), e⟩ : TangentBundle (𝓡 4) Space),
      hiota, fun a b h => D.symm.injective (Subtype.ext (hinj (D.symm a).2 (D.symm b).2 h)),
      fun s a b hab => hambinj s (sub_eq_zero.1 (himm _ _
        (mem_sphere_zero_iff_norm.1 (D.symm s).2)
        (by rw [inner_sub_right, hamb, hamb, sub_zero])
        ((map_sub _ _ _).trans (sub_eq_zero.2 ((hd s a).symm.trans (hab.trans (hd s b))))))),
      ?_, fun _ => rfl, fun s u h => ?_, ?_, ?_, ?_, ?_⟩ }, rfl, rfl, rfl, rfl⟩
  · intro s
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨hiota s, contMDiffAt_const (c := e) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp)⟩
  · exact he _ _ (mem_sphere_zero_iff_norm.1 (D.symm s).2)
      ((hd s u).symm.trans (eq_of_heq (Bundle.TotalSpace.mk.inj h).2).symm)
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨D ⟨p, hp⟩, by simp⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, (D.symm s).2, rfl⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]
  · -- the positive bases
    set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) with hσ
    have hdet : ∀ a u v : EuclideanSpace ℝ (Fin 3),
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons a ![u, v]) =
          triple (flat a) (flat u) (flat v) := fun a u v => by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, triple, flat]
      ring
    have hpos : ∀ (s : M) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s) σ
          ((OverHalfSpace.orientation 2 (sphereOrientation 2)).toFun s) ↔
        0 < triple (flat (D.symm s : EuclideanSpace ℝ (Fin 3))) (flat (amb s (b 0)))
          (flat (amb s (b 1))) := by
      intro s b
      obtain ⟨A, hA, hAo⟩ : (OverHalfSpace.orientation 2 (sphereOrientation 2)).PreservesAt
          (sphereOrientation 2) D.symm s :=
        ModelChange.preserves_equiv_symm _ _ _ s
      replace hAo : _root_.Orientation.map _ A
          ((OverHalfSpace.orientation 2 (sphereOrientation 2)).toFun s) =
            (sphereOrientation 2).toFun (D.symm s) := by
        exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl
          (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (D.symm s))) _)
          |>.symm.trans hAo
      have hb : (b.reindex σ.symm).orientation = _root_.Orientation.reindex ℝ _ σ.symm
          b.orientation := (Basis.orientation_reindex b σ.symm)
      have hiff := basis_orientation_eq_sphereOrientation_iff 2 (D.symm s) ((b.reindex σ.symm).map A)
      rw [Basis.orientation_map, ← hAo,
        (_root_.Orientation.map _ A).injective.eq_iff] at hiff
      refine Iff.trans ?_ (hiff.trans (iff_of_eq (congrArg (0 < ·) ((congrArg _ ?_).trans
        (hdet _ (amb s (b 0)) (amb s (b 1)))))))
      · rw [hb, ← _root_.Orientation.reindex_symm]
        exact (Equiv.symm_apply_eq _).symm
      · funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [Fin.cons_succ, Basis.map_apply, Basis.reindex_apply, hA, Equiv.symm_symm]
        fin_cases j <;> rfl
    ext q
    constructor
    · rintro ⟨p, w, w', hp, hw, hw', h, rfl⟩
      set s : M := D ⟨p, mem_sphere_zero_iff_norm.2 hp⟩ with hs
      have hsp : (D.symm s : EuclideanSpace ℝ (Fin 3)) = p := by rw [hs, D.symm_apply_apply]
      have hli : LinearIndependent ℝ ![w, w'] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        by_contra hne'
        have h0 := congrArg (fun z => triple (flat p) (flat z) (flat w')) hab
        have h1 := congrArg (fun z => triple (flat p) (flat w) (flat z)) hab
        simp [triple, flat] at h0 h1 h
        rcases not_and_or.1 hne' with ha | hb
        · exact ha (mul_left_cancel₀ h.ne' (by linear_combination h0))
        · exact hb (mul_left_cancel₀ h.ne' (by linear_combination h1))
      obtain ⟨b₂, hb₂⟩ := exists_basis_tangentSpace_sphere 2 (D.symm s) ![w, w'] hli fun j => by
        fin_cases j <;> simp [hsp, hw, hw']
      let A := (D.symm.mfderivToContinuousLinearEquiv (by simp) s).toLinearEquiv
      let b := (b₂.map A.symm).reindex σ
      have hab : ∀ j, amb s (b j) = ![w, w'] j := fun j => by
        have : mfderiv (𝓡∂ 2) (𝓡 2) D.symm s (A.symm (b₂ (σ.symm j))) = b₂ (σ.symm j) :=
          A.apply_symm_apply _
        simp only [amb, b, Basis.reindex_apply, Basis.map_apply, this]
        exact hb₂ j
      refine ⟨s, b, (hpos s b).2 ?_, ?_⟩
      · rw [hsp, hab, hab]
        exact h
      · have h0 := hab 0
        have h1 := hab 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        refine Prod.ext ?_ ?_ <;>
          refine Bundle.TotalSpace.ext (congrArg f hsp).symm (heq_of_eq ?_)
        · exact Eq.symm ((hd s (b 0)).trans (by rw [h0, hsp]))
        · exact Eq.symm ((hd s (b 1)).trans (by rw [h1, hsp]))
    · rintro ⟨s, b, hb, rfl⟩
      exact ⟨_, amb s (b 0), amb s (b 1), mem_sphere_zero_iff_norm.1 (D.symm s).2, hamb _ _,
        hamb _ _, (hpos s b).1 hb, by rw [hd, hd]⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨D ⟨p, hp⟩, congrArg (fun z : S2 => (⟨f z, e⟩ : TangentBundle (𝓡 4) Space))
        (D.symm_apply_apply _)⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨_, (D.symm s).2, rfl⟩, rfl⟩

/-- The triple product with the outward gradient has the sign of that with the point, on the
tangent vectors. -/
theorem triple_mul_inner_self {a x u v : Space} (ha : a 3 = 0) (hu : u 3 = 0) (hv : v 3 = 0)
    (hau : ⟪a, u⟫ = 0) (hav : ⟪a, v⟫ = 0) :
    triple x u v * ⟪a, a⟫ = ⟪a, x⟫ * triple a u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial, ha, hu, hv,
    mul_zero, add_zero] at hau hav ⊢
  unfold triple
  linear_combination ((a 1 * x 2 - a 2 * x 1) * u 0 + (a 2 * x 0 - a 0 * x 2) * u 1 +
    (a 0 * x 1 - a 1 * x 0) * u 2) * hav - ((a 1 * x 2 - a 2 * x 1) * v 0 +
    (a 2 * x 0 - a 0 * x 2) * v 1 + (a 0 * x 1 - a 1 * x 0) * v 2) * hau

/-- **A barrel moved by `x ↦ c + s x` is a surface.** -/
theorem exists_barrelSurface {l : ℝ} (hl : 0 ≤ l) (c : Space) {s : ℝ} (hs : 0 < s) {κ : ℝ}
    (hκ : κ ≠ 0) :
    ∃ S : Surface (𝓡 4) Space, S.carrier = (fun x => c + s • x) '' barrel l ∧ S.boundary = ∅ ∧
      S.normal = (fun x => (⟨x, κ • EuclideanSpace.single 3 1⟩ : TangentBundle (𝓡 4) Space)) ''
        S.carrier ∧
      S.frames = barrelFrames l c s := by
  obtain ⟨τ, hτs, hτh, hτm, hτn⟩ := exists_barrelRadius hl
  let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => τ (flat y) / ‖y‖
  let g : EuclideanSpace ℝ (Fin 3) → Space := fun y => σ y • flat y
  have hflat : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → flat y ≠ 0 := fun y hy h =>
    hy (norm_eq_zero.1 (by rw [← norm_flat, h, norm_zero]))
  have hσ : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → ContDiffAt ℝ ∞ σ y := fun y hy =>
    ((hτs _ (hflat y hy)).comp y flat.contDiff.contDiffAt).div (contDiffAt_norm ℝ hy)
      (norm_ne_zero_iff.2 hy)
  have hg3 : ∀ y, g y 3 = 0 := fun y => by simp [g, (flat_apply y).2.2.2]
  have hgm : ∀ y, y ≠ 0 → g y ∈ hyperBarrel l := fun y hy => by
    have h := (hτm _ (hflat y hy)).2
    rwa [norm_flat] at h
  have hgb : ∀ y, y ≠ 0 → g y ∈ barrel l := fun y hy => by
    rw [barrel_eq]; exact ⟨hgm y hy, hg3 y⟩
  have hgd : ∀ y, y ≠ 0 → HasFDerivAt g
      (σ y • flat + (fderiv ℝ σ y).smulRight (flat y)) y := fun y hy =>
    ((hσ y hy).differentiableAt (by simp)).hasFDerivAt.smul flat.hasFDerivAt
  let f : EuclideanSpace ℝ (Fin 3) → Space := fun y => c + s • g y
  have hfd : ∀ y, y ≠ 0 → ∀ w, fderiv ℝ f y w =
      s • (σ y • flat w + fderiv ℝ σ y w • flat y) := fun y hy w => by
    rw [(show HasFDerivAt f _ y from ((hgd y hy).const_smul s).const_add c).fderiv]
    simp
  have hp0 : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → p ≠ 0 := fun p hp e => by simp [e] at hp
  have hσ0 : ∀ p, ‖p‖ = 1 → σ p = τ (flat p) ∧ 0 < σ p := fun p hp => by
    refine ⟨by simp [σ, hp], ?_⟩
    simpa [σ, hp] using (hτm _ (hflat p (hp0 p hp))).1
  -- the tangent vectors
  have htan : ∀ p w : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
      ⟪outward l (g p), σ p • flat w + fderiv ℝ σ p w • flat p⟫ = 0 := fun p w hp => by
    rw [inner_outward l _ (by simp [(flat_apply _).2.2.2])]
    have hev : (fun y => level l (g y)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isOpen_ne.mem_nhds (hp0 p hp)] with y hy using hgm y hy
    have h := ((((contDiff_level l).differentiable (by simp)) (g p)).hasFDerivAt.comp p
      (hgd p (hp0 p hp))).fderiv
    rw [show level l ∘ g = fun y => level l (g y) from rfl, hev.fderiv_eq,
      fderiv_const_apply] at h
    have := (congrArg (fun L => L w) h).symm
    simpa using this
  have hray : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → 0 < ⟪outward l (g p), g p⟫ := fun p hp => by
    rw [inner_outward l _ (hg3 p)]
    exact fderiv_level_self_pos hl (hgm p (hp0 p hp))
  have hout : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
      0 < ⟪outward l (g p), outward l (g p)⟫ := fun p hp =>
    real_inner_self_pos.2 fun h => (hray p hp).ne' (by rw [h, inner_zero_left])
  have hsign : ∀ p w w' : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
      (0 < triple (flat p) (flat w) (flat w') ↔
        0 < triple (outward l (g p)) (σ p • flat w + fderiv ℝ σ p w • flat p)
          (σ p • flat w' + fderiv ℝ σ p w' • flat p)) := fun p w w' hp => by
    have h := triple_mul_inner_self (x := g p) (a := outward l (g p)) (by simp [outward])
      (by simp [(flat_apply _).2.2.2]) (by simp [(flat_apply _).2.2.2]) (htan p w hp) (htan p w' hp)
    have e : triple (g p) (σ p • flat w + fderiv ℝ σ p w • flat p)
        (σ p • flat w' + fderiv ℝ σ p w' • flat p) =
          σ p ^ 3 * triple (flat p) (flat w) (flat w') := by
      simp [triple, g]
      ring
    rw [e] at h
    have h3 : 0 < σ p ^ 3 := pow_pos (hσ0 p hp).2 3
    constructor <;> intro hpos
    · exact (mul_pos_iff_of_pos_left (hray p hp)).1 (h ▸ mul_pos (mul_pos h3 hpos) (hout p hp))
    · exact (mul_pos_iff_of_pos_left h3).1
        ((mul_pos_iff_of_pos_right (hout p hp)).1 (h.symm ▸ mul_pos (hray p hp) hpos))
  obtain ⟨S, hSc, hSb, hSn, hSf⟩ := exists_sphereSurface (f := f)
    (fun y hy => (contDiffAt_const.add
      (((hσ y hy).smul flat.contDiff.contDiffAt).const_smul s)).contDiffWithinAt)
    (fun p hp q hq hpq => by
      rw [mem_sphere_zero_iff_norm] at hp hq
      have he : g p = g q := smul_right_injective Space hs.ne' (add_left_cancel hpq)
      have hn : σ p = σ q := by
        have := congrArg norm he
        simpa [g, norm_smul, norm_flat, hp, hq, abs_of_pos (hσ0 p hp).2,
          abs_of_pos (hσ0 q hq).2] using this
      simp only [g, hn] at he
      have := smul_right_injective Space (hσ0 q hq).2.ne' he
      exact sub_eq_zero.1 (norm_eq_zero.1 (by rw [← norm_flat, map_sub, this, sub_self, norm_zero])))
    (fun p w hp hpw h => by
      rw [hfd p (hp0 p hp), smul_eq_zero, or_iff_right hs.ne'] at h
      have h0 := congrArg (fun z => ⟪flat p, z⟫) h
      simp only [inner_add_right, inner_smul_right, inner_flat, hpw, mul_zero, zero_add,
        inner_zero_right, real_inner_self_eq_norm_sq, norm_flat, hp] at h0
      rw [show fderiv ℝ σ p w = 0 by simpa using h0, zero_smul, add_zero, smul_eq_zero,
        or_iff_right (hσ0 p hp).2.ne'] at h
      exact norm_eq_zero.1 (by rw [← norm_flat, h, norm_zero]))
    (κ • EuclideanSpace.single 3 1) fun p w hp h => by
      rw [hfd p (hp0 p hp)] at h
      have := congrArg (fun z : Space => z 3) h
      simp [(flat_apply _).2.2.2] at this
      exact hκ this.symm
  have hcar : S.carrier = (fun x => c + s • x) '' barrel l := by
    rw [hSc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨g p, hgb p (hp0 p (mem_sphere_zero_iff_norm.1 hp)), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [barrel_eq] at hx
      obtain ⟨y, rfl⟩ := exists_flat_eq hx.2
      have hy : y ≠ 0 := fun e => zero_notMem_hyperBarrel hl (by simpa [e] using hx.1)
      refine ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hy]), ?_⟩
      show c + s • ((τ (flat (‖y‖⁻¹ • y)) / ‖‖y‖⁻¹ • y‖) • flat (‖y‖⁻¹ • y)) = c + s • flat y
      rw [map_smul, hτh _ _ (by positivity), hτn _ hx.1, norm_flat]
      simp [norm_smul, hy, smul_smul]
  refine ⟨S, hcar, hSb, hSn, hSf.trans ?_⟩
  ext ⟨⟨a, u⟩, ⟨b, v⟩⟩
  constructor
  · rintro ⟨p, w, w', hp, -, -, hdet, he⟩
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    obtain rfl : a = f p := congrArg Bundle.TotalSpace.proj he₁
    obtain rfl : b = f p := congrArg Bundle.TotalSpace.proj he₂
    obtain rfl : u = fderiv ℝ f p w := eq_of_heq (Bundle.TotalSpace.mk.inj he₁).2
    obtain rfl : v = fderiv ℝ f p w' := eq_of_heq (Bundle.TotalSpace.mk.inj he₂).2
    refine ⟨rfl, g p, hgb p (hp0 p hp), rfl, ?_⟩
    simp only [IsBarrelBasis, hfd p (hp0 p hp), inner_smul_right, htan p w hp, htan p w' hp]
    refine ⟨by simp [(flat_apply _).2.2.2], by simp [(flat_apply _).2.2.2], mul_zero _,
      mul_zero _, ?_⟩
    have h := (hsign p w w' hp).1 hdet
    refine lt_of_lt_of_eq (mul_pos (mul_pos hs hs) h) ?_
    simp [triple]
    ring
  · rintro ⟨hba, x, hx, ha, hu3, hv3, hu, hv, hdet⟩
    change b = a at hba
    change a = c + s • x at ha
    subst hba ha
    rw [barrel_eq] at hx
    obtain ⟨y, rfl⟩ := exists_flat_eq hx.2
    have hy : y ≠ 0 := fun e => zero_notMem_hyperBarrel hl (by simpa [e] using hx.1)
    set p := ‖y‖⁻¹ • y with hpdef
    have hp : ‖p‖ = 1 := by simp [hpdef, norm_smul, hy]
    have hgp : g p = flat y := by
      show (τ (flat p) / ‖p‖) • flat p = flat y
      rw [hp, hpdef, map_smul, hτh _ _ (by positivity), hτn _ hx.1, norm_flat]
      simp [hy, smul_smul]
    have key : ∀ U : Space, U 3 = 0 → ⟪outward l (g p), U⟫ = 0 →
        ∃ w, ⟪p, w⟫ = 0 ∧ fderiv ℝ f p w = U := by
      intro U hU hUt
      obtain ⟨z, hz⟩ := exists_flat_eq (x := s⁻¹ • U) (by simp [hU])
      have hσp := (hσ0 p hp).2.ne'
      refine ⟨(σ p)⁻¹ • (z - ⟪p, z⟫ • p), ?_, ?_⟩
      · simp [inner_smul_right, inner_sub_right, hp]
      · have hd := htan p ((σ p)⁻¹ • (z - ⟪p, z⟫ • p)) hp
        rw [hfd p (hp0 p hp)]
        set d := fderiv ℝ σ p ((σ p)⁻¹ • (z - ⟪p, z⟫ • p))
        have e : σ p • flat ((σ p)⁻¹ • (z - ⟪p, z⟫ • p)) + d • flat p =
            flat z + ((d - ⟪p, z⟫) / σ p) • g p := by
          simp only [g, map_smul, map_sub, smul_smul, mul_inv_cancel₀ hσp, one_smul,
            div_mul_cancel₀ _ hσp]
          module
        rw [e, hz, inner_add_right, inner_smul_right, inner_smul_right, hUt, mul_zero, zero_add,
          mul_eq_zero, or_iff_left (hray p hp).ne'] at hd
        rw [e, hd, zero_smul, add_zero, hz, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← hgp] at hu hv hdet
    obtain ⟨w, hw, rfl⟩ := key u hu3 hu
    obtain ⟨w', hw', rfl⟩ := key v hv3 hv
    refine ⟨p, w, w', hp, hw, hw', (hsign p w w' hp).2 ?_, by rw [← hgp]⟩
    simp only [hfd p (hp0 p hp)] at hdet
    refine (mul_pos_iff_of_pos_left (mul_pos hs hs)).1 (lt_of_lt_of_eq hdet ?_)
    simp [triple]
    ring

end Lasagna.TubeNeck

end
