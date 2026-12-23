/-
The fibration of a surgery on the round key chain, with its tubes.
-/
import Canon.Lemmas.FurtherTheory.KeyChainInvariants.SolidTori
import Canon.Lemmas.Manifold3.KeyChainFibration

/-!
# The fibration of a surgery on the round key chain

On the complement of the round key chain the fibres are the circles on which the first complex
coordinate is constant.  This file follows them through a surgery with coefficients `b / 1` on the
great circle and `pᵢ / qᵢ` on the keys: the new solid tori of
`FurtherTheory.KeyChainInvariants.SolidTori` are tubes of the resulting Seifert fibration.

## Main definitions and results

* `FurtherTheory.KeyChainInvariants.SolidTori.base`: the projection onto the 2-sphere.
* `FurtherTheory.KeyChainInvariants.SolidTori.isTubeOver_torus`: the new solid tori are tubes.
* `FurtherTheory.KeyChainInvariants.SolidTori.exists_isTubeOver_map`: the other fibres are regular.
* `FurtherTheory.KeyChainInvariants.SolidTori.exists_seifertFibration`: the fibration.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.KeyChainInvariants

open Manifold3 Manifold3.WeightedAction Knot.KeyChainRound
open Manifold3.KeyChainSurgery (proj value root tubeParam tubeRep)

/-! ### The value at the core -/

/-- The radial root vanishes at zero. -/
theorem root_zero (m : ℕ) : root m 0 = 0 := by simp [root, dir]

/-- The radial root is continuous at zero. -/
theorem tendsto_root {m : ℕ} (hm : m ≠ 0) : Filter.Tendsto (root m) (𝓝 0) (𝓝 0) := by
  have h1 : Filter.Tendsto (fun ζ : ℂ => ‖ζ‖ ^ (1 / (m : ℝ))) (𝓝 0) (𝓝 0) := by
    have hm' : (0 : ℝ) < 1 / m := by positivity
    have := (continuous_norm (E := ℂ)).continuousAt.rpow_const (x := 0) (p := 1 / (m : ℝ))
      (Or.inr hm'.le)
    simpa only [ContinuousAt, norm_zero, Real.zero_rpow hm'.ne'] using this
  refine squeeze_zero_norm (fun ζ => ?_) h1
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simpa [root_zero] using Real.rpow_nonneg le_rfl _
  · rw [root, norm_mul, norm_dir hζ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The values near the image of a component tend to the value at the component. -/
theorem tendsto_value {n : ℕ} {δ : ℝ} (hδ : IsRadius n δ) (a : Fin (n + 1)) :
    Filter.Tendsto (value n δ a) (𝓝 0) (𝓝 (value n δ a 0)) := by
  intro U hU
  have hG : Continuous fun y : ℝ × ℂ => proj (tubeFun n δ a y) :=
    KeyChainSurgery.continuous_proj.comp (contMDiff_tubeFun hδ a).continuous
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ τ ∈ Icc (-Real.pi) Real.pi,
      proj (tubeFun n δ a (τ, w)) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have h0 : proj (tubeFun n δ a (τ, (0 : ℂ))) = value n δ a 0 :=
      (KeyChainSurgery.proj_tubeFun hδ a (τ, 0)).trans
        (congrArg _ ((KeyChainSurgery.tubeParam_eq_zero_iff a (τ, 0)).2 rfl))
    have hev := (hG.continuousAt (x := (τ, (0 : ℂ)))).eventually (h0.symm ▸ hU :)
    exact (continuous_swap.tendsto ((0 : ℂ), τ)).eventually hev
  have hn : Filter.Tendsto (fun ζ : ℂ => (tubeRep n a ζ).2) (𝓝 0) (𝓝 0) := by
    refine Fin.cases ?_ (fun i => ?_) a
    · exact (Complex.continuous_ofReal.comp continuous_norm).tendsto' 0 0 (by simp)
    · exact Filter.tendsto_id
  rw [Filter.mem_map]
  filter_upwards [hn.eventually hsmall] with ζ hζ
  refine hζ _ ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · exact ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩
  · exact ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩

/-! ### The coordinates of the tubes -/

/-- The second coordinate is not zero off the link. -/
theorem sndCoord_ne_zero {n : ℕ} {δ : ℝ} (hδ : IsRadius n δ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ (roundChain n).toSphere.complement) :
    sndCoord y ≠ 0 := fun hv =>
  (KeyChainSurgery.mem_complement_iff hδ y).1 hy 0 ((KeyChainSurgery.proj_eq_iff _ _).2
    (Or.inl ⟨hv, by
      have h2 := norm_tubePoint_lt hδ 0 (tubeRep n 0 0)
      simp only [tubeFun, coord, Fin.cases_zero] at h2 ⊢
      rw [KeyChainSurgery.sndCoord_coSphereCoord h2]
      simp [tubePoint, tubeRep, discCentre, KeyChain.squash_zero]⟩))

/-- The first coordinate on the tube of a key. -/
theorem fstCoord_tubeFun_succ {n : ℕ} {δ : ℝ} (hδ : IsRadius n δ) (i : Fin n) (x : ℝ × ℂ) :
    fstCoord (tubeFun n δ i.succ x) = (centre n i + KeyChain.squash δ 1 x.2) / 4 := by
  simp only [tubeFun, coord, Fin.cases_succ]
  rw [KeyChainSurgery.fstCoord_sphereCoord (norm_tubePoint_lt hδ i.succ x)]
  rfl

/-- The second coordinate on the tube of a key. -/
theorem sndCoord_tubeFun_succ {n : ℕ} {δ : ℝ} (hδ : IsRadius n δ) (i : Fin n) (x : ℝ × ℂ) :
    ∃ c : ℝ, 0 < c ∧ sndCoord (tubeFun n δ i.succ x) =
      c * Complex.exp (((x.1 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have h := norm_tubePoint_lt hδ i.succ x
  simp only [tubeFun, coord, Fin.cases_succ]
  rw [KeyChainSurgery.sndCoord_sphereCoord h]
  exact ⟨_, Real.sqrt_pos.2 (KeyChain.radicand_pos h), rfl⟩

/-- The second coordinate on the tube of the great circle. -/
theorem sndCoord_tubeFun_zero {n : ℕ} {δ : ℝ} (hδ : IsRadius n δ) (x : ℝ × ℂ) :
    ∃ c : ℝ, 0 < c ∧ sndCoord (tubeFun n δ 0 x) = c * x.2 := by
  have h := norm_tubePoint_lt hδ 0 x
  simp only [tubeFun, coord, Fin.cases_zero]
  rw [KeyChainSurgery.sndCoord_coSphereCoord h]
  refine ⟨1 / 2 / √(1 + 1 * (x.2.re ^ 2 + x.2.im ^ 2)) / 4, by positivity, ?_⟩
  simp only [tubePoint, discCentre, discRadius, Fin.cases_zero, zero_add, KeyChain.squash,
    Complex.real_smul]
  push_cast
  ring

namespace SolidTori

variable {n : ℕ} {δ : ℝ} {hδ : IsRadius n δ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
  (D : SolidTori (tube n hδ) (Fin.cons b fun i => (p i : ℤ)) (Fin.cons 1 q) oM)

/-- The projection of the surgered manifold onto the 2-sphere. -/
def base (x : M) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  open Classical in
  if hx : x ∈ range D.map then proj (hx.choose : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  else value n δ ((D.mem_or_core x).resolve_left hx).choose 0

/-- The projection on the complement of the link. -/
theorem base_map (y : (roundChain n).toSphere.complement) :
    D.base (D.map y) = proj (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hy : D.map y ∈ range D.map := mem_range_self y
  simp only [base, dif_pos hy]
  rw [D.isOpenEmbedding_map.injective hy.choose_spec]

/-- The projection on the new cores. -/
theorem base_core (a : Fin (n + 1)) (w : Circle) : D.base (D.torus a (0, w)) = value n δ a 0 := by
  simp only [base, dif_neg (D.core_notMem a w)]
  suffices hu : ∀ c : ∃ a' w', D.torus a (0, w) = D.torus a' (0, w'), c.choose = a by rw [hu]
  intro c
  obtain ⟨w', hw'⟩ := c.choose_spec
  exact (D.eq_of_core _ _ _ _ hw').symm

/-- The twists of the new solid tori. -/
def twist : Fin (n + 1) → ℤ := Fin.cons (D.s 0) fun i => D.r i.succ

/-- The multiplicities of the new cores. -/
def mult (p : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.cons 1 p

/-- The multiplicities are not zero. -/
theorem mult_ne_zero (hp : ∀ i, 2 ≤ p i) (a : Fin (n + 1)) : mult p a ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [mult]
  · have := hp i
    simp [mult]
    omega

/-- The projection on the new solid tori. -/
theorem base_torus (hp : ∀ i, 2 ≤ p i) (a : Fin (n + 1)) (x : ℂ × Circle) :
    D.base (D.torus a x) = value n δ a (root (mult p a) (tubeProj (D.twist a) (mult p a) x)) := by
  obtain ⟨w, z⟩ := x
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rcases eq_or_ne w 0 with rfl | hw
  · rw [base_core, (tubeProj_eq_zero_iff (mult_ne_zero hp a)).2 rfl, root_zero]
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  rw [D.torus_exp, base_map, SurgeryData.coe_gluePoint]
  refine (KeyChainSurgery.proj_tubeFun hδ a _).trans (congrArg _ ?_)
  have hroot : ∀ (j : ℕ) (φ : ℝ), j ≠ 0 →
      root j (Complex.exp (((j : ℝ) * u : ℝ) + (φ : ℂ) * Complex.I)) =
        Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    intro j φ hj
    have hn : ‖Complex.exp ((((j : ℝ) * u : ℝ) : ℂ) + (φ : ℂ) * Complex.I)‖ =
        Real.exp ((j : ℝ) * u) := by simp [Complex.norm_exp]
    rw [root, dir, hn, ← Real.exp_mul, show (j : ℝ) * u * (1 / (j : ℝ)) = u by field_simp,
      Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  have hproj : ∀ (j : ℕ) (l : ℤ), tubeProj l j (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I),
      Circle.exp t) = Complex.exp ((((j : ℝ) * u : ℝ) : ℂ) +
        (((j : ℝ) * θ - (l : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    intro j l
    rw [tubeProj, ← Complex.exp_nat_mul, ← Circle.exp_zsmul, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast [zsmul_eq_mul]
    ring
  rw [hproj, hroot _ _ (mult_ne_zero hp a)]
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [tubeParam, twist, mult, Complex.norm_exp, sub_eq_add_neg]
    rw [← Complex.exp_add]
  · simp [tubeParam, twist, mult, sub_eq_add_neg]

/-- **The new solid tori are tubes.** -/
theorem isTubeOver_torus (hp : ∀ i, 2 ≤ p i) (a : Fin (n + 1)) :
    IsTubeOver D.base (D.twist a) (mult p a) (D.torus a)
      fun ζ => value n δ a (root (mult p a) ζ) := by
  refine ⟨D.isOpenEmbedding_torus a, ?_, mult_ne_zero hp a, fun ζ ζ' h =>
    KeyChainSurgery.root_injective (mult_ne_zero hp a) (KeyChainSurgery.value_inj hδ h).2,
    D.base_torus hp a, fun x ζ hx => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa [twist, mult] using isCoprime_one_right
    · refine ⟨-q i, D.s i.succ, ?_⟩
      have := D.det i.succ
      simp at this
      simp [twist, mult]
      linarith
  · rcases D.mem_or_core x with ⟨y, rfl⟩ | ⟨a', w, rfl⟩
    · rw [base_map] at hx
      obtain ⟨x, hy, -⟩ := KeyChainSurgery.exists_eq_tubeFun hδ hx
      exact D.map_mem a y x hy
    · rw [base_core] at hx
      obtain ⟨rfl, -⟩ := KeyChainSurgery.value_inj hδ hx
      exact mem_range_self _

/-- The projection is continuous. -/
theorem continuous_base (hp : ∀ i, 2 ≤ p i) : Continuous D.base := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases D.mem_or_core x with ⟨y, rfl⟩ | ⟨a, w, rfl⟩
  · rw [← D.isOpenEmbedding_map.continuousAt_iff]
    rw [show D.base ∘ D.map = fun y : (roundChain n).toSphere.complement =>
      proj (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) from funext D.base_map]
    exact (KeyChainSurgery.continuous_proj.comp continuous_subtype_val).continuousAt
  · rw [← (D.isOpenEmbedding_torus a).continuousAt_iff, ContinuousAt, Function.comp_apply,
      base_core, show D.base ∘ D.torus a = _ from funext (D.base_torus hp a)]
    refine (tendsto_value hδ a).comp ((tendsto_root (mult_ne_zero hp a)).comp ?_)
    exact continuous_tubeProj.tendsto' _ _ ((tubeProj_eq_zero_iff (mult_ne_zero hp a)).2 rfl)

/-- The projection is onto. -/
theorem surjective_base : Function.Surjective D.base := fun P => by
  obtain ⟨y, rfl⟩ := KeyChainSurgery.proj_surjective P
  by_cases hy : y ∈ (roundChain n).toSphere.complement
  · exact ⟨D.map ⟨y, hy⟩, D.base_map _⟩
  · rw [KeyChainSurgery.mem_complement_iff hδ] at hy
    push Not at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨D.torus a (0, 1), (D.base_core a 1).trans ha.symm⟩

/-- **The fibres in the complement of the link are regular.** -/
theorem exists_isTubeOver_map (y : (roundChain n).toSphere.complement) :
    ∃ (φ : ℂ × Circle → M) (j : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsTubeOver D.base 0 1 φ j ∧ D.base (D.map y) = j 0 := by
  obtain ⟨y, hy⟩ := y
  have hy' := (KeyChainSurgery.mem_complement_iff hδ y).1 hy
  have hv : sndCoord y ≠ 0 := sndCoord_ne_zero hδ hy
  have hu : ‖fstCoord y‖ < 1 := by
    have := norm_sq_add_norm_sq y
    nlinarith [norm_nonneg (fstCoord y), norm_pos_iff.2 hv, norm_nonneg (sndCoord y)]
  have hc : ∀ i, fstCoord y ≠ centre n i / 4 := fun i hi =>
    hy' i.succ ((KeyChainSurgery.proj_eq_iff _ _).2 (Or.inr ⟨hv,
      KeyChainSurgery.sndCoord_sphereCoord_ne_zero (norm_tubePoint_lt hδ i.succ _),
      by rw [hi, fstCoord_tubeFun_succ hδ]; simp [tubeRep, KeyChain.squash_zero]⟩))
  -- a small disc of values of the first coordinate
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    (isOpen_ball.sdiff (finite_range fun i => centre n i / 4).isClosed :
      IsOpen (ball (0 : ℂ) 1 \ range fun i => centre n i / 4)) (fstCoord y)
    ⟨mem_ball_zero_iff.2 hu, fun ⟨i, hi⟩ => hc i hi.symm⟩
  let d : ℂ → ℂ := fun ζ => fstCoord y + KeyChain.squash ρ 1 ζ
  have hd : ∀ ζ, d ζ ∈ ball (0 : ℂ) 1 \ range fun i => centre n i / 4 := fun ζ =>
    hball (mem_ball_iff_norm.2 (by simpa [d] using norm_squash_one_lt hρ ζ))
  have hdc : Continuous d := continuous_const.add (KeyChain.contDiff_squash zero_le_one).continuous
  have hdi : Function.Injective d := fun ζ ζ' h =>
    KeyChain.squash_injective hρ.ne' zero_le_one (add_left_cancel h)
  have hd1 : ∀ ζ, 0 < 1 - ‖d ζ‖ ^ 2 := fun ζ => by
    have := mem_ball_zero_iff.1 (hd ζ).1
    nlinarith [norm_nonneg (d ζ)]
  -- the tube of the circles over it
  let c : ℂ → ℝ := fun ζ => √(1 - ‖d ζ‖ ^ 2)
  have hc0 : ∀ ζ, (c ζ : ℂ) ≠ 0 := fun ζ => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hd1 ζ)).ne'
  let pt : ℂ × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
    ofCoord (d x.1) (c x.1 * (x.2 : ℂ)) (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hd1 _).le]
      ring)
  have hsnd : ∀ x, sndCoord (pt x) = c x.1 * (x.2 : ℂ) := fun x => Complex.ext rfl rfl
  have hsnd0 : ∀ x, sndCoord (pt x) ≠ 0 := fun x => by
    rw [hsnd]
    exact mul_ne_zero (hc0 _) (Circle.coe_ne_zero _)
  have hmem : ∀ x, pt x ∈ (roundChain n).toSphere.complement := fun x => by
    rw [KeyChainSurgery.mem_complement_iff hδ]
    intro a ha
    obtain ⟨z, hz, hz0⟩ := KeyChainSurgery.exists_eq_tubeFun hδ ha
    rw [KeyChainSurgery.tubeParam_eq_zero_iff] at hz0
    revert hz
    refine Fin.cases (fun hz => ?_) (fun i hz => ?_) a
    · obtain ⟨c, -, hc⟩ := sndCoord_tubeFun_zero hδ z
      exact hsnd0 x (by rw [hz, hc, hz0, mul_zero])
    · refine (hd x.1).2 ⟨i, ?_⟩
      have := (congrArg fstCoord hz).trans (fstCoord_tubeFun_succ hδ i z)
      rw [hz0, KeyChain.squash_zero, add_zero] at this
      exact this.symm
  have hptc : Continuous pt := by
    have hv' : Continuous fun x : ℂ × Circle => (c x.1 : ℂ) * (x.2 : ℂ) := by
      simp only [c]
      fun_prop
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [Complex.continuous_re.comp (hdc.comp continuous_fst),
      Complex.continuous_im.comp (hdc.comp continuous_fst), Complex.continuous_re.comp hv',
      Complex.continuous_im.comp hv']
  have hpti : Function.Injective pt := fun x x' hxx => by
    have h1 : x.1 = x'.1 := hdi (congrArg fstCoord hxx :)
    have h2 := congrArg sndCoord hxx
    rw [hsnd, hsnd, h1] at h2
    exact Prod.ext h1 (Circle.ext (mul_left_cancel₀ (hc0 _) h2))
  refine ⟨fun x => D.map ⟨pt x, hmem x⟩, fun ζ => proj (pt (ζ, 1)),
    ⟨isOpenEmbedding_of_injective (D.isOpenEmbedding_map.continuous.comp (hptc.subtype_mk _))
      (fun x x' h => hpti (congrArg Subtype.val (D.isOpenEmbedding_map.injective h))),
      isCoprime_one_right, one_ne_zero, fun ζ ζ' h => ?_, fun x => ?_, fun x ζ hx => ?_⟩, ?_⟩
  · rcases (KeyChainSurgery.proj_eq_iff _ _).1 h with ⟨h0, -⟩ | ⟨-, -, hf⟩
    · exact absurd h0 (hsnd0 _)
    · exact hdi hf
  · rw [base_map]
    refine (KeyChainSurgery.proj_eq_iff _ _).2 (Or.inr ⟨hsnd0 _, hsnd0 _, congrArg d ?_⟩)
    simp [tubeProj]
  · rcases D.mem_or_core x with ⟨z, rfl⟩ | ⟨a, w, rfl⟩
    · rw [base_map] at hx
      rcases (KeyChainSurgery.proj_eq_iff _ _).1 hx with ⟨-, h0⟩ | ⟨hz0, -, hz⟩
      · exact absurd h0 (hsnd0 _)
      refine ⟨(ζ, ⟨dir (sndCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        mem_sphere_zero_iff_norm.2 (norm_dir hz0)⟩), congrArg D.map (Subtype.ext ?_)⟩
      refine ext_coord hz.symm ?_
      rw [hsnd]
      change ((√(1 - ‖d ζ‖ ^ 2) : ℝ) : ℂ) * dir _ = _
      have hzd : fstCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = d ζ := hz
      have hn := norm_sq_add_norm_sq (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      rw [← hzd, show (1 : ℝ) - ‖fstCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖ ^ 2 =
        ‖sndCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _), dir, mul_div_cancel₀ _ (by simpa using hz0)]
    · rw [base_core] at hx
      exact absurd hx.symm ((KeyChainSurgery.mem_complement_iff hδ _).1 (hmem (ζ, 1)) a)
  · rw [base_map]
    refine (KeyChainSurgery.proj_eq_iff _ _).2 (Or.inr ⟨hv, hsnd0 _, ?_⟩)
    simp [pt, d, KeyChain.squash_zero]

/-- **The fibration** of the surgered manifold by the point inverses of the projection. -/
theorem exists_seifertFibration [T2Space M] [CompactSpace M] (hp : ∀ i, 2 ≤ p i) :
    ∃ S : SeifertFibration M, S.fibres = Setoid.ker D.base ∧
      Nonempty (Quotient S.fibres ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hM : IsOrientableManifold M := by
    have hsc : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
    let d := Manifold.OverHalfSpace.diffeomorph 3 M 1
    have : T2Space (Manifold.OverHalfSpace 3 M) := d.toHomeomorph.symm.isEmbedding.t2Space
    have : SecondCountableTopology (Manifold.OverHalfSpace 3 M) :=
      d.toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact (IsOrientableManifold.of_isOrientable
      ⟨Manifold.OverHalfSpace.orientation 3 oM⟩).of_homeomorph d.toHomeomorph.symm
  refine exists_seifertFibration_of_isTubeOver hM (D.continuous_base hp) D.surjective_base
    fun x => ?_
  rcases D.mem_or_core x with ⟨y, rfl⟩ | ⟨a, w, rfl⟩
  · obtain ⟨φ, j, hφ, hy⟩ := D.exists_isTubeOver_map y
    exact ⟨0, 1, φ, j, hφ, hy⟩
  · exact ⟨_, _, _, _, D.isTubeOver_torus hp a, by rw [base_core, root_zero]⟩

end SolidTori

end FurtherTheory.KeyChainInvariants
