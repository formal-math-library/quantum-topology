/-
The field along the crossings of a straight pair, and its signs on the edge.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Tubes
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The field along the crossings of a straight pair

In the cover the turns of the two maps near one have differentials `a` and `b`; the vector
`crossVec a b` is killed by both and runs along the crossings.  Where the pair is straight with
degrees `1` and `-1` about the strands it points away from the tubes, and out of the cylinder at
the wall.

## Main definitions

* `FloerLinks.GrigsbyNi.crossVec`, `FloerLinks.GrigsbyNi.triple`
* `FloerLinks.GrigsbyNi.LiftedExterior.pulledTurn`
* `FloerLinks.GrigsbyNi.LiftedExterior.crossField`
* `FloerLinks.GrigsbyNi.LiftedExterior.tubeRadius`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.tubeRadius_rises`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.norm_rises`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon.Sutured Manifold3.DoubleSum

/-- The vector product of two functionals of space. -/
def crossVec (a b : ℂ × ℝ →L[ℝ] ℝ) : ℂ × ℝ :=
  (⟨a (Complex.I, 0) * b (0, 1) - a (0, 1) * b (Complex.I, 0),
    a (0, 1) * b (1, 0) - a (1, 0) * b (0, 1)⟩,
    a (1, 0) * b (Complex.I, 0) - a (Complex.I, 0) * b (1, 0))

/-- The triple product of three vectors of space. -/
def triple (x y z : ℂ × ℝ) : ℝ :=
  x.1.re * (y.1.im * z.2 - z.1.im * y.2) - x.1.im * (y.1.re * z.2 - z.1.re * y.2) +
    x.2 * (y.1.re * z.1.im - z.1.re * y.1.im)

/-- A functional of space in coordinates. -/
theorem apply_eq_coords (a : ℂ × ℝ →L[ℝ] ℝ) (x : ℂ × ℝ) :
    a x = x.1.re * a (1, 0) + x.1.im * a (Complex.I, 0) + x.2 * a (0, 1) := by
  conv_lhs => rw [show x = x.1.re • ((1 : ℂ), (0 : ℝ)) + x.1.im • (Complex.I, (0 : ℝ)) +
    x.2 • ((0 : ℂ), (1 : ℝ)) from Prod.ext (by apply Complex.ext <;> simp) (by simp)]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The two functionals kill their product. -/
theorem apply_crossVec (a b : ℂ × ℝ →L[ℝ] ℝ) : a (crossVec a b) = 0 ∧ b (crossVec a b) = 0 := by
  rw [apply_eq_coords a, apply_eq_coords b]
  simp only [crossVec]
  constructor <;> ring

/-- A vector killed by both functionals is a multiple of their product. -/
theorem triple_smul_crossVec {a b : ℂ × ℝ →L[ℝ] ℝ} {x : ℂ × ℝ} (hax : a x = 0) (hbx : b x = 0)
    (y z : ℂ × ℝ) : triple x y z • crossVec a b = (a y * b z - a z * b y) • x := by
  rw [apply_eq_coords a] at hax
  rw [apply_eq_coords b] at hbx
  rw [apply_eq_coords a y, apply_eq_coords a z, apply_eq_coords b y, apply_eq_coords b z]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [triple, crossVec, Prod.smul_fst, Complex.smul_re, smul_eq_mul]
    linear_combination (norm := ring_nf)
      ((y.1.re * b (1, 0) + y.1.im * b (Complex.I, 0) + y.2 * b (0, 1)) * z.1.re -
        (z.1.re * b (1, 0) + z.1.im * b (Complex.I, 0) + z.2 * b (0, 1)) * y.1.re) * hax -
      ((y.1.re * a (1, 0) + y.1.im * a (Complex.I, 0) + y.2 * a (0, 1)) * z.1.re -
        (z.1.re * a (1, 0) + z.1.im * a (Complex.I, 0) + z.2 * a (0, 1)) * y.1.re) * hbx
  · simp only [triple, crossVec, Prod.smul_fst, Complex.smul_im, smul_eq_mul]
    linear_combination (norm := ring_nf)
      ((y.1.re * b (1, 0) + y.1.im * b (Complex.I, 0) + y.2 * b (0, 1)) * z.1.im -
        (z.1.re * b (1, 0) + z.1.im * b (Complex.I, 0) + z.2 * b (0, 1)) * y.1.im) * hax -
      ((y.1.re * a (1, 0) + y.1.im * a (Complex.I, 0) + y.2 * a (0, 1)) * z.1.im -
        (z.1.re * a (1, 0) + z.1.im * a (Complex.I, 0) + z.2 * a (0, 1)) * y.1.im) * hbx
  · simp only [triple, crossVec, Prod.smul_snd, smul_eq_mul]
    linear_combination (norm := ring_nf)
      ((y.1.re * b (1, 0) + y.1.im * b (Complex.I, 0) + y.2 * b (0, 1)) * z.2 -
        (z.1.re * b (1, 0) + z.1.im * b (Complex.I, 0) + z.2 * b (0, 1)) * y.2) * hax -
      ((y.1.re * a (1, 0) + y.1.im * a (Complex.I, 0) + y.2 * a (0, 1)) * z.2 -
        (z.1.re * a (1, 0) + z.1.im * a (Complex.I, 0) + z.2 * a (0, 1)) * y.2) * hbx

/-- Independent functionals have a product. -/
theorem crossVec_ne_zero {a b : ℂ × ℝ →L[ℝ] ℝ} {y z : ℂ × ℝ}
    (h : a y * b z - a z * b y ≠ 0) : crossVec a b ≠ 0 := fun h0 => h <| by
  have e1 := congrArg (fun p : ℂ × ℝ => p.1.re) h0
  have e2 := congrArg (fun p : ℂ × ℝ => p.1.im) h0
  have e3 := congrArg (fun p : ℂ × ℝ => p.2) h0
  simp only [crossVec, Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at e1 e2 e3
  rw [apply_eq_coords a y, apply_eq_coords a z, apply_eq_coords b y, apply_eq_coords b z]
  linear_combination (y.1.im * z.2 - z.1.im * y.2) * e1 - (y.1.re * z.2 - z.1.re * y.2) * e2 +
    (y.1.re * z.1.im - z.1.re * y.1.im) * e3

/-- A map of space multiplies the triple product by its determinant. -/
theorem triple_map (M : ℂ × ℝ →L[ℝ] ℂ × ℝ) (x y z : ℂ × ℝ) :
    triple (M x) (M y) (M z) = M.det * triple x y z := by
  set e : (ℂ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1.re, p.1.im, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      left_inv := fun p => rfl
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  set B := Module.Basis.ofEquivFun e
  have he : ∀ p i, B.repr p i = ![p.1.re, p.1.im, p.2] i := fun p i => rfl
  have hdet : ∀ x y z, B.det ![x, y, z] = triple x y z := fun x y z => by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, he, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, triple]
    ring
  have h := B.det_comp (M : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ![x, y, z]
  rw [hdet] at h
  rw [← hdet, show ![M x, M y, M z] = (M : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ ![x, y, z] from by
    funext i; fin_cases i <;> rfl]
  exact h

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ}

/-- The turn of a map of the exterior near one, in the cover. -/
def pulledTurn (φ : N → ℂ) (p : ℂ × ℝ) : ℝ := nearTurn (φ (X.proj p))

/-- The field along the crossings. -/
def crossField (φ ψ : N → ℂ) (p : ℂ × ℝ) : ℂ × ℝ :=
  crossVec (fderiv ℝ (X.pulledTurn φ) p) (fderiv ℝ (X.pulledTurn ψ) p)

/-- The distance from the core in the coordinates of the tube, and two outside. -/
def tubeRadius : ℂ × ℝ → ℝ := X.glue (fun _ q => ‖q.2‖) fun _ => 2

/-- The distance from the core in a tube. -/
theorem tubeRadius_tube (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    X.tubeRadius (X.tube i q) = ‖q.2‖ := X.glue_tube _ _ i hq

/-- A distance below two is taken in a tube. -/
theorem exists_of_tubeRadius_lt {p : ℂ × ℝ} (h : X.tubeRadius p < 2) :
    ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ = X.tubeRadius p ∧ X.tube i q = p := by
  by_cases he : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p
  · obtain ⟨i, q, hq, rfl⟩ := he
    exact ⟨i, q, (X.tubeRadius_tube i hq).symm, rfl⟩
  · push Not at he
    rw [tubeRadius, X.glue_eq _ _ fun i q hq e => absurd e (he i q hq)] at h
    exact absurd h (lt_irrefl 2)

/-- The closed cylinder without the open tubes by the distance from the cores. -/
theorem mem_liftedSide_iff {p : ℂ × ℝ} :
    p ∈ X.liftedSide ↔ ‖p.1‖ ≤ X.radius ∧ 1 ≤ X.tubeRadius p := by
  refine and_congr_right fun _ => ⟨fun h => le_of_not_gt fun hlt => ?_, fun h i q hq he => ?_⟩
  · obtain ⟨i, q, hq, he⟩ := X.exists_of_tubeRadius_lt (hlt.trans one_lt_two)
    exact h i q (hq.trans_lt hlt) he
  · rw [← he, X.tubeRadius_tube i (hq.trans one_lt_two)] at h
    exact h.not_gt hq

/-- Inside the cylinder and off the closed tubes the exterior is a neighbourhood. -/
theorem liftedSide_mem_nhds {p : ℂ × ℝ} (hp : ‖p.1‖ < X.radius) (ht : 1 < X.tubeRadius p) :
    X.liftedSide ∈ 𝓝 p := by
  have h1 : p ∉ X.tubes 1 := fun h => by
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    rw [X.tubeRadius_tube i (lt_of_le_of_lt hq one_lt_two)] at ht
    exact ht.not_ge hq
  filter_upwards [(X.isClosed_tubes 1).isOpen_compl.mem_nhds h1,
    (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with y hy hy'
  exact ⟨le_of_lt hy', fun i q hq he => hy (mem_iUnion.2 ⟨i, q, le_of_lt hq, he⟩)⟩

/-- The distance from the core is smooth in a tube off the core. -/
theorem contDiffAt_tubeRadius (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) (h0 : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ X.tubeRadius (X.tube i q) := by
  obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube i hq
  set e := (X.contDiff_tube i).contDiffAt (x := q)
  have hinv : ContDiffAt ℝ ∞ (e.localInverse hL.hasFDerivAt (by simp)) (X.tube i q) :=
    e.to_localInverse hL.hasFDerivAt (by simp)
  have hval := e.localInverse_apply_image hL.hasFDerivAt (by simp)
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun y => ‖(e.localInverse hL.hasFDerivAt (by simp) y).2‖) ?_ ?_
  · refine (contDiffAt_norm ℝ ?_).comp (X.tube i q) (contDiffAt_snd.comp (X.tube i q) hinv)
    rw [hval]
    exact h0
  · filter_upwards [(e.hasStrictFDerivAt' hL.hasFDerivAt (by simp)).eventually_right_inverse,
      hinv.continuousAt.preimage_mem_nhds (hval.symm ▸
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hq)] with y hy hy2
    exact (congrArg X.tubeRadius hy).symm.trans (X.tubeRadius_tube i hy2)

/-- A smooth map of the exterior is smooth on the domain of the covering map. -/
theorem contDiffAt_pull (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {p : ℂ × ℝ} (hp : p ∈ X.domain) :
    ContDiffAt ℝ ∞ (fun y => φ (X.proj y)) p :=
  contMDiffAt_iff_contDiffAt.1 ((hφ (X.proj p)).comp p
    (X.contMDiffOn_proj.contMDiffAt (X.isOpen_domain.mem_nhds hp)))

/-- The pulled turn is smooth on the domain of the covering map. -/
theorem contDiffAt_pulledTurn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {p : ℂ × ℝ}
    (hp : p ∈ X.domain) : ContDiffAt ℝ ∞ (X.pulledTurn φ) p :=
  contDiff_nearTurn.contDiffAt.comp p (X.contDiffAt_pull hφ hp)

/-- The field along the crossings is smooth on the domain of the covering map. -/
theorem contDiffAt_crossField (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) {p : ℂ × ℝ} (hp : p ∈ X.domain) :
    ContDiffAt ℝ ∞ (X.crossField φ ψ) p := by
  have h : ∀ {θ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → ∀ v,
      ContDiffAt ℝ ∞ (fun y => fderiv ℝ (X.pulledTurn θ) y v) p := fun hθ v =>
    ((X.contDiffAt_pulledTurn hθ hp).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    (((((h hφ _).mul (h hψ _)).sub ((h hφ _).mul (h hψ _)))).prodMk
      (((h hφ _).mul (h hψ _)).sub ((h hφ _).mul (h hψ _))))).prodMk
    (((h hφ _).mul (h hψ _)).sub ((h hφ _).mul (h hψ _)))

variable {X}

/-- The pulled turn along a curve on which the map turns linearly from one. -/
theorem fderiv_pulledTurn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {γ : ℝ → ℂ × ℝ} {d : ℂ × ℝ} {c : ℝ}
    (hp : γ 0 ∈ X.domain) (hd : HasDerivAt γ d 0)
    (he : ∀ᶠ x in 𝓝 0, φ (X.proj (γ x)) = (Circle.exp (2 * π * (c * x)) : ℂ)) :
    fderiv ℝ (X.pulledTurn φ) (γ 0) d = c := by
  have h1 := ((X.contDiffAt_pulledTurn hφ hp).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) hd
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), |c * x| < 1 / 6 :=
    (isOpen_lt (continuous_const.mul continuous_id).abs continuous_const).mem_nhds
      (show |c * (0 : ℝ)| < 1 / 6 by norm_num)
  have h2 : (X.pulledTurn φ ∘ γ) =ᶠ[𝓝 0] fun x => c * x := by
    filter_upwards [he, hsmall] with x hx hx'
    show nearTurn (φ (X.proj (γ x))) = c * x
    have hre : 1 / 4 ≤ (Circle.exp (2 * π * (c * x)) : ℂ).re := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← cos_abs]
      have hb : |2 * π * (c * x)| ≤ π / 3 := by
        rw [abs_mul, abs_of_pos two_pi_pos]
        nlinarith [pi_pos]
      have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hb
      rw [cos_pi_div_three] at this
      linarith
    rw [hx, nearTurn_eq hre, signedTurn_exp (hx'.trans (by norm_num))]
  have h3 : HasDerivAt (X.pulledTurn φ ∘ γ) c 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul c).congr_deriv (mul_one c)).congr_of_eventuallyEq h2
  exact h1.unique h3

/-- A point of the unit circle turned by an angle. -/
theorem hasDerivAt_mul_exp (v : ℂ) :
    HasDerivAt (fun x : ℝ => v * Complex.exp (x * Complex.I)) (Complex.I * v) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul v
  simpa [mul_comm] using h

/-- A turned point in terms of the turn. -/
theorem div_norm_mul_exp {v : ℂ} (x : ℝ) :
    (v * Complex.exp (x * Complex.I)) / (‖v * Complex.exp (x * Complex.I)‖ : ℂ) =
      v / (‖v‖ : ℂ) * (Circle.exp (2 * π * (x / (2 * π))) : ℂ) := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_div_cancel₀ _ two_pi_pos.ne',
    Circle.coe_exp, mul_div_right_comm]

/-- On a tube torus the crossings leave the tube. -/
theorem IsStraightPair.tubeRadius_rises (h : X.IsStraightPair φ ψ k 1) (i : Fin n) (s : ℝ) {v : ℂ}
    (hv : ‖v‖ = 1) (hP : φ (X.proj (X.tube i (s, v))) = 1)
    (hQ : ψ (X.proj (X.tube i (s, v))) = 1) :
    0 < fderiv ℝ X.tubeRadius (X.tube i (s, v)) (X.crossField φ ψ (X.tube i (s, v))) := by
  obtain ⟨δ₁, hδ₁, hl⟩ := h.left.exists_tube
  obtain ⟨δ₂, hδ₂, hr⟩ := h.right.exists_tube
  obtain ⟨α, hα⟩ := hl i
  obtain ⟨β, hβ⟩ := hr i
  have hv0 : v ≠ 0 := fun e => by simp [e] at hv
  have hvd : v / (‖v‖ : ℂ) = v := by rw [hv, Complex.ofReal_one, div_one]
  have hq2 : ‖((s, v) : ℝ × ℂ).2‖ < 2 := by show ‖v‖ < 2; linarith
  set p := X.tube i (s, v)
  have hp : p ∈ X.domain := X.tube_mem_domain i hq2 hv0
  have hv1 : ∀ u : ℂ, ‖u‖ = 1 → |‖u‖ - 1| < δ₁ ∧ |‖u‖ - 1| < δ₂ := fun u hu => by
    rw [hu, sub_self, abs_zero]; exact ⟨hδ₁, hδ₂⟩
  have hA := (hα s v (hv1 v hv).1).symm.trans hP
  have hB := (hβ s v (hv1 v hv).2).symm.trans hQ
  set L := fderiv ℝ (X.tube i) (s, v)
  have hTd : HasFDerivAt (X.tube i) L (s, v) :=
    ((X.contDiff_tube i).differentiable (by simp) _).hasFDerivAt
  -- along the radius
  have c1 : HasDerivAt (fun x : ℝ => X.tube i (s, ((1 + x : ℝ) : ℂ) * v)) (L (0, v)) 0 := by
    have h0 : HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ) * v) v 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const v)
    exact hTd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) s).prodMk h0) (by simp)
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < δ₁ ∧ |x| < δ₂ ∧ |x| < 1 / 2 :=
    ((isOpen_lt continuous_abs continuous_const).inter
      ((isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt continuous_abs continuous_const))).mem_nhds
      ⟨by simpa using hδ₁, by simpa using hδ₂, by simp⟩
  have hnorm : ∀ x : ℝ, |x| < 1 / 2 → ‖((1 + x : ℝ) : ℂ) * v‖ = 1 + x := fun x hx => by
    rw [norm_mul, hv, mul_one, Complex.norm_real, norm_of_nonneg (by linarith [abs_lt.1 hx])]
  have hunit : ∀ x : ℝ, |x| < 1 / 2 →
      ((1 + x : ℝ) : ℂ) * v / (‖((1 + x : ℝ) : ℂ) * v‖ : ℂ) = v := fun x hx => by
    rw [hnorm x hx, mul_div_assoc, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.2 (by linarith [abs_lt.1 hx])
  have hρ : fderiv ℝ X.tubeRadius p (L (0, v)) = 1 := by
    have h1 := ((X.contDiffAt_tubeRadius i hq2 hv0).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) c1 (by simp)
    have h2 : (fun x : ℝ => X.tubeRadius (X.tube i (s, ((1 + x : ℝ) : ℂ) * v))) =ᶠ[𝓝 0]
        fun x => 1 + x := by
      filter_upwards [hsmall] with x ⟨_, _, hx⟩
      rw [X.tubeRadius_tube i (q := (s, ((1 + x : ℝ) : ℂ) * v))
        (by show ‖_‖ < (2 : ℝ); rw [hnorm x hx]; linarith [abs_lt.1 hx])]
      exact hnorm x hx
    exact h1.unique (((hasDerivAt_id (0 : ℝ)).const_add 1).congr_of_eventuallyEq h2)
  -- the two turns along the radius, the circle and the line
  have key : ∀ {θ : N → ℂ} {μ : ℤ} {γ₀ δ : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      (∀ᶠ x in 𝓝 (0 : ℝ), |x| < δ) →
      (∀ x : ℝ, ∀ u : ℂ, |‖u‖ - 1| < δ → θ (X.proj (X.tube i (x, u))) =
        (Circle.exp (2 * π * (k * x + γ₀)) : ℂ) * (u / (‖u‖ : ℂ)) ^ μ) → 0 < δ →
      θ (X.proj p) = 1 →
      fderiv ℝ (X.pulledTurn θ) p (L (0, v)) = 0 ∧
        fderiv ℝ (X.pulledTurn θ) p (L (0, Complex.I * v)) = μ / (2 * π) ∧
        fderiv ℝ (X.pulledTurn θ) p (L (1, 0)) = k := by
    intro θ μ γ₀ δ hθ hδev hform hδ h1
    have hbase := (hform s v (by rw [hv, sub_self, abs_zero]; exact hδ)).symm.trans h1
    rw [hvd] at hbase
    refine ⟨?_, ?_, ?_⟩
    · have h := fderiv_pulledTurn (X := X) (c := 0) hθ (by simpa using hp) c1 ?_
      · simpa using h
      filter_upwards [hδev, hsmall] with x hx ⟨_, _, hx'⟩
      rw [hform s _ (by rw [hnorm x hx', show 1 + x - 1 = x by ring]; exact hx), hunit x hx',
        hbase, zero_mul, mul_zero, Circle.exp_zero, Circle.coe_one]
    · have c2 : HasDerivAt (fun x : ℝ => X.tube i (s, v * Complex.exp (x * Complex.I)))
          (L (0, Complex.I * v)) 0 :=
        hTd.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_mul_exp v)) (by simp)
      have h := fderiv_pulledTurn (X := X) (c := μ / (2 * π)) hθ (by simpa using hp) c2 ?_
      · simpa using h
      refine Eventually.of_forall fun x => ?_
      have hx : |‖v * Complex.exp (x * Complex.I)‖ - 1| < δ := by
        rw [norm_mul, hv, Complex.norm_exp_ofReal_mul_I, mul_one, sub_self, abs_zero]
        exact hδ
      rw [hform s _ hx, div_norm_mul_exp, hvd, mul_zpow, ← mul_assoc, hbase, one_mul,
        ← Circle.coe_zpow, ← Circle.exp_zsmul]
      congr 2
      rw [zsmul_eq_mul]
      ring
    · have c3 : HasDerivAt (fun x : ℝ => X.tube i (s + x, v)) (L (1, 0)) 0 :=
        hTd.comp_hasDerivAt_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).const_add s).prodMk (hasDerivAt_const (0 : ℝ) v)) (by simp)
      have h := fderiv_pulledTurn (X := X) (c := k) hθ (by simpa using hp) c3 ?_
      · simpa using h
      refine Eventually.of_forall fun x => ?_
      rw [hform (s + x) v (by rw [hv, sub_self, abs_zero]; exact hδ), hvd,
        show (Circle.exp (2 * π * (k * (s + x) + γ₀)) : ℂ) =
          Circle.exp (2 * π * (k * s + γ₀)) * Circle.exp (2 * π * (k * x)) by
            rw [← Circle.coe_mul, ← Circle.exp_add]; ring_nf]
      rw [mul_right_comm, hbase, one_mul]
  obtain ⟨a1, a2, a3⟩ := key h.isCrossing.left.contMDiff (hsmall.mono fun x hx => hx.1)
    (fun x u hu => hα x u hu) hδ₁ hP
  obtain ⟨b1, b2, b3⟩ := key h.isCrossing.right.contMDiff (hsmall.mono fun x hx => hx.2.1)
    (fun x u hu => hβ x u hu) hδ₂ hQ
  set M := L.comp (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ : ℂ × ℝ →L[ℝ] ℝ × ℂ)
  have hT : triple (L (0, v)) (L (0, Complex.I * v)) (L (1, 0)) =
      M.det * triple (v, 0) (Complex.I * v, 0) (0, 1) := by
    simpa [M] using triple_map M (v, 0) (Complex.I * v, 0) (0, 1)
  have hT0 : triple (v, 0) (Complex.I * v, 0) (0, 1) = 1 := by
    have hn : v.re * v.re + v.im * v.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
    simp only [triple, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    linarith
  rw [hT0, mul_one] at hT
  have hdet : 0 < M.det := X.det_tube_pos i _ hq2
  have hc := triple_smul_crossVec a1 b1 (L (0, Complex.I * v)) (L (1, 0))
  rw [hT, a2, a3, b2, b3] at hc
  have hc' := congrArg (fderiv ℝ X.tubeRadius p) hc
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hρ, mul_one] at hc'
  refine (pos_iff_pos_of_mul_pos ?_).1 hdet
  show 0 < M.det * fderiv ℝ X.tubeRadius p (crossVec _ _)
  rw [hc']
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  push_cast
  have h2 : (0 : ℝ) < 1 / (2 * π) * k := by positivity
  rw [neg_div]
  linarith

/-- On the wall the crossings leave the cylinder. -/
theorem IsStraightPair.norm_rises (h : X.IsStraightPair φ ψ k 1) (hn : 0 < n) {z : ℂ} (t : ℝ)
    (hz : ‖z‖ = X.radius) (hP : φ (X.proj (z, t)) = 1) (hQ : ψ (X.proj (z, t)) = 1) :
    0 < fderiv ℝ (fun y : ℂ × ℝ => ‖y.1‖) (z, t) (X.crossField φ ψ (z, t)) := by
  obtain ⟨δ₁, hδ₁, α, hα⟩ := h.left.exists_wall
  obtain ⟨δ₂, hδ₂, β, hβ⟩ := h.right.exists_wall
  have hR := X.radius_pos
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz; linarith
  set p : ℂ × ℝ := (z, t)
  have hp : p ∈ X.domain :=
    ⟨hz.trans_lt X.radius_lt_one, fun i s he => by
      have := X.norm_tube_lt i (s, 0) (by simp)
      rw [he] at this
      exact this.ne hz⟩
  have c1 : HasDerivAt (fun x : ℝ => ((((1 + x : ℝ) : ℂ) * z, t) : ℂ × ℝ)) (z, 0) 0 := by
    have h0 : HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ) * z) z 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z)
    exact h0.prodMk (hasDerivAt_const 0 t)
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ),
      |x| * X.radius < δ₁ ∧ |x| * X.radius < δ₂ ∧ |x| < 1 / 2 :=
    ((isOpen_lt (continuous_abs.mul continuous_const) continuous_const).inter
      ((isOpen_lt (continuous_abs.mul continuous_const) continuous_const).inter
        (isOpen_lt continuous_abs continuous_const))).mem_nhds
      ⟨by simpa using hδ₁, by simpa using hδ₂, by simp⟩
  have hnorm : ∀ x : ℝ, |x| < 1 / 2 → ‖((1 + x : ℝ) : ℂ) * z‖ = (1 + x) * X.radius := fun x hx => by
    rw [norm_mul, hz, Complex.norm_real, norm_of_nonneg (by linarith [abs_lt.1 hx])]
  have hrise : fderiv ℝ (fun y : ℂ × ℝ => ‖y.1‖) p (z, 0) = X.radius := by
    have h1 := (((contDiffAt_norm ℝ (n := ∞) (show (p.1) ≠ 0 from hz0)).comp p
      contDiffAt_fst).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) c1
      (by simp [p])
    have h2 : (fun x : ℝ => ‖((1 + x : ℝ) : ℂ) * z‖) =ᶠ[𝓝 0]
        fun x => (1 + x) * X.radius := by
      filter_upwards [hsmall] with x ⟨_, _, hx⟩ using hnorm x hx
    exact h1.unique ((((((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const X.radius)).congr_deriv
      (one_mul _)).congr_of_eventuallyEq h2)
  have key : ∀ {θ : N → ℂ} {μ : ℤ} {γ₀ δ : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      (∀ᶠ x in 𝓝 (0 : ℝ), |x| * X.radius < δ) →
      (∀ u : ℂ, ∀ x : ℝ, |‖u‖ - X.radius| < δ → θ (X.proj (u, x)) =
        (Circle.exp (2 * π * (k * x + γ₀)) : ℂ) * (u / (‖u‖ : ℂ)) ^ μ) → 0 < δ →
      θ (X.proj p) = 1 →
      fderiv ℝ (X.pulledTurn θ) p (z, 0) = 0 ∧
        fderiv ℝ (X.pulledTurn θ) p (Complex.I * z, 0) = μ / (2 * π) ∧
        fderiv ℝ (X.pulledTurn θ) p (0, 1) = k := by
    intro θ μ γ₀ δ hθ hδev hform hδ h1
    have hbase := (hform z t (by rw [hz, sub_self, abs_zero]; exact hδ)).symm.trans h1
    refine ⟨?_, ?_, ?_⟩
    · have h := fderiv_pulledTurn (X := X) (c := 0) hθ (by simpa using hp) c1 ?_
      · simpa using h
      filter_upwards [hδev, hsmall] with x hx ⟨_, _, hx'⟩
      have hpos : (0 : ℝ) < 1 + x := by linarith [abs_lt.1 hx']
      rw [hform _ t (by
        rw [hnorm x hx', show (1 + x) * X.radius - X.radius = x * X.radius by ring, abs_mul,
          abs_of_pos hR]
        exact hx), hnorm x hx', ← hz, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hpos.ne'),
        hbase, zero_mul, mul_zero, Circle.exp_zero, Circle.coe_one]
    · have c2 : HasDerivAt (fun x : ℝ => ((z * Complex.exp (x * Complex.I), t) : ℂ × ℝ))
          (Complex.I * z, 0) 0 := (hasDerivAt_mul_exp z).prodMk (hasDerivAt_const (0 : ℝ) t)
      have h := fderiv_pulledTurn (X := X) (c := μ / (2 * π)) hθ (by simpa using hp) c2 ?_
      · simpa using h
      refine Eventually.of_forall fun x => ?_
      have hx : |‖z * Complex.exp (x * Complex.I)‖ - X.radius| < δ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz, sub_self, abs_zero]
        exact hδ
      rw [hform _ t hx, div_norm_mul_exp, mul_zpow, ← mul_assoc, hbase, one_mul,
        ← Circle.coe_zpow, ← Circle.exp_zsmul]
      congr 2
      rw [zsmul_eq_mul]
      ring
    · have c3 : HasDerivAt (fun x : ℝ => ((z, t + x) : ℂ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)
      have h := fderiv_pulledTurn (X := X) (c := k) hθ (by simpa using hp) c3 ?_
      · simpa using h
      refine Eventually.of_forall fun x => ?_
      rw [hform z (t + x) (by rw [hz, sub_self, abs_zero]; exact hδ),
        show (Circle.exp (2 * π * (k * (t + x) + γ₀)) : ℂ) =
          Circle.exp (2 * π * (k * t + γ₀)) * Circle.exp (2 * π * (k * x)) by
            rw [← Circle.coe_mul, ← Circle.exp_add]; ring_nf]
      rw [mul_right_comm, hbase, one_mul]
  obtain ⟨a1, a2, a3⟩ := key h.isCrossing.left.contMDiff (hsmall.mono fun x hx => hx.1)
    hα hδ₁ hP
  obtain ⟨b1, b2, b3⟩ := key h.isCrossing.right.contMDiff (hsmall.mono fun x hx => hx.2.1)
    hβ hδ₂ hQ
  have hT : triple (z, 0) (Complex.I * z, 0) (0, 1) = X.radius * X.radius := by
    have h1 : z.re * z.re + z.im * z.im = X.radius * X.radius := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, sq]
    simp only [triple, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    linarith
  have hc := triple_smul_crossVec a1 b1 (Complex.I * z, 0) (0, 1)
  rw [hT, a2, a3, b2, b3] at hc
  have hc' := congrArg (fderiv ℝ (fun y : ℂ × ℝ => ‖y.1‖) p) hc
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hrise] at hc'
  refine (pos_iff_pos_of_mul_pos ?_).1 (mul_pos hR hR)
  show 0 < X.radius * X.radius * fderiv ℝ (fun y : ℂ × ℝ => ‖y.1‖) p (crossVec _ _)
  rw [hc']
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  have h2 : (0 : ℝ) < n / (2 * π) * k * X.radius := by positivity
  ring_nf at h2 ⊢
  linarith

/-- At a crossing the two turns are independent. -/
theorem IsStraightPair.exists_turn_vector (h : X.IsStraightPair φ ψ k ε) {p : ℂ × ℝ}
    (hp : p ∈ X.liftedSide) (hP : φ (X.proj p) = 1) (hQ : ψ (X.proj p) = 1) (a b : ℝ) :
    ∃ v, fderiv ℝ (X.pulledTurn φ) p v = a ∧ fderiv ℝ (X.pulledTurn ψ) p v = b := by
  have hd := X.liftedSide_subset_domain hp
  have hside : 0 ≤ X.side (X.proj p) := (X.side_iff p hp.1 hd.2).2 hp.2
  have hd' : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨v, hv1, hv2⟩ := exists_pair_vector
    ((h.isCrossing.left.contMDiff_nearTurn _).mdifferentiableAt hd')
    ((h.isCrossing.right.contMDiff_nearTurn _).mdifferentiableAt hd')
    (h.isCrossing.pair _ ⟨⟨hside, hP⟩, hside, hQ⟩) a b
  obtain ⟨u, rfl⟩ := (X.bijective_mfderiv p hp.1 hd.2).2 v
  have hproj : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) X.proj p :=
    (X.contMDiffOn_proj.contMDiffAt (X.isOpen_domain.mem_nhds hd)).mdifferentiableAt hd'
  have key : ∀ {θ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => nearTurn (θ y)) →
      fderiv ℝ (X.pulledTurn θ) p u = mvfderiv (𝓡 3) (fun y => nearTurn (θ y)) (X.proj p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) X.proj p u) := fun {θ} hθ => by
    have h1 := mfderiv_comp p ((hθ _).mdifferentiableAt hd') hproj
    rw [mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 u
  exact ⟨u, (key h.isCrossing.left.contMDiff_nearTurn).trans hv1,
    (key h.isCrossing.right.contMDiff_nearTurn).trans hv2⟩

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
