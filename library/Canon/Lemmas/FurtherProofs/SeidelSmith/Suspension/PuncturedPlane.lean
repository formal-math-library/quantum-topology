/-
The strips of the punctured plane between the real axis and the unit circle.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CutOutPlane
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The punctured plane

In the plane without `-i` the real axis and the unit circle are two closed curves that meet in `-1`
and `1`.  The holomorphic strips between them are the constants at these corners and the translates
of one bigon from `-1` to `1`, and all are cut out transversally, the constants with index zero and
the bigon with index one.  The plane is a closed subset of `ℂ²`, with an exact area form for which
both curves are exact.

## Main definitions

* `SeidelSmith.puncturedPlane`, `SeidelSmith.realLine`, `SeidelSmith.unitCircle`: the curves.
* `SeidelSmith.planeBigon`: the bigon.
* `SeidelSmith.planeEmbedding`, `SeidelSmith.planeForm`: the closed embedding and the one-form.

## Main results

* `SeidelSmith.isStraightPair_plane`: the curves are straight in smooth charts.
* `SeidelSmith.strips_plane`: the strips.
* `SeidelSmith.isCutOutWithIndex_corner`, `SeidelSmith.isCutOutWithIndex_planeBigon`: their indices.
-/

open Set Metric HeegaardFloer EmbeddedKahler FarFloer.Sutured PlaneModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- The plane without `-i`. -/
def puncturedPlane : TopologicalSpace.Opens (Fin 1 → ℂ) where
  carrier := {ζ | ζ 0 ≠ -Complex.I}
  is_open' := isOpen_ne_fun (continuous_apply 0) continuous_const

/-- The real axis. -/
def realLine : Set puncturedPlane := {ζ | (ζ.1 0).im = 0}

/-- The unit circle. -/
def unitCircle : Set puncturedPlane := {ζ | ‖ζ.1 0‖ = 1}

/-- The corner `-1`. -/
def leftCorner : puncturedPlane :=
  ⟨fun _ => -1, fun h => by simpa using congrArg Complex.re h⟩

/-- The corner `1`. -/
def rightCorner : puncturedPlane :=
  ⟨fun _ => 1, fun h => by simpa using congrArg Complex.re h⟩

/-- The bigon omits `-i`. -/
theorem bigonMap_ne (z : ℂ) : bigonMap z ≠ -Complex.I := by
  intro h
  have hd := bigonMap_denom_ne_zero z
  rw [bigonMap, div_eq_iff hd] at h
  set a := (z + Complex.I) ^ (2⁻¹ : ℂ) with ha
  set b := (1 + Complex.I * z) ^ (2⁻¹ : ℂ) with hb
  have hab : a = -Complex.I * b := by
    have h1 : (1 + Complex.I) * (a + Complex.I * b) = 0 := by
      linear_combination h + b * Complex.I_sq
    have h2 : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    linear_combination (mul_eq_zero.1 h1).resolve_left h2
  have ha2 : a ^ 2 = z + Complex.I := by rw [ha, Complex.cpow_ofNat_inv_pow]
  have hb2 : b ^ 2 = 1 + Complex.I * z := by rw [hb, Complex.cpow_ofNat_inv_pow]
  have hz : z = -1 := by
    have h1 : (1 + Complex.I) * (z + 1) = 0 := by
      have : a ^ 2 = -b ^ 2 := by rw [hab]; linear_combination b ^ 2 * Complex.I_sq
      linear_combination this - ha2 - hb2
    have h2 : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    linear_combination (mul_eq_zero.1 h1).resolve_left h2
  have hre : 0 ≤ a.re := by rw [ha, Complex.cpow_inv_two_re]; positivity
  have hre' : 0 ≤ b.re := by rw [hb, Complex.cpow_inv_two_re]; positivity
  have him : a.im = -b.re := by rw [hab]; simp
  have h1 := congrArg Complex.im ha2
  rw [hz, sq] at h1
  simp at h1
  nlinarith

/-- The bigon between the axis and the circle. -/
def planeBigon : C(closedBall (0 : ℂ) 1, puncturedPlane) :=
  ⟨fun z => ⟨fun _ => bigonDisk z, bigonMap_ne z⟩,
    (continuous_pi fun _ => bigonDisk.continuous).subtype_mk _⟩

/-- The plane without `-i` as a closed subset of a vector space. -/
def planeEmbedding (ζ : puncturedPlane) : ℂ × ℂ := (ζ.1 0, (ζ.1 0 + Complex.I)⁻¹)

/-- The one-form `(x dy - y dx) / 2` of the first factor. -/
def planeForm (w : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (w.1.re • Complex.imCLM - w.1.im • Complex.reCLM).comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ)

/-! ### The curves -/

/-- The curves meet in the two corners. -/
theorem realLine_inter_unitCircle : realLine ∩ unitCircle = {leftCorner, rightCorner} := by
  ext ζ
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (ζ.1 0).im = 0 := h1
    have h2' : ‖ζ.1 0‖ = 1 := h2
    have h3 : ((ζ.1 0).re + 1) * ((ζ.1 0).re - 1) = 0 := by
      have := Complex.sq_norm (ζ.1 0)
      rw [h2', Complex.normSq_apply, h1'] at this
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · refine Or.inl (Subtype.ext (funext fun k => ?_))
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp [leftCorner]; linarith) (by simp [leftCorner, h1'])
    · refine Or.inr (Subtype.ext (funext fun k => ?_))
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp [rightCorner]; linarith) (by simp [rightCorner, h1'])
  · rintro (rfl | rfl) <;> exact ⟨by simp [realLine, leftCorner, rightCorner],
      by simp [unitCircle, leftCorner, rightCorner]⟩

/-- The coordinate of the plane without `-i`. -/
theorem continuous_coordinate : Continuous fun ζ : puncturedPlane => ζ.1 0 :=
  (continuous_apply 0).comp continuous_subtype_val

/-- The axis is closed. -/
theorem isClosed_realLine : IsClosed realLine :=
  isClosed_eq (Complex.continuous_im.comp continuous_coordinate) continuous_const

/-- The circle is closed. -/
theorem isClosed_unitCircle : IsClosed unitCircle :=
  isClosed_eq continuous_coordinate.norm continuous_const

/-- Smooth coordinates of the plane give a chart of the plane without `-i`. -/
theorem exists_chart_of_coordinate (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) {x : puncturedPlane} :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) (∞ : ℕ∞ω) puncturedPlane,
      ∀ ζ, (ζ ∈ φ.source ↔ ζ.1 0 ∈ e.source) ∧ φ ζ = fun _ => e (ζ.1 0) := by
  have hc : ContDiff ℝ ∞ fun w : Fin 1 → ℂ => w 0 := contDiff_apply ℝ ℂ 0
  have hs : ContDiff ℝ ∞ fun z : ℂ => fun _ : Fin 1 => z := contDiff_pi.2 fun _ => contDiff_id
  set i := puncturedPlane.openPartialHomeomorphSubtypeCoe ⟨x⟩
  set h := (Homeomorph.funUnique (Fin 1) ℂ).toOpenPartialHomeomorph
  set φ := i ≫ₕ h ≫ₕ e ≫ₕ h.symm
  have hφ : ∀ ζ, (ζ ∈ φ.source ↔ ζ.1 0 ∈ e.source) ∧ φ ζ = fun _ => e (ζ.1 0) := fun ζ =>
    ⟨by simp [φ, i, h], rfl⟩
  refine ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn (fun ζ hζ => ?_) (fun w hw => ?_), hφ⟩
  · have h1 : ContDiffAt ℝ ∞ (e ∘ fun w : Fin 1 → ℂ => w 0) ζ.1 :=
      (he.contDiffAt (e.open_source.mem_nhds ((hφ ζ).1.1 hζ))).comp ζ.1 hc.contDiffAt
    exact ((hs.contDiffAt.comp ζ.1 h1).contMDiffAt.comp ζ
      (contMDiff_subtype_val ζ)).contMDiffWithinAt
  · refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_
    have h1 : ContDiffAt ℝ ∞ (e.symm ∘ fun w : Fin 1 → ℂ => w 0) w :=
      (he'.contDiffAt (e.open_target.mem_nhds hw.1.1.2)).comp w hc.contDiffAt
    exact (hs.contDiffAt.comp w h1).contMDiffAt.contMDiffWithinAt.congr_of_mem
      (fun v hv => i.right_inv hv.2) hw

/-- Around each point there is a logarithm as a chart. -/
theorem exists_chart_log {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (x : puncturedPlane) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) (∞ : ℕ∞ω) puncturedPlane,
      ∀ ζ, (ζ ∈ φ.source ↔ a * ζ.1 0 ∈ Complex.slitPlane) ∧
        φ ζ = fun _ => b * Complex.log (a * ζ.1 0) := by
  set e : OpenPartialHomeomorph ℂ ℂ :=
    (Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph ≫ₕ Complex.expOpenPartialHomeomorph.symm ≫ₕ
      (Homeomorph.mulLeft₀ b hb).toOpenPartialHomeomorph
  have hs : ∀ z, z ∈ e.source ↔ a * z ∈ Complex.slitPlane := fun z => by
    simp [e, Complex.expOpenPartialHomeomorph]
  have h1 : ∀ z ∈ e.source, ContDiffAt ℂ ∞ (fun z => b * Complex.log (a * z)) z := fun z hz =>
    contDiffAt_const.mul ((Complex.contDiffAt_log ((hs z).1 hz)).comp z
      (contDiffAt_const.mul contDiffAt_id))
  have h2 : ContDiff ℂ ∞ fun z => a⁻¹ * Complex.exp (b⁻¹ * z) :=
    contDiff_const.mul (contDiff_const.mul contDiff_id).cexp
  obtain ⟨φ, hφ, h⟩ := exists_chart_of_coordinate e (x := x)
    (fun z hz => ((h1 z hz).restrict_scalars ℝ).contDiffWithinAt)
    (h2.restrict_scalars ℝ).contDiffOn
  exact ⟨φ, hφ, fun ζ => ⟨(h ζ).1.trans (hs _), (h ζ).2⟩⟩

/-- **The two curves are straight in smooth charts**: branches of the logarithm. -/
theorem isStraightPair_plane : IsStraightPair (d := 1) realLine unitCircle := by
  have hlog : ∀ {w : ℂ}, w ∈ Complex.slitPlane → ((Complex.log w).re = 0 ↔ ‖w‖ = 1) := by
    intro w hw
    rw [Complex.log_re, Real.log_eq_zero]
    have := norm_nonneg w
    have := norm_pos_iff.2 (Complex.slitPlane_ne_zero hw)
    constructor
    · rintro (h | h | h) <;> linarith
    · exact fun h => Or.inr (Or.inl h)
  refine ⟨fun x _ => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, hφ, h⟩ := exists_chart_of_coordinate (OpenPartialHomeomorph.refl ℂ) (x := x)
      contDiffOn_id contDiffOn_id
    refine ⟨φ, hφ, (h x).1.2 trivial, fun ζ _ => ?_⟩
    rw [(h ζ).2]
    exact ⟨fun h _ => h, fun h => h 0⟩
  · have hx' : ‖x.1 0‖ = 1 := hx
    have hx0 : x.1 0 ≠ 0 := fun h => by simp [h] at hx'
    obtain ⟨φ, hφ, h⟩ := exists_chart_log (inv_ne_zero hx0) Complex.I_ne_zero x
    refine ⟨φ, hφ, (h x).1.2 (by simp [hx0]), fun ζ hζ => ?_⟩
    have h1 := hlog ((h ζ).1.1 hζ)
    rw [norm_mul, norm_inv, hx', inv_one, one_mul] at h1
    rw [(h ζ).2]
    exact h1.symm.trans ⟨fun h _ => by simpa using h, fun h => by simpa using h 0⟩
  · have hx' : ‖x.1 0‖ = 1 := hx.2
    have him : (x.1 0).im = 0 := hx.1
    have hx0 : x.1 0 ≠ 0 := fun h => by simp [h] at hx'
    have hre : (x.1 0)⁻¹.re ≠ 0 := fun h => inv_ne_zero hx0 (Complex.ext h (by simp [him]))
    obtain ⟨φ, hφ, h⟩ := exists_chart_log (inv_ne_zero hx0) one_ne_zero x
    refine ⟨φ, hφ, (h x).1.2 (by simp [hx0]), by rw [(h x).2]; simp [hx0]; rfl, fun ζ hζ => ?_⟩
    have hs := (h ζ).1.1 hζ
    have h1 := hlog hs
    rw [norm_mul, norm_inv, hx', inv_one, one_mul] at h1
    have h2 : (Complex.log ((x.1 0)⁻¹ * ζ.1 0)).im = 0 ↔ (ζ.1 0).im = 0 := by
      rw [Complex.log_im, Complex.arg_eq_zero_iff]
      have h3 : ((x.1 0)⁻¹ * ζ.1 0).im = (x.1 0)⁻¹.re * (ζ.1 0).im := by
        simp [Complex.mul_im, him]
      constructor
      · exact fun h => (mul_eq_zero.1 (h3 ▸ h.2)).resolve_left hre
      · intro h
        rw [h, mul_zero] at h3
        exact ⟨((Complex.mem_slitPlane_iff.1 hs).resolve_right (· h3)).le, h3⟩
    rw [(h ζ).2]
    exact ⟨h2.symm.trans ⟨fun h _ => by simpa using h, fun h => by simpa using h 0⟩,
      h1.symm.trans ⟨fun h _ => by simpa using h, fun h => by simpa using h 0⟩⟩

/-! ### The closed embedding -/

/-- Off `-i` the denominator of the second coordinate does not vanish. -/
theorem add_I_ne_zero (ζ : puncturedPlane) : ζ.1 0 + Complex.I ≠ 0 :=
  fun h => ζ.2 (eq_neg_of_add_eq_zero_left h)

/-- The embedding is smooth. -/
theorem contMDiff_planeEmbedding :
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ planeEmbedding := by
  have h : ContMDiffOn 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun w : Fin 1 → ℂ => ((w 0, (w 0 + Complex.I)⁻¹) : ℂ × ℂ)) puncturedPlane := by
    refine ContDiffOn.contMDiffOn ?_
    have h0 : ContDiff ℝ ∞ fun w : Fin 1 → ℂ => w 0 := contDiff_apply ℝ ℂ 0
    exact h0.contDiffOn.prodMk ((h0.add contDiff_const).contDiffOn.inv fun w hw h =>
      hw (eq_neg_of_add_eq_zero_left h))
  exact fun ζ => (h.contMDiffAt (puncturedPlane.2.mem_nhds ζ.2)).comp ζ
    (contMDiff_subtype_val (n := ∞) ζ)

/-- The embedding is closed. -/
theorem isClosedEmbedding_planeEmbedding : Topology.IsClosedEmbedding planeEmbedding := by
  refine ⟨Topology.IsEmbedding.of_comp contMDiff_planeEmbedding.continuous continuous_fst
    ((Homeomorph.funUnique (Fin 1) ℂ).isEmbedding.comp Topology.IsEmbedding.subtypeVal), ?_⟩
  have h : range planeEmbedding = {w | (w.1 + Complex.I) * w.2 = 1} := by
    ext w
    constructor
    · rintro ⟨ζ, rfl⟩
      exact mul_inv_cancel₀ (add_I_ne_zero ζ)
    · intro hw
      have h0 : w.1 + Complex.I ≠ 0 := left_ne_zero_of_mul_eq_one hw
      exact ⟨⟨fun _ => w.1, fun h => h0 (eq_neg_iff_add_eq_zero.1 h)⟩,
        Prod.ext rfl (eq_inv_of_mul_eq_one_right hw).symm⟩
  rw [h]
  exact isClosed_eq ((continuous_fst.add continuous_const).mul continuous_snd) continuous_const

/-- The first component of the derivative of the embedding. -/
theorem mfderiv_planeEmbedding_fst (ζ : puncturedPlane) (v : Fin 1 → ℂ) :
    (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ × ℂ) planeEmbedding ζ v : ℂ × ℂ).1 = v 0 := by
  have h1 := mfderiv_comp ζ (g := Prod.fst) (f := planeEmbedding) (I := 𝓘(ℝ, Fin 1 → ℂ))
    (I' := 𝓘(ℝ, ℂ × ℂ)) (I'' := 𝓘(ℝ, ℂ))
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (contMDiff_planeEmbedding.mdifferentiableAt (x := ζ) (by simp))
  have h2 := mfderiv_comp_opens_val (E := Fin 1 → ℂ) puncturedPlane
    (fun w : Fin 1 → ℂ => w 0) ζ
  have h3 : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (fun w : Fin 1 → ℂ => w 0) (ζ : Fin 1 → ℂ) =
      ContinuousLinearMap.proj 0 := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).fderiv
  have h4 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst (planeEmbedding ζ) =
      ContinuousLinearMap.fst ℝ ℂ ℂ := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_fst
  rw [h4] at h1
  exact (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun (h2.trans h3) v)

/-- The one-form depends linearly on the point. -/
theorem planeForm_eq : planeForm = ((1 / 2 : ℝ) •
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) :
      ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) := by
  funext w
  ext v <;> simp [planeForm]

/-- The one-form is smooth. -/
theorem contDiff_planeForm : ContDiff ℝ ∞ planeForm :=
  planeForm_eq ▸ ContinuousLinearMap.contDiff _

/-- The exterior derivative of the one-form is the area form. -/
theorem curl_planeForm (w v v' : ℂ × ℂ) :
    curl planeForm w v v' = v.1.re * v'.1.im - v.1.im * v'.1.re := by
  rw [curl, planeForm_eq, ContinuousLinearMap.fderiv]
  simp
  ring

/-- The derivative of a function that is constant on a set vanishes on the tangent cone. -/
theorem apply_eq_zero_of_mem_tangentConeAt {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : W → F} {f' : W →L[ℝ] F} {T : Set W} {y w : W}
    (hf : HasFDerivAt f f' y) (hT : ∀ z ∈ T, f z = f y) (hw : w ∈ tangentConeAt ℝ T y) :
    f' w = 0 :=
  hf.hasFDerivWithinAt.unique_on
    ((hasFDerivWithinAt_const (f y) y T).congr hT rfl) hw

/-- The one-form vanishes on the axis. -/
theorem isPrimitiveOn_realLine : IsPrimitiveOn planeForm 0 (planeEmbedding '' realLine) := by
  rintro _ ⟨ζ, hζ, rfl⟩ w hw
  have h0 : (ζ.1 0).im = 0 := hζ
  have h1 : w.1.im = 0 := apply_eq_zero_of_mem_tangentConeAt
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    (forall_mem_image.2 fun _ hζ' => Eq.trans hζ' h0.symm) hw
  simp [planeForm, planeEmbedding, h0, h1]

/-- The one-form is exact on the circle without `-i`. -/
theorem exists_isPrimitiveOn_unitCircle : ∃ g : ℂ × ℂ → ℝ, ContDiff ℝ ∞ g ∧
    IsPrimitiveOn planeForm g (planeEmbedding '' unitCircle) := by
  have hd : ∀ q : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ => (Complex.I * ((q.1 - Complex.I) * q.2)).re)
      (Complex.reCLM.comp (Complex.I • ((q.1 - Complex.I) • ContinuousLinearMap.snd ℝ ℂ ℂ +
        q.2 • ContinuousLinearMap.fst ℝ ℂ ℂ))) q := fun q =>
    Complex.reCLM.hasFDerivAt.comp q
      ((((hasFDerivAt_fst (𝕜 := ℝ)).sub_const Complex.I).mul hasFDerivAt_snd).const_mul Complex.I)
  refine ⟨fun q => -Real.arctan (Complex.I * ((q.1 - Complex.I) * q.2)).re, ?_, ?_⟩
  · exact ((Complex.reCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_fst.sub contDiff_const).mul contDiff_snd))).arctan).neg
  · rintro _ ⟨ζ, hζ, rfl⟩ ⟨a, b⟩ hw
    have h0 := add_I_ne_zero ζ
    have hb : (ζ.1 0 + Complex.I) * b + (ζ.1 0 + Complex.I)⁻¹ * a = 0 :=
      apply_eq_zero_of_mem_tangentConeAt (f := fun q : ℂ × ℂ => (q.1 + Complex.I) * q.2)
        (((hasFDerivAt_fst (𝕜 := ℝ)).add_const Complex.I).mul hasFDerivAt_snd)
        (forall_mem_image.2 fun ζ' _ => (mul_inv_cancel₀ (add_I_ne_zero ζ')).trans
          (mul_inv_cancel₀ h0).symm) hw
    refine Eq.trans ?_ (DFunLike.congr_fun (hd (planeEmbedding ζ)).arctan.neg.fderiv (a, b)).symm
    have hζ' : ‖ζ.1 0‖ = 1 := hζ
    have hn : (ζ.1 0).re ^ 2 + (ζ.1 0).im ^ 2 = 1 := by
      have := Complex.sq_norm (ζ.1 0)
      rw [hζ', Complex.normSq_apply] at this
      linarith
    simp only [planeEmbedding, planeForm]
    generalize ζ.1 0 = z at *
    -- the coordinate `t = 2 Re w` of the circle
    obtain ⟨w, hw⟩ : ∃ w, w = (z + Complex.I)⁻¹ := ⟨_, rfl⟩
    rw [← hw] at hb ⊢
    have h1 : (z + Complex.I) * w = 1 := hw ▸ mul_inv_cancel₀ h0
    have hb' : b = -(w * w * a) := by linear_combination w * hb - b * h1
    obtain ⟨x, y⟩ := z
    obtain ⟨r, s⟩ := w
    obtain ⟨c, d⟩ := a
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    simp at e1 e2 hn
    have hy : y + 1 ≠ 0 := fun h => by
      have hx : x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
        linear_combination hn - (y - 1) * h)
      simp [hx, h] at e1
    have hs : s = -1 / 2 := by
      have : (y + 1) * (2 * s + 1) = 0 := by
        linear_combination x * e2 - (y + 1) * e1 - s * hn
      have := (mul_eq_zero.1 this).resolve_left hy
      linarith
    subst hs
    have ht : 0 < 1 + 4 * r ^ 2 := by positivity
    have hy' : y = (1 - 4 * r ^ 2) / (1 + 4 * r ^ 2) := by
      field_simp
      linear_combination 2 * e1 + 4 * r * e2
    have hx : x = 4 * r / (1 + 4 * r ^ 2) := by
      field_simp
      linear_combination 4 * r * e1 - 2 * e2
    subst hx hy' hb'
    simp
    field_simp
    ring

/-! ### The strips -/

/-- The axis is the trace of an axis of the plane. -/
theorem mem_realLine_iff (ζ : puncturedPlane) : ζ ∈ realLine ↔ ζ.1 ∈ realAxisTorus :=
  ⟨fun h => FirstPower.mem_torus_model_iff.2 h, fun h => FirstPower.mem_torus_model_iff.1 h⟩

/-- The circle is the trace of a circle of the plane. -/
theorem mem_unitCircle_iff (ζ : puncturedPlane) : ζ ∈ unitCircle ↔ ζ.1 ∈ puncturedCircleTorus :=
  ⟨fun h => FirstPower.mem_torus_model_iff.2 ⟨h, ζ.2⟩,
    fun h => (FirstPower.mem_torus_model_iff.1 h).1⟩

variable {x y : puncturedPlane} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}

/-- Whitney disks of the plane without `-i` are those of the plane. -/
theorem isWhitneyDisk_inclDisk : IsWhitneyDisk realLine unitCircle x y v ↔
    IsWhitneyDisk realAxisTorus puncturedCircleTorus x.1 y.1 (inclDisk v) :=
  and_congr (forall₂_congr fun _ _ => Subtype.ext_iff) (and_congr
    (forall₂_congr fun _ _ => Subtype.ext_iff) (and_congr
      (forall₃_congr fun _ _ _ => mem_realLine_iff _)
      (forall₃_congr fun _ _ _ => mem_unitCircle_iff _)))

/-- **The strips of the plane**: constants at the corners and translates of the bigon. -/
theorem strips_plane (hx : x ∈ realLine ∩ unitCircle) (hy : y ∈ realLine ∩ unitCircle)
    (hw : IsWhitneyDisk realLine unitCircle x y v)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath puncturedPlane) v) :
    (x = y ∧ ∀ z, v z = x) ∨ (x = leftCorner ∧ y = rightCorner ∧ IsTranslate planeBigon v) := by
  have hw' := isWhitneyDisk_inclDisk.1 hw
  have hv' : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure (inclDisk v) :=
    (isHolomorphicDisk_inclDisk v).2 hv
  rw [realLine_inter_unitCircle] at hx hy
  have hconst : x = y → x = y ∧ ∀ z, v z = x := fun h => by
    subst h
    rw [← planeDisk_eval (inclDisk v)] at hw' hv'
    set g : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => inclDisk v z 0, by fun_prop⟩
    obtain ⟨hα, hβ, h1, h2⟩ := boundary_of_isWhitneyDisk (isWhitneyDisk_planeDisk_iff.1 hw')
    refine ⟨rfl, fun z => Subtype.ext (funext fun k => ?_)⟩
    rw [Subsingleton.elim k 0, ← h1]
    exact (diskExtension_of_mem g z.2).symm.trans (FloerTheory.StripExamples.eq_of_corner
      (A := {w | w.im = 0}) (fun w => Or.inl) (continuousOn_diskExtension g)
      ((isHolomorphicDisk_planeDisk_iff g).1 hv') hα hβ (h2.trans h1.symm) z z.2)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl (hconst rfl)
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    obtain ⟨c, hc, h⟩ := isTranslate_planeDisk_bigonDisk_of_isHolomorphicDisk hw' hv'
    exact ⟨c, hc, fun z z' hz => Subtype.ext (h z z' hz)⟩
  · exact absurd hv' (not_isHolomorphicDisk_of_isWhitneyDisk_reversed hw')
  · exact Or.inl (hconst rfl)

/-- The bigon is a Whitney disk. -/
theorem isWhitneyDisk_planeBigon :
    IsWhitneyDisk realLine unitCircle leftCorner rightCorner planeBigon :=
  isWhitneyDisk_inclDisk.2 isWhitneyDisk_planeDisk_bigonDisk

/-- The bigon is holomorphic. -/
theorem isHolomorphicDisk_planeBigon :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath puncturedPlane) planeBigon :=
  (isHolomorphicDisk_inclDisk planeBigon).1 isHolomorphicDisk_planeDisk_bigonDisk

/-- Strips of the plane without `-i` that are cut out in the plane are cut out. -/
theorem isCutOutWithIndex_of_inclDisk {n : ℕ}
    {ψ : WhitneyClass realAxisTorus puncturedCircleTorus x.1 y.1}
    (h : IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ)) ψ (inclDisk v) n)
    (hw : IsWhitneyDisk realLine unitCircle x y v) :
    IsCutOutWithIndex (d := 1) (complexStructurePath puncturedPlane) (Quot.mk _ ⟨v, hw⟩) v n := by
  revert hw
  rw [ext mem_realLine_iff, ext mem_unitCircle_iff]
  exact fun hw => isCutOutWithIndex_restrictPath h hw

/-- Constants at the corners are cut out with index zero. -/
theorem isCutOutWithIndex_corner (hx : x ∈ realLine ∩ unitCircle)
    (φ : WhitneyClass realLine unitCircle x x) (hv : ∀ z, v z = x)
    (hφ : ∃ h, φ = Quot.mk _ ⟨v, h⟩) :
    IsCutOutWithIndex (d := 1) (complexStructurePath puncturedPlane) φ v 0 := by
  obtain ⟨hw, rfl⟩ := hφ
  obtain rfl : v = ContinuousMap.const _ x := ContinuousMap.ext hv
  rw [realLine_inter_unitCircle] at hx
  rcases hx with rfl | rfl
  · exact isCutOutWithIndex_of_inclDisk
      (isCutOutWithIndex_const (Or.inl rfl) (isWhitneyDisk_inclDisk.1 hw)) hw
  · exact isCutOutWithIndex_of_inclDisk
      (isCutOutWithIndex_const (Or.inr rfl) (isWhitneyDisk_inclDisk.1 hw)) hw

/-- Translates of the bigon are cut out with index one. -/
theorem isCutOutWithIndex_planeBigon (hv : IsTranslate planeBigon v)
    (hw : IsWhitneyDisk realLine unitCircle leftCorner rightCorner v) :
    IsCutOutWithIndex (d := 1) (complexStructurePath puncturedPlane) (Quot.mk _ ⟨v, hw⟩) v 1 := by
  obtain ⟨c, hc, h⟩ := hv
  exact isCutOutWithIndex_of_inclDisk (isCutOutWithIndex_bigonDisk
    ⟨c, hc, fun z z' hz => congrArg Subtype.val (h z z' hz)⟩ (isWhitneyDisk_inclDisk.1 hw)) hw

/-- The values of the bigon. -/
theorem planeBigon_mem (z : closedBall (0 : ℂ) 1) :
    ‖(planeBigon z).1 0‖ ≤ 1 ∧ 0 ≤ ((planeBigon z).1 0).im :=
  have h := FloerAnalysis.Orientation.bigonMap_mem_upperHalfDisc (mem_closedBall_zero_iff.1 z.2)
  ⟨h.1, h.2.1⟩

/-- The bigon is injective. -/
theorem injective_planeBigon : Function.Injective planeBigon := fun _ _ h =>
  injective_bigonDisk (congrFun (congrArg Subtype.val h) 0)

end SeidelSmith
