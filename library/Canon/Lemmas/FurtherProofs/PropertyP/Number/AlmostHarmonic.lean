/-
The coefficients of almost harmonic forms on the covering of a curve of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordPullback
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverForm
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SurfaceForm

/-!
# Almost harmonic forms on the covering

On the covering of the curve of genus two a one-form with values in the imaginary quaternions has
three components.  They are the real parts of complex forms, and at the ordinary points these have
quotients by the three twisted holomorphic forms.  For twisted harmonic forms the quotients are
constant, and for almost harmonic forms they are almost constant.

## Main definition

* `FurtherProofs.PropertyP.sheetMap`: the quotients.

## Main results

* `FurtherProofs.PropertyP.exists_norm_sheetMap_sub_le`: almost harmonic forms.
* `FurtherProofs.PropertyP.exists_norm_sheetMap_sq_sub_le`: the squares.
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open FurtherProofs.InstantonKnot (mdifferentiableAt_frameDeriv)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {p : curveRoots.Cover}

theorem norm_quaternionPart_le (l : Fin 3) (v : ℍ[ℝ]) : ‖quaternionPart l v‖ ≤ ‖v‖ :=
  (abs_real_inner_le_norm (partUnit l) v).trans_eq (by rw [norm_partUnit, one_mul])

/-- The components are the real parts of multiples of the coefficients. -/
theorem quaternionPart_eq_re_coordCoeff (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (hp : curveRoots.proj p ∈ ordinary 2)
    {B : Fin 3 → ℍ[ℝ]} (hB : ∑ i, n i (curveRoots.proj p) • B i = 0) (l m : Fin 3) :
    quaternionPart l (B m) =
      (coordCoeff u B p l * frameDeriv (curveRoots.liftFrame u) m coverCoord p).re := by
  have : IsManifold 𝓘(ℂ) ω curveRoots.Cover :=
    RootData.isLocalHomeomorph_proj.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  exact eq_re_complexCoeff_mul (hn.liftFrame curveRoots) (s := 1) (fun p => by
    simpa using isQuarterTurn_liftFrame hu p) (mdifferentiableAt_coverCoord hp.1)
      (mfderiv_coverCoord_ne_zero hp) (by simpa using congrArg (quaternionPart l) hB) m

/-- The sum of the squares of the coefficients is the square of the form on a vector. -/
theorem exists_sum_coordCoeff_sq (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hp : curveRoots.proj p ∈ ordinary 2) : ∃ v : Fin 3 → ℝ, ∀ a ∈ imaginaryForms,
      ∑ i, n i (curveRoots.proj p) • a i.succ = 0 →
        ∑ l, coordCoeff u (fun k => a k.succ) p l ^ 2 =
          formSquare (fun i => n i (curveRoots.proj p)) v a := by
  obtain ⟨v, hv⟩ := exists_sum_smul_frameDeriv_eq ((hn.liftFrame curveRoots).exists_eq p)
    (mdifferentiableAt_coverCoord hp.1) (mfderiv_coverCoord_ne_zero hp) 1
  refine ⟨v, fun a ha h0 => ?_⟩
  rw [formSquare_eq_sum ha (isQuarterTurn_frameDeriv_coverCoord hu hp)
    (quaternionPart_eq_re_coordCoeff hn hu hp h0), hv]
  simp only [mul_one]

variable (u p) in
/-- The component `l` of a form at the point `p`, divided by the holomorphic form `l`. -/
def sheetMap (l : Fin 3) : FormSpace →L[ℝ] ℂ :=
  ∑ m : Fin 3, ((quaternionPart l).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
    m.succ)).smulRight (sheetForm l p *
      ((2 / ∑ j, Complex.normSq (frameDeriv (curveRoots.liftFrame u) j coverCoord p) : ℝ) *
        conj (frameDeriv (curveRoots.liftFrame u) m coverCoord p)))

theorem sheetMap_apply (l : Fin 3) (a : FormSpace) :
    sheetMap u p l a = sheetForm l p * coordCoeff u (fun k => a k.succ) p l := by
  simp only [sheetMap, coordCoeff, complexCoeff, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Finset.smul_sum,
    Finset.mul_sum, Complex.real_smul]
  exact Finset.sum_congr rfl fun m _ => by
    simp only [PiLp.proj_apply]
    ring

theorem sheetForm_ne_zero (hp : curveRoots.proj p ∈ ordinary 2) (l : Fin 3) : sheetForm l p ≠ 0 :=
  (IsCoverLift.exists_eq p).choose_spec.coverForm_ne_zero hp l

/-- The holomorphic forms are bounded from above and from below near the ordinary points. -/
theorem exists_norm_sheetForm_le (hp : curveRoots.proj p ∈ ordinary 2) :
    ∃ C, ∀ᶠ q in 𝓝 p, ∀ l, ‖sheetForm l q‖ ≤ C ∧ ‖(sheetForm l q)⁻¹‖ ≤ C := by
  let g : Fin 3 → curveRoots.Cover → ℝ := fun l p =>
    √‖curveFactor (coverCoord p) 1 l.castSucc * curveFactor (coverCoord p) 1 3‖
  have h1 : ∀ p, curveRoots.proj p ∈ piece false → ∀ l, ‖sheetForm l p‖ = g l p := fun p hp l => by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, sheetForm,
      ((IsCoverLift.exists_eq p).choose_spec.1.exists_ne_zero hp).2]
    rfl
  have h2 : ∀ l, ContinuousAt (fun p => g l p + (g l p)⁻¹) p := fun l => by
    have h3 : ∀ m, Continuous fun x => curveFactor x 1 m := fun m => by
      fin_cases m <;> simp [curveFactor] <;> fun_prop
    have h4 : ContinuousAt (g l) p := Real.continuous_sqrt.continuousAt.comp
      ((((h3 _).mul (h3 _)).continuousAt.comp
        (mdifferentiableAt_coverCoord hp.1).continuousAt).norm)
    exact h4.add (h4.inv₀ (by
      rw [← h1 p hp.1]
      exact norm_ne_zero_iff.2 (sheetForm_ne_zero hp l)))
  refine ⟨∑ l, (g l p + (g l p)⁻¹ + 1), ?_⟩
  have h3 : ∀ l p, 0 ≤ g l p := fun l p => Real.sqrt_nonneg _
  filter_upwards [eventually_all.2 fun l => (h2 l).eventually_lt_const (lt_add_one _),
    RootData.continuous_proj.continuousAt.eventually ((isOpen_piece false).mem_nhds hp.1)]
    with q h4 h5 l
  have h6 := Finset.single_le_sum (f := fun l => g l p + (g l p)⁻¹ + 1) (fun l _ => by
    have := h3 l p
    positivity) (Finset.mem_univ l)
  rw [norm_inv, h1 q h5]
  have h7 := inv_nonneg.2 (h3 l q)
  constructor <;> linarith [h4 l, h3 l q]

/-- The quotients are bounded near the ordinary points. -/
theorem exists_norm_sheetMap_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hp : curveRoots.proj p ∈ ordinary 2) :
    ∃ C ≥ 0, ∀ᶠ q in 𝓝 p, ∀ l a, ‖sheetMap u q l a‖ ≤ C * ‖a‖ := by
  have : IsManifold 𝓘(ℂ) ω curveRoots.Cover :=
    RootData.isLocalHomeomorph_proj.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have h1 : ∀ m, ContinuousAt (frameDeriv (curveRoots.liftFrame u) m coverCoord) p := fun m =>
    (mdifferentiableAt_frameDeriv ((hn.liftFrame curveRoots).contMDiff_tangent m p)
      ((contMDiffAt_restrictScalars (contMDiffAt_of_eventually_mdifferentiableAt
        ((RootData.continuous_proj.continuousAt.eventually ((isOpen_piece false).mem_nhds
          hp.1)).mono fun p' hp' => mdifferentiableAt_coverCoord hp'))).of_le
            ENat.LEInfty.out)).continuousAt
  have h2 : ContinuousAt (fun p =>
      ‖2 / ∑ j, Complex.normSq (frameDeriv (curveRoots.liftFrame u) j coverCoord p)‖ *
        ∑ m, ‖frameDeriv (curveRoots.liftFrame u) m coverCoord p‖) p :=
    (continuousAt_const.div (tendsto_finsetSum _ fun j _ =>
      Complex.continuous_normSq.continuousAt.comp (h1 j)) (sum_normSq_ne_zero
        (frameDeriv_coverCoord_ne_zero hn hp))).norm.mul
          (tendsto_finsetSum _ fun m _ => (h1 m).norm)
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ p in 𝓝 p,
      ‖2 / ∑ j, Complex.normSq (frameDeriv (curveRoots.liftFrame u) j coverCoord p)‖ *
        ∑ m, ‖frameDeriv (curveRoots.liftFrame u) m coverCoord p‖ < C :=
    ⟨_, h2.eventually_lt_const (lt_add_one _)⟩
  obtain ⟨B, hB⟩ := exists_norm_sheetForm_le hp
  refine ⟨|B| * |C|, by positivity, ?_⟩
  filter_upwards [hC, hB] with p h3 h4 l a
  rw [sheetMap_apply, norm_mul, mul_assoc]
  refine mul_le_mul ((h4 l).1.trans (le_abs_self B)) (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h3.le.trans (le_abs_self C)) (norm_nonneg a))) (norm_nonneg _) (abs_nonneg B)
  rw [coordCoeff, complexCoeff, norm_smul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
    (norm_nonneg _)
  rw [norm_smul, Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_left ((norm_quaternionPart_le l _).trans (PiLp.norm_apply_le a _))
    (norm_nonneg _)

/-! ### Harmonic forms -/

/-- The quotients are constant for harmonic forms. -/
theorem exists_sheetMap_eq (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    {W : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p)}
    (hW : surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 W = 0) :
    ∃ c : Fin 3 → ℂ, ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ l, sheetMap u p l (W.1 p) = c l := by
  obtain ⟨h1, h2, h3⟩ := mem_surfaceForms.1 W.2
  obtain ⟨c, hc⟩ := exists_quaternionPart_eq (hn.liftFrame curveRoots)
    (isQuarterTurn_liftFrame hu) (curveRoots.isTwist u) h1 (fun g r => h2.smul g r) h3
      fun r => congrArg (fun V : C(curveRoots.Cover, FormSpace) => V r) hW
  refine ⟨c, fun p hp l => ?_⟩
  obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
  rw [sheetMap_apply, mul_comm, ← eq_div_iff (sheetForm_ne_zero hp l),
    ← hv.coverForm_eq_sheetForm]
  refine eq_of_re_mul_eq (exists_sum_smul_frameDeriv_eq ((hn.liftFrame curveRoots).exists_eq p)
    (mdifferentiableAt_coverCoord hp.1) (mfderiv_coverCoord_ne_zero hp)) fun m => ?_
  rw [← hc p hp v hv, ← quaternionPart_eq_re_coordCoeff hn hu hp (h3 p).2]

/-- Harmonic forms are bounded by their quotients at a point. -/
theorem exists_norm_le_sheetMap (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hp : curveRoots.proj p ∈ ordinary 2) :
    ∃ C, ∀ W : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p),
      surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 W = 0 →
        ‖W.1‖ ≤ C * ‖fun l => sheetMap u p l (W.1 p)‖ := by
  set S := surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p)
  set D : S →ₗ[ℝ] C(curveRoots.Cover, FormSpace) :=
    surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0
  let Γ : LinearMap.ker D →ₗ[ℝ] Fin 3 → ℂ :=
    { toFun := fun W l => sheetMap u p l (W.1.1 p)
      map_add' := fun V W => funext fun l => map_add (sheetMap u p l) (V.1.1 p) (W.1.1 p)
      map_smul' := fun c V => funext fun l => map_smul (sheetMap u p l) c (V.1.1 p) }
  let : AddCommGroup (LinearMap.ker D) := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨g, hg⟩ := Γ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun W hW => by
    obtain ⟨c, hc⟩ := exists_sheetMap_eq hn hu (LinearMap.mem_ker.1 W.2)
    obtain ⟨h1, h2, h3⟩ := mem_surfaceForms.1 W.1.2
    refine Subtype.ext (Subtype.ext (ContinuousMap.coe_injective
      (eq_zero_of_quaternionPart_eq_zero h1.continuous h2.mem (fun r => (h3 r).1)
        fun q hq l m => ?_)))
    have h4 := (hc q hq l).trans ((hc p hp l).symm.trans (congrFun hW l))
    rw [sheetMap_apply] at h4
    rw [quaternionPart_eq_re_coordCoeff hn hu hq (h3 q).2,
      (mul_eq_zero.1 h4).resolve_left (sheetForm_ne_zero hq l), zero_mul, Complex.zero_re])
  let G : (Fin 3 → ℂ) →ₗ[ℝ] C(curveRoots.Cover, FormSpace) :=
    S.subtype ∘ₗ (LinearMap.ker D).subtype ∘ₗ g
  refine ⟨‖LinearMap.toContinuousLinearMap G‖, fun W hW => ?_⟩
  have h1 := (LinearMap.toContinuousLinearMap G).le_opNorm (Γ ⟨W, hW⟩)
  have h2 : LinearMap.toContinuousLinearMap G (Γ ⟨W, hW⟩) = W.1 :=
    congrArg (fun W : LinearMap.ker D => W.1.1) (LinearMap.congr_fun hg ⟨W, hW⟩)
  rw [h2] at h1
  exact h1

/-! ### Almost harmonic forms -/

/-- **Almost harmonic forms** have almost constant quotients. -/
theorem exists_norm_sheetMap_sub_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hp : curveRoots.proj p ∈ ordinary 2) :
    (∃ C ≥ 0, ∀ V : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p),
      ‖V.1‖ ≤ C * (‖fun l => sheetMap u p l (V.1 p)‖ +
        ‖surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 V‖)) ∧
    ∀ p', curveRoots.proj p' ∈ ordinary 2 → ∃ C ≥ 0, ∀ᶠ q in 𝓝 p',
      ∀ (V : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p)) l,
        ‖sheetMap u q l (V.1 q) - sheetMap u p l (V.1 p)‖ ≤
          C * ‖surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 V‖ := by
  have : CompactSpace curveRoots.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := curveRoots) isCompact_univ⟩
  set D := surfaceAdjoint (q := pairTwist) isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0
  obtain ⟨C₀, hC₀⟩ := exists_norm_sub_le_surfaceForms (q := pairTwist) isLocalFrameOn_planeFrame
    (hn.liftFrame curveRoots) (curveRoots.isTwist u) (fun i g r => rfl) 0
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_sheetMap hn hu hp
  obtain ⟨M, hM0, hM⟩ := exists_norm_sheetMap_le hn hp
  have h1 : ∀ V : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p),
      ∃ W, D W = 0 ∧ ‖V.1 - W.1‖ ≤ |C₀| * ‖D V‖ := fun V =>
    (hC₀ V).imp fun W hW => ⟨hW.1, hW.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (norm_nonneg _))⟩
  have h2 : ∀ {M : ℝ} {q : curveRoots.Cover} {l : Fin 3}
      {V W : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p)}, 0 ≤ M →
      (∀ l a, ‖sheetMap u q l a‖ ≤ M * ‖a‖) → ‖V.1 - W.1‖ ≤ |C₀| * ‖D V‖ →
        ‖sheetMap u q l (V.1 q) - sheetMap u q l (W.1 q)‖ ≤ M * (|C₀| * ‖D V‖) :=
    fun {M q l V W} hM0 hM h => by
      rw [← map_sub]
      exact (hM l _).trans (mul_le_mul_of_nonneg_left (((V.1 - W.1).norm_coe_le_norm q).trans h)
        hM0)
  refine ⟨⟨|C₀| + |C₁| * (1 + M * |C₀|), by positivity, fun V => ?_⟩, fun p' hp' => ?_⟩
  · obtain ⟨W, hW, hVW⟩ := h1 V
    have h3 : ‖fun l => sheetMap u p l (W.1 p)‖ ≤
        ‖fun l => sheetMap u p l (V.1 p)‖ + M * (|C₀| * ‖D V‖) := by
      refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => h2 hM0 hM.self_of_nhds hVW) _)
    have h4 : ‖W.1‖ ≤ |C₁| * ‖fun l => sheetMap u p l (W.1 p)‖ :=
      (hC₁ W hW).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _))
    have h5 := norm_le_norm_add_norm_sub' V.1 W.1
    have h6 : 0 ≤ |C₀| * ‖fun l => sheetMap u p l (V.1 p)‖ + |C₁| * ‖D V‖ +
      |C₁| * (M * |C₀|) * ‖fun l => sheetMap u p l (V.1 p)‖ := by positivity
    have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C₁)
    linarith
  · obtain ⟨M', hM0', hM'⟩ := exists_norm_sheetMap_le (u := u) hn hp'
    refine ⟨M' * |C₀| + M * |C₀|, by positivity, ?_⟩
    filter_upwards [hM', RootData.continuous_proj.continuousAt.eventually
      ((isOpen_ordinary 2).mem_nhds hp')] with q h3 hq V l
    obtain ⟨W, hW, hVW⟩ := h1 V
    obtain ⟨c, hc⟩ := exists_sheetMap_eq hn hu hW
    have h4 := h2 (l := l) hM0' h3 hVW
    have h5 := h2 (l := l) hM0 hM.self_of_nhds hVW
    rw [hc q hq] at h4
    rw [hc p hp] at h5
    have h6 := norm_sub_le_norm_sub_add_norm_sub (sheetMap u q l (V.1 q)) (c l)
      (sheetMap u p l (V.1 p))
    rw [norm_sub_rev (c l)] at h6
    linarith

/-- The squares of the quotients are determined by the squares of the form on three vectors, up to
small errors. -/
theorem exists_norm_sheetMap_sq_sub_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hp : curveRoots.proj p ∈ ordinary 2) :
    ∃ (p' : Fin 3 → curveRoots.Cover) (v : Fin 3 → Fin 3 → ℝ), ∃ C ≥ 0, ∀ s : Fin 3 → ℂ,
      ∃ q : Fin 3 → ℂ, ∀ V : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p),
        (∀ k, formSquare (fun i => n i (curveRoots.proj (p' k))) (v k) (V.1 (p' k)) = s k) →
          ‖(fun l => sheetMap u p l (V.1 p)) ^ 2 - q‖ ≤ C *
            (‖surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 V‖ *
              ‖V.1‖) := by
  obtain ⟨p', v', hp', hind⟩ := exists_sum_div_coverForm
  let T : (Fin 3 → ℂ) →ₗ[ℂ] Fin 3 → ℂ :=
    LinearMap.pi fun k => ∑ l, (coverForm l (v' k) ^ 2)⁻¹ • LinearMap.proj l
  have hT : ∀ c k, T c k = ∑ l, c l / coverForm l (v' k) ^ 2 := fun c k => by
    simp [T, div_eq_inv_mul]
  let e := LinearEquiv.ofInjectiveEndo T (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2
    fun c hc => hind c fun k => (hT c k).symm.trans (congrFun hc k)))
  have he : ∀ x, ‖e.symm x‖ ≤ ‖LinearMap.toContinuousLinearMap e.symm.toLinearMap‖ * ‖x‖ :=
    (LinearMap.toContinuousLinearMap e.symm.toLinearMap).le_opNorm
  choose v hv using fun k => exists_sum_coordCoeff_sq hn hu (hp' k).1
  obtain ⟨M, hM0, hM⟩ := exists_norm_sheetMap_le hn hp
  have h1 : ∀ k, ∃ C ≥ 0, ∀ (V : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p))
      l, ‖sheetMap u p l (V.1 p) ^ 2 - sheetMap u (p' k) l (V.1 (p' k)) ^ 2‖ ≤ C *
        (‖surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 V‖ * ‖V.1‖) :=
    fun k => by
      obtain ⟨C, hC0, hC⟩ := (exists_norm_sheetMap_sub_le hn hu hp).2 (p' k) (hp' k).1
      obtain ⟨M', hM0', hM'⟩ := exists_norm_sheetMap_le hn (hp' k).1
      refine ⟨(M' + M) * C, by positivity, fun V l => ?_⟩
      have h2 := (norm_add_le _ _).trans (add_le_add
        ((hM'.self_of_nhds l (V.1 (p' k))).trans (mul_le_mul_of_nonneg_left
          (V.1.norm_coe_le_norm (p' k)) hM0')) ((hM.self_of_nhds l (V.1 p)).trans
            (mul_le_mul_of_nonneg_left (V.1.norm_coe_le_norm p) hM0)))
      rw [norm_sub_rev, sq_sub_sq, norm_mul]
      refine (mul_le_mul h2 (hC.self_of_nhds V l) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
  choose C hC0 hC using h1
  have hK : ∀ k ∈ Finset.univ, 0 ≤ (∑ l, ‖(coverForm l (v' k) ^ 2)⁻¹‖) * C k := fun k _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hC0 k)
  refine ⟨p', v, ‖LinearMap.toContinuousLinearMap e.symm.toLinearMap‖ *
    ∑ k, (∑ l, ‖(coverForm l (v' k) ^ 2)⁻¹‖) * C k, mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg hK), fun s => ⟨e.symm s, fun V hV => ?_⟩⟩
  set f : Fin 3 → ℂ := fun l => sheetMap u p l (V.1 p)
  have h2 : f ^ 2 - e.symm s = e.symm (T (f ^ 2) - s) := by
    rw [map_sub]
    exact congrArg (· - _) (e.symm_apply_apply (f ^ 2)).symm
  rw [h2, mul_assoc]
  refine (he _).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg hK) (by positivity))).2 fun k => ?_) (norm_nonneg _))
  have h3 : (T (f ^ 2) - s) k = ∑ l, (coverForm l (v' k) ^ 2)⁻¹ *
      (sheetMap u p l (V.1 p) ^ 2 - sheetMap u (p' k) l (V.1 (p' k)) ^ 2) := by
    obtain ⟨h4, h5, h6⟩ := mem_surfaceForms.1 V.2
    rw [Pi.sub_apply, hT, ← hV, ← hv k _ (h5.mem _) (h6 _).2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sheetMap_apply (p := p' k), (hp' k).2.coverForm_eq_sheetForm]
    have h7 := sheetForm_ne_zero (hp' k).1 l
    simp only [f, Pi.pow_apply]
    field_simp
  rw [h3]
  refine (norm_sum_le_of_le _ fun l _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (hC k V l) (norm_nonneg _))).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hK (Finset.mem_univ k)) (by positivity)

end FurtherProofs.PropertyP
