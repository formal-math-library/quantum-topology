/-
A framing which takes a prescribed form in a ball off its Heegaard diagram.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LocalChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LocalPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio
import Canon.Lemmas.FurtherProofs.KuperbergFramed.UprightPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.MovingScalar

/-!
# Framings in a ball off the diagram

A framing which is presented by a Heegaard diagram can be given any prescribed form in a ball off
the circles and off the singular point of the combing, provided that the prescribed combing is not
normal to the surface in this ball. The diagram presents the new framing with the same scalar.

## Main results

* `FurtherProofs.KuperbergFramed.IsLooseElement.exists_eqOn`: a ball in a chart in which the
  surface is straight.
* `FurtherProofs.KuperbergFramed.IsLooseElement.exists_eq_constant`: a ball in a chart in which
  the surface is the graph `y₀ + y₀³ / 3 = y₂² - y₁²`, and a frame which is constant in the chart.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Manifold3.KKT Metric
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A continuous map of the space to a ball which keeps the points of the ball. -/
theorem exists_closedBall_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) : ∃ ρ : C(E, closedBall (0 : E) R), ∀ x : closedBall (0 : E) R, ρ x = x := by
  have h1 (y : E) : 0 < max 1 (‖y‖ / R) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨⟨fun y => ⟨(max 1 (‖y‖ / R))⁻¹ • y, ?_⟩, ?_⟩, fun x => Subtype.ext ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (h1 y).le,
      inv_mul_le_iff₀ (h1 y), ← div_le_iff₀ hR]
    exact le_max_right _ _
  · refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop)
      fun y => (h1 y).ne') continuous_id) _
  · show (max 1 (‖(x : E)‖ / R))⁻¹ • (x : E) = x
    rw [max_eq_left ((div_le_one hR).2 (mem_closedBall_zero_iff.1 x.2)), inv_one, one_smul]

/-- **A contraction of the space** to a point which keeps the surface `y₀ + y₀³ / 3 = y₂² - y₁²` and
does not increase the distance to the point. -/
theorem exists_bendContraction : ∃ c : C(unitInterval × VecThree, VecThree),
    (∀ x, c (0, x) = x) ∧ (∀ x, c (1, x) = 0) ∧ (∀ t x, ‖c (t, x)‖ ≤ ‖x‖) ∧
      ∀ t x, ∃ a : ℝ, c (t, x) 0 ^ 3 / 3 + c (t, x) 0 + (c (t, x) 1 ^ 2 - c (t, x) 2 ^ 2) =
        a * (x 0 ^ 3 / 3 + x 0 + (x 1 ^ 2 - x 2 ^ 2)) := by
  let q : ℝ → ℝ → ℝ := fun l s => l * (l ^ 2 * s ^ 2 / 3 + 1) / (s ^ 2 / 3 + 1)
  have hs (s : ℝ) : 0 < s ^ 2 / 3 + 1 := by positivity
  have hq : Continuous fun p : ℝ × ℝ => q p.1 p.2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun p => (hs p.2).ne'
  have hq0 {l : ℝ} (hl : 0 ≤ l) (s) : 0 ≤ q l s := by positivity
  have hq1 {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (s) : q l s ≤ 1 := by
    refine (div_le_one (hs s)).2 ((mul_le_mul hl1 ?_ (by positivity) zero_le_one).trans_eq
      (one_mul _))
    have : l ^ 2 * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg s) (pow_le_one₀ hl hl1)
    linarith
  let a : unitInterval × VecThree → ℝ := fun p => √(q (1 - p.1) (p.2 0))
  have ha : Continuous a := Real.continuous_sqrt.comp (hq.comp
    (f := fun p : unitInterval × VecThree => ((1 - p.1 : ℝ), p.2 0)) (by fun_prop))
  have ht (t : unitInterval) : 0 ≤ 1 - (t : ℝ) ∧ 1 - (t : ℝ) ≤ 1 :=
    ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  have hsq (p) : a p ^ 2 = q (1 - p.1) (p.2 0) := Real.sq_sqrt (hq0 (ht _).1 _)
  refine ⟨⟨fun p => !₂[(1 - p.1) * p.2 0, a p * p.2 1, a p * p.2 2], ?_⟩, fun x => ?_, fun x => ?_,
    fun t x => ?_, fun t x => ⟨q (1 - t) (x 0), ?_⟩⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have h1 : a (0, x) = 1 := by simp [a, q, (hs (x 0)).ne']
    ext i
    fin_cases i <;> simp [h1]
  · have h1 : a (1, x) = 0 := by simp [a, q]
    ext i
    fin_cases i <;> simp [h1]
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp only [ContinuousMap.coe_mk, PiLp.toLp_apply, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, hsq]
    have h1 := hq1 (ht t).1 (ht t).2 (x 0)
    have h2 : (1 - (t : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (ht t).1 (ht t).2
    have := mul_le_of_le_one_left (sq_nonneg (x 0)) h2
    have := mul_le_of_le_one_left (sq_nonneg (x 1)) h1
    have := mul_le_of_le_one_left (sq_nonneg (x 2)) h1
    linarith
  · simp only [ContinuousMap.coe_mk, PiLp.toLp_apply, Matrix.cons_val]
    rw [mul_pow (a (t, x)), mul_pow (a (t, x)), hsq]
    simp only [q]
    field_simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}

/-- The combing has no zeros off the circles and off the ball around the singular point. -/
theorem IsLooseElement.not_isCombingZero (hz : IsLooseElement P o F h α β χ z) {p : M}
    (hp : h p = 0) (hα : ∀ i, p ∉ range (α i)) (hβ : ∀ j, p ∉ range (β j))
    (hχ : p ∉ χ '' closedBall 0 1) : ¬ IsCombingZero F h p := by
  intro h0
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hz
  rcases hF.mem_of_isCombingZero hp (hc.regular p hp) h0 with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨v, hv, hvp⟩
  exacts [hα i ⟨1, hi.symm⟩, hβ j ⟨1, hj.symm⟩, hχ ⟨v, mem_closedBall_zero_iff.2 hv, hvp⟩]

variable {e : VecThree → M} {U : Set VecThree} {r R : ℝ}

omit [T2Space M] in
/-- The coordinates of the image of a vector under the differential of a chart are continuous. -/
theorem continuousOn_frame_symm_mfderiv (hF : IsFraming o F) (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e U)
    (hU : IsOpen U) (w : VecThree) :
    ContinuousOn (fun x => ((F (e x)).symm (mfderiv (𝓡 3) (𝓡 3) e x w) : VecThree)) U := by
  have h1 := he.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
  have h2 : Continuous fun x : VecThree => (⟨x, w⟩ : TangentBundle (𝓡 3) VecThree) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp (Continuous.prodMk_left w)
  have h3 : ContinuousOn (fun x => tangentMapWithin (𝓡 3) (𝓡 3) e U
      (⟨x, w⟩ : TangentBundle (𝓡 3) VecThree)) U :=
    h1.comp h2.continuousOn fun x hx => hx
  refine (hF.continuous_symm.comp_continuousOn h3).congr fun x hx => ?_
  show _ = (F (e x)).symm (mfderivWithin (𝓡 3) (𝓡 3) e U x w)
  rw [mfderivWithin_of_isOpen hU hx]

/-- **A framing takes a prescribed form** in a ball off the diagram. -/
theorem IsLooseElement.exists_eqOn (hz : IsLooseElement P o F h α β χ z) (hU : IsOpen U)
    (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e U) (hi : InjOn e U) (hr : r < R) (hR : 0 < R)
    (hRU : closedBall 0 R ⊆ U) (ho : (Manifold.Orientation.euclidean 3).PreservesAt o e 0)
    {c : C(unitInterval × VecThree, VecThree)} (hc0 : ∀ x, c (0, x) = x) (hc1 : ∀ x, c (1, x) = 0)
    (hcR : ∀ t x, ‖c (t, x)‖ ≤ ‖x‖)
    (hcZ : ∀ t, ∀ x ∈ closedBall 0 R, h (e x) = 0 → h (e (c (t, x))) = 0) (h0 : h (e 0) = 0)
    {J B : VecThree → EndThree} (hJ : Continuous J) (hB : Continuous B)
    (hJdet : ∀ x, 0 < (J x).det) (hBdet : ∀ x, 0 < (B x).det)
    (hJh : ∀ x ∈ closedBall 0 R, h (e x) = 0 → ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ w : VecThree,
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) : ℝ) = ρ * J x w 2)
    (hBh : ∀ x ∈ closedBall 0 R, h (e x) = 0 → J x * B x ∈ uprightMaps)
    (hα : ∀ i, Disjoint (e '' U) (range (α i))) (hβ : ∀ j, Disjoint (e '' U) (range (β j)))
    (hχ : Disjoint (e '' U) (χ '' closedBall 0 1)) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α β χ z ∧
      ∀ x ∈ closedBall 0 r, ∀ v, F' (e x) v = mfderiv (𝓡 3) (𝓡 3) e x (B x v) := by
  obtain ⟨ρ, hρ⟩ := exists_closedBall_retraction (E := VecThree) hR
  have hF : IsFraming o F := by
    obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hz
    exact hc.isFraming
  -- the chart in the coordinates of the frame
  let Q : C(closedBall (0 : VecThree) R, EndThree) :=
    { toFun := fun x => LinearMap.toContinuousLinearMap ((F (e x)).symm.toLinearMap ∘ₗ
        (mfderiv (𝓡 3) (𝓡 3) e x : VecThree →L[ℝ] TangentSpace (𝓡 3) (e x)).toLinearMap)
      continuous_toFun := by
        refine continuous_clm_apply.2 fun w => ?_
        exact (continuousOn_frame_symm_mfderiv hF he.contMDiffOn hU w).comp_continuous
          continuous_subtype_val fun x => hRU x.2 }
  have hQ (x : closedBall (0 : VecThree) R) (w : VecThree) :
      F (e x) (Q x w) = mfderiv (𝓡 3) (𝓡 3) e x w := LinearEquiv.apply_symm_apply _ _
  have hQdet (x) : 0 < (Q x).det := by
    have hne (x) : (Q x).det ≠ 0 :=
      (((he ⟨x, hRU x.2⟩).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.trans
        (F (e x)).symm).isUnit_det'.ne_zero
    have hc : PreconnectedSpace (closedBall (0 : VecThree) R) :=
      Subtype.preconnectedSpace (convex_closedBall 0 R).isPreconnected
    by_contra h1
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge (f := fun x => (Q x).det) (c := 0)
      (continuous_det.comp Q.continuous) ⟨x, not_lt.1 h1⟩ ⟨⟨0, by simp [hR.le]⟩,
        (det_symm_mfderiv_pos hF ho).le.trans_eq (det_eq_basis_det (Q ⟨0, by simp [hR.le]⟩)).symm⟩
    exact hne y hy
  have hmul (S T : EndThree) : (S * T).det = S.det * T.det :=
    LinearMap.det_comp (S : VecThree →ₗ[ℝ] VecThree) (T : VecThree →ₗ[ℝ] VecThree)
  have hone : (1 : EndThree).det = 1 := LinearMap.det_id
  have hinv {T : EndThree} (hT : 0 < T.det) : 0 < (Ring.inverse T).det := by
    have h1 := congrArg ContinuousLinearMap.det (Ring.mul_inverse_cancel T (isUnit_of_det_pos hT))
    rw [hmul, hone] at h1
    exact (mul_pos_iff_of_pos_left hT).1 (h1 ▸ one_pos)
  -- the frame in straight coordinates
  let A : C(closedBall (0 : VecThree) R, EndThree) :=
    ⟨fun x => J x * Ring.inverse (Q x), (hJ.comp continuous_subtype_val).mul
      (continuous_ringInverse Q.continuous hQdet)⟩
  let B' : C(closedBall (0 : VecThree) R, EndThree) :=
    ⟨fun x => J x * B x, (hJ.comp continuous_subtype_val).mul (hB.comp continuous_subtype_val)⟩
  let Z : Set (closedBall (0 : VecThree) R) := {x | h (e x) = 0}
  let c' : C(unitInterval × closedBall (0 : VecThree) R, closedBall (0 : VecThree) R) :=
    ⟨fun q => ⟨c (q.1, q.2), mem_closedBall_zero_iff.2 ((hcR _ _).trans
      (mem_closedBall_zero_iff.1 q.2.2))⟩, by fun_prop⟩
  have hJJ (x) (T : EndThree) : Ring.inverse (J x) * (J x * T) = T := by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_of_det_pos (hJdet x)), one_mul]
  have hQA (x) : Q x * Ring.inverse (J x) * A x = 1 := by
    rw [mul_assoc]
    exact (congrArg (Q x * ·) (hJJ x _)).trans
      (Ring.mul_inverse_cancel _ (isUnit_of_det_pos (hQdet x)))
  have key (x) (hx : x ∈ Z) : ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ (T : EndThree) (v : VecThree),
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e x) (F (e x) ((Q x * Ring.inverse (J x) * T) v)) : ℝ) =
        ρ * T v 2 := by
    obtain ⟨ρ, hρ, h1⟩ := hJh x x.2 hx
    refine ⟨ρ, hρ, fun T v => ?_⟩
    have h2 : F (e x) ((Q x * Ring.inverse (J x) * T) v) =
      mfderiv (𝓡 3) (𝓡 3) e x (Ring.inverse (J x) (T v)) := hQ x _
    rw [h2, h1]
    have h3 : J x (Ring.inverse (J x) (T v)) = T v := congrArg (fun S : EndThree => S (T v))
      (Ring.mul_inverse_cancel _ (isUnit_of_det_pos (hJdet x)))
    rw [h3]
  have hA (x) : 0 < (A x).det ∧ (x ∈ Z → A x ∈ uprightMaps) := by
    have h1 : 0 < (A x).det := (mul_pos (hJdet x) (hinv (hQdet x))).trans_eq (hmul _ _).symm
    refine ⟨h1, fun hx => ⟨h1, ?_⟩⟩
    obtain ⟨ρ, hρ, h2⟩ := key x hx
    by_contra h3
    push Not at h3
    have h4 (i : Fin 3) (hi : i ≠ 0) : frameGradient F h (e x) i = 0 := by
      have h5 := h2 (A x) (EuclideanSpace.single i 1)
      rw [hQA, ← endMatrix_apply, h3 i hi, mul_zero] at h5
      exact h5
    have hxU : e x ∈ e '' U := mem_image_of_mem e (hRU x.2)
    exact hz.not_isCombingZero hx (fun i => disjoint_left.1 (hα i) hxU)
      (fun j => disjoint_left.1 (hβ j) hxU) (disjoint_left.1 hχ hxU)
      ⟨h4 1 (by decide), h4 2 (by decide)⟩
  obtain ⟨H⟩ := homotopicWith_upright (Z := Z) (c := c') (x₀ := ⟨0, by simp [hR.le]⟩) h0
    (fun x => Subtype.ext (hc0 x)) (fun x => Subtype.ext (hc1 x)) (fun t x hx => hcZ t x x.2 hx)
    hA (B := B') fun x => ⟨(mul_pos (hJdet x) (hBdet x)).trans_eq (hmul _ _).symm, hBh x x.2⟩
  let η : C(VecThree, unitInterval) :=
    ⟨fun y => projIcc 0 1 zero_le_one ((R - ‖y‖) / (R - r)), by fun_prop⟩
  let k : unitInterval × VecThree → EndThree := fun q =>
    Q (ρ q.2) * Ring.inverse (J (ρ q.2)) * H (q.1 * η q.2, ρ q.2)
  have hk : Continuous k := by
    have h1 := continuous_ringInverse hJ hJdet
    refine ((Q.continuous.comp (ρ.continuous.comp continuous_snd)).mul (h1.comp
      (continuous_subtype_val.comp (ρ.continuous.comp continuous_snd)))).mul (H.continuous.comp
        ((continuous_fst.mul (η.continuous.comp continuous_snd)).prodMk
          (ρ.continuous.comp continuous_snd)))
  have hkdet (q) : 0 < (k q).det := by
    rw [hmul, hmul]
    exact mul_pos (mul_pos (hQdet _) (hinv (hJdet _))) (H.prop _ _).1
  have hk0 {q} (hq : q.1 * η q.2 = 0) : k q = 1 := by
    simp only [k, hq]
    exact (congrArg _ (H.apply_zero _)).trans (hQA _)
  have hη (t) (y) (hy : y ∉ closedBall (0 : VecThree) R) : t * η y = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hy
    have h1 : η y = 0 := projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [h1, mul_zero]
  let m : unitInterval × M → EndThree := fun q => pushChange e U (fun y => k (q.1, y)) q.2
  have hm : Continuous m := continuous_pushChange_family hU he hi (isCompact_closedBall 0 R) hRU hk
    fun t y hy => hk0 (hη t y hy)
  have hmdet (q) : 0 < (m q).det :=
    pushChange_induction (P := fun T => 0 < T.det) (hone ▸ one_pos) (fun y => hkdet _) _
  have hm0 (p) : m (0, p) = 1 :=
    pushChange_induction (P := fun T => T = 1) rfl (fun y => hk0 (zero_mul _)) _
  have hmx (t) (x : closedBall (0 : VecThree) R) :
      m (t, e x) = Q x * Ring.inverse (J x) * H (t * η x, x) := by
    refine (pushChange_apply hi (hRU x.2)).trans ?_
    simp only [k, hρ]
  have hFm (t) (x : closedBall (0 : VecThree) R) (v) : frameMul F (fun p => m (t, p)) (e x) v =
      F (e x) ((Q x * Ring.inverse (J x) * H (t * η x, x)) v) := by
    rw [frameMul_apply F (fun p => m (t, p)) (bijective_of_det_pos (hmdet (t, e x))), hmx]
  refine ⟨frameMul F fun p => m (1, p), ?_, hz.frameMul_of_path hm hmdet hm0
    (isClosed_image he (isCompact_closedBall 0 R) hRU) (fun t p hp => pushChange_eq_one hi
      (fun y _ hy => hk0 (hη t y hy)) hp) ?_ (fun i => (hα i).mono_left (image_mono hRU))
    (fun j => (hβ j).mono_left (image_mono hRU)) (hχ.mono_left (image_mono hRU)), ?_⟩
  · have h1 := framingHomotopic_frameMul hF hm hmdet
    rwa [show frameMul F (fun x => m (0, x)) = F from
      funext fun p => frameMul_eq_self (hm0 p)] at h1
  · rintro t _ ⟨x, hx, rfl⟩ hp h1
    obtain ⟨a, ha, h2⟩ := key ⟨x, hx⟩ hp
    obtain ⟨-, i, hi0, h3⟩ := (H.prop (t * η x) ⟨x, hx⟩).2 hp
    have h4 : frameGradient (frameMul F fun p => m (t, p)) h (e x) i = 0 := by
      fin_cases i
      exacts [absurd rfl hi0, h1.1, h1.2]
    refine h3 ((mul_eq_zero.1 ?_).resolve_left ha)
    rw [endMatrix_apply]
    refine (h2 _ _).symm.trans (Eq.trans ?_ h4)
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e x)) (hFm t ⟨x, hx⟩ _).symm
  · intro x hx v
    have hxR : x ∈ closedBall 0 R := closedBall_subset_closedBall hr.le hx
    have h1 : η x = 1 := projIcc_of_right_le zero_le_one
      ((one_le_div (sub_pos.2 hr)).2 (by linarith [mem_closedBall_zero_iff.1 hx]))
    have h2 : H (1, ⟨x, hxR⟩) = J x * B x := H.apply_one _
    rw [hFm 1 ⟨x, hxR⟩, h1, mul_one, h2, mul_assoc, hJJ]
    exact hQ ⟨x, hxR⟩ _

variable {ψ : OpenPartialHomeomorph M VecThree}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Two functions with the same signs in a chart have proportional differentials at a common
regular zero. -/
theorem exists_mfderiv_eq_of_sign_eq {f : VecThree → ℝ} (hf : ContDiff ℝ ∞ f)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hh : ∀ x ∈ ψ.source, SignType.sign (h x) = SignType.sign (f (ψ x))) {x : VecThree}
    (hx : x ∈ ψ.target) (hx0 : h (ψ.symm x) = 0) (hf0 : fderiv ℝ f x ≠ 0) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ w : VecThree, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ.symm x)
      (mfderiv (𝓡 3) (𝓡 3) ψ.symm x w) : ℝ) = ρ * fderiv ℝ f x w := by
  classical
  have hloc := isLocalDiffeomorphAt_chart_symm hψ hx
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (fderiv ℝ f x) :=
    (hf.differentiable (by simp) x).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => if y ∈ ψ.target then h (ψ.symm y) else f y) x
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ.symm x)).comp (mfderiv (𝓡 3) (𝓡 3) ψ.symm x)) := by
    refine ((hhs.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hloc.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds hx] with y hy
    exact if_pos hy
  have hsgn (y) : SignType.sign (f y) =
      SignType.sign (if y ∈ ψ.target then h (ψ.symm y) else f y) := by
    split_ifs with hy
    · rw [hh _ (ψ.map_target hy), ψ.right_inv hy]
    · rfl
  have e1 : {y | f y ≤ 0} = {y | (if y ∈ ψ.target then h (ψ.symm y) else f y) ≤ 0} :=
    Set.ext fun y => by
      rw [Set.mem_ofPred, ← sign_nonpos_iff, hsgn, sign_nonpos_iff, Set.mem_ofPred]
  have e2 : {y | 0 ≤ f y} = {y | 0 ≤ if y ∈ ψ.target then h (ψ.symm y) else f y} :=
    Set.ext fun y => by
      rw [Set.mem_ofPred, ← sign_nonneg_iff, hsgn, sign_nonneg_iff, Set.mem_ofPred]
  have hfx : f x = 0 := by
    rw [← sign_eq_zero_iff, hsgn, if_pos hx, hx0, sign_zero]
  have hne : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ.symm x)).comp (mfderiv (𝓡 3) (𝓡 3) ψ.symm x) ≠ 0 := by
    refine fun h3 => hreg _ hx0 (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective w
    exact congrArg (fun L : VecThree →L[ℝ] ℝ => L v) h3
  obtain ⟨ρ, hρ, h3⟩ := exists_pos_smul_of_hasMFDerivAt h1 h2 e1 e2 hfx hf0 hne
  exact ⟨ρ, hρ.ne', fun w => congrArg (fun L : VecThree →L[ℝ] ℝ => L w) h3⟩

/-- **A framing becomes constant in a ball off the diagram.** The ball lies in a chart in which the
surface is `y₀ + y₀³ / 3 = y₂² - y₁²`. The constant combing is the second coordinate vector of the
chart. -/
theorem IsLooseElement.exists_eq_constant (hz : IsLooseElement P o F h α β χ z)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hr : 0 ≤ r) (hball : closedBall 0 r ⊆ ψ.target)
    (ho : (Manifold.Orientation.euclidean 3).PreservesAt o ψ.symm 0)
    (hh : ∀ x ∈ ψ.source, SignType.sign (h x) =
      SignType.sign (ψ x 0 ^ 3 / 3 + ψ x 0 + (ψ x 1 ^ 2 - ψ x 2 ^ 2)))
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hβ : ∀ j, Disjoint ψ.source (range (β j)))
    (hχ : Disjoint ψ.source (χ '' closedBall 0 1)) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α β χ z ∧
      ∀ y ∈ closedBall 0 r, ∀ v, F' (ψ.symm y) v =
        mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree) := by
  have hhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := by
    obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hz
    refine ⟨hc.contMDiff, fun p hp h0 => ?_⟩
    obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (congrArg (fun L : VecThree →L[ℝ] ℝ => L _) h0)
  obtain ⟨R, hrR, hRU⟩ : ∃ R > r, closedBall 0 R ⊆ ψ.target := by
    obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall (0 : VecThree) r).exists_cthickening_subset_open
      ψ.open_target hball
    exact ⟨δ + r, by linarith, (cthickening_closedBall hδ.le hr 0).symm.trans_subset h1⟩
  obtain ⟨c, hc0, hc1, hcR, hcf⟩ := exists_bendContraction
  have hsource : ψ.symm '' ψ.target = ψ.source := ψ.symm_image_target_eq_source
  have hsgn {y} (hy : y ∈ ψ.target) : h (ψ.symm y) = 0 ↔
      y 0 ^ 3 / 3 + y 0 + (y 1 ^ 2 - y 2 ^ 2) = 0 := by
    rw [← sign_eq_zero_iff, hh _ (ψ.map_target hy), ψ.right_inv hy, sign_eq_zero_iff]
  let A : VecThree → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    !![0, 1, 0; 0, 0, 1; x 0 ^ 2 + 1, 2 * x 1, -2 * x 2]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  have happ (X : Matrix (Fin 3) (Fin 3) ℝ) (v : VecThree) (i : Fin 3) :
      endMatrix.symm X v i = ∑ j, X i j * v j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [← endMatrix_apply, mul_comm]
  have hB (v : VecThree) : endMatrix.symm B v = !₂[v 2, v 0, v 1] := by
    ext i
    fin_cases i <;> simp [happ, B, Fin.sum_univ_three]
  have hA : Continuous fun x => endMatrix.symm (A x) := by
    refine endMatrix.symm.toLinearMap.continuous_of_finiteDimensional.comp ?_
    fun_prop
  have hdet {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : 0 < X.det) : 0 < (endMatrix.symm X).det := by
    rwa [← det_endMatrix, AlgEquiv.apply_symm_apply]
  have hAdet (x) : 0 < (A x).det := by
    rw [Matrix.det_fin_three]
    simp [A]
    positivity
  have hBdet : 0 < B.det := by simp [B, Matrix.det_fin_three]
  let f : VecThree → ℝ := fun y => y 0 ^ 3 / 3 + y 0 + (y 1 ^ 2 - y 2 ^ 2)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hfd (x w : VecThree) : fderiv ℝ f x w = endMatrix.symm (A x) w 2 := by
    have hp (i : Fin 3) :
        HasFDerivAt (fun y : VecThree => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h1 : HasFDerivAt f _ x := ((((hp 0).pow 3).mul_const (3⁻¹ : ℝ)).add (hp 0)).add
      (((hp 1).pow 2).sub ((hp 2).pow 2))
    rw [h1.fderiv, happ]
    simp [A, Fin.sum_univ_three]
    ring
  have hgrad (x : VecThree) (hx : x ∈ closedBall 0 R) (h0 : h (ψ.symm x) = 0) :
      ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ w : VecThree, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ.symm x)
        (mfderiv (𝓡 3) (𝓡 3) ψ.symm x w) : ℝ) = ρ * endMatrix.symm (A x) w 2 := by
    have hne : fderiv ℝ f x ≠ 0 := fun h1 => by
      have h2 := hfd x (EuclideanSpace.single 0 1)
      rw [h1, happ] at h2
      simp [A] at h2
      nlinarith
    simp only [← hfd]
    exact exists_mfderiv_eq_of_sign_eq hf hψ hhs.1 hhs.2 hh (hRU hx) h0 hne
  have h0 : h (ψ.symm 0) = 0 := (hsgn (hball (by simp [hr]))).2 (by simp)
  have hcZ (t) (x : VecThree) (hx : x ∈ closedBall 0 R) (hx0 : h (ψ.symm x) = 0) :
      h (ψ.symm (c (t, x))) = 0 := by
    obtain ⟨a, ha⟩ := hcf t x
    rw [hsgn (hRU (mem_closedBall_zero_iff.2 ((hcR t x).trans (mem_closedBall_zero_iff.1 hx)))),
      ha, (hsgn (hRU hx)).1 hx0, mul_zero]
  have hup (x) : endMatrix.symm (A x) * endMatrix.symm B ∈ uprightMaps := by
    rw [← map_mul]
    refine ⟨hdet ((mul_pos (hAdet x) hBdet).trans_eq (Matrix.det_mul _ _).symm), 2, by decide, ?_⟩
    rw [AlgEquiv.apply_symm_apply]
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    positivity
  obtain ⟨F', h1, h2, h3⟩ := hz.exists_eqOn ψ.open_target (e := ψ.symm)
    (fun x => isLocalDiffeomorphAt_chart_symm hψ x.2) ψ.symm.injOn hrR (hr.trans_lt hrR) hRU ho
    hc0 hc1 hcR hcZ h0 hA (continuous_const (y := endMatrix.symm B)) (fun x => hdet (hAdet x))
    (fun _ => hdet hBdet) hgrad (fun x _ _ => hup x) (by rwa [hsource]) (by rwa [hsource])
    (by rwa [hsource])
  exact ⟨F', h1, h2, fun y hy v => (h3 y hy v).trans (congrArg _ (hB v))⟩

end FurtherProofs.KuperbergFramed

end
