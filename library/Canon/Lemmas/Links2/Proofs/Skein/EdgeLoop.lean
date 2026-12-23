/-
The upper edge of a band of space and the push-off of a knotted band.
-/
import Canon.Lemmas.Skein.LinkingSign.Defs
import Canon.Topology.Knot.LinkingNumber

/-!
# Push-offs along a band

The centre line of an embedded band is pushed off itself along the band to the upper edge of the
band.  In `ℝ³` the bands of a family `Skein.IsBandFamily` are knotted bands `KnottedBand`, every
knotted band is the band of a family, and the upper edge `Skein.IsBandFamily.edgeLoop` is the
push-off `KnottedBand.pushoff`.

## Main results

* `Published2.Links.Skein.knottedBandEquiv`: families of one band of `ℝ³` are knotted bands.
* `Published2.Links.Skein.edgeLoop_eq_pushoff`: the two push-offs agree.
-/

open Function Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The parameters in which a band `ℝ × [-1, 1]` of period one is a band of the circle and the unit
interval. -/
def turnLevel (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / (2 * π), 2 * p.2 - 1)

/-- A band of period one depends on the first variable only through its turn of the circle. -/
theorem apply_arg_exp (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n) (t u : ℝ) :
    b i (turnLevel (Complex.arg (Circle.exp t), u)) = b i (turnLevel (t, u)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  have hper : Periodic (fun s => b i (s, 2 * u - 1)) 1 := fun s => hb.2.1 i s _
  have e : Complex.arg (Circle.exp t) / (2 * π) = t / (2 * π) + m * 1 := by
    rw [hm]
    field_simp
  simp only [turnLevel, e]
  exact hper.int_mul m _

/-- The change of parameters is smooth. -/
theorem contDiff_turnLevel : ContDiff ℝ ∞ turnLevel := by
  unfold turnLevel
  fun_prop

/-- The differential of the change of parameters. -/
theorem hasFDerivAt_turnLevel (p : ℝ × ℝ) : HasFDerivAt turnLevel
    (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    p := by
  refine HasFDerivAt.prodMk ?_ ((hasFDerivAt_snd.const_smul (2 : ℝ)).sub_const 1)
  simpa [div_eq_inv_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_const_smul (2 * π)⁻¹

/-- A map of the plane whose differential at a point is injective has independent partial
derivatives there. -/
theorem linearIndependent_partial {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t u : ℝ}
    (hG : DifferentiableAt ℝ G (t, u)) :
    Injective (fderiv ℝ G (t, u)) ↔
      LinearIndependent ℝ ![deriv (fun t => G (t, u)) t, deriv (fun u => G (t, u)) u] := by
  have h1 : deriv (fun t => G (t, u)) t = fderiv ℝ G (t, u) (1, 0) :=
    (hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))).deriv
  have h2 : deriv (fun u => G (t, u)) u = fderiv ℝ G (t, u) (0, 1) :=
    (hG.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))).deriv
  rw [h1, h2, LinearIndependent.pair_iff]
  have key (x y : ℝ) : x • fderiv ℝ G (t, u) (1, 0) + y • fderiv ℝ G (t, u) (0, 1) =
      fderiv ℝ G (t, u) (x, y) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  simp only [key]
  refine ⟨fun h x y e => ?_, fun h => (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · simpa using h (e.trans (map_zero _).symm)
  · exact Prod.ext (h v.1 v.2 e).1 (h v.1 v.2 e).2

/-- **A band of a family in `ℝ³` as a knotted band.** -/
def knottedBand (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n) : KnottedBand where
  toFun p := b i (turnLevel (Complex.arg p.1, p.2))
  contDiff' := by
    simp only [apply_arg_exp hb]
    exact (hb.1 i).contDiff.comp contDiff_turnLevel
  injOn' := by
    rintro ⟨z, u⟩ ⟨-, hu⟩ ⟨w, v⟩ ⟨-, hv⟩ h
    have hu' : |2 * u - 1| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv' : |2 * v - 1| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨-, h1, k, hk⟩ := hb.2.2.2.1 i i _ _ _ _ hu' hv' h
    refine Prod.ext ?_ (by linarith)
    rw [← Circle.exp_arg z, ← Circle.exp_arg w]
    refine Circle.exp_eq_exp.2 ⟨-k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  linearIndependent' t u hu := by
    have hu' : |2 * u - 1| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [apply_arg_exp hb]
    have hd := (hb.1 i).contDiff.differentiable (by simp) (turnLevel (t, u))
    have hc := hd.hasFDerivAt.comp (t, u) (hasFDerivAt_turnLevel (t, u))
    refine (linearIndependent_partial (G := b i ∘ turnLevel) hc.differentiableAt).1 ?_
    rw [hc.fderiv]
    have hinj := hb.2.2.1 i (t / (2 * π)) (2 * u - 1) hu'
    rw [mfderiv_eq_fderiv] at hinj
    refine Injective.comp (g := fderiv ℝ (b i) (turnLevel (t, u))) hinj fun x y h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
    exact Prod.ext (mul_left_cancel₀ hπ h1) (mul_left_cancel₀ two_ne_zero h2)

/-- A knotted band as the band of a family. -/
def bandOfKnotted (B : KnottedBand) (_ : Fin 1) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  B.toFun (Circle.exp (2 * π * p.1), (p.2 + 1) / 2)

/-- A knotted band forms a family of bands. -/
theorem isBandFamily_bandOfKnotted (B : KnottedBand) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (bandOfKnotted B) := by
  have hG := B.contDiff'
  have hm {t : ℝ} (ht : |t| ≤ 1) : (t + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  refine ⟨fun _ => ?_, fun _ s t => ?_, fun _ s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact (hG.comp (g := fun p : ℝ × ℝ => B.toFun (Circle.exp p.1, p.2))
      (f := fun p : ℝ × ℝ => (2 * π * p.1, (p.2 + 1) / 2)) (by fun_prop)).contMDiff
  · simp [bandOfKnotted, mul_add, Circle.exp_add]
  · have hd := hG.differentiable (by simp) (2 * π * s, (t + 1) / 2)
    have hinj := (linearIndependent_partial hd).2 (B.linearIndependent' (2 * π * s) _ (hm ht))
    have hT : HasFDerivAt (fun p : ℝ × ℝ => (2 * π * p.1, (p.2 + 1) / 2))
        (((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) := by
      refine HasFDerivAt.prodMk ?_ ?_
      · simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).fun_const_smul (2 * π)
      · simpa [div_eq_inv_mul] using
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).add_const 1).fun_const_smul (2 : ℝ)⁻¹
    have hc := hd.hasFDerivAt.comp (s, t) hT
    rw [mfderiv_eq_fderiv]
    refine (congrArg Injective (congrArg DFunLike.coe hc.fderiv)).mpr (hinj.comp fun x y h => ?_)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hπ : 2 * π ≠ 0 := by positivity
    exact Prod.ext (mul_left_cancel₀ hπ h1) (mul_left_cancel₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h2)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (B.injOn' ⟨mem_univ _, hm ht⟩ ⟨mem_univ _, hm ht'⟩ h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨Subsingleton.elim _ _, by linarith, -m, ?_⟩
    have hπ := Real.pi_pos
    push_cast
    nlinarith

/-- **The families of one band in `ℝ³` are the knotted bands.** -/
def knottedBandEquiv : {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) //
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b} ≃ KnottedBand where
  toFun b := knottedBand b.2 0
  invFun B := ⟨bandOfKnotted B, isBandFamily_bandOfKnotted B⟩
  left_inv b := by
    refine Subtype.ext (funext fun i => funext fun p => ?_)
    obtain rfl := Subsingleton.elim i 0
    refine (apply_arg_exp b.2 0 _ _).trans (congrArg (b.1 0) (Prod.ext ?_ ?_))
    · exact mul_div_cancel_left₀ _ (by positivity)
    · show 2 * ((p.2 + 1) / 2) - 1 = p.2
      ring
  right_inv B := by
    have key {B C : KnottedBand} (h : B.toFun = C.toFun) : B = C := by
      cases B
      cases C
      congr
    refine key (funext fun p => congrArg B.toFun (Prod.ext ?_ ?_))
    · show Circle.exp (2 * π * (Complex.arg p.1 / (2 * π))) = p.1
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    · show (2 * p.2 - 1 + 1) / 2 = p.2
      ring

/-- The centre line of a band of a family in `ℝ³` is the core of the knotted band. -/
theorem levelLoop_zero_eq_core (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n)
    (s : unitInterval) : hb.levelLoop i 0 s = (knottedBand hb i).core (Circle.exp (2 * π * s)) := by
  refine Eq.trans ?_ (apply_arg_exp hb i (2 * π * s) (1 / 2)).symm
  refine congrArg (b i) (Prod.ext (mul_div_cancel_left₀ _ (by positivity)).symm ?_)
  show (0 : ℝ) = 2 * (1 / 2) - 1
  norm_num

/-- **The upper edge of a band of a family in `ℝ³` is the push-off of the knotted band**, run
through once by both. -/
theorem edgeLoop_eq_pushoff (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n)
    (s : unitInterval) :
    (hb.edgeLoop i s : EuclideanSpace ℝ (Fin 3)) =
      (knottedBand hb i).pushoff (Circle.exp (2 * π * s)) := by
  refine Eq.trans ?_ (apply_arg_exp hb i (2 * π * s) 1).symm
  refine congrArg (b i) (Prod.ext (mul_div_cancel_left₀ _ (by positivity)).symm ?_)
  show (1 : ℝ) = 2 * 1 - 1
  norm_num

end Published2.Links.Skein
