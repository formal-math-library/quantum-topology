/-
The curves to be compressed as knots framed by the normal of the surface, with framing zero.
-/
import Canon.Lemmas.Knot.AlexanderOne.Proofs.Assembly
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Knot.SelfLinking

/-!
# The curves to be compressed, with their normal fields

In compression data of a knot with Alexander polynomial one the band around the oval `k` gives
the curve `t ↦ band k (t, 0)` two normal fields: the direction of the band in the surface and
the normal `ν` of the surface.  Framed by `ν` the curve has self-linking number zero: it is the
input of the construction of framed immersed discs.

## Main results

* `Knot.AlexanderOne.CutData.framedCurve`: the framed knot.
* `Knot.AlexanderOne.CutData.isSelfLinkingNumber_framedCurve`: its framing is zero.
* `Knot.AlexanderOne.CutData.linearIndependent_bandField`: the three directions are independent.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Function Real Filter

noncomputable section

namespace Knot.AlexanderOne.CutData

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  (k : Fin D.genus)

include k in
/-- The band is positive in width. -/
theorem abs_zero_lt_bandWidth : |(0 : ℝ)| < Surface.StandardSolid.bandWidth D.genus := by
  simpa using Surface.StandardSolid.bandWidth_pos k

/-- The core of the band. -/
def bandCore (t : ℝ) : EuclideanSpace ℝ (Fin 3) := D.band k (t, 0)

/-- The direction of the band along its core, in the surface. -/
def bandField (t : ℝ) : EuclideanSpace ℝ (Fin 3) := fderiv ℝ (D.band k) (t, 0) (0, 1)

/-- The core of the band is the curve to be compressed. -/
theorem bandCore_eq (t : ℝ) : D.bandCore k t = D.curve (.inr k) (Circle.exp t) := by
  rw [bandCore, (D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).1, D.curve_inr]
  refine congrArg Subtype.val (congrArg D.chart (Subtype.ext ?_))
  exact Surface.StandardSolid.discPoint_eq_ovalPoint k _

/-- The band has period `2π`. -/
theorem band_add_two_pi (t : ℝ) {w : ℝ} (hw : |w| < Surface.StandardSolid.bandWidth D.genus) :
    D.band k (t + 2 * π, w) = D.band k (t, w) := by
  rw [(D.band_spec k _ w hw).1, (D.band_spec k t w hw).1]
  refine congrArg Subtype.val (congrArg D.chart (Subtype.ext ?_))
  show Surface.StandardSolid.meridianPoint k (t + 2 * π) w =
    Surface.StandardSolid.meridianPoint k t w
  rw [Surface.StandardSolid.meridianPoint, Surface.StandardSolid.meridianPoint,
    Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The core is smooth. -/
theorem contDiff_bandCore : ContDiff ℝ ∞ (D.bandCore k) :=
  contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp t (D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.1
      (contDiffAt_id.prodMk contDiffAt_const)

/-- The direction of the band is smooth. -/
theorem contDiff_bandField : ContDiff ℝ ∞ (D.bandField k) :=
  contDiff_iff_contDiffAt.2 fun t => by
    have h := ((D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.1.fderiv_right
      (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))
    exact h.comp t (contDiffAt_id.prodMk contDiffAt_const)

/-- The core has period `2π`. -/
theorem periodic_bandCore : Periodic (D.bandCore k) (2 * π) := fun t =>
  D.band_add_two_pi k t (D.abs_zero_lt_bandWidth k)

/-- The direction of the band has period `2π`. -/
theorem periodic_bandField : Periodic (D.bandField k) (2 * π) := fun t => by
  have hev : (fun p => D.band k (p + (2 * π, 0))) =ᶠ[𝓝 (t, 0)] D.band k := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (D.abs_zero_lt_bandWidth k)] with p hp
    obtain ⟨a, w⟩ := p
    simpa using D.band_add_two_pi k a hp
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  simp only [Prod.mk_add_mk, add_zero] at h
  exact congrArg (fun L => L (0, 1)) h

/-- The velocity of the core. -/
theorem deriv_bandCore (t : ℝ) :
    deriv (D.bandCore k) t = fderiv ℝ (D.band k) (t, 0) (1, 0) :=
  (((D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.1.differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))).deriv

/-- The normal of the surface is orthogonal to the band. -/
theorem inner_normal_fderiv_band (t : ℝ) (v : ℝ × ℝ) :
    ⟪D.normal (D.bandCore k t), fderiv ℝ (D.band k) (t, 0) v⟫_ℝ = 0 := by
  obtain ⟨-, -, -, -, -, ho⟩ := D.isOriented
  have hbw := Surface.StandardSolid.bandWidth_pos k
  set L := fderiv ℝ (D.band k) (t, 0)
  have hL : HasFDerivAt (D.band k) L (t, 0) :=
    ((D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.1.differentiableAt (by simp)).hasFDerivAt
  -- a curve of the band with the given velocity, slowed down to stay in it
  have key : ∀ (b : ℝ) (a : ℝ), |b| < Surface.StandardSolid.bandWidth D.genus →
      ⟪D.normal (D.bandCore k t), L (a, b)⟫_ℝ = 0 := fun b a hb => by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => D.band k (t + a * s, b * sin s)
    have hlt : ∀ s, |b * sin s| < Surface.StandardSolid.bandWidth D.genus := fun s => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one s)).trans_lt hb
    have h1 : HasDerivAt (fun s => (t + a * s, b * sin s)) (a, b) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add t).prodMk
        ((Real.hasDerivAt_sin 0).const_mul b)
      simpa using h
    have hγ : HasDerivAt γ (L (a, b)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := D.band k) 0 (by simpa using hL) h1
    have h := (ho γ (L (a, b)) (fun s _ => by
      show D.band k _ ∈ D.surface
      rw [(D.band_spec k _ _ (hlt s)).1]
      exact (D.chart _).2) hγ.hasDerivWithinAt).1
    have e : γ 0 = D.bandCore k t := by simp [γ, bandCore]
    rwa [e] at h
  obtain ⟨a, b⟩ := v
  -- scale into the band
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ |c * b| < Surface.StandardSolid.bandWidth D.genus := by
    refine ⟨Surface.StandardSolid.bandWidth D.genus / (|b| + 1), div_pos hbw (by positivity), ?_⟩
    rw [abs_mul, abs_of_pos (div_pos hbw (by positivity)), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg b]
  have h := key (c * b) (c * a) hcb
  rw [show (c * a, c * b) = c • (a, b) by simp, map_smul, inner_smul_right] at h
  exact (mul_eq_zero.1 h).resolve_left hc.ne'

/-- **The three directions are independent**: the velocity, the direction of the band and the
normal. -/
theorem linearIndependent_bandField (t : ℝ) :
    LinearIndependent ℝ
      ![deriv (D.bandCore k) t, D.bandField k t, D.normal (D.bandCore k t)] := by
  obtain ⟨-, -, -, -, hunit, -⟩ := D.isOriented
  have hmem : D.bandCore k t ∈ D.surface := by
    rw [D.bandCore_eq k]
    exact (D.curve_mem _ _).1
  rw [Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hf
  rw [D.deriv_bandCore k, bandField, ← map_smul, ← map_smul, ← map_add] at hf
  have h2 : f 2 = 0 := by
    have h := congrArg (fun x => ⟪D.normal (D.bandCore k t), x⟫_ℝ) hf
    simpa [inner_add_right, inner_smul_right, D.inner_normal_fderiv_band k t,
      real_inner_self_eq_norm_sq, hunit _ hmem] using h
  rw [h2, zero_smul, add_zero] at hf
  have h := (D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.2.1
    (hf.trans (map_zero _).symm)
  intro i
  fin_cases i
  · simpa using congrArg Prod.fst h
  · simpa using congrArg Prod.snd h
  · exact h2

/-- The curve to be compressed, framed by the normal of the surface. -/
def framedCurve : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toFun _ := D.bandCore k
  contMDiff' _ := (D.contDiff_bandCore k).contMDiff
  periodic' _ := D.periodic_bandCore k
  mfderiv_ne_zero' _ t h := by
    rw [mfderiv_eq_fderiv] at h
    refine (D.linearIndependent_bandField k t).ne_zero 0 ?_
    show deriv (D.bandCore k) t = 0
    rw [← fderiv_apply_one_eq_deriv, h]
    rfl
  injective' i j s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rw [D.bandCore_eq k, D.bandCore_eq k] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((D.isPairedCurves.injective (.inr k)) h)
    exact ⟨m, by rw [hm]; ring⟩
  framing _ t := D.normal (D.bandCore k t)
  contDiff_framing' _ := D.isOriented.2.2.2.1.comp (D.contDiff_bandCore k)
  periodic_framing' _ := (D.periodic_bandCore k).comp _
  not_tangent' _ t c h := by
    have hli := Fintype.linearIndependent_iff.1 (D.linearIndependent_bandField k t) ![-c, 0, 1] (by
      simp [Fin.sum_univ_three, h]) 2
    simp at hli

/-- **The framing is zero.** -/
theorem isSelfLinkingNumber_framedCurve : (D.framedCurve k).IsSelfLinkingNumber 0 := by
  obtain ⟨z, ε₀, hε₀, hz⟩ := (D.framedCurve k).exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε, hlk, hε, hle⟩ : ∃ ε, (∀ x y, curveLinkingNumber (fun t => D.curve x (Circle.exp t))
      (IsSeifertMatrix.pushOff D.normal ε fun t => D.curve y (Circle.exp t)) = D.linking x y) ∧
      0 < ε ∧ ε ≤ ε₀ :=
    (D.linking_spec.and (Ioc_mem_nhdsGT hε₀)).exists
  have hcore : (fun t => D.curve (.inr k) (Circle.exp t)) = D.bandCore k :=
    funext fun t => (D.bandCore_eq k t).symm
  have h0 : z 0 = 0 := by
    have h := hlk (.inr k) (.inr k)
    rw [hcore, show D.linking (.inr k) (.inr k) = 0 from
      congrFun (congrFun D.linking_inr k) k] at h
    rw [← h, curveLinkingNumber]
    show z 0 = round (linkingIntegral ((D.framedCurve k).toFun 0)
      ((D.framedCurve k).pushoff 0 ε) / (4 * π))
    rw [(hz ε hε hle 0).1, mul_div_cancel_left₀ _ (by positivity), round_intCast]
  obtain ⟨ε₁, hε₁, h⟩ := (D.framedCurve k).exists_pos_forall_link_pushoff 0 (z := 0) hε₀
    fun ε hε hle => by rw [(hz ε hε hle 0).1, h0]
  exact ⟨ε₁, hε₁, h⟩

end Knot.AlexanderOne.CutData
