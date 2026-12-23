/-
The exponential map of a real Lie group.
-/
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Manifold.GroupODE
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# The exponential map of a Lie group

Every vector `X` of the Lie algebra of a real Lie group, compact or not, is the velocity of a
one-parameter subgroup `t ↦ exp (t X)`: the right-invariant field of `X` has integral curves for a
uniform time.  The exponential map is smooth, a diffeomorphism near zero, and turns conjugation
into the adjoint action.

## Main results

* `LieGroup.exists_exponentialMap`: the exponential map.
* `LieGroup.conj_exponentialMap`: conjugation and the adjoint action.
* `LieGroup.isLocalDiffeomorphAt_exponentialMap`: the logarithm near the identity.
* `LieGroup.commute_exponentialMap`, `LieGroup.adjoint_apply_eq_of_eventually_commute`: the elements
  that fix a vector are those that commute with its one-parameter subgroup.
-/

open Bundle Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The right-invariant vector field of a vector of the Lie algebra is smooth. -/
theorem contMDiff_rightTranslate (X : E) :
    ContMDiff I I.tangent ∞ fun g : G => (⟨g, rightTranslate I g X⟩ : TangentBundle I G) := by
  have h := contMDiff_parameterField (I := I) (G := G) (V := ℝ) (a := fun _ => X) contDiff_const
    (c := fun _ => 1) contDiff_const
  have hs : ContMDiff I (𝓘(ℝ, ℝ × ℝ).prod I) ∞ fun g : G => (((0 : ℝ), (0 : ℝ)), g) :=
    contMDiff_const.prodMk contMDiff_id
  refine ((contMDiff_snd.contMDiff_tangentMap le_rfl).comp (h.comp hs)).congr fun g => ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show rightTranslate I g X = mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) I Prod.snd (((0 : ℝ), (0 : ℝ)), g)
    (((1 : ℝ), (0 : ℝ)), rightTranslate I g ((1 : ℝ) • X))
  rw [mfderiv_snd, one_smul]
  rfl

omit [LieGroup I ∞ G] in
/-- A curve with right logarithmic derivative `X` is an integral curve of the right-invariant
field of `X`. -/
theorem isMIntegralCurveOn_iff {γ : ℝ → G} {X : E} {s : Set ℝ} (hs : IsOpen s) :
    IsMIntegralCurveOn γ (fun g => rightTranslate I g X) s ↔
      ∀ t ∈ s, HasRightLogDerivAt I γ X t := by
  refine forall₂_congr fun t ht => ⟨fun h => ?_, fun h => ?_⟩
  · exact (h.hasMFDerivAt (hs.mem_nhds ht)).congr_mfderiv
      (ContinuousLinearMap.ext_ring rfl)
  · exact (HasMFDerivAt.hasMFDerivWithinAt h).congr_mfderiv
      (ContinuousLinearMap.ext_ring rfl)

/-- Right translation of a curve keeps its right logarithmic derivative. -/
theorem HasRightLogDerivAt.mul_const {γ : ℝ → G} {X : E} {t : ℝ}
    (h : HasRightLogDerivAt I γ X t) (g : G) :
    HasRightLogDerivAt I (fun s => γ s * g) X t := by
  refine ((mdifferentiableAt_mul_right (I := I) g (γ t)).hasMFDerivAt.comp t h).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  show mfderiv I I (fun k : G => k * g) (γ t) ((1 : ℝ) • rightTranslate I (γ t) X) =
    (1 : ℝ) • rightTranslate I _ _
  rw [one_smul, one_smul, mfderiv_mul_rightTranslate]

omit [LieGroup I ∞ G] in
/-- An affine change of time rescales the right logarithmic derivative. -/
theorem HasRightLogDerivAt.comp_mul_add {γ : ℝ → G} {X : E} {r a t : ℝ}
    (h : HasRightLogDerivAt I γ X (t * r + a)) :
    HasRightLogDerivAt I (fun s => γ (s * r + a)) (r • X) t := by
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u * r + a) t _ :=
    (((hasFDerivAt_id t).mul_const r).add_const a).hasMFDerivAt
  refine (HasMFDerivAt.comp (f := fun u : ℝ => u * r + a) t h hl).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  let L : E →L[ℝ] E := mfderiv I I (fun k : G => k * γ (t * r + a)) 1
  show (r • (1 : ℝ)) • L X = (1 : ℝ) • L (r • X)
  rw [map_smul, smul_eq_mul, mul_one, one_smul]

/-- Conjugation of a curve applies the adjoint action to its right logarithmic derivative. -/
theorem HasRightLogDerivAt.conj {γ : ℝ → G} {X : E} {t : ℝ}
    (hγ : HasRightLogDerivAt I γ X t) (g : G) :
    HasRightLogDerivAt I (fun s => g * γ s * g⁻¹) (adjoint I G g X) t := by
  let F : G → G := fun k => g * k * g⁻¹
  have hF : ContMDiff I I ∞ F := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hR : ∀ b x : G, MDifferentiableAt I I (fun k : G => k * b) x := fun b x =>
    mdifferentiableAt_mul_right b x
  have e1 := mfderiv_comp_apply_of_eq (g := F) (f := fun k : G => k * γ t) (1 : G)
    (hF.mdifferentiableAt (by simp)) (hR _ _) (one_mul _) X
  have e2 := mfderiv_comp_apply_of_eq (g := fun k : G => k * F (γ t)) (f := F) (1 : G)
    (hR _ (1 : G)) (hF.mdifferentiableAt (by simp)) (by simp [F]) X
  rw [show F ∘ (fun k : G => k * γ t) = (fun k : G => k * F (γ t)) ∘ F from
    funext fun k => by simp only [F, Function.comp_apply]; group] at e1
  refine ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hγ).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  let L : E →L[ℝ] E := mfderiv I I F (γ t)
  show L ((1 : ℝ) • @id E (rightTranslate I (γ t) X)) =
    (1 : ℝ) • @id E (rightTranslate I (F (γ t)) (adjoint I G g X))
  rw [one_smul, one_smul]
  exact e1.symm.trans e2

variable [T2Space G]

/-- Two curves with the same constant right logarithmic derivative that agree at one time agree. -/
theorem eqOn_of_hasRightLogDerivAt {γ γ' : ℝ → G} {X : E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ : ∀ t ∈ Ioo a b, HasRightLogDerivAt I γ X t)
    (hγ' : ∀ t ∈ Ioo a b, HasRightLogDerivAt I γ' X t) (h : γ t₀ = γ' t₀) :
    EqOn γ γ' (Ioo a b) := by
  have := boundarylessManifold I G
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀
    ((contMDiff_rightTranslate X).of_le (by simp)) ((isMIntegralCurveOn_iff isOpen_Ioo).2 hγ)
    ((isMIntegralCurveOn_iff isOpen_Ioo).2 hγ') h

variable [FiniteDimensional ℝ E]

/-- Every vector of the Lie algebra has a one-parameter subgroup. -/
theorem exists_forall_hasRightLogDerivAt (X : E) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ ∀ t, HasRightLogDerivAt I γ X t := by
  have := boundarylessManifold I G
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv : ContMDiff I I.tangent 1
      fun g : G => (⟨g, rightTranslate I g X⟩ : TangentBundle I G) :=
    (contMDiff_rightTranslate X).of_le (by simp)
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0)
    (hv.contMDiffAt (x := (1 : G)))
  obtain ⟨ε, hε, hγ⟩ := isMIntegralCurveAt_iff'.1 hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add, isMIntegralCurveOn_iff isOpen_Ioo] at hγ
  obtain ⟨δ, h1, hδ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε (fun g =>
    ⟨fun t => γ t * g, by simp [h0], (isMIntegralCurveOn_iff isOpen_Ioo).2 fun t ht =>
      (hγ t ht).mul_const g⟩) 1
  exact ⟨δ, h1, fun t => (isMIntegralCurveOn_iff isOpen_univ).1
    (isMIntegralCurve_iff_isMIntegralCurveOn.1 hδ) t trivial⟩

variable (I G) in
/-- **The exponential map** of a Lie group: `t ↦ e (t • X)` is the one-parameter subgroup with
velocity `X`. -/
theorem exists_exponentialMap :
    ∃ e : E → G, ContMDiff 𝓘(ℝ, E) I ∞ e ∧ e 0 = 1 ∧
      ∀ X t, HasRightLogDerivAt I (fun s : ℝ => e (s • X)) X t := by
  choose γ h0 hγ using exists_forall_hasRightLogDerivAt (I := I) (G := G)
  have huniq : ∀ (κ : ℝ → G) (X : E), κ 0 = 1 → (∀ t, HasRightLogDerivAt I κ X t) →
      ∀ t, κ t = γ X t := fun κ X hκ h t =>
    eqOn_of_hasRightLogDerivAt (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (fun u _ => h u)
      (fun u _ => hγ X u) (hκ.trans (h0 X).symm)
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hsc : ∀ (X : E) (r : ℝ), γ (r • X) 1 = γ X r := fun X r => by
    have h := huniq (fun t => γ X (t * r + 0)) (r • X) (by simp [h0])
      (fun t => (hγ X (t * r + 0)).comp_mul_add) 1
    simpa using h.symm
  have hadd : ∀ (X : E) (s t : ℝ), γ X (t + s) = γ X t * γ X s := fun X s t => by
    have h := huniq (fun t => γ X (t * 1 + s) * (γ X s)⁻¹) ((1 : ℝ) • X) (by simp)
      (fun t => ((hγ X (t * 1 + s)).comp_mul_add).mul_const _) t
    rw [one_smul, mul_one] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  have hpow : ∀ (X : E) (t : ℝ) (n : ℕ), γ X (n * t) = γ X t ^ n := fun X t n => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_one_mul, hadd, ih, pow_succ]
  refine ⟨fun X => γ X 1, fun X₀ => ?_, ?_, fun X t => ?_⟩
  · have := boundarylessManifold I G
    have hW := contMDiff_parameterField (I := I) (G := G) (V := E) (a := fun z => z.2)
      contDiff_snd (c := fun _ => 1) contDiff_const
    obtain ⟨U, hU, hXU, δ, hδ, θ, hθ0, hθ, hθs⟩ := Manifold.exists_local_flow hW
      (x₀ := (((0 : ℝ), X₀), (1 : G))) BoundarylessManifold.isInteriorPoint
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    set r : ℝ := 1 / (n + 1)
    have hr : r ∈ Ioo (-δ) δ := ⟨(neg_lt_zero.2 hδ).trans (by positivity), hn⟩
    have hin : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × E).prod I)) ∞
        fun X : E => (r, (((0 : ℝ), X), (1 : G))) :=
      contMDiff_const.prodMk ((contDiff_const.prodMk contDiff_id).contMDiff.prodMk contMDiff_const)
    have hθX : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ × E).prod I) ∞ (fun X : E => θ r ((0, X), 1)) X₀ :=
      ContMDiffAt.comp (g := fun p : ℝ × (ℝ × E) × G => θ p.1 p.2) X₀ (hθs r hr _ hXU)
        hin.contMDiffAt
    have hs : ContMDiffAt 𝓘(ℝ, E) I ∞ (fun X : E => (θ r ((0, X), 1)).2 ^ (n + 1)) X₀ :=
      (contMDiff_pow (n + 1)).contMDiffAt.comp X₀ (contMDiff_snd.contMDiffAt.comp X₀ hθX)
    refine hs.congr_of_eventuallyEq ?_
    have hU' : ∀ᶠ X in 𝓝 X₀, (((0 : ℝ), X), (1 : G)) ∈ U :=
      (hin.continuous.snd.continuousAt (x := X₀)).eventually_mem (hU.mem_nhds hXU)
    filter_upwards [hU'] with X hX
    have h : θ r ((0, X), 1) = ((r, X), γ X r) :=
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨neg_lt_zero.2 hδ, hδ⟩
        (hW.of_le (by simp)) (hθ _ hX)
        (isMIntegralCurveOn_graph (c := fun _ => 1) (v := X) (fun _ _ => rfl) fun t _ => hγ X t)
        (by rw [hθ0 _ hX, h0]) hr
    rw [h, ← hpow, Nat.cast_succ, mul_one_div_cancel (by positivity)]
  · simpa [h0] using hsc 0 0
  · rw [show (fun s : ℝ => γ (s • X) 1) = γ X from funext (hsc X)]
    exact hγ X t

variable {e : E → G} (he0 : e 0 = 1)
  (he : ∀ X t, HasRightLogDerivAt I (fun s : ℝ => e (s • X)) X t)

omit [FiniteDimensional ℝ E] in
include he0 he in
/-- Conjugation turns into the adjoint action under the exponential map. -/
theorem conj_exponentialMap (g : G) (X : E) : g * e X * g⁻¹ = e (adjoint I G g X) := by
  have h : ∀ Y : E, (∀ t, HasRightLogDerivAt I (fun s : ℝ => g * e (s • X) * g⁻¹) Y t) →
      g * e X * g⁻¹ = e Y := fun Y hY => by
    simpa using eqOn_of_hasRightLogDerivAt (a := -1) (b := 2) (t₀ := 0) (by norm_num)
      (fun t _ => hY t) (fun t _ => he Y t) (by simp [he0])
      (show (1 : ℝ) ∈ Ioo (-1) 2 by norm_num)
  exact h _ fun t => (he X t).conj g

omit [T2Space G] in
include he0 he in
/-- The exponential map is a diffeomorphism near zero. -/
theorem isLocalDiffeomorphAt_exponentialMap (hs : ContMDiff 𝓘(ℝ, E) I ∞ e) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ e 0 := by
  have := boundarylessManifold I G
  have hid : ∀ X : E, (mfderiv 𝓘(ℝ, E) I e 0 X : E) = X := fun X => by
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => r • X) 0
        (ContinuousLinearMap.toSpanSingleton ℝ X) :=
      (ContinuousLinearMap.toSpanSingleton ℝ X).hasFDerivAt.hasMFDerivAt
    have h1 := mfderiv_comp_apply_of_eq (g := e) (f := fun r : ℝ => r • X) (0 : ℝ)
      (hs.mdifferentiableAt (by simp)) hline.mdifferentiableAt (zero_smul ℝ X) (1 : ℝ)
    rw [hline.mfderiv] at h1
    have h2 : (ContinuousLinearMap.toSpanSingleton ℝ X : ℝ →L[ℝ] E) (1 : ℝ) = X := by simp
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => e (s • X)) 0 _ := he X 0
    refine (congrArg (fun Y : E => (mfderiv 𝓘(ℝ, E) I e 0 Y : E)) h2).symm.trans (h1.symm.trans ?_)
    show (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => e (s • X)) 0 (1 : ℝ) : E) = X
    rw [h3.mfderiv]
    show (1 : ℝ) • @id E (rightTranslate I (e ((0 : ℝ) • X)) X) = X
    rw [one_smul, zero_smul, he0, rightTranslate, show (fun k : G => k * 1) = id from
      funext mul_one, mfderiv_id]
    rfl
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hs.contMDiffAt)
    ⟨fun X Y h => (hid X).symm.trans (h.trans (hid Y)), fun X => ⟨X, hid X⟩⟩

omit [FiniteDimensional ℝ E] in
include he0 he in
/-- An element that fixes a vector commutes with its one-parameter subgroup. -/
theorem commute_exponentialMap {g : G} {X : E} (h : (adjoint I G g X : E) = X) (t : ℝ) :
    Commute g (e (t • X)) := by
  let L : E →L[ℝ] E := adjoint I G g
  have h1 : L (t • X) = t • X := by rw [map_smul]; exact congrArg (t • ·) h
  exact mul_inv_eq_iff_eq_mul.1 ((conj_exponentialMap he0 he g (t • X)).trans (congrArg e h1))

omit [T2Space G] [FiniteDimensional ℝ E] in
include he0 he in
/-- An element that commutes with a one-parameter subgroup near the identity fixes its velocity. -/
theorem adjoint_apply_eq_of_eventually_commute {g : G} {X : E}
    (h : ∀ᶠ t : ℝ in 𝓝 0, Commute g (e (t • X))) : (adjoint I G g X : E) = X := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => e (s • X)) 0 _ :=
    HasMFDerivAt.congr_of_eventuallyEq ((he X 0).conj g)
      (h.mono fun t ht => (mul_inv_eq_iff_eq_mul.2 ht).symm)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => e (s • X)) 0 _ := he X 0
  have h3 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hasMFDerivAt_unique h1 h2)
  have h4 : ∀ (k : G) (Y : E), k = 1 → @id E (rightTranslate I k Y) = Y := fun k Y hk => by
    rw [hk, rightTranslate, show (fun k : G => k * 1) = id from funext mul_one, mfderiv_id]
    rfl
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h3
  exact (h4 _ _ (by simp [he0])).symm.trans (h3.trans (h4 _ _ (by simp [he0])))

end LieGroup
