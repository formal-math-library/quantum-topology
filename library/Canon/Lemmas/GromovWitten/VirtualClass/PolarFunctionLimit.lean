/-
Functions with converging polar parts and branch divisors converge.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Continuity
import Canon.Lemmas.GromovWitten.BranchMap.FrameCoordinates
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle

/-!
# Limits of polar functions

Over a model family of stable curves let the vectors that describe the polar parts at the marks
converge, and the sums of the branch divisors of functions with these polar parts.  Then the
functions converge, uniformly on the compact sets without marks and nodes.  Near a mark they are the
sums of the polar parts and of holomorphic functions, which converge uniformly on a disc.

## Main definitions

* `GromovWitten.frameFactor`: the coordinate at a mark, up to a high order, divided by that of the
  disc of the mark.

## Main results

* `GromovWitten.tendstoUniformlyOn_polarFunction`: the functions converge off the marks.
* `GromovWitten.exists_tendstoUniformlyOn_regularPart`: the functions near the marks.
-/

open Set Filter Topology Metric
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ} {C : StableNodalCurve g n}

section Frames

variable (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (N : ℕ)
  (z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ) (a : Fin F.paramDim → ℂ) (i : Fin n)

/-- The Taylor coefficients of the coordinate at a mark in the disc of the mark, up to the order
`N + 1`. -/
def frameTaylor (j : ℕ) : ℂ :=
  if j ≤ N + 1 then iteratedDeriv j (fun ζ => frameCoordinate F hN z a i
    (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i) /
      j.factorial else 0

/-- The polynomial `k` of degree `N` such that, up to the order `N + 1`, the coordinate at a mark is
`ζ * k ζ` with the coordinate `ζ` of the disc round the mark. -/
def frameFactor (ζ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), frameTaylor F hN N z a i (j + 1) * ζ ^ j

/-- The polynomial is holomorphic. -/
theorem differentiable_frameFactor : Differentiable ℂ (frameFactor F hN N z a i) := by
  unfold frameFactor
  fun_prop

/-- The Taylor polynomial in terms of the factor. -/
theorem taylorCoord_frameTaylor (ζ : ℂ) :
    taylorCoord (N + 1) (frameTaylor F hN N z a i) ((F.familyParam a).2.2 i)
      ((F.familyParam a).2.2 i + ζ) = ζ * frameFactor F hN N z a i ζ := by
  simp [taylorCoord, frameFactor]

/-- A function near a mark less its polar part, in the coordinate `ζ` of the disc round the mark. -/
def regularPart (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : (F.curveFamily hN a).carrier → ℂ) (ζ : ℂ) :
    ℂ :=
  f (familyPatch F hN i a ζ) -
    (polarPolynomial (μ i) (x i).2).eval ((x i).1 / (ζ * frameFactor F hN N z a i ζ))

/-- The branch divisor of a function for a vector that is given in the frames. -/
theorem polarBranch_frame (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ))
    (f : (F.curveFamily hN a).carrier → ℂ) :
    polarBranch (F.curveFamily hN a) (fun i => ((markFrame F hN i a).symm (x i).1, (x i).2)) f =
      polarBranch (F.curveFamily hN a) x f :=
  branchDivisor_congr _ (fun _ => LinearEquiv.map_eq_zero_iff _) f

variable {F hN N z a i} (hz : IsMarkCoordinates (N + 1) z)
include hz

/-- The first Taylor coefficient is `1`. -/
theorem frameTaylor_one : frameTaylor F hN N z a i 1 = 1 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hp := mdifferentiableAt_familyPatch (F := F) (hN := hN) (i := i) (a := a) h0
  have h1 := (hz.mdifferentiableAt (F.curveFamily hN a) i).self_of_nhds
  rw [← familyPatch_zero] at h1
  have h2 : deriv (fun ζ => frameCoordinate F hN z a i (familyPatch F hN i a ζ)) 0 = 1 := by
    have h3 : deriv (z (F.curveFamily hN a) i ∘ familyPatch F hN i a) 0 =
        (markFrame F hN i a).symm 1 := by
      have h4 := curveDeriv_comp_at h1 hp 1
      rw [familyPatch_zero, ← mul_one (curveDeriv (familyPatch F hN i a) 0 1), ← smul_eq_mul,
        map_smul, hz.curveDeriv_mark, smul_eq_mul, mul_one] at h4
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact h4
    have h5 : (fun ζ => frameCoordinate F hN z a i (familyPatch F hN i a ζ)) = fun ζ =>
        markFrame F hN i a 1 * (z (F.curveFamily hN a) i ∘ familyPatch F hN i a) ζ :=
      funext fun ζ => markFrame_eq_mul F hN a i _
    rw [h5, deriv_const_mul_field, h3, ← markFrame_eq_mul, LinearEquiv.apply_symm_apply]
  rw [frameTaylor, if_pos (by omega), iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [← h2]
  have h6 := deriv_comp_const_add (fun ζ => frameCoordinate F hN z a i
    (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i) 0
  rw [add_zero] at h6
  exact h6.symm

/-- The polynomial has the value `1` at the mark. -/
theorem frameFactor_zero : frameFactor F hN N z a i 0 = 1 := by
  simp [frameFactor, Finset.sum_range_succ', frameTaylor_one hz]

/-- The Taylor coefficients are continuous. -/
theorem continuousOn_frameTaylor (i : Fin n) (j : ℕ) :
    ContinuousOn (fun a => frameTaylor F hN N z a i j) {a | ‖F.paramEquiv a‖ < 1 / 8} := by
  unfold frameTaylor
  split_ifs with hj
  · exact (hz.continuousOn_frameCoordinate i hj).div_const _
  · exact continuousOn_const

/-- A function with polar parts in the coordinates at the marks has those in their Taylor
polynomials. -/
theorem IsPolarFunction.frameTaylor (hμN : ∀ i, μ i ≤ N) {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {f : (F.curveFamily hN a).carrier → ℂ}
    (hf : IsPolarFunction (F.curveFamily hN a) (polarParts x (frameCoordinate F hN z a)) f) :
    IsPolarFunction (F.curveFamily hN a) (fun i P => polarPart (polarPolynomial (μ i) (x i).2)
      (x i).1 (GromovWitten.taylorCoord (N + 1) (GromovWitten.frameTaylor F hN N z a i)
        ((F.familyParam a).2.2 i)) (markCoord F (F.familyParam a) (F.norm_familyParam_lt a) i P))
          f := by
  have h := IsPolarFunction.taylorCoord (hw := F.norm_familyParam_lt a) hf
    (hz.mdifferentiableAt_frameCoordinate a) (hz.frameCoordinate_mark a)
    (fun i => deriv_comp_discPoint_ne_zero _
      (hz.mdifferentiableAt_frameCoordinate a i).self_of_nhds
        (hz.curveDeriv_frameCoordinate_ne_zero a i)) (m := N)
    fun i => (natDegree_polarPolynomial _).trans_le (hμN i)
  have htaylor : ∀ (b : ℕ → ℂ) (x : ℂ), GromovWitten.taylorCoord (N + 1)
      (fun j => if j ≤ N + 1 then b j else 0) x = GromovWitten.taylorCoord (N + 1) b x :=
    fun b x => by
    funext ζ
    unfold GromovWitten.taylorCoord
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    exact congrArg (· * _) (if_pos (by simpa using hj))
  unfold GromovWitten.frameTaylor
  simp only [htaylor]
  exact h

end Frames

variable {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r} {N : ℕ}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {α : Type*} {l : Filter α}
  {p : α → Fin F.paramDim → ℂ} {p₀ : Fin F.paramDim → ℂ}
  {x : α → ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  (hμN : ∀ i, μ i ≤ N) (hz : IsMarkCoordinates (N + 1) z) (hp₀ : ‖F.paramEquiv p₀‖ < 1 / 8)
  (hp : Tendsto p l (𝓝 p₀)) (hx : Tendsto x l (𝓝 x₀))
include hμN hz hp₀ hp hx

variable (hN) in
/-- The polar parts converge. -/
theorem exists_polarPartsTendsto_frame :
    ∃ ρ, PolarPartsTendsto l (fun a => F.familyParam (p a)) (F.familyParam p₀)
      (fun a i => polarPart (polarPolynomial (μ i) (x a i).2) (x a i).1 (taylorCoord (N + 1)
        (frameTaylor F hN N z (p a) i) ((F.familyParam (p a)).2.2 i)))
      (fun i => polarPart (polarPolynomial (μ i) (x₀ i).2) (x₀ i).1 (taylorCoord (N + 1)
        (frameTaylor F hN N z p₀ i) ((F.familyParam p₀).2.2 i))) ρ := by
  have hp' : ∀ᶠ a in l, ‖F.paramEquiv (p a)‖ < 1 / 8 :=
    ((F.paramEquiv.continuous.tendsto p₀).comp hp).norm.eventually_lt_const hp₀
  have hx' : ∀ i, Tendsto (fun a => x a i) l (𝓝 (x₀ i)) := tendsto_pi_nhds.1 hx
  refine exists_polarPartsTendsto ?_ N.succ_pos
    (fun a i => (natDegree_polarPolynomial _).trans_le (hμN i))
    (fun i => (natDegree_polarPolynomial _).trans_le (hμN i)) (fun i j => ?_)
    (fun i => (continuous_fst.tendsto _).comp (hx' i)) (fun i j => ?_)
    fun i => (frameTaylor_one hz).trans_ne one_ne_zero
  · rw [F.familyParam_eq hp₀]
    exact ((F.paramEquiv.continuous.tendsto p₀).comp hp).congr' (hp'.mono fun a ha =>
      (F.familyParam_eq ha).symm)
  · simp only [coeff_polarPolynomial]
    split_ifs with h1 h2
    · exact tendsto_const_nhds
    · exact tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp (hx' i)) _
    · exact tendsto_const_nhds
  · exact (continuousOn_frameTaylor hz i j p₀ hp₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hp, hp'⟩)

omit hμN hx in
variable (hN) in
/-- The factors of the coordinates converge. -/
theorem tendstoLocallyUniformlyOn_frameFactor (i : Fin n) {U : Set ℂ} (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun a => frameFactor F hN N z (p a) i) (frameFactor F hN N z p₀ i) l
      U := by
  have hp' : ∀ᶠ a in l, ‖F.paramEquiv (p a)‖ < 1 / 8 :=
    ((F.paramEquiv.continuous.tendsto p₀).comp hp).norm.eventually_lt_const hp₀
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K _ hK =>
    tendstoUniformlyOn_of_continuousAt
      (G := fun (q : ℕ → ℂ) ζ => ∑ j ∈ Finset.range (N + 1), q (j + 1) * ζ ^ j)
      (tendsto_pi_nhds.2 fun j => (continuousOn_frameTaylor hz i j p₀ hp₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp, hp'⟩)) hK fun ζ _ => by fun_prop

variable (hμ : ∀ i, 0 < μ i) {Φ : ∀ a, (F.curveFamily hN (p a)).carrier → ℂ}
  (hΦ : ∀ᶠ a in l, IsPolarFunction (F.curveFamily hN (p a))
    (polarParts (x a) (frameCoordinate F hN z (p a))) (Φ a))
  {Φ₀ : (F.curveFamily hN p₀).carrier → ℂ} (hΦ₀ : IsPolarFunction (F.curveFamily hN p₀)
    (polarParts x₀ (frameCoordinate F hN z p₀)) Φ₀)
include hμ hΦ hΦ₀

/-- The power sums of the branch divisor converge when the values at one point do. -/
theorem tendsto_powerSum_polarBranch {y : F.core}
    (hy : ∀ i, markCore F (F.familyParam p₀) (F.norm_familyParam_lt p₀) i ≠ y)
    (hlim : Tendsto (fun a => Φ a (F.ofCore (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) y))
      l (𝓝 (Φ₀ (F.ofCore (F.familyParam p₀) (F.norm_familyParam_lt p₀) y)))) (m : ℕ) :
    Tendsto (fun a => powerSum m (polarBranch (F.curveFamily hN (p a)) (x a) (Φ a))) l
      (𝓝 (powerSum m (polarBranch (F.curveFamily hN p₀) x₀ Φ₀))) := by
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto_frame hN hμN hz hp₀ hp hx
  have hx' : ∀ i, Tendsto (fun a => x a i) l (𝓝 (x₀ i)) := tendsto_pi_nhds.1 hx
  refine h.tendsto_powerSum_branchDivisor hμ (Eventually.of_forall fun a i =>
    ⟨monic_polarPolynomial _, natDegree_polarPolynomial _, eval_zero_polarPolynomial (hμ i) _⟩)
    (fun i => ⟨monic_polarPolynomial _, natDegree_polarPolynomial _,
      eval_zero_polarPolynomial (hμ i) _⟩) (fun i j => ?_)
    (fun i => (continuous_fst.tendsto _).comp (hx' i)) one_pos
    (Eventually.of_forall fun a i => taylorCoord_frameTaylor F hN N z (p a) i)
    (taylorCoord_frameTaylor F hN N z p₀)
    (Eventually.of_forall fun a i => (differentiable_frameFactor F hN N z (p a) i).differentiableOn)
    (fun i => ⟨(differentiable_frameFactor F hN N z p₀ i).differentiableOn,
      (frameFactor_zero hz).trans_ne one_ne_zero⟩)
    (fun i => tendstoLocallyUniformlyOn_frameFactor hN hz hp₀ hp i isOpen_ball)
    (hΦ.mono fun a ha => ha.frameTaylor hz hμN) (hΦ₀.frameTaylor hz hμN) hy hlim m
  simp only [coeff_polarPolynomial]
  split_ifs with h1 h2
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp (hx' i)) _
  · exact tendsto_const_nhds

variable (hg : 2 < 2 * g + n)
  (hsum : Tendsto (fun a => (polarBranch (F.curveFamily hN (p a)) (x a) (Φ a)).sum) l
    (𝓝 (polarBranch (F.curveFamily hN p₀) x₀ Φ₀).sum))
include hg hsum

/-- The values at one point converge. -/
theorem exists_tendsto_apply_ofCore :
    ∃ y : F.core, (∀ i, markCore F (F.familyParam p₀) (F.norm_familyParam_lt p₀) i ≠ y) ∧
      Tendsto (fun a => Φ a (F.ofCore (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) y)) l
        (𝓝 (Φ₀ (F.ofCore (F.familyParam p₀) (F.norm_familyParam_lt p₀) y))) := by
  set y := F.collarPoint (.inl ⟨0, F.crit_pos⟩)
  have hy : ∀ i, markCore F (F.familyParam p₀) (F.norm_familyParam_lt p₀) i ≠ y := fun i h =>
    symm_notMem_cut ((Param.norm_mark_lt (F.norm_familyParam_lt p₀) i).le.trans (by norm_num)) _
      ⟨3 / 2, by rw [mem_closedBall_zero_iff]; norm_num, (congrArg Subtype.val h).symm⟩
  refine ⟨y, hy, ?_⟩
  set v : α → ℂ := fun a => Φ a (F.ofCore (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) y)
  set v₀ := Φ₀ (F.ofCore (F.familyParam p₀) (F.norm_familyParam_lt p₀) y)
  -- the functions that vanish at the point
  have key := tendsto_powerSum_polarBranch hμN hz hp₀ hp hx hμ
    (Φ := fun a P => Φ a P + -v a) (hΦ.mono fun a ha => ha.add_const _)
    (Φ₀ := fun P => Φ₀ P + -v₀) (hΦ₀.add_const _) hy
    (by simpa only [v, v₀, add_neg_cancel] using tendsto_const_nhds)
  have h0 := key 0
  have h1 := hsum.sub (key 1)
  simp only [powerSum_zero, powerSum_one, polarBranch_add, Multiset.card_map,
    Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul, mul_neg, sub_add_cancel_left, neg_neg] at h0 h1
  have hcard : (Multiset.card (polarBranch (F.curveFamily hN p₀) x₀ Φ₀) : ℂ) ≠ 0 := by
    have h2 := (hΦ₀.hasMarkPoles_polarParts hμ fun i => ?_).card_branchDivisor
      (Q := fun i => polarPolynomial (μ i) (x₀ i).2) fun i _ => natDegree_polarPolynomial _
    · have h3 : Multiset.card (polarBranch (F.curveFamily hN p₀) x₀ Φ₀) ≠ 0 := by
        rw [polarBranch]
        omega
      exact_mod_cast h3
    · refine Eq.trans ?_ ((order_const_mul ((LinearEquiv.map_ne_zero_iff (markFrame F hN i p₀)).2
        one_ne_zero) _ _).trans (hz.order_mark (F.curveFamily hN p₀) i))
      exact congrArg (RiemannSurface.order · _) (funext fun _ => markFrame_eq_mul F hN p₀ i _)
  have h2 := h1.div h0 hcard
  rw [mul_div_cancel_left₀ _ hcard] at h2
  refine h2.congr' ?_
  filter_upwards [h0.eventually_ne hcard] with a ha
  exact mul_div_cancel_left₀ _ ha

/-- **The functions converge** on the compact sets without marks and nodes. -/
theorem tendstoUniformlyOn_polarFunction {K : Set F.core} (hK : IsCompact K)
    (hK₀ : ∀ i, markCore F (F.familyParam p₀) (F.norm_familyParam_lt p₀) i ∉ K) :
    TendstoUniformlyOn
      (fun a y => Φ a (F.ofCore (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) y))
      (fun y => Φ₀ (F.ofCore (F.familyParam p₀) (F.norm_familyParam_lt p₀) y)) l K := by
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto_frame hN hμN hz hp₀ hp hx
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_apply_ofCore hμN hz hp₀ hp hx hμ hΦ hΦ₀ hg hsum
  exact h.tendstoUniformlyOn_core (hΦ.mono fun a ha => ha.frameTaylor hz hμN)
    (hΦ₀.frameTaylor hz hμN) hy hlim hK hK₀

/-- **The functions converge at the marks**: on a disc round a mark their regular parts are
holomorphic and converge uniformly, and so do the factors of the coordinate, which are near `1`. -/
theorem exists_tendstoUniformlyOn_regularPart :
    ∃ ρ > 0, ∀ i,
      ((∀ᶠ a in l, DifferentiableOn ℂ (regularPart F hN N z (p a) i (x a) (Φ a)) (ball 0 ρ)) ∧
        DifferentiableOn ℂ (regularPart F hN N z p₀ i x₀ Φ₀) (ball 0 ρ) ∧
        TendstoUniformlyOn (fun a => regularPart F hN N z (p a) i (x a) (Φ a))
          (regularPart F hN N z p₀ i x₀ Φ₀) l (ball 0 ρ)) ∧
      (∀ᶠ a in l, ∀ ζ ∈ ball 0 ρ, ‖frameFactor F hN N z (p a) i ζ - 1‖ < 1 / 2) ∧
        (∀ ζ ∈ ball 0 ρ, ‖frameFactor F hN N z p₀ i ζ - 1‖ < 1 / 2) ∧
        TendstoUniformlyOn (fun a => frameFactor F hN N z (p a) i) (frameFactor F hN N z p₀ i) l
          (ball 0 ρ) := by
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto_frame hN hμN hz hp₀ hp hx
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_apply_ofCore hμN hz hp₀ hp hx hμ hΦ hΦ₀ hg hsum
  have hreg := h.tendstoLocallyUniformlyOn_regular (hΦ.mono fun a ha => ha.frameTaylor hz hμN)
    (hΦ₀.frameTaylor hz hμN) hy hlim
  simp only [polarPart, taylorCoord_frameTaylor] at hreg
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i =>
    (((differentiable_frameFactor F hN N z p₀ i).continuous.tendsto' 0 1
      (frameFactor_zero hz)).eventually (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))))
  have hsub : ball (0 : ℂ) (min r (ρ / 4)) ⊆ closedBall 0 (ρ / 4) :=
    (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have hsub' : closedBall (0 : ℂ) (ρ / 4) ⊆ ball 0 (ρ / 2) :=
    closedBall_subset_ball (by linarith [h.pos])
  refine ⟨min r (ρ / 4), lt_min hr (by linarith [h.pos]), fun i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hreg i
  have hk : TendstoUniformlyOn (fun a => frameFactor F hN N z (p a) i) (frameFactor F hN N z p₀ i) l
      (ball 0 (min r (ρ / 4))) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1
      (tendstoLocallyUniformlyOn_frameFactor hN hz hp₀ hp i isOpen_univ) _ (subset_univ _)
        (isCompact_closedBall 0 (ρ / 4))).mono hsub
  have hk₀ : ∀ ζ ∈ ball (0 : ℂ) (min r (ρ / 4)), ‖frameFactor F hN N z p₀ i ζ - 1‖ < 1 / 4 :=
    fun ζ hζ => mem_ball_iff_norm.1 (hr' ζ (ball_subset_ball (min_le_left _ _) hζ) i)
  refine ⟨⟨h1.mono fun a ha => ha.mono (hsub.trans hsub'), h2.mono (hsub.trans hsub'),
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h3 _ hsub'
      (isCompact_closedBall 0 (ρ / 4))).mono hsub⟩, ?_, fun ζ hζ => (hk₀ ζ hζ).trans (by norm_num),
    hk⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hk (1 / 4) (by norm_num)] with a ha ζ hζ
  have h4 := ha ζ hζ
  rw [dist_comm, dist_eq_norm] at h4
  linarith [norm_sub_le_norm_sub_add_norm_sub (frameFactor F hN N z (p a) i ζ)
    (frameFactor F hN N z p₀ i ζ) 1, hk₀ ζ hζ]

end GromovWitten
