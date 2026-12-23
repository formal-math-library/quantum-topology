/-
Limits of the roots of polar functions near the marks.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarFunctionLimit
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoin
import Canon.Lemmas.GromovWitten.VirtualClass.RootLimit

/-!
# Roots near the marks

Let functions on converging stable curves have converging polar parts at the marks.  At a mark where
the limit has a pole the functions are powers of coordinates in which the curves converge.  So the
roots of the polar maps given by the functions, with converging derivatives, converge there.

## Main results

* `GromovWitten.IsPolarJoin.toFun_familyPatch`: a polar map near a pole at a mark.
* `GromovWitten.exists_tendsto_root_mark`: the roots converge.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section Polynomial

variable {m : ℕ}

/-- With the polynomial `Q` of a polar part, `Q (1 / q) + r` is this number divided by `q ^ m`. -/
def poleFactor (m : ℕ) (c : Fin (m - 1) → ℂ) (q r : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (polarPolynomial m c).coeff j * q ^ (m - j) + r * q ^ m

/-- The value of the polynomial near its pole. -/
theorem eval_inv_add_eq (c : Fin (m - 1) → ℂ) {q : ℂ} (hq : q ≠ 0) (r : ℂ) :
    (polarPolynomial m c).eval q⁻¹ + r = poleFactor m c q r / q ^ m := by
  rw [poleFactor, add_div, mul_div_cancel_right₀ _ (pow_ne_zero m hq), Finset.sum_div,
    Polynomial.eval_eq_sum_range, natDegree_polarPolynomial]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := pow_sub_mul_pow q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [mul_div_assoc, inv_pow, ← h1, div_mul_eq_div_div, div_self (pow_ne_zero _ hq), one_div]

/-- At the pole the number is `1`. -/
theorem poleFactor_zero (hm : 0 < m) (c : Fin (m - 1) → ℂ) (r : ℂ) : poleFactor m c 0 r = 1 := by
  rw [poleFactor, zero_pow hm.ne', mul_zero, add_zero, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hj)), mul_zero]]
  rw [zero_add, Nat.sub_self, pow_zero, mul_one, coeff_polarPolynomial, if_pos rfl]

/-- The number is continuous in the coefficients, the coordinate and the summand. -/
theorem tendsto_poleFactor {β : Type*} {L : Filter β} {c : β → Fin (m - 1) → ℂ}
    {c₀ : Fin (m - 1) → ℂ} {q r : β → ℂ} {q₀ r₀ : ℂ} (hc : Tendsto c L (𝓝 c₀))
    (hq : Tendsto q L (𝓝 q₀)) (hr : Tendsto r L (𝓝 r₀)) :
    Tendsto (fun b => poleFactor m (c b) (q b) (r b)) L (𝓝 (poleFactor m c₀ q₀ r₀)) := by
  refine (tendsto_finsetSum _ fun j _ => Tendsto.mul ?_ (hq.pow _)).add (hr.mul (hq.pow m))
  simp only [coeff_polarPolynomial]
  split_ifs with h1 h2
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.1 hc _
  · exact tendsto_const_nhds

end Polynomial

variable {g n : ℕ} {μ : Fin n → ℕ} {α : Type*} {l : Filter α} {C : StableNodalCurve g n}
  {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r} {N : ℕ}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

section Join

variable {a : Fin F.paramDim → ℂ} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  {f : (F.curveFamily hN a).carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ}
  {i : (F.curveFamily hN a).carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
  {k : Fin n} {v : ℂ}

variable (F hN N z a x k) in
/-- The coordinate `q` in which the polar part at the mark `k` is the value of the polynomial at
`1 / q`, at the point `v` of the disc round the mark. -/
def poleCoordinate (v : ℂ) : ℂ :=
  v * frameFactor F hN N z a k v / (x k).1

variable (F hN N z a x k f) in
/-- The function times the power of the coordinate. -/
def poleValue (v : ℂ) : ℂ :=
  poleFactor (μ k) (x k).2 (poleCoordinate F hN N z a x k v) (regularPart F hN N z a k x f v)

/-- The function near a mark. -/
theorem apply_familyPatch_eq (hk : (x k).1 ≠ 0) (hv : v ≠ 0)
    (hκ : frameFactor F hN N z a k v ≠ 0) : f (familyPatch F hN k a v) =
      poleValue F hN N z a x f k v / poleCoordinate F hN N z a x k v ^ μ k := by
  have hq : poleCoordinate F hN N z a x k v ≠ 0 := div_ne_zero (mul_ne_zero hv hκ) hk
  rw [poleValue, ← eval_inv_add_eq _ hq, regularPart, poleCoordinate, inv_div, add_sub_cancel]

variable (h : IsPolarJoin (F.curveFamily hN a)
  (fun i => ((markFrame F hN i a).symm (x i).1, (x i).2)) f P t i j) (hk : (x k).1 ≠ 0)
include h hk

/-- The polar map near a pole at a mark. -/
theorem IsPolarJoin.toFun_familyPatch (hμ : 0 < μ k) (hv : ‖v‖ < 1)
    (hκ : frameFactor F hN N z a k v ≠ 0) (hP : poleValue F hN N z a x f k v ≠ 0) :
    P.toFun (i (familyPatch F hN k a v)) = sphereInv ((poleCoordinate F hN N z a x k v ^ μ k /
      poleValue F hN N z a x f k v : ℂ) : OnePoint ℂ) := by
  have hk' : (markFrame F hN k a).symm (x k).1 ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hk
  obtain rfl | hv0 := eq_or_ne v 0
  · rw [familyPatch_zero, ← h.mark_curve k hk', (P.toFun_eq_infty_iff _).2 (mem_range_self k),
      poleCoordinate, zero_mul, zero_div, zero_pow hμ.ne', zero_div, sphereInv_zero]
  · have hq : poleCoordinate F hN N z a x k v ≠ 0 := div_ne_zero (mul_ne_zero hv0 hκ) hk
    rw [h.apply_curve _ fun k' _ hk' => familyPatch_notMem_special hv hv0 (.inr ⟨k', hk'⟩),
      apply_familyPatch_eq (f := f) hk hv0 hκ,
      sphereInv_coe_of_ne (div_ne_zero (pow_ne_zero _ hq) hP), inv_div]

/-- The derivative at a pole of a map into the disc round the mark. -/
theorem IsPolarJoin.curveDeriv_familyPatch {ζ : ℂ → ℂ} (hζ : DifferentiableAt ℂ ζ 0)
    (hζ0 : ζ 0 = 0) : curveDeriv (fun u => i (familyPatch F hN k a (ζ u))) 0 1 =
      deriv ζ 0 / (x k).1 * t k := by
  have hk' : (markFrame F hN k a).symm (x k).1 ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hk
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hp := mdifferentiableAt_familyPatch (F := F) (hN := hN) (i := k) (a := a) h0
  rw [← hζ0] at hp
  have h1 : curveDeriv (fun u => i (familyPatch F hN k a (ζ u))) 0 1 = curveDeriv i
      (familyPatch F hN k a (ζ 0)) (curveDeriv (familyPatch F hN k a) (ζ 0) (deriv ζ 0)) := by
    refine (curveDeriv_comp_at (f := familyPatch F hN k a ∘ ζ) (h.curve.1 _)
      (hp.comp 0 hζ.mdifferentiableAt) 1).trans ?_
    rw [comp_apply, curveDeriv_comp_at hp hζ.mdifferentiableAt, curveDeriv, curveDeriv, curveDeriv,
      mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv]
  have h2 : curveDeriv (familyPatch F hN k a) 0 (deriv ζ 0) =
      deriv ζ 0 / (x k).1 * (markFrame F hN k a).symm (x k).1 := by
    change (markFrame F hN k a).symm (deriv ζ 0) = _
    rw [← smul_eq_mul, ← _root_.map_smul, smul_eq_mul, div_mul_cancel₀ _ hk]
  rw [h1, hζ0, h2, familyPatch_zero, ← smul_eq_mul, _root_.map_smul, smul_eq_mul,
    h.vector_curve k hk']

/-- The root at a pole at a mark, read in the disc round the mark. -/
theorem IsPolarJoin.exists_markRoot {R : ℝ} (hR : 0 < R) (hμ : 0 < μ k)
    {D : Fin n → ℂ → P.curve.carrier} (hD : P.IsRoots R D) (ht : curveDeriv (D k) 0 1 = t k) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ s > 0, ball 0 s ⊆ rootDisc (μ k) R ∧ ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ (ball 0 s) ∧
      ζ 0 = 0 ∧ deriv ζ 0 = (x k).1 ∧
        ∀ u ∈ ball 0 s, ‖ζ u‖ < ρ ∧ i (familyPatch F hN k a (ζ u)) = D k u := by
  have hk' : (markFrame F hN k a).symm (x k).1 ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hk
  obtain ⟨hc, hi, ho⟩ := disc_spec (p := familyPatch F hN k a) (isOpenEmbedding_familyPatch le_rfl)
  have h0 : (0 : ℂ) ∈ rootDisc (μ k) R := by rwa [mem_rootDisc, norm_zero, zero_pow hμ.ne']
  have hD0 : D k 0 = i (familyPatch F hN k a 0) := by
    rw [hD.apply_zero, familyPatch_zero, h.mark_curve k hk']
  have hDd : ∀ u ∈ rootDisc (μ k) R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D k) u := fun u hu =>
    (hD.isLocalDiffeomorphAt k u hu).contMDiffAt.mdifferentiableAt (by simp)
  have hU : i '' (familyPatch F hN k a '' ball 0 ρ) ∈ 𝓝 (D k 0) :=
    (h.curve.2.isOpenMap _ (ho _ (ball_subset_ball hρ1) isOpen_ball)).mem_nhds
      ⟨_, ⟨0, mem_ball_self hρ, rfl⟩, hD0.symm⟩
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ((isOpen_rootDisc _ _).mem_nhds h0)
    ((hDd 0 h0).continuousAt.preimage_mem_nhds hU))
  have hv : ∀ u ∈ ball (0 : ℂ) s, ∃ v, ‖v‖ < ρ ∧ i (familyPatch F hN k a v) = D k u :=
    fun u hu => by
      obtain ⟨_, ⟨v, hv, rfl⟩, hvu⟩ := (hsub hu).2
      exact ⟨v, mem_ball_zero_iff.1 hv, hvu⟩
  choose! ζ hζ using hv
  have h0s : (0 : ℂ) ∈ ball 0 s := mem_ball_self hs
  have : Nonempty (F.curveFamily hN a).carrier := ⟨familyPatch F hN k a 0⟩
  have hζd : DifferentiableOn ℂ ζ (ball 0 s) := by
    refine DifferentiableOn.congr (f := fun u => familyCoord F hN k a (invFun i (D k u)))
      (fun u hu => ?_) fun u hu => ?_
    · have h1 : invFun i (D k u) = familyPatch F hN k a (ζ u) := by
        rw [← (hζ u hu).2]
        exact leftInverse_invFun h.curve.2.injective _
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (familyCoord F hN k a) (invFun i (D k u)) :=
        h1 ▸ mdifferentiableAt_familyCoord ((hζ u hu).1.trans_le hρ1)
      exact (mdifferentiableAt_iff_differentiableAt.1 <| h2.comp u <|
        ((mdifferentiableOn_invFun h.curve.1 h.curve.2).mdifferentiableAt
          (h.curve.2.isOpen_range.mem_nhds ⟨_, (hζ u hu).2⟩)).comp u
            (hDd u (hsub hu).1)).differentiableWithinAt
    · rw [← (hζ u hu).2, leftInverse_invFun h.curve.2.injective,
        familyCoord_familyPatch ((hζ u hu).1.trans_le hρ1)]
  have hζ0 : ζ 0 = 0 := hi (mem_ball_zero_iff.2 ((hζ 0 h0s).1.trans_le hρ1))
    (mem_ball_self one_pos) (h.curve.2.injective ((hζ 0 h0s).2.trans hD0))
  refine ⟨s, hs, fun u hu => (hsub hu).1, ζ, hζd, hζ0, ?_, hζ⟩
  have h1 := h.curveDeriv_familyPatch hk (hζd.differentiableAt (isOpen_ball.mem_nhds h0s)) hζ0
  have h2 : (fun u => i (familyPatch F hN k a (ζ u))) =ᶠ[𝓝 0] D k := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with u hu using (hζ u hu).2
  have h3 : t k ≠ 0 := fun h3 => one_ne_zero (α := ℂ)
    (((hD.isLocalDiffeomorphAt k 0 h0).mfderivToContinuousLinearEquiv (by simp)).injective
      ((ht.trans h3).trans (map_zero _).symm))
  rw [curveDeriv, h2.mfderiv_eq] at h1
  exact (div_eq_one_iff_eq hk).1 (mul_right_cancel₀ h3 ((h1.symm.trans ht).trans (one_mul _).symm))

end Join

variable {p : α → Fin F.paramDim → ℂ}
  {x : α → ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i) (hμN : ∀ i, μ i ≤ N) (hz : IsMarkCoordinates (N + 1) z)
  (hp : Tendsto p l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀))
  {Φ : ∀ a, (F.curveFamily hN (p a)).carrier → ℂ}
  (hΦ : ∀ a, IsPolarFunction (F.curveFamily hN (p a))
    (polarParts (x a) (frameCoordinate F hN z (p a))) (Φ a))
  {Φ₀ : (F.curveFamily hN 0).carrier → ℂ} (hΦ₀ : IsPolarFunction (F.curveFamily hN 0)
    (polarParts x₀ (frameCoordinate F hN z 0)) Φ₀)
  (hsum : Tendsto (fun a => (polarBranch (F.curveFamily hN (p a)) (x a) (Φ a)).sum) l
    (𝓝 (polarBranch (F.curveFamily hN 0) x₀ Φ₀).sum))
  {P₀ : PolarMap μ} {t₀ : Fin n → ℂ} {i₀ : (F.curveFamily hN 0).carrier → P₀.curve.carrier}
  {j₀ : Fin n → OnePoint ℂ → P₀.curve.carrier}
  (h₀ : IsPolarJoin (F.curveFamily hN 0) (fun i => ((markFrame F hN i 0).symm (x₀ i).1, (x₀ i).2))
    Φ₀ P₀ t₀ i₀ j₀)
  {P : α → PolarMap μ} {t : α → Fin n → ℂ}
  {i : ∀ a, (F.curveFamily hN (p a)).carrier → (P a).curve.carrier}
  {j : ∀ a, Fin n → OnePoint ℂ → (P a).curve.carrier}
  (h : ∀ a, IsPolarJoin (F.curveFamily hN (p a))
    (fun i => ((markFrame F hN i (p a)).symm (x a i).1, (x a i).2)) (Φ a) (P a) (t a) (i a) (j a))
  {R : ℝ} (hR : 0 < R) {D₀ : Fin n → ℂ → P₀.curve.carrier} (hD₀ : P₀.IsRoots R D₀)
  (ht₀ : ∀ k, curveDeriv (D₀ k) 0 1 = t₀ k) {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
  (hD : ∀ a, (P a).IsRoots R (D a)) (ht : ∀ a k, curveDeriv (D a k) 0 1 = t a k) {k : Fin n}
include hg hμ hμN hz hp hx hΦ hΦ₀ hsum h₀ h hR hD₀ ht₀ hD ht

/-- **The roots near the marks.**  At a mark `k` where the limit has a pole, the point with the
parameter `u` of the root of the limit is, in the disc round the mark, the point with a parameter
near `u` of the roots of the converging polar maps. -/
theorem exists_tendsto_root_mark (hk : (x₀ k).1 ≠ 0) :
    ∃ s > 0, ∃ (ζ : ℂ → ℂ) (g : α → ℂ → ℂ), TendstoUniformlyOn g id l (ball 0 s) ∧
      (∀ u ∈ ball (0 : ℂ) s, ‖ζ u‖ < 1 / 8 ∧ i₀ (familyPatch F hN k 0 (ζ u)) = D₀ k u) ∧
      ∀ᶠ a in l, ∀ u ∈ ball (0 : ℂ) s,
        i a (familyPatch F hN k (p a) (ζ u)) = D a k (g a u) := by
  obtain ⟨ρ, hρ, hreg⟩ := exists_tendstoUniformlyOn_regularPart hμN hz (by simp) hp hx hμ
    (.of_forall hΦ) hΦ₀ hg hsum
  obtain ⟨⟨-, hr₀, hr⟩, hκ, hκ₀, hκl⟩ := hreg k
  obtain ⟨s₁, hs₁, hsR, ζ, hζd, hζ0, hζ', hζ⟩ := h₀.exists_markRoot hk hR (hμ k) hD₀ (ht₀ k)
    (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 8)) ((min_le_right _ _).trans (by norm_num))
  have hζρ : ∀ u ∈ ball (0 : ℂ) s₁, ζ u ∈ ball (0 : ℂ) ρ := fun u hu =>
    mem_ball_zero_iff.2 ((hζ u hu).1.trans_le (min_le_left _ _))
  have hxk : Tendsto (fun a => x a k) l (𝓝 (x₀ k)) := tendsto_pi_nhds.1 hx k
  have hxk1 := (continuous_fst.tendsto _).comp hxk
  have hxk2 := (continuous_snd.tendsto _).comp hxk
  -- the functions converge in both variables
  have hζl : ∀ u ∈ ball (0 : ℂ) s₁, Tendsto (fun b : α × ℂ => ζ b.2) (l ×ˢ 𝓝 u)
      (𝓝[ball 0 ρ] ζ u) := fun u hu => by
    have hu' := isOpen_ball.mem_nhds hu
    exact tendsto_nhdsWithin_iff.2 ⟨(hζd.differentiableAt hu').continuousAt.tendsto.comp
      tendsto_snd, tendsto_snd.eventually (Filter.mem_of_superset hu' hζρ)⟩
  have hpair : ∀ {f : α → ℂ → ℂ} {f₀ : ℂ → ℂ}, TendstoUniformlyOn f f₀ l (ball 0 ρ) →
      ContinuousOn f₀ (ball 0 ρ) → ∀ u ∈ ball (0 : ℂ) s₁,
        Tendsto (fun b : α × ℂ => f b.1 (ζ b.2)) (l ×ˢ 𝓝 u) (𝓝 (f₀ (ζ u))) := fun hf hf₀ u hu =>
    TendstoUniformlyOn.tendsto_comp (F := fun b : α × ℂ => _)
      (fun V hV => tendsto_fst.eventually (hf V hV)) (hf₀ _ (hζρ u hu)) (hζl u hu)
  have hq : ∀ u ∈ ball (0 : ℂ) s₁, Tendsto (fun b : α × ℂ =>
      poleCoordinate F hN N z (p b.1) (x b.1) k (ζ b.2)) (l ×ˢ 𝓝 u)
        (𝓝 (poleCoordinate F hN N z 0 x₀ k (ζ u))) := fun u hu =>
    (((hζl u hu).mono_right nhdsWithin_le_nhds).mul (hpair hκl
      (differentiable_frameFactor F hN N z 0 k).continuous.continuousOn u hu)).div
        (hxk1.comp tendsto_fst) hk
  have hV : ∀ u ∈ ball (0 : ℂ) s₁, Tendsto (fun b : α × ℂ =>
      poleValue F hN N z (p b.1) (x b.1) (Φ b.1) k (ζ b.2)) (l ×ˢ 𝓝 u)
        (𝓝 (poleValue F hN N z 0 x₀ Φ₀ k (ζ u))) := fun u hu =>
    tendsto_poleFactor (hxk2.comp tendsto_fst) (hq u hu) (hpair hr hr₀.continuousOn u hu)
  have hlim : ∀ u ∈ ball (0 : ℂ) s₁, poleValue F hN N z 0 x₀ Φ₀ k (ζ u) ≠ 0 ∧
      poleCoordinate F hN N z 0 x₀ k (ζ u) ^ μ k / poleValue F hN N z 0 x₀ Φ₀ k (ζ u) =
        u ^ μ k := by
    intro u hu
    obtain rfl | hu0 := eq_or_ne u 0
    · simp [hζ0, poleValue, poleCoordinate, poleFactor_zero (hμ k), (hμ k).ne']
    have h1 : ζ u ≠ 0 := fun h1 => hu0 <| hD₀.injOn k (hsR hu) (hsR (mem_ball_self hs₁)) <| by
      rw [← (hζ u hu).2, ← (hζ 0 (mem_ball_self hs₁)).2, h1, hζ0]
    have hκ0 : frameFactor F hN N z 0 k (ζ u) ≠ 0 := fun h2 => by
      have := hκ₀ _ (hζρ u hu)
      norm_num [h2] at this
    have h3 : ‖ζ u‖ < 1 := (hζ u hu).1.trans_le ((min_le_right _ _).trans (by norm_num))
    have h4 := hD₀.toFun_apply k u (hsR hu)
    rw [← (hζ u hu).2, h₀.apply_curve _ fun k' _ hk' => familyPatch_notMem_special h3 h1
      (.inr ⟨k', hk'⟩), apply_familyPatch_eq (f := Φ₀) hk h1 hκ0,
        sphereInv_coe_of_ne (pow_ne_zero _ hu0), OnePoint.coe_eq_coe] at h4
    have h5 : poleValue F hN N z 0 x₀ Φ₀ k (ζ u) ≠ 0 := fun h5 => by
      rw [h5, zero_div] at h4
      exact inv_ne_zero (pow_ne_zero _ hu0) h4.symm
    exact ⟨h5, by rw [← inv_inj, inv_div, h4]⟩
  have hs2 : closedBall (0 : ℂ) (s₁ / 2) ⊆ ball 0 s₁ := closedBall_subset_ball (half_lt_self hs₁)
  have hne : ∀ᶠ a in l, ∀ u ∈ closedBall (0 : ℂ) (s₁ / 2),
      poleValue F hN N z (p a) (x a) (Φ a) k (ζ u) ≠ 0 :=
    (Filter.Eventually.curry ((isCompact_closedBall (0 : ℂ) (s₁ / 2)).mem_prod_nhdsSet_of_forall
      fun u hu => (hV u (hs2 hu)).eventually_ne (hlim u (hs2 hu)).1)).mono
        fun a ha u hu => ha.self_of_nhdsSet u hu
  have hunif : TendstoUniformlyOn (fun a u => poleCoordinate F hN N z (p a) (x a) k (ζ u) ^ μ k /
      poleValue F hN N z (p a) (x a) (Φ a) k (ζ u)) (fun u => u ^ μ k) l (ball 0 (s₁ / 2)) := by
    refine ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).1 (tendstoLocallyUniformlyOn_iff_forall_tendsto.2
        fun u hu => ?_)).mono ball_subset_closedBall
    have h1 := ((hq u (hs2 hu)).pow (μ k)).div (hV u (hs2 hu)) (hlim u (hs2 hu)).1
    rw [(hlim u (hs2 hu)).2] at h1
    exact ((((continuous_pow (μ k)).tendsto u).comp tendsto_snd).prodMk_nhds h1).mono_left
      (prod_mono_right _ nhdsWithin_le_nhds) |>.mono_right (nhds_le_uniformity _)
  have h0 : (0 : ℂ) ∈ ball 0 s₁ := mem_ball_self hs₁
  have hζ1 : ∀ u ∈ ball (0 : ℂ) s₁, ‖ζ u‖ < 1 := fun u hu =>
    (hζ u hu).1.trans_le ((min_le_right _ _).trans (by norm_num))
  have hxk0 : ∀ᶠ a in l, (x a k).1 ≠ 0 := hxk1.eventually_ne hk
  have hsR' : (s₁ / 2) ^ μ k < R := by
    have h1 : ((s₁ / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (s₁ / 2) := by simp [abs_of_pos hs₁]
    have h2 := mem_rootDisc.1 (hsR (hs2 h1))
    rwa [Complex.norm_real, Real.norm_of_nonneg (half_pos hs₁).le] at h2
  have hc : Tendsto (fun a => (x₀ k).1 / (x a k).1) l (𝓝 1) :=
    div_self hk ▸ tendsto_const_nhds.div hxk1 hk
  have hk1 : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun u => i a (familyPatch F hN k (p a) (ζ u))) (ball 0 (s₁ / 2)) ∧
        i a (familyPatch F hN k (p a) (ζ 0)) = (P a).curve.mark k := by
    filter_upwards [hxk0] with a ha
    refine ⟨fun u hu => ?_, ?_⟩
    · have hu' := hs2 (ball_subset_closedBall hu)
      exact (((h a).curve.1 _).comp u ((mdifferentiableAt_familyPatch (hζ1 u hu')).comp u
        (hζd.differentiableAt (isOpen_ball.mem_nhds hu')).mdifferentiableAt)
          ).mdifferentiableWithinAt
    · rw [hζ0, familyPatch_zero, (h a).mark_curve k ((LinearEquiv.map_ne_zero_iff _).2 ha)]
  have hkc : ∀ᶠ a in l, curveDeriv (fun u => i a (familyPatch F hN k (p a) (ζ u))) 0 1 =
      (x₀ k).1 / (x a k).1 * curveDeriv (D a k) 0 1 := by
    filter_upwards [hxk0] with a ha
    rw [(h a).curveDeriv_familyPatch ha (hζd.differentiableAt (isOpen_ball.mem_nhds h0)) hζ0, hζ',
      ht a k]
  have hG : ∀ᶠ a in l, ∀ u ∈ ball (0 : ℂ) (s₁ / 2),
      (P a).toFun (i a (familyPatch F hN k (p a) (ζ u))) = sphereInv
        ((poleCoordinate F hN N z (p a) (x a) k (ζ u) ^ μ k /
          poleValue F hN N z (p a) (x a) (Φ a) k (ζ u) : ℂ) : OnePoint ℂ) := by
    filter_upwards [hxk0, hne, hκ] with a ha hna hκa u hu
    have hu' := ball_subset_closedBall hu
    refine (h a).toFun_familyPatch ha (hμ k) (hζ1 u (hs2 hu')) (fun h2 => ?_) (hna u hu')
    have := hκa _ (hζρ u (hs2 hu'))
    norm_num [h2] at this
  obtain ⟨g, hg, hga⟩ := PolarMap.exists_tendsto_root hR hD (half_pos hs₁) hsR'
    (by linarith : s₁ / 4 < s₁ / 2) hk1 hc hkc hG hunif
  have hs4 : ball (0 : ℂ) (s₁ / 4) ⊆ ball 0 (s₁ / 2) := ball_subset_ball (by linarith)
  refine ⟨s₁ / 4, by positivity, ζ, g, hg, fun u hu => ?_, hga.mono fun a ha u hu =>
    (ha.2 u (hs4 hu)).2.symm⟩
  have hu' := hs2 (ball_subset_closedBall (hs4 hu))
  exact ⟨(hζ u hu').1.trans_le (min_le_right _ _), (hζ u hu').2⟩

end GromovWitten
