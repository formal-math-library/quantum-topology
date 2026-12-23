/-
Existence and uniqueness up to isotopy of the resolutions of a singular long knot.
-/
import Canon.Lemmas.GaussDiagram.Formula.Resolution
import Canon.Lemmas.Vassiliev.SingularValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Every singular long knot has a resolution, unique up to isotopy

Lifting one branch of each double point a little along the cross product of the two velocities
unfolds a singular long knot.  Two unfoldings are joined, near the singular knot, by their convex
combinations, which are embedded, so the corners of any two unfoldings are isotopic.

## Main results

* `Knot.SingularLongKnot.exists_isResolution`: existence.
* `Knot.SingularLongKnot.isotopic_of_isResolution`: uniqueness up to isotopy.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot.SingularLongKnot

variable {k : ℕ} (K : SingularLongKnot k)

/-- The resolutions given by two unfoldings are isotopic corner by corner. -/
theorem isotopic_of_isResolution {T T' : (Fin k → Bool) → LongKnot} (hT : K.IsResolution T)
    (hT' : K.IsResolution T') (ε : Fin k → Bool) : (T ε).Isotopic (T' ε) := by
  obtain ⟨F, hF, hTF⟩ := hT
  obtain ⟨F', hF', hTF'⟩ := hT'
  let P : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - p.2.1) • F (p.1 • corner ε) p.2.2 + p.2.1 • F' (p.1 • corner ε) p.2.2
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hP : ContDiff ℝ ∞ P := by
    have harg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1 • corner ε, p.2.2) :=
      (contDiff_fst.smul contDiff_const).prodMk (contDiff_snd.comp contDiff_snd)
    exact ((contDiff_const.sub hs).smul (hF.1.comp harg)).add (hs.smul (hF'.1.comp harg))
  obtain ⟨R, hR⟩ := hF.2.2.2.1
  obtain ⟨R', hR'⟩ := hF'.2.2.2.1
  have hline : ∀ δ s t, max R R' ≤ |t| → P (δ, s, t) = LongKnot.line t := fun δ s t ht => by
    simp only [P, hR _ t (le_of_max_le_left ht), hR' _ t (le_of_max_le_right ht)]
    module
  have h0 : ∀ s t, P (0, s, t) = K.toFun t := fun s t => by
    simp only [P, zero_smul, hF.2.1, hF'.2.1]
    module
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv K.toFun (K.branch j true), deriv K.toFun (K.branch j false),
        deriv (fun x => P (x, s, K.branch j true)) 0 -
          deriv (fun x => P (x, s, K.branch j false)) 0] := by
    intro s hs j
    have hd : ∀ {G : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}, K.IsUnfolding G → ∀ t,
        DifferentiableAt ℝ (fun x : ℝ => G (x • corner ε) t) 0 := fun hG t =>
      (hG.1.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)).differentiable
        (by simp) 0
    have hpos : ∀ {G : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}, K.IsUnfolding G →
        0 < tripleProduct (deriv K.toFun (K.branch j true)) (deriv K.toFun (K.branch j false))
          (deriv (fun a => G (Function.update 0 j a) (K.branch j true)) 0 -
            deriv (fun a => G (Function.update 0 j a) (K.branch j false)) 0) := fun {G} hG => by
      have h := hG.2.2.2.2.2 0 j rfl
      rwa [show G 0 = K.toFun from funext hG.2.1] at h
    have hder : ∀ t, deriv (fun x => P (x, s, t)) 0 =
        (1 - s) • deriv (fun x : ℝ => F (x • corner ε) t) 0 +
          s • deriv (fun x : ℝ => F' (x • corner ε) t) 0 := fun t =>
      (((hd hF t).hasDerivAt.const_smul (1 - s)).add
        ((hd hF' t).hasDerivAt.const_smul s)).deriv
    apply Vassiliev.linearIndependent_of_tripleProduct_ne_zero
    have he : deriv (fun x => P (x, s, K.branch j true)) 0 -
        deriv (fun x => P (x, s, K.branch j false)) 0 = corner ε j • ((1 - s) •
        (deriv (fun a => F (Function.update 0 j a) (K.branch j true)) 0 -
            deriv (fun a => F (Function.update 0 j a) (K.branch j false)) 0) + s •
        (deriv (fun a => F' (Function.update 0 j a) (K.branch j true)) 0 -
            deriv (fun a => F' (Function.update 0 j a) (K.branch j false)) 0)) := by
      rw [hder, hder, smul_add, smul_comm (corner ε j), smul_comm (corner ε j),
        ← hF.deriv_sub_branch (corner ε) j, ← hF'.deriv_sub_branch (corner ε) j]
      module
    rw [he, Vassiliev.tripleProduct_smul_right, Vassiliev.tripleProduct_add_right,
      Vassiliev.tripleProduct_smul_right, Vassiliev.tripleProduct_smul_right]
    refine mul_ne_zero (by cases h : ε j <;> simp [corner, h]) (ne_of_gt ?_)
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simpa using hpos hF'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs1) (hpos hF))
        (mul_nonneg hs.1 (hpos hF').le)
  obtain ⟨δ, hgood, hδ⟩ : ∃ δ : ℝ, (δ ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (fun t => P (δ, s, t)) ∧
        ∀ t, deriv (fun x => P (δ, s, x)) t ≠ 0) ∧ 0 < δ :=
    (((K.eventually_embedded hP ⟨_, hline⟩ h0 hw).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hc : ∀ j, corner ε j ≠ 0 := fun j => by cases h : ε j <;> simp [corner, h]
  have hst : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  let L : ℝ → LongKnot := fun x =>
    { toFun := fun t => P (δ, Real.smoothTransition x, t)
      contDiff' := hP.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      deriv_ne_zero' := (hgood hδ.ne' _ (hst x)).2
      injective' := (hgood hδ.ne' _ (hst x)).1
      eq_line' := ⟨_, hline δ _⟩ }
  have hmid : (hF.knot (δ • corner ε) fun j => mul_ne_zero hδ.ne' (hc j)).Isotopic
      (hF'.knot (δ • corner ε) fun j => mul_ne_zero hδ.ne' (hc j)) :=
    ⟨L, hP.comp (contDiff_const.prodMk
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)),
      ⟨_, fun x t ht => hline δ _ t ht⟩,
      LongKnot.ext fun t => by simp [L, P, IsUnfolding.knot, Real.smoothTransition.zero],
      LongKnot.ext fun t => by simp [L, P, IsUnfolding.knot, Real.smoothTransition.one]⟩
  have e : hF.knot (corner ε) hc = T ε := LongKnot.ext fun t => (hTF ε t).symm
  have e' : hF'.knot (corner ε) hc = T' ε := LongKnot.ext fun t => (hTF' ε t).symm
  rw [← e, ← e']
  exact LongKnot.Isotopic.trans (LongKnot.Isotopic.trans (hF.isotopic_smul hc hδ) hmid)
    (LongKnot.Isotopic.symm (hF'.isotopic_smul hc hδ))

/-- The singular long knot with a branch of each double point moved along a vector near it. -/
def lift (φ : Fin k → ℝ → ℝ) (n : Fin k → EuclideanSpace ℝ (Fin 3))
    (p : (Fin k → ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  K.toFun p.2 + ∑ j, (p.1 j * φ j p.2) • n j

/-- Bumps at the first branches of the double points, away from all the other branches. -/
theorem exists_bump : ∃ φ : Fin k → ℝ → ℝ,
    (∀ j, ContDiff ℝ ∞ (φ j)) ∧ (∀ j, φ j (K.branch j true) = 1) ∧
    (∀ i j b, (i, true) ≠ (j, b) → φ i =ᶠ[𝓝 (K.branch j b)] 0) ∧
    ∀ j, ∃ R : ℝ, ∀ t, R ≤ |t| → φ j t = 0 := by
  classical
  have h : ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧ ∀ j b, (i, true) ≠ (j, b) →
      r < dist (K.branch j b) (K.branch i true) := by
    intro i
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : Fin k × Bool, (i, true) ≠ x →
        r < dist (K.branch x.1 x.2) (K.branch i true) := by
      refine eventually_all.2 fun x => ?_
      by_cases hx : (i, true) = x
      · exact Eventually.of_forall fun r h => absurd hx h
      · have hd : 0 < dist (K.branch x.1 x.2) (K.branch i true) := dist_pos.2 fun e => by
          obtain ⟨h1, h2⟩ := K.branch_injective' _ _ _ _ e
          exact hx (Prod.ext h1.symm h2.symm)
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hd)] with r hr _ using hr
    obtain ⟨r, hr, hpos⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hpos, fun j b hne => hr (j, b) hne⟩
  choose r hr hfar using h
  let f : ∀ i, ContDiffBump (K.branch i true) := fun i =>
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  refine ⟨fun i => f i, fun i => (f i).contDiff, fun i => (f i).one_of_mem_closedBall
    (Metric.mem_closedBall_self (half_pos (hr i)).le), fun i j b hne => ?_,
    fun i => ⟨|K.branch i true| + r i, fun t ht => (f i).zero_of_le_dist ?_⟩⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      (hfar i j b hne)] with t ht using (f i).zero_of_le_dist (le_of_lt ht)
  · rw [Real.dist_eq]
    calc r i ≤ |t| - |K.branch i true| := by linarith
      _ ≤ |t - K.branch i true| := abs_sub_abs_le_abs_sub _ _

/-- **Existence of resolutions.**  Every singular long knot has a resolution. -/
theorem exists_isResolution : ∃ T : (Fin k → Bool) → LongKnot, K.IsResolution T := by
  classical
  obtain ⟨φ, hφs, hφone, hφzero, hφsupp⟩ := K.exists_bump
  let n : Fin k → EuclideanSpace ℝ (Fin 3) := fun j =>
    Vassiliev.cross (deriv K.toFun (K.branch j true)) (deriv K.toFun (K.branch j false))
  have hn : ∀ j, 0 < tripleProduct (deriv K.toFun (K.branch j true))
      (deriv K.toFun (K.branch j false)) (n j) := fun j =>
    Vassiliev.tripleProduct_cross_pos (K.transversal' j)
  let G := K.lift φ n
  have hG : ContDiff ℝ ∞ G := (K.contDiff'.comp contDiff_snd).add (ContDiff.sum fun j _ =>
    (((contDiff_apply ℝ ℝ j).comp contDiff_fst).mul ((hφs j).comp contDiff_snd)).smul
      contDiff_const)
  have hG0 : ∀ t, G (0, t) = K.toFun t := fun t => by simp [G, lift]
  have hsupp : ∀ᶠ R in atTop, ∀ j t, R ≤ |t| → φ j t = 0 := eventually_all.2 fun j => by
    obtain ⟨R, hR⟩ := hφsupp j
    filter_upwards [eventually_ge_atTop R] with S hS t ht using hR t (hS.trans ht)
  obtain ⟨RK, hRK⟩ := K.eq_line'
  obtain ⟨R, hRφ, hRK'⟩ := (hsupp.and (eventually_ge_atTop RK)).exists
  have hline : ∀ v t, R ≤ |t| → G (v, t) = LongKnot.line t := fun v t ht => by
    simp [G, lift, hRφ _ t ht, hRK t (hRK'.trans ht)]
  -- near a branch only the bump of its double point acts
  have hnear : ∀ v j b, v j = 0 → ∀ᶠ t in 𝓝 (K.branch j b), G (v, t) = K.toFun t := by
    intro v j b hv
    have : ∀ i, ∀ᶠ t in 𝓝 (K.branch j b), v i * φ i t = 0 := fun i => by
      by_cases hi : i = j
      · exact Eventually.of_forall fun t => by simp [hi, hv]
      · filter_upwards [hφzero i j b (by simp [hi])] with t ht
        simp [ht]
    filter_upwards [eventually_all.2 this] with t ht
    simp [G, lift, ht]
  have hat : ∀ v j b, v j = 0 → G (v, K.branch j b) = K.toFun (K.branch j b) :=
    fun v j b hv => (hnear v j b hv).self_of_nhds
  have hbranch : ∀ j b, K.toFun (K.branch j b) = K.toFun (K.branch j !b) := fun j b =>
    (K.eq_iff' _ _).2 (Or.inr ⟨j, b, rfl, rfl⟩)
  -- partial derivatives at the singular knot
  have hfd : ∀ t x z, fderiv ℝ G (0, t) (x, z) =
      z • deriv K.toFun t + ∑ j, (x j * φ j t) • n j := by
    intro t x z
    have hline' : HasDerivAt (fun s : ℝ => (s • x, t + s * z)) (x, z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).prodMk
        (((hasDerivAt_id (0 : ℝ)).mul_const z).const_add t)
    have h1 := (hG.differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline'
      (by simp)
    have hK : HasDerivAt (fun s : ℝ => K.toFun (t + s * z)) (z • deriv K.toFun t) 0 :=
      (K.contDiff'.differentiable (by simp) t).hasDerivAt.scomp_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).const_add t) (by simp)
    have hsum : HasDerivAt (fun s : ℝ => ∑ j, (s * x j * φ j (t + s * z)) • n j)
        (∑ j, (x j * φ j t) • n j) 0 := HasDerivAt.fun_sum fun j _ => by
      have hc : DifferentiableAt ℝ (fun s : ℝ => φ j (t + s * z)) 0 :=
        (((hφs j).comp (contDiff_const.add (contDiff_id.mul contDiff_const))).differentiable
          (by simp) 0)
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (x j)).mul hc.hasDerivAt)).smul_const (n j)
    refine h1.unique ((hK.add hsum).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [G, lift]
  -- the curves near the singular knot
  have hdiag : ∀ t₀, ∀ᶠ z : (Fin k → ℝ) × ℝ × ℝ in 𝓝 (0, t₀, t₀),
      G (z.1, z.2.1) = G (z.1, z.2.2) → z.2.1 = z.2.2 := by
    intro t₀
    let Φ : (Fin k → ℝ) × ℝ → (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3) := fun p => (p.1, G p)
    let Φ' := (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).prod (fderiv ℝ G (0, t₀))
    have hΦ : HasStrictFDerivAt Φ Φ' ((0 : Fin k → ℝ), t₀) :=
      hasStrictFDerivAt_fst.prodMk (hG.contDiffAt.hasStrictFDerivAt (by simp))
    have hinj : Function.Injective Φ' := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, z⟩ h
      simp only [Φ', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        Prod.mk_eq_zero] at h
      obtain ⟨rfl, h⟩ := h
      simp [hfd, K.deriv_ne_zero' t₀] at h
      simp [h]
    have hmap : Tendsto (fun z : (Fin k → ℝ) × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2)))
        (𝓝 (0, t₀, t₀)) (𝓝 (((0 : Fin k → ℝ), t₀), ((0 : Fin k → ℝ), t₀))) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [hmap.eventually
      (Vassiliev.Perturbation.eventually_eq_of_hasStrictFDerivAt hΦ hinj)] with z hz h
    exact congrArg Prod.snd (hz (Prod.ext rfl h))
  have hbr : ∀ j b, ∀ᶠ z : (Fin k → ℝ) × ℝ × ℝ in 𝓝 (0, K.branch j b, K.branch j !b),
      G (z.1, z.2.1) = G (z.1, z.2.2) →
        z.1 j = 0 ∧ z.2.1 = K.branch j b ∧ z.2.2 = K.branch j !b := by
    intro j b
    let D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun i =>
      if i = j then 0 else ContinuousLinearMap.proj i
    have hD : ∀ v, D v = Function.update v j 0 := fun v => funext fun i => by
      by_cases hi : i = j
      · subst hi; simp [D]
      · simp [D, hi]
    let π₁ : (Fin k → ℝ) × ℝ × ℝ →L[ℝ] (Fin k → ℝ) × ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    let π₂ : (Fin k → ℝ) × ℝ × ℝ →L[ℝ] (Fin k → ℝ) × ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    let p : (Fin k → ℝ) × ℝ × ℝ := (0, K.branch j b, K.branch j !b)
    let Φ : (Fin k → ℝ) × ℝ × ℝ → (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3) :=
      fun z => (D z.1, G (π₁ z) - G (π₂ z))
    let Φ' := (D.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ × ℝ))).prod
      ((fderiv ℝ G (π₁ p)).comp π₁ - (fderiv ℝ G (π₂ p)).comp π₂)
    have hΦ : HasStrictFDerivAt Φ Φ' p :=
      (D.hasStrictFDerivAt.comp p hasStrictFDerivAt_fst).prodMk
        (((hG.contDiffAt.hasStrictFDerivAt (by simp)).comp p π₁.hasStrictFDerivAt).sub
          ((hG.contDiffAt.hasStrictFDerivAt (by simp)).comp p π₂.hasStrictFDerivAt))
    have hinj : Function.Injective Φ' := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, z, z'⟩ h
      simp only [Φ', π₁, π₂, p, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.mk_eq_zero, hD] at h
      obtain ⟨hx, h⟩ := h
      have hx' : ∀ i, i ≠ j → x i = 0 := fun i hi => by
        simpa [hi] using congrFun hx i
      have hsum : ∀ c, ∑ i, (x i * φ i (K.branch j c)) • n i =
          if c then x j • n j else 0 := fun c => by
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [hx' i hi]) (by simp)]
        cases c
        · simp [(hφzero j j false (by simp)).self_of_nhds]
        · simp [hφone]
      rw [hfd, hfd, hsum, hsum] at h
      have hli := Fintype.linearIndependent_iff.1
        (Vassiliev.linearIndependent_of_tripleProduct_ne_zero (hn j).ne')
      have hzero : x j = 0 ∧ z = 0 ∧ z' = 0 := by
        cases b
        · have h3 := hli ![-z', z, -(x j)] (by
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [← h]
            simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
            module)
          exact ⟨by simpa using h3 2, by simpa using h3 1, by simpa using h3 0⟩
        · have h3 := hli ![z, -z', x j] (by
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [← h]
            simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
            module)
          exact ⟨by simpa using h3 2, by simpa using h3 0, by simpa using h3 1⟩
      obtain ⟨hxj, rfl, rfl⟩ := hzero
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i = j
      · subst hi; exact hxj
      · exact hx' i hi
    have hmap : Tendsto
        (fun z : (Fin k → ℝ) × ℝ × ℝ => (z, (D z.1, K.branch j b, K.branch j !b))) (𝓝 p)
        (𝓝 (p, p)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [p])
    filter_upwards [hmap.eventually
      (Vassiliev.Perturbation.eventually_eq_of_hasStrictFDerivAt hΦ hinj)] with z hz h
    have he := hz (by
      simp [Φ, π₁, π₂, h, hD, hat (Function.update z.1 j 0) j _ (by simp), hbranch j b])
    exact ⟨by rw [congrArg Prod.fst he, hD]; simp, congrArg (fun w => w.2.1) he,
      congrArg (fun w => w.2.2) he⟩
  -- all parameters at once
  obtain ⟨M, hM⟩ := (((isCompact_closedBall (0 : Fin k → ℝ) 1).prod
    (isCompact_Icc (a := -|R|) (b := |R|))).image hG.continuous.norm).bddAbove
  set R' : ℝ := |R| + |M| + 1
  have hI := isCompact_Icc (a := -R') (b := R')
  have hgood : ∀ᶠ v in 𝓝 (0 : Fin k → ℝ), (∀ t ∈ Icc (-R') R',
      fderiv ℝ G (v, t) (0, 1) ≠ 0) ∧ ∀ q ∈ Icc (-R') R' ×ˢ Icc (-R') R',
      G (v, q.1) = G (v, q.2) →
        q.1 = q.2 ∨ ∃ j b, v j = 0 ∧ q.1 = K.branch j b ∧ q.2 = K.branch j !b := by
    refine (hI.eventually_forall_of_forall_eventually fun t _ => ?_).and
      ((hI.prod hI).eventually_forall_of_forall_eventually ?_)
    · have hc : Continuous fun z : (Fin k → ℝ) × ℝ => fderiv ℝ G (z.1, z.2) (0, 1) :=
        (hG.continuous_fderiv (by simp)).clm_apply continuous_const
      exact hc.continuousAt.eventually_ne (by simp [hfd, K.deriv_ne_zero' t])
    · rintro ⟨t, t'⟩ -
      by_cases heq : K.toFun t = K.toFun t'
      swap
      · have hc : Continuous fun z : (Fin k → ℝ) × ℝ × ℝ =>
            G (z.1, z.2.1) - G (z.1, z.2.2) :=
          (hG.continuous.comp (by fun_prop)).sub (hG.continuous.comp (by fun_prop))
        filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : Fin k → ℝ), t, t')) (y := 0)
          (by simpa [hG0, sub_eq_zero] using heq)] with z hz h
        exact absurd (sub_eq_zero.2 h) hz
      rcases (K.eq_iff' t t').1 heq with rfl | ⟨j, b, rfl, rfl⟩
      · filter_upwards [hdiag t] with z hz h using Or.inl (hz h)
      · filter_upwards [hbr j b] with z hz h using Or.inr ⟨j, b, hz h⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (hgood.and (Metric.closedBall_mem_nhds (0 : Fin k → ℝ) one_pos))
  let c : ℝ → ℝ := fun x => ρ / 2 * (x / √(1 + x ^ 2))
  have hc0 : ∀ x, c x = 0 ↔ x = 0 := fun x => by
    have : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp [c, hρ.ne', this.ne']
  have hcsm : ContDiff ℝ ∞ c := contDiff_const.mul
    (contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity)
      fun x => (Real.sqrt_pos.2 (by positivity)).ne')
  have hcd : HasDerivAt c (ρ / 2) 0 := by
    have hsq : DifferentiableAt ℝ (fun x : ℝ => √(1 + x ^ 2)) 0 :=
      (((differentiableAt_const _).add (differentiableAt_id.pow 2)).sqrt (by norm_num))
    simpa [c] using (((hasDerivAt_id (0 : ℝ)).div hsq.hasDerivAt (by simp))).const_mul (ρ / 2)
  let sq : (Fin k → ℝ) → Fin k → ℝ := fun u j => c (u j)
  have hsq : ∀ u, dist (sq u) 0 < ρ := fun u => by
    refine (dist_pi_lt_iff hρ).2 fun j => ?_
    have h1 : |u j| ≤ √(1 + u j ^ 2) := Real.abs_le_sqrt (by linarith)
    have h2 : 0 < √(1 + u j ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [sq, c, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos h2, abs_of_pos (half_pos hρ)]
    nlinarith [(div_le_one h2).2 h1]
  let F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => G (sq u, t)
  have hF : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => F p.1 p.2 :=
    hG.comp ((contDiff_pi.2 fun j => hcsm.comp ((contDiff_apply ℝ ℝ j).comp contDiff_fst)).prodMk
      contDiff_snd)
  have hout : ∀ t, t ∉ Icc (-R') R' → R < |t| ∧ R' < |t| := fun t ht => by
    rw [mem_Icc, ← abs_le, not_le] at ht
    exact ⟨by linarith [le_abs_self R, abs_nonneg M], ht⟩
  have hder : ∀ u t, deriv (F u) t ≠ 0 := by
    intro u t
    by_cases ht : t ∈ Icc (-R') R'
    · have := (hball (hsq u)).1.1 t ht
      have h1 : HasDerivAt (F u) (fderiv ℝ G (sq u, t) (0, 1)) t :=
        (hG.differentiable (by simp) (sq u, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t (sq u)).prodMk (hasDerivAt_id t))
      rwa [h1.deriv]
    · have hev : F u =ᶠ[𝓝 t] LongKnot.line := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (hout t ht).1]
          with x hx using hline _ x (le_of_lt hx)
      intro hzero
      rw [hev.deriv_eq] at hzero
      have hl : HasDerivAt LongKnot.line (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
        have e : LongKnot.line = fun x : ℝ => x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
          funext x; ext i; fin_cases i <;> simp [LongKnot.line]
        rw [e]
        simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      rw [hl.deriv] at hzero
      simp at hzero
  have heq : ∀ u s t, F u s = F u t ↔
      s = t ∨ ∃ j b, u j = 0 ∧ s = K.branch j b ∧ t = K.branch j !b := by
    intro u s t
    refine ⟨fun h => ?_, ?_⟩
    · have key : ∀ s t, s ∉ Icc (-R') R' → F u s = F u t → s = t := by
        intro s t hs h
        obtain ⟨hs1, hs2⟩ := hout s hs
        have hx : ∀ x, LongKnot.line x 0 = x := fun x => by simp [LongKnot.line]
        simp only [F] at h
        by_cases ht : R ≤ |t|
        · rw [hline _ s hs1.le, hline _ t ht] at h
          rw [← hx s, h, hx t]
        · have h1 : ‖G (sq u, t)‖ ≤ M := hM ⟨(sq u, t), ⟨(hball (hsq u)).2,
            abs_le.1 ((le_of_not_ge ht).trans (le_abs_self R))⟩, rfl⟩
          rw [← h, hline _ s hs1.le] at h1
          have h2 := PiLp.norm_apply_le (LongKnot.line s) (0 : Fin 3)
          rw [hx s, Real.norm_eq_abs] at h2
          linarith [le_abs_self M, abs_nonneg R]
      by_cases hs : s ∈ Icc (-R') R'
      · by_cases ht : t ∈ Icc (-R') R'
        · exact ((hball (hsq u)).1.2 (s, t) ⟨hs, ht⟩ h).imp_right
            fun ⟨j, b, hj, hst⟩ => ⟨j, b, (hc0 _).1 hj, hst⟩
        · exact Or.inl (key t s ht h.symm).symm
      · exact Or.inl (key s t hs h)
    · rintro (rfl | ⟨j, b, hj, rfl, rfl⟩)
      · rfl
      · have h0 : sq u j = 0 := (hc0 _).2 hj
        simp only [F, hat _ j _ h0, hbranch j b]
  have hpos : ∀ u j, u j = 0 → 0 < tripleProduct
      (deriv (F u) (K.branch j true)) (deriv (F u) (K.branch j false))
      (deriv (fun a => F (Function.update u j a) (K.branch j true)) 0 -
        deriv (fun a => F (Function.update u j a) (K.branch j false)) 0) := by
    intro u j hu
    have hvel : ∀ b, deriv (F u) (K.branch j b) = deriv K.toFun (K.branch j b) := fun b =>
      Filter.EventuallyEq.deriv_eq (hnear (sq u) j b ((hc0 _).2 hu))
    have hsep : ∀ b, deriv (fun a => F (Function.update u j a) (K.branch j b)) 0 =
        if b then (ρ / 2) • n j else 0 := by
      intro b
      have hfun : (fun a => F (Function.update u j a) (K.branch j b)) = fun a =>
          K.toFun (K.branch j b) + (c a * φ j (K.branch j b)) • n j := funext fun a => by
        simp only [F, G, lift]
        congr 1
        rw [Finset.sum_eq_single j (fun i _ hi => by
          simp [(hφzero i j b (by simp [hi])).self_of_nhds]) (by simp)]
        simp [sq]
      rw [hfun, (((hcd.mul_const _).smul_const (n j)).const_add _).deriv]
      cases b
      · simp [(hφzero j j false (by simp)).self_of_nhds]
      · simp [hφone]
    simp only [hvel, hsep, if_true, Bool.false_eq_true, if_false, sub_zero,
      Vassiliev.tripleProduct_smul_right]
    exact mul_pos (half_pos hρ) (hn j)
  have hF0 : ∀ t, F 0 t = K.toFun t := fun t => by
    have : sq 0 = 0 := funext fun j => (hc0 _).2 rfl
    simp only [F, this, hG0]
  have hunf : K.IsUnfolding F :=
    ⟨hF, hF0, hder, ⟨R, fun u t ht => hline _ t ht⟩, heq, hpos⟩
  have hc : ∀ (ε : Fin k → Bool) j, corner ε j ≠ 0 := fun ε j => by
    cases h : ε j <;> simp [corner, h]
  exact ⟨fun ε => hunf.knot (corner ε) (hc ε), F, hunf, fun ε t => rfl⟩

end Knot.SingularLongKnot

end
