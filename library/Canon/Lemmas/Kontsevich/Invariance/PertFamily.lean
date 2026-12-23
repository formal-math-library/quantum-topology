/-
The perturbation of a smooth family of knots by a vertical polynomial field, damped in the
time, is a smooth family of knots when the coefficients of the field are small.
-/
import Canon.Lemmas.Kontsevich.Invariance.PertHeight
import Canon.Lemmas.Tangle.PertFamily

/-!
# The perturbed family of knots

Let `F` be a jointly smooth family of knots in Euclidean 3-space.  The perturbed height
`Kontsevich.Invariance.pertHeight S D p F` is the third coordinate of the curves

`s ↦ F u 0 s + timeCut u • pertVert S D p (F u 0 s)`,

where `Kontsevich.Invariance.pertVert S D p` is the vertical vector field on space whose third
coordinate is the second coordinate of the polynomial field `Reidemeister.Smooth.pertField S D p`.
These curves are the images of the knots `F u` under the ambient maps
`x ↦ x + timeCut u • pertVert S D p x`.  The knots of the family at the times between `-1` and
`2` lie in one closed ball, on which the derivative of the vertical field has norm at most one
half when the coefficients `p` are small; then the ambient maps are injective on the ball, with
injective derivatives, and they are the identity at all other times, at which the damping
function `Kontsevich.Invariance.timeCut` vanishes.  So for small coefficients the perturbed
curves are knots and form a jointly smooth family.

## Main definitions and results

* `Kontsevich.Invariance.pertVert`: the vertical perturbation field on space.
* `Kontsevich.Invariance.eventually_norm_fderiv_pertVert_le`: on a compact set its derivative is
  small for small coefficients.
* `Kontsevich.Invariance.exists_norm_knotFamily_le`: the knots of a smooth family at the times
  between `-1` and `2` lie in one ball.
* `Kontsevich.Invariance.eventually_exists_pertFamily`: for small coefficients the perturbed
  curves form a smooth family of knots.
-/

open scoped Manifold ContDiff Topology
open Set Filter Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### The vertical perturbation field -/

/-- The vertical perturbation field on space: the vertical vector whose third coordinate is the
second coordinate of the polynomial field with coefficients `p`. -/
def pertVert (S D : ℕ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (pertField S D p x) 1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The vertical perturbation field is jointly smooth in the coefficients and the point. -/
theorem contDiff_pertVert (S D : ℕ) :
    ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => pertVert S D z.1 z.2 := by
  have h1 := (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp (contDiff_pertField S D)
  have h2 : ContDiff ℝ ∞ fun _ : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := contDiff_const
  exact h1.smul h2

/-- The vertical perturbation field with given coefficients is smooth. -/
theorem contDiff_pertVert_right (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => pertVert S D p x := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (p, x) :=
    ContDiff.prodMk contDiff_const contDiff_id
  have h2 := ContDiff.comp (g := fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => pertVert S D z.1 z.2) (contDiff_pertVert S D) h
  exact h2

/-- With zero coefficients the vertical perturbation field vanishes. -/
theorem pertVert_zero (S D : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : pertVert S D 0 x = 0 := by
  rw [pertVert, pertField_zero, PiLp.zero_apply, zero_smul]

/-- On a compact set the derivative of the vertical perturbation field has norm at most one
half for small coefficients. -/
theorem eventually_norm_fderiv_pertVert_le (S D : ℕ) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ x ∈ K,
      ‖fderiv ℝ (pertVert S D p) x‖ ≤ 1 / 2 := by
  have hc : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => fderiv ℝ (pertVert S D z.1) z.2 := by
    have h3 : ContDiff ℝ ∞ fun w : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) => (w.1.1, w.2) :=
      contDiff_fst.fst.prodMk contDiff_snd
    have h4 := ContDiff.comp (g := fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => pertVert S D z.1 z.2) (contDiff_pertVert S D) h3
    have h := ContDiff.fderiv (𝕜 := ℝ) (m := ∞) (n := 0)
      (f := fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 3) => pertVert S D z.1) (g := fun z => z.2) h4
      contDiff_snd (by simp)
    exact h.continuous
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  have e : fderiv ℝ (pertVert S D (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) x
      = 0 := by
    have h0 : pertVert S D (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) = fun _ => 0 :=
      funext (pertVert_zero S D)
    rw [h0]
    simp
  have h1 : ‖fderiv ℝ (pertVert S D (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) x‖
      < 1 / 2 := by
    rw [e, norm_zero]
    norm_num
  exact ((hc.norm.tendsto (0, x)).eventually (gt_mem_nhds h1)).mono fun z hz => hz.le

/-! ### The perturbed family -/

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The knots of a jointly smooth family at the times between `-1` and `2` lie in one ball. -/
theorem exists_norm_knotFamily_le (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) :
    ∃ R : ℝ, ∀ u ∈ Icc (-1 : ℝ) 2, ∀ s, ‖F u 0 s‖ ≤ R := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => ‖F q.1 0 q.2‖)
      (Icc (-1 : ℝ) 2 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := hF.continuous.norm.continuousOn
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc
  refine ⟨R, fun u hu s => ?_⟩
  obtain ⟨t, ht, hst⟩ := ((F u).periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
  rw [hst]
  exact hR ⟨(u, t), ⟨hu, Ico_subset_Icc_self ht⟩, rfl⟩

/-- **Small perturbations of a family of knots are families of knots.**  For small coefficients
of the polynomial field, the curves of a jointly smooth family of knots moved vertically by the
second coordinate of the field, damped in the time, form a jointly smooth family of knots. -/
theorem eventually_exists_pertFamily (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2)
    (S D : ℕ) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 0 q.2) ∧ ∀ u s, G u 0 s =
          F u 0 s + (timeCut u * (pertField S D p (F u 0 s)) 1) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  obtain ⟨R, hR⟩ := exists_norm_knotFamily_le hF
  filter_upwards [eventually_norm_fderiv_pertVert_le S D
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)] with p hp
  have hVs : ContDiff ℝ ∞ (pertVert S D p) := contDiff_pertVert_right S D p
  have hVd : ∀ x, DifferentiableAt ℝ (pertVert S D p) x :=
    fun x => (hVs.differentiable (by simp)) x
  have hmem : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ s,
      F u 0 s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun u hu s => mem_closedBall_zero_iff.2 (hR u hu s)
  -- the ambient maps are injective on the knots, with injective derivatives along them
  have hinj : ∀ u s t, F u 0 s + timeCut u • pertVert S D p (F u 0 s) =
      F u 0 t + timeCut u • pertVert S D p (F u 0 t) → F u 0 s = F u 0 t := by
    intro u s t h
    by_cases hu : u ∈ Icc (-1 : ℝ) 2
    · exact TangleB.injOn_add_smul_of_norm_fderiv_le (convex_closedBall _ _)
        (fun x _ => hVd x) hp (abs_timeCut_le_one u) (hmem u hu s) (hmem u hu t) h
    · simpa [timeCut_eq_zero_of_notMem hu] using h
  have hder : ∀ u s, deriv (fun s => F u 0 s + timeCut u • pertVert S D p (F u 0 s)) s ≠ 0 := by
    intro u s h
    have hFd : DifferentiableAt ℝ (F u 0) s := ((F u).contDiff 0).differentiable (by simp) s
    by_cases hu : u ∈ Icc (-1 : ℝ) 2
    · have hΦ : DifferentiableAt ℝ (fun x => x + timeCut u • pertVert S D p x) (F u 0 s) :=
        ((hasFDerivAt_id _).add ((hVd _).hasFDerivAt.const_smul (timeCut u))).differentiableAt
      have h1 := fderiv_comp_deriv (l := fun x => x + timeCut u • pertVert S D p x) s hΦ hFd
      have h2 : deriv (F u 0) s = 0 :=
        TangleB.eq_zero_of_fderiv_add_smul_eq_zero (hVd _) (hp _ (hmem u hu s))
          (abs_timeCut_le_one u) (h1.symm.trans h)
      exact (F u).deriv_ne_zero 0 s h2
    · have h3 : (fun s => F u 0 s + timeCut u • pertVert S D p (F u 0 s)) = F u 0 := by
        funext s
        simp [timeCut_eq_zero_of_notMem hu]
      rw [h3] at h
      exact (F u).deriv_ne_zero 0 s h
  have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      F q.1 0 q.2 + timeCut q.1 • pertVert S D p (F q.1 0 q.2) :=
    hF.add ((contDiff_timeCut.comp contDiff_fst).smul (hVs.comp hF))
  refine ⟨fun u => Knot.Link.ofContDiff
    (fun _ s => F u 0 s + timeCut u • pertVert S D p (F u 0 s))
    (fun _ => hsm.comp (contDiff_const.prodMk contDiff_id))
    (fun _ s => by simp only [(F u).periodic 0 s])
    (fun _ s => hder u s)
    (fun i j s t h => ⟨Subsingleton.elim i j, ((F u).injective (hinj u s t h)).2⟩), hsm,
    fun u s => ?_⟩
  simp only [Knot.Link.ofContDiff_apply, pertVert, smul_smul]
