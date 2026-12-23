/-
Straightening a normal field along the paraboloid of a fold, the surface fixed pointwise.
-/
import Canon.Lemmas.Analysis.LineSection
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel
import Canon.Lemmas.Manifold.GermExtension

/-!
# Normal fields along a fold

In coordinates in which the paraboloid of the model of a fold is the plane `z = 0` of `ℂ × ℂ`, a
field along it that is nowhere tangent to it is carried, on as large a disc as wanted, to the
constant field `(0, I)` by a compactly supported family of diffeomorphisms all of which fix the
plane pointwise; `(0, I)` is `e₃` of the model.

## Main results

* `Lasagna.Fold.exists_family_field`: the family.
* `Lasagna.Fold.flatten`, `Lasagna.Fold.unflatten`: the coordinates.
* `Lasagna.Fold.fderiv_unflatten_normal`: the field `e₃`.
-/

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Lasagna

namespace Fold

/-- A field along `z = 0` nowhere tangent to it is turned into `(0, I)` over a disc by a family
that fixes the plane pointwise. -/
theorem exists_family_field {r : ℝ} (hr : 0 < r) {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hsub : ∀ w : ℂ, ‖w‖ ≤ r + 1 → (w, (0 : ℂ)) ∈ O) {μ : ℂ → ℂ × ℂ}
    (hμ : ContDiffOn ℝ ∞ μ (ball 0 (r + 2))) (hne : ∀ w ∈ ball (0 : ℂ) (r + 2), (μ w).2 ≠ 0) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t, ∀ w : ℂ, Θ t (w, 0) = (w, 0)) ∧
      ∀ w ∈ closedBall (0 : ℂ) r, fderiv ℝ (Θ 1) (w, 0) (μ w) = (0, Complex.I) := by
  let b₁ : ContDiffBump (0 : ℂ) := ⟨r + 1, r + 3 / 2, by linarith, by linarith⟩
  let b₂ : ContDiffBump (0 : ℂ) := ⟨r, r + 1 / 2, hr, by linarith⟩
  have hin : ∀ w : ℂ, (b₁ w : ℝ) • w ∈ ball (0 : ℂ) (r + 2) := fun w => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg b₁.nonneg]
    rcases le_or_gt (r + 3 / 2) ‖w‖ with h | h
    · rw [b₁.zero_of_le_dist (by simpa [b₁] using h), zero_mul]
      linarith
    · calc b₁ w * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right b₁.le_one (norm_nonneg w)
        _ < r + 2 := by linarith
  set μ' : ℂ → ℂ × ℂ := fun w => μ ((b₁ w : ℝ) • w) with hμ'
  have hμ's : ContDiff ℝ ∞ μ' := by
    rw [← contDiffOn_univ]
    exact hμ.comp (b₁.contDiff.smul contDiff_id).contDiffOn fun w _ => hin w
  have hμ'eq : ∀ w : ℂ, ‖w‖ ≤ r + 1 → μ' w = μ w := fun w hw => by
    rw [hμ']
    simp only
    rw [b₁.one_of_mem_closedBall (by simpa [b₁] using hw), one_smul]
  have hb0 : ∀ w, (μ' w).2 ≠ 0 := fun w => hne _ (hin w)
  obtain ⟨L, hL, hexp, -⟩ := Complex.exists_contDiff_log_of_normedSpace
    (w := fun w => Complex.I * ((μ' w).2)⁻¹) (contDiff_const.mul (hμ's.snd.inv hb0))
    (fun w => mul_ne_zero Complex.I_ne_zero (inv_ne_zero (hb0 w))) (y₀ := 0)
    (Complex.exp_log (mul_ne_zero Complex.I_ne_zero (inv_ne_zero (hb0 0))))
  set ℓ : ℂ → ℂ := fun w => (b₂ w : ℝ) • L w with hℓ
  set c : ℂ → ℂ := fun w => -((b₂ w : ℝ) • (μ' w).1) with hc
  have hℓs : ContDiff ℝ ∞ ℓ := b₂.contDiff.smul hL
  have hcs : ContDiff ℝ ∞ c := (b₂.contDiff.smul hμ's.fst).neg
  set A : ℂ × ℂ → ℂ := fun p => (p.2 * ((μ' p.1).2)⁻¹).re • c p.1 with hA
  set f : ℝ → ℂ × ℂ → ℂ × ℂ := fun s p =>
    (p.1 + s • A p, Complex.exp (s • ℓ p.1) * p.2) with hf
  have hfs : ContDiff ℝ ∞ (uncurry f) := by
    have hp1 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hp2 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
    exact (hp1.add (contDiff_fst.smul ((Complex.reCLM.contDiff.comp
      (hp2.mul ((hμ's.snd.inv hb0).comp hp1))).smul (hcs.comp hp1)))).prodMk
      ((Complex.contDiff_exp.comp (contDiff_fst.smul (hℓs.comp hp1))).mul hp2)
  have hat : ∀ s w, f s (w, 0) = (w, 0) := fun s w => by simp [hf, hA]
  have hd : ∀ s w (δ : ℂ × ℂ), fderiv ℝ (f s) (w, 0) δ =
      (δ.1 + s • ((δ.2 * ((μ' w).2)⁻¹).re • c w), Complex.exp (s • ℓ w) * δ.2) := by
    intro s w δ
    have hg : ∀ {φ : ℂ → ℂ}, ContDiff ℝ ∞ φ → HasFDerivAt (fun p : ℂ × ℂ => φ p.1)
        ((fderiv ℝ φ w).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (w, 0) := fun {φ} hφ =>
      ((hφ.differentiable (by simp)) w).hasFDerivAt.comp (w, 0) hasFDerivAt_fst
    have hA' : HasFDerivAt A _ (w, 0) :=
      (Complex.reCLM.hasFDerivAt.comp (w, (0 : ℂ))
        (hasFDerivAt_snd.mul' (hg (hμ's.snd.inv hb0)))).smul (hg hcs)
    have key : HasFDerivAt (f s) _ (w, 0) :=
      (hasFDerivAt_fst.add (hA'.const_smul s)).prodMk
        ((hg (Complex.contDiff_exp.comp (hℓs.const_smul s))).mul' hasFDerivAt_snd)
    rw [key.fderiv]
    ext <;> simp
  have hfix : ∀ s, ∀ p ∈ {p : ℂ × ℂ | r + 1 / 2 < ‖p.1‖}, f s p = p := fun s p hp => by
    have : (b₂ p.1 : ℝ) = 0 := b₂.zero_of_le_dist (by
      simp only [dist_zero_right]
      exact le_of_lt hp)
    simp [hf, hA, hℓ, hc, this]
  set K : Set (ℂ × ℂ) := closedBall (0 : ℂ) (r + 3 / 4) ×ˢ {0} with hK
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending (f := f)
    ((isCompact_closedBall (0 : ℂ) (r + 3 / 4)).prod isCompact_singleton) isOpen_univ
    (subset_univ _) hfs.contDiffOn (fun p _ => by simp [hf])
    (hO.inter (isOpen_ball.prod isOpen_univ : IsOpen (ball (0 : ℂ) (r + 3 / 4) ×ˢ univ)))
    (isOpen_lt continuous_const continuous_fst.norm) (fun s p hp => hfix s p hp.1)
    (fun s _ => by
      rintro ⟨w, z⟩ ⟨-, rfl⟩ ⟨w', z'⟩ ⟨-, rfl⟩ e
      rwa [hat, hat] at e)
    (fun s _ => by
      rintro ⟨w, z⟩ ⟨-, rfl⟩
      have hi : Injective (fderiv ℝ (f s) (w, 0)) := by
        rw [injective_iff_map_eq_zero]
        intro δ hδ
        rw [hd, Prod.mk_eq_zero, mul_eq_zero] at hδ
        have h2 := hδ.2.resolve_left (Complex.exp_ne_zero _)
        have h1 := hδ.1
        rw [h2] at h1
        simp at h1
        exact Prod.ext h1 h2
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
    (fun s _ => by
      rintro ⟨w, z⟩ ⟨hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rcases le_or_gt ‖w‖ (r + 1 / 2) with h | h
      · exact Or.inl (by rw [hat]; exact ⟨hsub w (by linarith),
          mem_ball_zero_iff.2 (by linarith), trivial⟩)
      · exact Or.inr h)
  refine ⟨Θ, hΘ.mono inter_subset_left, fun t w => ?_, fun w hw => ?_⟩
  · by_cases hw : ‖w‖ ≤ r + 3 / 4
    · rw [eventually_nhdsSet_iff_forall.1 hev (w, 0) ⟨mem_closedBall_zero_iff.2 hw, rfl⟩
        |>.self_of_nhds t, hat]
    · exact hΘ.eq_of_notMem t fun h => hw (mem_ball_zero_iff.1 h.2.1).le
  · rw [mem_closedBall_zero_iff] at hw
    have heq : Θ 1 =ᶠ[𝓝 (w, 0)] f 1 :=
      (eventually_nhdsSet_iff_forall.1 hev (w, 0)
        ⟨mem_closedBall_zero_iff.2 (by linarith), rfl⟩).mono fun y hy => by rw [hy 1, hτ1]
    have hb2 : (b₂ w : ℝ) = 1 := b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
    rw [heq.fderiv_eq, hd, ← hμ'eq w (by linarith)]
    simp [hℓ, hc, hb2, hexp, hb0 w]

/-- The coordinates in which the paraboloid is the plane `z = 0`. -/
def flatten (x : FoldModel.Space) : ℂ × ℂ :=
  (⟨x 1, x 2⟩, ⟨x 0 - 13 / 5 + 5 * (x 1 ^ 2 + x 2 ^ 2), x 3⟩)

/-- The inverse coordinates. -/
def unflatten (p : ℂ × ℂ) : FoldModel.Space :=
  !₂[p.2.re + 13 / 5 - 5 * (p.1.re ^ 2 + p.1.im ^ 2), p.1.re, p.1.im, p.2.im]

theorem flatten_unflatten (p : ℂ × ℂ) : flatten (unflatten p) = p := by
  refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp [flatten, unflatten]
  ring

theorem unflatten_flatten (x : FoldModel.Space) : unflatten (flatten x) = x := by
  ext j
  fin_cases j <;> simp [flatten, unflatten]
  ring

theorem mem_paraboloid_iff {x : FoldModel.Space} :
    x ∈ FoldModel.paraboloid ↔ (flatten x).2 = 0 := by
  simp only [FoldModel.paraboloid, mem_ofPred_eq, flatten, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem contDiff_flatten : ContDiff ℝ ∞ flatten := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : FoldModel.Space => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((hc 1).prodMk (hc 2))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((((hc 0).sub contDiff_const).add
        (contDiff_const.mul (((hc 1).pow 2).add ((hc 2).pow 2)))).prodMk (hc 3)))

theorem contDiff_unflatten : ContDiff ℝ ∞ unflatten := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [unflatten]
  · exact ((Complex.reCLM.contDiff.comp contDiff_snd).add contDiff_const).sub
      (contDiff_const.mul (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)))
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The disc of radius `ρ` of the paraboloid lies in the ball of radius `3 + ρ + 5 ρ²`. -/
theorem norm_unflatten_lt {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) :
    ‖unflatten (w, 0)‖ < 3 + ρ + 5 * ρ ^ 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg w).trans hw
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : ‖unflatten (w, 0)‖ ^ 2 = (13 / 5 - 5 * ‖w‖ ^ 2) ^ 2 + ‖w‖ ^ 2 := by
    rw [FoldModel.norm_sq, ← hsq]
    simp [unflatten]
    ring
  have hlt : ‖unflatten (w, 0)‖ ^ 2 < (3 + ρ + 5 * ρ ^ 2) ^ 2 := by
    rw [hn]
    have h2 : ‖w‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    nlinarith [sq_nonneg ‖w‖, sq_nonneg ρ]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt

/-- The vector `(0, I)` along the plane becomes `e₃` along the paraboloid. -/
theorem fderiv_unflatten_normal (w : ℂ) :
    fderiv ℝ unflatten (w, 0) (0, Complex.I) = EuclideanSpace.single 3 1 := by
  have hline : HasDerivAt (fun t : ℝ => ((w, t • Complex.I) : ℂ × ℂ)) (0, Complex.I) 0 :=
    (hasDerivAt_const (0 : ℝ) w).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Complex.I)
  have hc := ((contDiff_unflatten.differentiable (by simp)) (w, (0 : ℂ))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  refine hc.unique ?_
  have he : (unflatten ∘ fun t : ℝ => ((w, t • Complex.I) : ℂ × ℂ)) =
      fun t => unflatten (w, 0) + t • EuclideanSpace.single 3 1 := funext fun t => by
    ext j
    fin_cases j <;> simp [unflatten]
  rw [he]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add (unflatten (w, 0))

end Fold

end Lasagna

end
