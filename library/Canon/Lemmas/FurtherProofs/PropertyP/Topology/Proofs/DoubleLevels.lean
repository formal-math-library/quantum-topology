/-
Level curves on the double of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LevelCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ReflectedCover

/-!
# Level curves on the double

Let a map `E` to the circle turn along the curves where `a` and `b` are `-1`.  Then the angle of the
double turns along these curves on the double, which are the doubles of the arcs between the seams.
So a map that is on them an `n`-th power of the angle times a map of the manifold has `n` times as
many points over `1` as `E`.

## Main results

* `FurtherProofs.PropertyP.IsFold.exists_vector`: the tangent vectors of the double.
* `FurtherProofs.PropertyP.TurnsAlongLevel.double`
* `FurtherProofs.PropertyP.TurnsAlongLevel.ncard_double`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured Complex
open scoped Manifold ContDiff ComplexConjugate

namespace Manifold.IsRegularZeroSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j k : ℕ} {f : Fin j → M → ℝ}

/-- A vector that the functions do not see is tangent to their zero set. -/
theorem exists_mfderiv_val_eq (h : IsRegularZeroSet I k f) (x : zeroSet f) {v : TangentSpace I x.1}
    (hv : ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x.1 v = 0) :
    letI := h.chartedSpace
    ∃ w : TangentSpace (𝓡 k) x, mfderiv (𝓡 k) I (Subtype.val : zeroSet f → M) x w = v := by
  let _ := h.chartedSpace
  have := h.isManifold
  let d : ZeroSetChart I k f x := Classical.choice (h.nonempty_zeroSetChart x)
  have hd := d.mem_retractionDomain d.mem_source
  have h1 := d.mfderiv_val_retraction hd x.2 hv
  have h2 : HasMFDerivAt (𝓡 k) I (Subtype.val : zeroSet f → M) (d.retraction x.1)
      (mfderiv (𝓡 k) I (Subtype.val : zeroSet f → M) x) := by
    rw [d.retraction_val d.mem_source]
    exact (h.contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : MDifferentiableAt I (𝓡 k) d.retraction x.1 :=
    ((h.contMDiffOn_retraction d).contMDiffAt
      (d.isOpen_retractionDomain.mem_nhds hd)).mdifferentiableAt (by simp)
  have h4 : mfderiv I I (fun y => (d.retraction y : M)) x.1 = _ :=
    (h2.comp x.1 h3.hasMFDerivAt).mfderiv
  rw [h4] at h1
  exact ⟨mfderiv I (𝓡 k) d.retraction x.1 v, h1⟩

end Manifold.IsRegularZeroSet

namespace FurtherProofs.PropertyP.IsFold

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {E : N → ℂ} {r : ℝ} (H : IsFold n E r)

/-- A vector of the manifold and a rate of the height that fit together are those of a vector of
the double. -/
theorem exists_vector (p : H.Double) {v : EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    (h : H.height p * τ + arg (-E (H.proj p)) *
      mvfderiv (𝓡 n) (fun y => arg (-E y)) (H.proj p) v = 0) :
    ∃ w : TangentSpace (𝓡 n) p, mfderiv (𝓡 n) (𝓡 n) H.proj p w = v ∧
      mvfderiv (𝓡 n) H.height p w = τ := by
  obtain ⟨w, hw⟩ := H.regularZero.isRegularZeroSet.exists_mfderiv_val_eq p
    (v := ((v, τ) : EuclideanSpace ℝ (Fin n) × ℝ)) fun l => by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      refine (H.regularZero.mfderiv_squareRootFun _ (v, τ)).trans ?_
      have h1 := H.mvfderiv_sub_squaredAngle (H.abs_arg_le p) v
      refine (congrArg (2 * H.height p * τ - ·) h1).trans ?_
      exact (show ∀ t u d : ℝ, t * τ + u * d = 0 → 2 * t * τ - -(2 * u * d) = 0 from
        fun t u d h => by linear_combination 2 * h) _ _ _ h
  have h1 := (H.regularZero.mfderiv_incl_apply p w).symm.trans hw
  exact ⟨w, congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end FurtherProofs.PropertyP.IsFold

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a b E : N → ℂ} {r : ℝ}

namespace IsFold

variable (H : IsFold 3 E r)
include H

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate of the angle from `-1` is the rate at which the map turns. -/
theorem mvfderiv_arg_neg {x : N} (hx : |arg (-E x)| ≤ r) (v : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (fun y => arg (-E y)) x v = turnRate (fun _ => v) E x := by
  have hL := (H.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x)
  rw [mvfderiv, (hasMFDerivAt_arg_neg hL.hasMFDerivAt (H.norm_eq_one x) (H.ne_one hx)).mfderiv,
    turnRate_eq_im hL]
  rfl

/-- The rate of a function of the manifold on the double. -/
theorem rateAlong_comp_proj {f : N → ℝ} {p : H.Double}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (H.proj p)) {w v : EuclideanSpace ℝ (Fin 3)}
    (hw : mfderiv (𝓡 3) (𝓡 3) H.proj p w = v) :
    rateAlong (fun _ => w) (fun y => f (H.proj y)) p = rateAlong (fun _ => v) f (H.proj p) := by
  have h1 := mfderiv_comp p hf
    (H.regularZero.contMDiff_proj.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ p)
  exact (DFunLike.congr_fun h1 w).trans (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (H.proj p)) hw)

/-- The rate at which the angle of the double turns. -/
theorem turnRate_angle {p : H.Double} {w v : EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hw : mfderiv (𝓡 3) (𝓡 3) H.proj p w = v) (hτ : mvfderiv (𝓡 3) H.height p w = τ) :
    turnRate (fun _ => w) H.angle p =
      (H.height p * turnRate (fun _ => v) E (H.proj p) - arg (-E (H.proj p)) * τ) / r ^ 2 := by
  have hr := H.mem_Ioo.1.ne'
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arg (-E y)) (H.proj p) :=
    (hasMFDerivAt_arg_neg (H.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt _ _ _ (H.proj p)).hasMFDerivAt (H.norm_eq_one _)
      (H.ne_one (H.abs_arg_le p))).mdifferentiableAt
  have hu' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arg (-E (H.proj y))) p :=
    H.contMDiff_arg.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H.height p :=
    H.regularZero.contMDiff_height.mdifferentiableAt (by simp)
  have hdiv : ∀ {u : H.Double → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u p →
      rateAlong (fun _ => w) (fun y => u y / r) p = rateAlong (fun _ => w) u p / r := fun hu =>
    DFunLike.congr_fun (((ContinuousLinearMap.id ℝ ℝ).smulRight r⁻¹).hasFDerivAt.hasMFDerivAt.comp p
      hu.hasMFDerivAt).mfderiv w
  have h1 : rateAlong (fun _ => w) (fun y => (H.angle y).im) p =
      turnRate (fun _ => v) E (H.proj p) / r := by
    rw [← H.mvfderiv_arg_neg (H.abs_arg_le p)]
    exact (hdiv hu').trans (congrArg (· / r) (H.rateAlong_comp_proj hu hw))
  have h2 : rateAlong (fun _ => w) (fun y => (H.angle y).re) p = τ / r :=
    (hdiv ht).trans (congrArg (· / r) hτ)
  rw [turnRate, h1, h2]
  simp only [angle]
  field_simp

end IsFold

/-- The angle of the double turns along the level curves. -/
theorem TurnsAlongLevel.double (h : TurnsAlongLevel a b E) (H : IsFold 3 E r) :
    TurnsAlongLevel (a ∘ H.proj) (b ∘ H.proj) H.angle where
  contMDiff_left := h.contMDiff_left.comp H.regularZero.contMDiff_proj
  contMDiff_right := h.contMDiff_right.comp H.regularZero.contMDiff_proj
  contMDiff := H.contMDiff_angle
  norm_left _ := h.norm_left _
  norm_right _ := h.norm_right _
  norm_eq_one := H.norm_angle
  surjective p hap hbp := by
    rintro ⟨α, β, γ⟩
    have him : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
        (fun y => (f y).im) (H.proj p) := fun hf =>
      (imCLM.contDiff.contMDiff.comp hf).mdifferentiableAt (by simp)
    obtain ⟨v, hv⟩ := h.surjective (H.proj p) hap hbp (α, β, H.height p * γ)
    have hE : turnRate (fun _ => v) E (H.proj p) = H.height p * γ := congrArg (fun q => q.2.2) hv
    obtain ⟨w, hw, hτ⟩ := H.exists_vector p (v := v) (τ := -(arg (-E (H.proj p)) * γ)) (by
      rw [H.mvfderiv_arg_neg (H.abs_arg_le p), hE]
      ring)
    refine ⟨w, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact (H.rateAlong_comp_proj (him h.contMDiff_left) hw).trans (congrArg Prod.fst hv)
    · exact (H.rateAlong_comp_proj (him h.contMDiff_right) hw).trans (congrArg (fun q => q.2.1) hv)
    · refine (H.turnRate_angle hw hτ).trans ?_
      rw [hE, div_eq_iff (pow_ne_zero 2 H.mem_Ioo.1.ne')]
      linear_combination γ * H.height_sq p

/-- All fibres of a local homeomorphism of a compact space to the circle have the same number of
points. -/
theorem ncard_fibre_eq {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {f : Z → Circle} (hf : IsLocalHomeomorph f) (ζ ξ : Circle) :
    {z | f z = ζ}.ncard = {z | f z = ξ}.ncard := by
  have hcov := isLocalHomeomorph_iff_isCoveringMap.1 hf
  have h := hcov.monodromy_bijective (.mk (PathConnectedSpace.somePath ζ ξ))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ h)

/-- The points over `1` on the level curves. -/
private theorem ncard_level {X : Type*} {a b G : X → ℂ} {g : {x // a x = -1 ∧ b x = -1} → Circle}
    (hg : ∀ x, (g x : ℂ) = G x) :
    {x | G x = 1 ∧ a x = -1 ∧ b x = -1}.ncard = {x | g x = 1}.ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  refine congrArg _ (Set.ext fun x =>
    ⟨fun hx => ⟨⟨x, hx.2⟩, Circle.ext ((hg _).trans hx.1), rfl⟩, ?_⟩)
  rintro ⟨x, hx, rfl⟩
  exact ⟨(hg x).symm.trans (congrArg Subtype.val hx), x.2⟩

variable [T2Space N] [CompactSpace N] {Φ : N → ℂ}

namespace TurnsAlongLevel

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The level curves form a compact space. -/
theorem compactSpace (h : TurnsAlongLevel a b E) : CompactSpace {x // a x = -1 ∧ b x = -1} :=
  isCompact_iff_compactSpace.1 (isClosed_eq h.contMDiff_left.continuous continuous_const |>.inter
    (isClosed_eq h.contMDiff_right.continuous continuous_const)).isCompact

/-- **The count on the double.** Let `G` be on the level curves of the double the `n`-th power of
the angle times a map that comes from the manifold.  Then `G` has `n` times as many points over `1`
as `E`. -/
theorem ncard_double (h : TurnsAlongLevel a b E) (H : IsFold 3 E r) {G : H.Double → ℂ}
    (hG : TurnsAlongLevel (a ∘ H.proj) (b ∘ H.proj) G) {n : ℕ} (hn : n ≠ 0)
    (hΦ : Continuous fun y => Φ (H.proj y)) (hΦ1 : ∀ y, ‖Φ (H.proj y)‖ = 1)
    (hGw : ∀ y, a (H.proj y) = -1 → b (H.proj y) = -1 → G y = Φ (H.proj y) * H.angle y ^ n) :
    {y | G y = 1 ∧ a (H.proj y) = -1 ∧ b (H.proj y) = -1}.ncard =
      {x | E x = 1 ∧ a x = -1 ∧ b x = -1}.ncard * n := by
  have := h.compactSpace
  have := hG.compactSpace
  -- the maps of the level curves to the circle
  let e : {x // a x = -1 ∧ b x = -1} → Circle := fun x =>
    ⟨E x, mem_sphere_zero_iff_norm.2 (h.norm_eq_one x)⟩
  let F : {y : H.Double // (a ∘ H.proj) y = -1 ∧ (b ∘ H.proj) y = -1} → Circle := fun y =>
    ⟨H.angle y, mem_sphere_zero_iff_norm.2 (H.norm_angle y)⟩
  let g : {y : H.Double // (a ∘ H.proj) y = -1 ∧ (b ∘ H.proj) y = -1} → Circle := fun y =>
    ⟨G y, mem_sphere_zero_iff_norm.2 (hG.norm_eq_one y)⟩
  let w : {y : H.Double // (a ∘ H.proj) y = -1 ∧ (b ∘ H.proj) y = -1} → Circle := fun y =>
    ⟨Φ (H.proj y), mem_sphere_zero_iff_norm.2 (hΦ1 y)⟩
  let τ : {y : H.Double // (a ∘ H.proj) y = -1 ∧ (b ∘ H.proj) y = -1} →
      {y : H.Double // (a ∘ H.proj) y = -1 ∧ (b ∘ H.proj) y = -1} := fun y =>
    ⟨H.regularZero.reflection y, y.2⟩
  have he : IsLocalHomeomorph e := h.isLocalHomeomorph fun _ => rfl
  have hF : IsLocalHomeomorph F := (h.double H).isLocalHomeomorph fun _ => rfl
  have hg : IsLocalHomeomorph g := hG.isLocalHomeomorph fun _ => rfl
  have hrefl : ∀ y, H.angle (H.regularZero.reflection y) = -conj (H.angle y) := H.angle_reflection
  have h1 : {y | g y = 1}.ncard = {y | F y = Circle.exp (Real.pi / 2)}.ncard * n := by
    refine ncard_eq_mul_of_reflection (τ := τ) (w := w) hF ?_ (fun y => ?_) (fun y => ?_)
      (fun y hy => ?_) ?_ (fun y => rfl) hn hg (fun y => Circle.ext (hGw y y.2.1 y.2.2)) _
    · exact (H.regularZero.reflection.continuous.comp continuous_subtype_val).subtype_mk _
    · exact Subtype.ext (H.regularZero.ext_double rfl (neg_neg _))
    · exact Circle.ext ((hrefl y).trans (by rw [Circle.coe_neg, Circle.coe_inv_eq_conj]))
    · have h2 : -conj (H.angle y) = H.angle y := (hrefl y).symm.trans (congrArg Subtype.val hy)
      have h3 : H.height y / r = 0 := by
        have := congrArg re h2
        simp only [neg_re, conj_re, IsFold.angle] at this
        linarith
      have h4 : H.height y = 0 := (div_eq_zero_iff.1 h3).resolve_right H.mem_Ioo.1.ne'
      exact Subtype.ext (H.regularZero.ext_double rfl
        ((congrArg Neg.neg h4).trans (neg_zero.trans h4.symm)))
    · exact (hΦ.comp continuous_subtype_val).subtype_mk _
  -- the points of the double over `i` are the points at the angle `r`
  have hr := H.mem_Ioo
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = I := by
    rw [Circle.coe_exp]
    exact_mod_cast exp_pi_div_two_mul_I
  have h2 : {y | F y = Circle.exp (Real.pi / 2)}.ncard = {x | e x = -Circle.exp r}.ncard := by
    refine ncard_congr (fun y _ => ⟨H.proj y, y.2⟩) (fun y hy => Circle.ext ?_)
      (fun y y' hy hy' hp => ?_) fun x hx => ?_
    · have h3 : H.angle y = I := (congrArg Subtype.val hy).trans hi
      refine (H.apply_proj y).trans ?_
      rw [h3, I_im, Circle.coe_neg, Circle.coe_exp, ofReal_one, mul_one]
    · have h3 : H.angle y = H.angle y' := congrArg Subtype.val (hy.trans hy'.symm : F y = F y')
      have h4 : H.height y / r = H.height y' / r := congrArg re h3
      exact Subtype.ext (H.regularZero.ext_double (congrArg Subtype.val hp)
        ((div_left_inj' hr.1.ne').1 h4))
    · have h3 : -E x = exp (r * I) := by
        rw [show E x = -Circle.exp r from congrArg Subtype.val hx, Circle.coe_exp, neg_neg]
      have h4 : arg (-E x) = r := by
        rw [h3, arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2]⟩
      refine ⟨⟨H.pointOf x 0 (by rw [h4]; ring), x.2⟩, Circle.ext ?_, Subtype.ext rfl⟩
      refine Eq.trans ?_ hi.symm
      exact Complex.ext (zero_div r) ((congrArg (· / r) h4).trans (div_self hr.1.ne'))
  exact (ncard_level (a := a ∘ H.proj) (b := b ∘ H.proj) (G := G) (g := g) fun _ => rfl).trans
    (h1.trans (by rw [h2, ncard_level (g := e) fun _ => rfl, ncard_fibre_eq he _ 1]))

end TurnsAlongLevel

end FurtherProofs.PropertyP
