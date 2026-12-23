/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.EquivariantRegular
import Canon.Lemmas.Knot.RotationSymmetryLift
import Canon.Lemmas.Diagram.OfLink

/-!
# Equivariant isotopy to a regular projection, and the quotient

A rotation invariant link is isotopic through invariant links to one with regular projection, by
lifted shears; these keep the linking number with the axis and shear the quotient.  A rotation
invariant link of prime period has a quotient.

## Main results

* `Knot.Link.isRotationInvariant_of_symmetry`, `Knot.Link.isRotationQuotient_of_projection`:
  invariance and quotient from changes of parameter.
* `Knot.Link.axisLinkingNumber_eq_of_rootShear`: a lifted shear keeps the linking number with the
  axis.
* `Knot.Link.IsRotationInvariant.exists_regular`: equivariant general position.
* `Knot.Link.IsRotationInvariant.exists_quotient`: the quotient link exists.
* `Knot.Link.exists_isotopic_shear`: a sheared link is isotopic to the link.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The factor of a lifted shear along a curve off the axis is the exponential of a smooth
function of the point. -/
theorem exists_log_rootFactor {p : ℕ} {a : ℂ}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) (h0 : ∀ t, horiz (c t) ≠ 0)
    (ha : ∀ t, ‖(c t 2 : ℂ) * a / horiz (c t) ^ p‖ < 1) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧
      (∀ t, horiz (rootShear p a (c t)) = horiz (c t) * Complex.exp (g t)) ∧
      ∀ s t, c s = c t → g s = g t := by
  set b : ℝ → ℂ := fun t => 1 - (c t 2 : ℂ) * a / horiz (c t) ^ p with hb
  have hbs : ∀ t, b t ∈ Complex.slitPlane := fun t => one_sub_mem_slitPlane (ha t)
  refine ⟨fun t => Complex.log (b t) * (1 / (p : ℂ)), ?_, fun t => ?_, fun s t h => by
    simp only [hb, h]⟩
  · refine ContDiff.mul ?_ contDiff_const
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    have hb' : ContDiffAt ℝ ∞ b t :=
      contDiffAt_const.sub (((Complex.ofRealCLM.contDiff.contDiffAt.comp t
        ((EuclideanSpace.proj (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp t hc.contDiffAt)).mul
            contDiffAt_const).mul
        (((horiz.contDiff.contDiffAt.comp t hc.contDiffAt).pow p).inv (pow_ne_zero _ (h0 t))))
    exact ContDiffAt.comp (g := Complex.log) t
      (((analyticAt_clog (hbs t)).contDiffAt (n := ∞)).restrict_scalars ℝ) hb'
  · rw [horiz_rootShear, rootFactor,
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hbs t))]

/-- The winding density about the vertical axis in the horizontal coordinate. -/
theorem winding_density_eq {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) :
    (c t 0 * deriv c t 1 - c t 1 * deriv c t 0) / (c t 0 ^ 2 + c t 1 ^ 2) =
      (deriv (fun u => horiz (c u)) t / horiz (c t)).im := by
  have h : HasDerivAt (fun u => horiz (c u)) (horiz (deriv c t)) t :=
    horiz.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  rw [h.deriv, Complex.div_im,
    Complex.normSq_apply, horiz_re, horiz_re, horiz_im, horiz_im]
  ring

namespace Link

variable {n p : ℕ}

/-- Changes of parameter carrying a link to itself give invariance. -/
theorem isRotationInvariant_of_symmetry (hp : 1 < p)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hoff : ∀ i t, horiz (L i t) ≠ 0)
    {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hsym : ∀ i t, Knot.rotZ (2 * Real.pi / p) (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t) :
    L.IsRotationInvariant p := by
  refine ⟨hp, fun i t => (horiz_ne_zero_iff _).1 (hoff i t), fun i t =>
    ⟨π i, φ i t, hsym i t, deriv (φ i) t, hpos i t, ?_⟩⟩
  rw [show (fun u => axisTurnBy p (L i u)) = fun u => L (π i) (φ i u) from funext (hsym i)]
  exact ((((L.contDiff (π i)).differentiable (by simp)) _).hasDerivAt.scomp t
    (hφ i t).hasDerivAt).deriv

/-- A projection with increasing changes of parameter makes a quotient. -/
theorem isRotationQuotient_of_projection {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsRotationInvariant p)
    {κ : Fin n → Fin m} {ψ : Fin n → ℝ → ℝ} (hκ : Function.Surjective κ)
    (hq : ∀ i t, axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (hψpos : ∀ i t, 0 < deriv (ψ i) t)
    (hψsurj : ∀ i, Function.Surjective (ψ i)) : L.IsRotationQuotient p L' := by
  refine ⟨hL, ?_, fun i t j s h => ⟨deriv (ψ i) t, hψpos i t, ?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨c, y, rfl⟩ := Set.mem_iUnion.1 hx
      obtain ⟨i, rfl⟩ := hκ c
      obtain ⟨t, rfl⟩ := hψsurj i y
      exact ⟨L i t, Set.mem_iUnion.2 ⟨i, t, rfl⟩, (axisPower_eq_axisPow p _).trans (hq i t)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨κ i, ψ i t, ((axisPower_eq_axisPow p _).trans (hq i t)).symm⟩
  · rw [axisPower_eq_axisPow, hq] at h
    obtain ⟨rfl, e, he⟩ := L'.injective h
    have hds : deriv (L' (κ i)) s = deriv (L' (κ i)) (ψ i t) := by
      rw [sub_eq_iff_eq_add'.1 he, (deriv_periodic_of_periodic (L'.periodic _)).int_mul e]
    rw [show (fun u => axisPower p (L i u)) = fun u => L' (κ i) (ψ i u) from
      funext fun u => (axisPower_eq_axisPow p _).trans (hq i u), hds]
    exact ((((L'.contDiff _).differentiable (by simp)) _).hasDerivAt.scomp t
      (hψ i t).hasDerivAt).deriv

/-- A lifted shear keeps the linking number with the axis. -/
theorem axisLinkingNumber_eq_of_rootShear
    {L L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : ∀ i t, horiz (L i t) ≠ 0) {a : ℂ}
    (ha : ∀ i t, ‖(L i t 2 : ℂ) * a / horiz (L i t) ^ p‖ < 1)
    (h₁ : ∀ i t, L₁ i t = rootShear p a (L i t)) :
    L₁.axisLinkingNumber = L.axisLinkingNumber := by
  have hL₁ : ∀ i t, horiz (L₁ i t) ≠ 0 := fun i t => by
    rw [h₁]
    exact horiz_rootShear_ne_zero (hL i t) (ha i t)
  rw [axisLinkingNumber, axisLinkingNumber, if_pos fun i t => (horiz_ne_zero_iff _).1 (hL₁ i t),
    if_pos fun i t => (horiz_ne_zero_iff _).1 (hL i t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, hg, hg1, hg2⟩ := exists_log_rootFactor (p := p) (a := a) (L.contDiff i) (hL i) (ha i)
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable (by simp) t).hasDerivAt
  have hz : ∀ t, HasDerivAt (fun u => horiz (L i u)) (deriv (fun u => horiz (L i u)) t) t :=
    fun t => ((horiz.contDiff.comp (L.contDiff i)).differentiable (n := ∞) (by simp) t).hasDerivAt
  have hpt : ∀ t, (L₁ i t 0 * deriv (L₁ i) t 1 - L₁ i t 1 * deriv (L₁ i) t 0) /
      (L₁ i t 0 ^ 2 + L₁ i t 1 ^ 2) =
      (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) /
        (L i t 0 ^ 2 + L i t 1 ^ 2) + (deriv g t).im := by
    intro t
    rw [winding_density_eq ((L₁.contDiff i).differentiable (by simp) t),
      winding_density_eq ((L.contDiff i).differentiable (by simp) t), ← Complex.add_im]
    congr 1
    have h := ((hz t).mul (hd t).cexp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => (congrArg horiz (h₁ i u)).trans (hg1 u))
    rw [h.deriv, h₁, hg1]
    field_simp [hL i t, Complex.exp_ne_zero]
  have hzero : (∫ t in (0 : ℝ)..(2 * Real.pi), (deriv g t).im) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (g t).im)
      (f' := fun t => (deriv g t).im)
      (fun t _ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t))
      ((Complex.continuous_im.comp (hg.continuous_deriv (by simp))).intervalIntegrable _ _),
      hg2 (2 * Real.pi) 0 (by simpa using L.periodic i 0), sub_self]
  have hcw : Continuous fun t => (deriv (fun u => horiz (L i u)) t / horiz (L i t)).im :=
    Complex.continuous_im.comp (((horiz.contDiff.comp (L.contDiff i)).continuous_deriv
      (n := ∞) (by simp)).div (horiz.continuous.comp (L.contDiff i).continuous) (hL i))
  have hI : IntervalIntegrable (fun t => (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) /
      (L i t 0 ^ 2 + L i t 1 ^ 2)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hcw.congr fun t => (winding_density_eq
      ((L.contDiff i).differentiable (by simp) t)).symm).intervalIntegrable _ _
  have hI' : IntervalIntegrable (fun t => (deriv g t).im) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_im.comp (hg.continuous_deriv (by simp))).intervalIntegrable _ _
  simp only [hpt]
  rw [intervalIntegral.integral_add hI hI', hzero, add_zero]

/-- **Equivariant general position** of a rotation invariant link, with what it does to the
linking number with the axis and to the image downstairs. -/
theorem IsRotationInvariant.exists_regular {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsRotationInvariant p) :
    ∃ (w : ℂ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PlaneDiagram n),
      L.RotationIsotopic p L₁ ∧ D.IsProjectionOf L₁ ∧
      L₁.axisLinkingNumber = L.axisLinkingNumber ∧
      ∀ i t, axisPow p (L₁ i t) =
        RegularProjection.shear (ofHoriz (w, 0)) 1 (axisPow p (L i t)) := by
  have hp : p ≠ 0 := (Nat.zero_lt_of_lt hL.1).ne'
  obtain ⟨π, φ, hsym, hφ, hpos, -⟩ := hL.exists_symmetry
  have hoff : ∀ i t, horiz (L i t) ≠ 0 := fun i t => (horiz_ne_zero_iff _).2 (hL.2.1 i t)
  obtain ⟨w, L₁, ⟨F, hF, hF0, hF1, hFu⟩, happ, -, h1, h2, h3⟩ :=
    exists_isotopic_rootShear_regular hp L hoff
  refine ⟨w, L₁, Diagram.PlaneDiagram.ofLink L₁ h1 h2 h3, ⟨F, hF, hF0, hF1, fun u => ?_⟩,
    Diagram.PlaneDiagram.isProjectionOf_ofLink L₁ h1 h2 h3, ?_, fun i t => ?_⟩
  · obtain ⟨a, ha⟩ := hFu u
    refine isRotationInvariant_of_symmetry hL.1 (F u) (fun i t => ?_) (π := π) (φ := φ)
      (fun i t => ?_) (fun i => (hφ i).differentiable (by simp)) hpos
    · rw [(ha i t).1]
      exact horiz_rootShear_ne_zero (hoff i t) (ha i t).2
    · rw [(ha i t).1, (ha _ _).1, ← hsym, rootShear_rotZ (exp_two_pi_div_pow hp)]
  · obtain ⟨a, ha⟩ := hFu 1
    exact axisLinkingNumber_eq_of_rootShear hoff (fun i t => (ha i t).2)
      fun i t => hF1 ▸ (ha i t).1
  · refine eq_of_horiz_eq ?_ ?_
    · rw [horiz_axisPow, happ, horiz_rootShear_pow hp _ (hoff i t),
        RegularProjection.shear_apply, map_sub, map_smul, map_smul, horiz_axisPow,
        axisPow_apply_two, horiz_ofHoriz, one_smul, Complex.real_smul]
    · simp [RegularProjection.shear_apply, axisPow_apply_two, happ, rootShear_apply_two]

/-- The quotient of a rotation invariant link of prime period exists. -/
theorem IsRotationInvariant.exists_quotient {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hp : p.Prime) (hL : L.IsRotationInvariant p) :
    ∃ (m : ℕ) (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), L.IsRotationQuotient p L' := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.exists_symmetry
  obtain ⟨m, L', κ, ψ, hκ, -, -, hq, hψ⟩ := exists_quotient_link hp (exp_two_pi_div_pow hp.ne_zero)
    (exp_two_pi_div_ne_one hp.one_lt) (fun i t => (horiz_ne_zero_iff _).2 (hL.2.1 i t)) hsym hφ
    hpos hper
  exact ⟨m, L', isRotationQuotient_of_projection hL hκ hq
    (fun i => (hψ i).1.differentiable (by simp)) (fun i => (hψ i).2.1) fun i => (hψ i).2.2.1⟩

/-- A link is isotopic to its image under a shear along a horizontal vector. -/
theorem exists_isotopic_shear (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) :
    ∃ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L₁ ∧ ∀ i t, L₁ i t = RegularProjection.shear w 1 (L i t) := by
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u i t => RegularProjection.shear w u (L i t) with hΓ
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => L i q.2 := (L.contDiff i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => RegularProjection.coord 2 (L i q.2) :=
      (RegularProjection.coord 2).contDiff.comp h1
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        L i q.2 - q.1 • (RegularProjection.coord 2 (L i q.2) • w) :=
      h1.sub (contDiff_fst.smul (h2.smul contDiff_const))
    rwa [show (fun q : ℝ × ℝ => Γ q.1 i q.2) = fun q =>
        L i q.2 - q.1 • (RegularProjection.coord 2 (L i q.2) • w) from
      funext fun q => by simp [hΓ, RegularProjection.shear]]
  have hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun u i j s t h => L.injective (RegularProjection.shear_injective hw u h)
  have hne : ∀ u i t, deriv (Γ u i) t ≠ 0 := fun u i t h => by
    rw [show Γ u i = fun x => RegularProjection.shear w u (L i x) from rfl,
      RegularProjection.deriv_shear_comp w u ((L.contDiff i).differentiable (by simp) t)] at h
    exact L.deriv_ne_zero i t (RegularProjection.shear_injective hw u (h.trans (map_zero _).symm))
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [hΓ, L.periodic i t]
  refine ⟨ofContDiff (Γ 1) (fun i => ?_) (hper 1) (hne 1) (hinj 1),
    isotopic_of_curveFamily L _ Γ hsm (fun u _ => hper u) (fun u _ => hne u) (fun u _ => hinj u)
      (fun i t => by simp [hΓ, RegularProjection.shear]) fun i t => rfl, fun i t => rfl⟩
  exact (RegularProjection.shear w 1).contDiff.comp (L.contDiff i)

end Link

end Knot
