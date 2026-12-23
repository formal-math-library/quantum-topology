/-
Two maps near a third one, joined by a cut-off function.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece

/-!
# Near maps are joined

Two maps that are near a third one are joined by a cut-off function to one map.  The linear
combination of their values is corrected by the displacements onto a cone, so that near points of
the cone are joined in the cone.  The joined map is near the third one, with its derivatives.

## Main definitions

* `KnotContact.Gluing.join N b x y`: the joined point.

## Main results

* `KnotContact.IsRetraction.exists_jetDist_join_le`: the joined map is near the given one.
* `KnotContact.IsRetraction.exists_join_mem`: it stays on the cone.
* `KnotContact.IsRetraction.contDiffOn_join`: it is smooth.
* `KnotContact.Gluing.exists_norm_comp_sub_le`: composition with smooth maps is Lipschitz.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (IsLagrangianCone fderivWithin_scaleFibre fibreScaling fibreScaling_apply
  gradientSize relDist scaleFibre_inv_scaleFibre)

/-- Composition with a smooth map is Lipschitz on the derivatives of order at most one. -/
theorem exists_norm_comp_sub_le {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Z → F} {Ω K : Set Z}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (A : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ (S : Set ℂ) (z : ℂ) (f g : ℂ → Z) (r η : ℝ), UniqueDiffWithinAt ℝ S z →
      DifferentiableWithinAt ℝ f S z → DifferentiableWithinAt ℝ g S z → g z ∈ K → 0 ≤ r →
      r * ‖fderivWithin ℝ g S z‖ ≤ A → η ≤ ρ → ‖f z - g z‖ ≤ η →
      r * ‖fderivWithin ℝ f S z - fderivWithin ℝ g S z‖ ≤ η →
      f z ∈ Ω ∧ ‖G (f z) - G (g z)‖ ≤ M * η ∧
        r * ‖fderivWithin ℝ (fun w => G (f w)) S z - fderivWithin ℝ (fun w => G (g w)) S z‖ ≤
          M * η := by
  obtain ⟨ρ, hρ, hρΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hd := hG.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  obtain ⟨C, hC⟩ := hK.cthickening.exists_bound_of_continuousOn (hd.continuousOn.mono hρΩ)
  obtain ⟨C', hC'⟩ := hK.cthickening.exists_bound_of_continuousOn
    ((hd.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hρΩ)
  refine ⟨ρ, hρ, C' * (A + ρ) + C, fun S z f g r η hS hf hg hgK hr hA hη h0 h1 => ?_⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h0
  have hball : closedBall (g z) ρ ⊆ cthickening ρ K := closedBall_subset_cthickening hgK ρ
  have hgz : g z ∈ closedBall (g z) ρ := mem_closedBall_self hρ.le
  have hfz : f z ∈ closedBall (g z) ρ := mem_closedBall_iff_norm.2 (h0.trans hη)
  have hdG {x : Z} (hx : x ∈ closedBall (g z) ρ) : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hΩ.mem_nhds (hρΩ (hball hx)))).differentiableAt (by simp)
  have hddG {x : Z} (hx : x ∈ closedBall (g z) ρ) : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hd.contDiffAt (hΩ.mem_nhds (hρΩ (hball hx)))).differentiableAt (by simp)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hball hgz))
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' _ (hball hgz))
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ _).trans hA
  have e1 : ‖G (f z) - G (g z)‖ ≤ C * ‖f z - g z‖ :=
    (convex_closedBall (g z) ρ).norm_image_sub_le_of_norm_fderiv_le (fun x hx => hdG hx)
      (fun x hx => hC x (hball hx)) hgz hfz
  have e2 : ‖fderiv ℝ G (f z) - fderiv ℝ G (g z)‖ ≤ C' * ‖f z - g z‖ :=
    (convex_closedBall (g z) ρ).norm_image_sub_le_of_norm_fderiv_le (fun x hx => hddG hx)
      (fun x hx => hC' x (hball hx)) hgz hfz
  refine ⟨hρΩ (hball hfz), e1.trans ?_, ?_⟩
  · have : C ≤ C' * (A + ρ) + C := by linarith [show 0 ≤ C' * (A + ρ) by positivity]
    gcongr
  have d1 : fderivWithin ℝ (fun w => G (f w)) S z =
      (fderiv ℝ G (f z)).comp (fderivWithin ℝ f S z) :=
    ((hdG hfz).hasFDerivAt.comp_hasFDerivWithinAt z hf.hasFDerivWithinAt).fderivWithin hS
  have d2 : fderivWithin ℝ (fun w => G (g w)) S z =
      (fderiv ℝ G (g z)).comp (fderivWithin ℝ g S z) :=
    ((hdG hgz).hasFDerivAt.comp_hasFDerivWithinAt z hg.hasFDerivWithinAt).fderivWithin hS
  rw [d1, d2]
  set a := fderivWithin ℝ f S z
  set b := fderivWithin ℝ g S z
  have e3 : (fderiv ℝ G (f z)).comp a - (fderiv ℝ G (g z)).comp b =
      (fderiv ℝ G (f z) - fderiv ℝ G (g z)).comp a + (fderiv ℝ G (g z)).comp (a - b) := by
    ext v
    simp
  have e4 : r * ‖a‖ ≤ A + ρ := by
    have : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by simpa using norm_add_le b (a - b)
    nlinarith
  calc r * ‖(fderiv ℝ G (f z)).comp a - (fderiv ℝ G (g z)).comp b‖
      ≤ r * (C' * η * ‖a‖ + C * ‖a - b‖) := by
        rw [e3]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))) hr
        · exact mul_le_mul_of_nonneg_right (e2.trans (by gcongr)) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right (hC _ (hball hgz)) (norm_nonneg _)
    _ = C' * η * (r * ‖a‖) + C * (r * ‖a - b‖) := by ring
    _ ≤ C' * η * (A + ρ) + C * η := by gcongr
    _ = (C' * (A + ρ) + C) * η := by ring


/-- The point `x` for `b = 1` and `y` for `b = 0`, and in general a point of the cone of `N`, if `x`
and `y` are points of the cone near each other. -/
def join (N : Phase → Phase) (b : ℝ) (x y : Phase) : Phase :=
  b • x + (1 - b) • y + (N (b • x + (1 - b) • y) - (b • N x + (1 - b) • N y))

variable {L : Set Phase} {N : Phase → Phase} {b : ℝ} {x y : Phase}

theorem join_one : join N 1 x y = x := by
  simp [join]

theorem join_zero : join N 0 x y = y := by
  simp [join]

theorem join_self : join N b x x = x := by
  simp [join, ← add_smul]

theorem join_scaleFibre (hN : IsRetraction L N) {c : ℝ} (hc : 0 < c) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0)
    (h : (b • x + (1 - b) • y).2 ≠ 0) :
    join N b (scaleFibre c x) (scaleFibre c y) = scaleFibre c (join N b x y) := by
  have h1 : b • scaleFibre c x + (1 - b) • scaleFibre c y = scaleFibre c (b • x + (1 - b) • y) := by
    simp only [← fibreScaling_apply, map_add, map_smul]
  rw [join, h1, hN.map_scale _ h c hc, hN.map_scale _ hx c hc, hN.map_scale _ hy c hc, join]
  simp only [← fibreScaling_apply, map_add, map_sub, map_smul]

/-- The triples at which joining is smooth. -/
private def joinDomain : Set (ℝ × Phase × Phase) :=
  {a | a.2.1.2 ≠ 0 ∧ a.2.2.2 ≠ 0 ∧ (a.1 • a.2.1 + (1 - a.1) • a.2.2).2 ≠ 0}

private theorem isOpen_joinDomain : IsOpen joinDomain :=
  (isOpen_ne_fun (by fun_prop) continuous_const).inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))

private theorem contDiffOn_joinDomain (hN : IsRetraction L N) :
    ContDiffOn ℝ ∞ (fun a : ℝ × Phase × Phase => join N a.1 a.2.1 a.2.2) joinDomain := by
  have h1 : ContDiff ℝ ∞ fun a : ℝ × Phase × Phase => a.1 • a.2.1 + (1 - a.1) • a.2.2 := by fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun a : ℝ × Phase × Phase => N (a.1 • a.2.1 + (1 - a.1) • a.2.2))
    joinDomain := hN.contDiffOn.comp h1.contDiffOn fun a ha => ha.2.2
  have h3 : ContDiffOn ℝ ∞ (fun a : ℝ × Phase × Phase => N a.2.1) joinDomain :=
    hN.contDiffOn.comp (by fun_prop) fun a ha => ha.1
  have h4 : ContDiffOn ℝ ∞ (fun a : ℝ × Phase × Phase => N a.2.2) joinDomain :=
    hN.contDiffOn.comp (by fun_prop) fun a ha => ha.2.1
  exact h1.contDiffOn.add (h2.sub ((contDiff_fst.contDiffOn.smul h3).add
    ((contDiff_const.sub contDiff_fst).contDiffOn.smul h4)))


/-- The size of a linear map whose covectors are scaled. -/
private theorem norm_fibreScaling_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (a : E →L[ℝ] Phase) :
    ‖(fibreScaling c).comp a‖ ≤ ‖(ContinuousLinearMap.fst ℝ Space Space).comp a‖ +
        c * ‖(ContinuousLinearMap.snd ℝ Space Space).comp a‖ ∧
      ‖(ContinuousLinearMap.fst ℝ Space Space).comp a‖ +
        c * ‖(ContinuousLinearMap.snd ℝ Space Space).comp a‖ ≤ 2 * ‖(fibreScaling c).comp a‖ := by
  have h1 : (ContinuousLinearMap.fst ℝ Space Space).comp a =
      (ContinuousLinearMap.fst ℝ Space Space).comp ((fibreScaling c).comp a) := by
    ext v : 1
    rfl
  have h2 : c * ‖(ContinuousLinearMap.snd ℝ Space Space).comp a‖ =
      ‖(ContinuousLinearMap.snd ℝ Space Space).comp ((fibreScaling c).comp a)‖ := by
    rw [show (ContinuousLinearMap.snd ℝ Space Space).comp ((fibreScaling c).comp a) =
      c • (ContinuousLinearMap.snd ℝ Space Space).comp a from rfl, norm_smul,
      Real.norm_of_nonneg hc.le]
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => max_le ?_ ?_
    · refine (((ContinuousLinearMap.fst ℝ Space Space).comp a).le_opNorm v).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    · refine (((ContinuousLinearMap.snd ℝ Space Space).comp
        ((fibreScaling c).comp a)).le_opNorm v).trans ?_
      rw [h2]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
  · rw [h2, h1, two_mul]
    exact add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)))

private theorem mul_norm_prod_le {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {r A : ℝ}
    (hr : 0 ≤ r) {f : E →L[ℝ] F} {g : E →L[ℝ] F'} (hf : r * ‖f‖ ≤ A) (hg : r * ‖g‖ ≤ A) :
    r * ‖f.prod g‖ ≤ A := by
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, mul_max_of_nonneg _ _ hr]
  exact max_le hf hg

theorem jetDist_nonneg {r : ℝ} (hr : 0 ≤ r) {y u : ℂ → Phase} {z : ℂ} : 0 ≤ jetDist r y u z := by
  unfold jetDist relDist
  positivity

/-- The distance of two points after the covectors are scaled. -/
theorem norm_fibreScaling_sub_le_relDist (x y : Phase) :
    ‖fibreScaling ‖y.2‖⁻¹ x - fibreScaling ‖y.2‖⁻¹ y‖ ≤ relDist x y := by
  rw [← map_sub]
  refine max_le (le_add_of_nonneg_right (by positivity)) ?_
  change ‖‖y.2‖⁻¹ • (x.2 - y.2)‖ ≤ _
  rw [norm_smul, norm_inv, norm_norm]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- The distance of two maps with their derivatives, after the covectors are scaled. -/
theorem norm_fibreScaling_le_jetDist {r : ℝ} (hr : 0 ≤ r) {y u : ℂ → Phase} {z : ℂ}
    (h : (y z).2 ≠ 0) :
    ‖fibreScaling ‖(y z).2‖⁻¹ (u z) - fibreScaling ‖(y z).2‖⁻¹ (y z)‖ +
      r * ‖(fibreScaling ‖(y z).2‖⁻¹).comp (fderivWithin ℝ u upperHalf z) -
        (fibreScaling ‖(y z).2‖⁻¹).comp (fderivWithin ℝ y upperHalf z)‖ ≤ jetDist r y u z := by
  have hc : 0 < ‖(y z).2‖⁻¹ := by positivity
  rw [← ContinuousLinearMap.comp_sub]
  exact add_le_add (norm_fibreScaling_sub_le_relDist _ _)
    (mul_le_mul_of_nonneg_left (norm_fibreScaling_comp hc _).1 hr)

/-- The distance of two maps with their derivatives, after the covectors are scaled. -/
theorem jetDist_le_norm_fibreScaling {r : ℝ} (hr : 0 ≤ r) {y u : ℂ → Phase} {z : ℂ}
    (h : (y z).2 ≠ 0) :
    jetDist r y u z ≤ 2 * (‖fibreScaling ‖(y z).2‖⁻¹ (u z) - fibreScaling ‖(y z).2‖⁻¹ (y z)‖ +
      r * ‖(fibreScaling ‖(y z).2‖⁻¹).comp (fderivWithin ℝ u upperHalf z) -
        (fibreScaling ‖(y z).2‖⁻¹).comp (fderivWithin ℝ y upperHalf z)‖) := by
  have hc : 0 < ‖(y z).2‖⁻¹ := by positivity
  have h2 := mul_le_mul_of_nonneg_left (norm_fibreScaling_comp hc
    (fderivWithin ℝ u upperHalf z - fderivWithin ℝ y upperHalf z)).2 hr
  rw [← ContinuousLinearMap.comp_sub, ← map_sub, jetDist, relDist, mul_add (2 : ℝ),
    mul_left_comm (2 : ℝ)]
  refine add_le_add ?_ h2
  have h1 : ‖‖(y z).2‖⁻¹ • ((u z).2 - (y z).2)‖ ≤ ‖fibreScaling ‖(y z).2‖⁻¹ (u z - y z)‖ :=
    le_max_right _ _
  rw [norm_smul, Real.norm_of_nonneg hc.le] at h1
  rw [two_mul]
  exact add_le_add (le_max_left _ _) h1

private theorem exists_norm_join_sub_le (hN : IsRetraction L N) (B A : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ z ∈ upperHalf, ∀ (b : ℂ → ℝ) (y u u' : ℂ → Phase)
      (dy du du' : ℂ →L[ℝ] Phase) (r η : ℝ), DifferentiableWithinAt ℝ b upperHalf z →
      HasFDerivWithinAt y dy upperHalf z → HasFDerivWithinAt u du upperHalf z →
      HasFDerivWithinAt u' du' upperHalf z → ‖(y z).2‖ = 1 → ‖(y z).1‖ ≤ B → 0 ≤ r →
      b z ∈ Icc (0 : ℝ) 1 → r * ‖fderivWithin ℝ b upperHalf z‖ ≤ A → r * ‖dy‖ ≤ A → η ≤ ρ →
      ‖u z - y z‖ + r * ‖du - dy‖ ≤ η → ‖u' z - y z‖ + r * ‖du' - dy‖ ≤ η →
      (u z).2 ≠ 0 ∧ (u' z).2 ≠ 0 ∧ (b z • u z + (1 - b z) • u' z).2 ≠ 0 ∧
        ‖join N (b z) (u z) (u' z) - y z‖ +
          r * ‖fderivWithin ℝ (fun w => join N (b w) (u w) (u' w)) upperHalf z - dy‖ ≤ M * η := by
  set K : Set (ℝ × Phase × Phase) := (fun a : ℝ × Phase => (a.1, a.2, a.2)) ''
    (Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : Space) B ×ˢ sphere (0 : Space) 1)) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_sphere _ _))).image (by fun_prop)
  have hK' : K ⊆ joinDomain := by
    rintro _ ⟨a, ⟨-, -, ha⟩, rfl⟩
    have h : a.2.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 ha]; simp)
    exact ⟨h, h, by simpa [← add_smul] using h⟩
  obtain ⟨ρ, hρ, M, hM⟩ :=
    exists_norm_comp_sub_le isOpen_joinDomain (contDiffOn_joinDomain hN) hK hK' A
  refine ⟨ρ, hρ, 2 * M, fun z hz b y u u' dy du du' r η hb hy hu hu' h0 hB hr hb1 hbA hyA hη
    h1 h2 => ?_⟩
  have hS : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz
  have hf := hb.hasFDerivWithinAt.prodMk (hu.prodMk hu')
  have hg := hb.hasFDerivWithinAt.prodMk (hy.prodMk hy)
  have key := hM upperHalf z _ _ r η hS hf.differentiableWithinAt hg.differentiableWithinAt
    ⟨(b z, y z), ⟨hb1, mem_closedBall_zero_iff.2 hB, mem_sphere_zero_iff_norm.2 h0⟩, rfl⟩ hr
  rw [hf.fderivWithin hS, hg.fderivWithin hS] at key
  have hη0 : 0 ≤ η := (by positivity : (0 : ℝ) ≤ _).trans h1
  have k0 {d : ℂ →L[ℝ] Phase} : 0 ≤ r * ‖d - dy‖ := by positivity
  have k1 : ‖(b z, u z, u' z) - (b z, y z, y z)‖ ≤ η := by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self]
    exact max_le (norm_zero.trans_le hη0) (max_le ((le_add_of_nonneg_right k0).trans h1)
      ((le_add_of_nonneg_right k0).trans h2))
  have k2 : r * ‖(fderivWithin ℝ b upperHalf z).prod (du.prod du') -
      (fderivWithin ℝ b upperHalf z).prod (dy.prod dy)‖ ≤ η := by
    rw [show (fderivWithin ℝ b upperHalf z).prod (du.prod du') -
      (fderivWithin ℝ b upperHalf z).prod (dy.prod dy) =
        (0 : ℂ →L[ℝ] ℝ).prod ((du - dy).prod (du' - dy)) by ext v : 1; simp]
    refine mul_norm_prod_le hr (by rwa [norm_zero, mul_zero]) (mul_norm_prod_le hr ?_ ?_)
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans h1
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans h2
  obtain ⟨⟨m1, m2, m3⟩, n1, n2⟩ :=
    key (mul_norm_prod_le hr hbA (mul_norm_prod_le hr hyA hyA)) hη k1 k2
  simp only [join_self, hy.fderivWithin hS] at n1 n2
  exact ⟨m1, m2, m3, by linarith⟩

/-- **Near maps are joined.**  If `u` and `u'` are near `y`, and the function `b` varies slowly, the
joined map is near `y`. -/
theorem _root_.KnotContact.IsRetraction.exists_jetDist_join_le (hN : IsRetraction L N) (B A : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ z ∈ upperHalf, ∀ (b : ℂ → ℝ) (y u u' : ℂ → Phase) (r η : ℝ),
      DifferentiableWithinAt ℝ b upperHalf z → DifferentiableWithinAt ℝ y upperHalf z →
      DifferentiableWithinAt ℝ u upperHalf z → DifferentiableWithinAt ℝ u' upperHalf z →
      (y z).2 ≠ 0 → ‖(y z).1‖ ≤ B → 0 ≤ r → b z ∈ Icc (0 : ℝ) 1 →
      r * ‖fderivWithin ℝ b upperHalf z‖ ≤ A → r * gradientSize upperHalf y z ≤ A → η ≤ ρ →
      jetDist r y u z ≤ η → jetDist r y u' z ≤ η →
      (u z).2 ≠ 0 ∧ (u' z).2 ≠ 0 ∧ (b z • u z + (1 - b z) • u' z).2 ≠ 0 ∧
        jetDist r y (fun w => join N (b w) (u w) (u' w)) z ≤ M * η := by
  obtain ⟨ρ, hρ, M, hM⟩ := exists_norm_join_sub_le hN B A
  refine ⟨ρ, hρ, 2 * M, fun z hz b y u u' r η hb hy hu hu' h0 hB hr hb1 hbA hyA hη h1 h2 => ?_⟩
  have hc : 0 < ‖(y z).2‖⁻¹ := by positivity
  have hS : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz
  have h3 := norm_fibreScaling_le_jetDist hr h0 (u := u)
  have h4 := norm_fibreScaling_le_jetDist hr h0 (u := u')
  have h5 := jetDist_le_norm_fibreScaling hr h0 (u := fun w => join N (b w) (u w) (u' w))
  have hy1 : ‖(fibreScaling ‖(y z).2‖⁻¹ (y z)).2‖ = 1 := by
    change ‖‖(y z).2‖⁻¹ • (y z).2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hgA : r * ‖(fibreScaling ‖(y z).2‖⁻¹).comp (fderivWithin ℝ y upperHalf z)‖ ≤ A :=
    (mul_le_mul_of_nonneg_left (norm_fibreScaling_comp hc _).1 hr).trans hyA
  generalize ‖(y z).2‖⁻¹ = c at *
  have hsd {v : ℂ → Phase} (hv : DifferentiableWithinAt ℝ v upperHalf z) :
      HasFDerivWithinAt (fun w => fibreScaling c (v w))
        ((fibreScaling c).comp (fderivWithin ℝ v upperHalf z)) upperHalf z :=
    (fibreScaling c).hasFDerivAt.comp_hasFDerivWithinAt z hv.hasFDerivWithinAt
  obtain ⟨m1, m2, m3, m4⟩ := hM z hz b _ _ _ _ _ _ r η hb (hsd hy) (hsd hu) (hsd hu') hy1 hB hr hb1
    hbA hgA hη (h3.trans h1) (h4.trans h2)
  have hne {x : Phase} (h : (fibreScaling c x).2 ≠ 0) : x.2 ≠ 0 := fun h' => h <| by
    change c • x.2 = 0
    rw [h', smul_zero]
  have q1 := hne m1
  have q2 := hne m2
  rw [← map_smul, ← map_smul, ← map_add] at m3
  have q3 := hne m3
  refine ⟨q1, q2, q3, h5.trans ?_⟩
  have hev : ∀ᶠ w in 𝓝[upperHalf] z, join N (b w) (fibreScaling c (u w)) (fibreScaling c (u' w)) =
      fibreScaling c (join N (b w) (u w) (u' w)) := by
    filter_upwards [hu.continuousWithinAt.snd.eventually_ne q1,
      hu'.continuousWithinAt.snd.eventually_ne q2,
      ((hb.continuousWithinAt.smul hu.continuousWithinAt).add
        ((continuousWithinAt_const.sub hb.continuousWithinAt).smul
          hu'.continuousWithinAt)).snd.eventually_ne q3] with w w1 w2 w3
    exact join_scaleFibre hN hc w1 w2 w3
  have he := hev.self_of_nhdsWithin hz
  rw [he, Filter.EventuallyEq.fderivWithin_eq hev he] at m4
  have g1 : fderivWithin ℝ (fun w => fibreScaling c (join N (b w) (u w) (u' w))) upperHalf z =
      (fibreScaling c).comp (fderivWithin ℝ (fun w => join N (b w) (u w) (u' w)) upperHalf z) :=
    fderivWithin_scaleFibre hc hS
  rw [g1] at m4
  linarith

/-- Near points of the cone are joined in the cone. -/
theorem _root_.KnotContact.IsRetraction.exists_join_mem (hN : IsRetraction L N)
    (hL : IsLagrangianCone L) (B : ℝ) :
    ∃ ρ > 0, ∀ p ∈ L, ‖p.1‖ ≤ B → ∀ x ∈ L, ∀ y ∈ L, ∀ b ∈ Icc (0 : ℝ) 1, relDist x p ≤ ρ →
      relDist y p ≤ ρ → join N b x y ∈ L := by
  set K : Set Phase := closure L ∩ closedBall (0 : Space) B ×ˢ sphere (0 : Space) 1 with hKdef
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_left isClosed_closure
  have hne {x : Phase} (hx : x ∈ K) : x.2 ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hx.2.2]; simp)
  set U : Set Phase := interior {x | x + N x ∈ L} ∩ {x | x.2 ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_interior.inter (isOpen_ne_fun continuous_snd continuous_const)
  have hKU : K ⊆ U := fun x hx => ⟨mem_interior_iff_mem_nhds.2
    (hN.add_mem x (hL.mem_of_mem_closure x hx.1 (hne hx))), hne hx⟩
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨ρ, hρ, fun p hp hpB x hx y hy b hb hxp hyp => ?_⟩
  have hp0 : p.2 ≠ 0 := hL.subset hp
  have hc : 0 < ‖p.2‖⁻¹ := by positivity
  have h1 := (norm_fibreScaling_sub_le_relDist x p).trans hxp
  have h2 := (norm_fibreScaling_sub_le_relDist y p).trans hyp
  have hpK : fibreScaling ‖p.2‖⁻¹ p ∈ K := by
    refine ⟨subset_closure (hL.scale_mem p hp _ hc), mem_closedBall_zero_iff.2 hpB,
      mem_sphere_zero_iff_norm.2 ?_⟩
    change ‖‖p.2‖⁻¹ • p.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
  generalize ‖p.2‖⁻¹ = c at *
  have h3 : fibreScaling c (b • x + (1 - b) • y) ∈ U := by
    refine hρU (closedBall_subset_cthickening hpK ρ ?_)
    rw [map_add, map_smul, map_smul]
    exact convex_closedBall _ ρ (mem_closedBall_iff_norm.2 h1) (mem_closedBall_iff_norm.2 h2) hb.1
      (sub_nonneg.2 hb.2) (add_sub_cancel b 1)
  have h4 : (b • x + (1 - b) • y).2 ≠ 0 := fun h => h3.2 <| by
    change c • (b • x + (1 - b) • y).2 = 0
    rw [h, smul_zero]
  have h5 := interior_subset h3.1
  change scaleFibre c (b • x + (1 - b) • y) + N (scaleFibre c (b • x + (1 - b) • y)) ∈ L at h5
  rw [hN.map_scale _ h4 c hc, ← fibreScaling_apply, ← fibreScaling_apply, ← map_add] at h5
  have h6 := hL.scale_mem _ h5 c⁻¹ (inv_pos.2 hc)
  rw [fibreScaling_apply, scaleFibre_inv_scaleFibre hc.ne'] at h6
  rwa [join, hN.eq_zero x hx, hN.eq_zero y hy, smul_zero, smul_zero, add_zero, sub_zero]

/-- Smooth maps are joined smoothly. -/
theorem _root_.KnotContact.IsRetraction.contDiffOn_join (hN : IsRetraction L N) {S : Set ℂ}
    {b : ℂ → ℝ} {u u' : ℂ → Phase} (hb : ContDiffOn ℝ ∞ b S) (hu : ContDiffOn ℝ ∞ u S)
    (hu' : ContDiffOn ℝ ∞ u' S) (h : ∀ z ∈ S, (u z).2 ≠ 0 ∧ (u' z).2 ≠ 0 ∧
      (b z • u z + (1 - b z) • u' z).2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => join N (b z) (u z) (u' z)) S :=
  (contDiffOn_joinDomain hN).comp (hb.prodMk (hu.prodMk hu')) h

end KnotContact.Gluing
