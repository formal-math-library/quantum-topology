/-
What a Lagrangian solid torus that is exponentially asymptotic to a cone says about the form.
-/
import Canon.Lemmas.Geometry.Conifold.LagrangianSubspace
import Canon.Lemmas.FurtherProofs.Refutations.ConeRate.SlowForm
import Canon.Lemmas.FurtherProofs.Refutations.ConeRate.TorusTangent

/-!
# The limit along the end of a solid torus

A solid torus that is Lagrangian for the form of a slow potential and exponentially asymptotic to
the cone over a torus `Λ` of the unit cosphere bundle: far out the canonical form is exponentially
small on it, so that the form of the potential, which is not, has to vanish on the tangent planes of
`Λ`.

## Main results

* `FurtherProofs.ConeRate.exists_isLegendrianTorus`: this condition on `Λ`.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Filter Real Set
open FurtherProofs.OoguriVafa
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.ConeRate

/-- The map `Z` is a parametrisation, of period `2π` in both variables, of an embedded Legendrian
torus of the unit cosphere bundle with image `Λ`. -/
structure IsLegendrianTorus (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop where
  contDiff : ContDiff ℝ ∞ Z
  periodic : ∀ a b, Z (a + 2 * π, b) = Z (a, b) ∧ Z (a, b + 2 * π) = Z (a, b)
  injective_fderiv : ∀ x, Function.Injective (fderiv ℝ Z x)
  injective : ∀ x y, Z x = Z y →
    ∃ k l : ℤ, x.1 - y.1 = k * (2 * π) ∧ x.2 - y.2 = l * (2 * π)
  mem : ∀ x, Z x ∈ cotangentSphere ∧ ‖(Z x).2‖ = 1
  liouville : ∀ x u, liouvilleOneForm (Z x) ![fderiv ℝ Z x u] = 0
  range_eq : range Z = Λ

variable {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The canonical form vanishes on a Legendrian torus. -/
theorem IsLegendrianTorus.canonicalForm_eq_zero (h : IsLegendrianTorus Λ Z) (x u v : ℝ × ℝ) :
    canonicalForm (Z x) ![fderiv ℝ Z x u, fderiv ℝ Z x v] = 0 := by
  have hs : IsSymmSndFDerivAt ℝ Z x := h.contDiff.contDiffAt.isSymmSndFDerivAt minSmoothness_two_le
  have hd : HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) x) x :=
    ((h.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hZ : HasFDerivAt Z (fderiv ℝ Z x) x := (h.contDiff.differentiable (by simp) x).hasFDerivAt
  have key : ∀ a b : ℝ × ℝ, ⟪(fderiv ℝ Z x b).2, (fderiv ℝ Z x a).1⟫ +
      ⟪(Z x).2, (fderiv ℝ (fderiv ℝ Z) x b a).1⟫ = 0 := fun a b => by
    have h1 : HasFDerivAt (fun y => ⟪(Z y).2, (fderiv ℝ Z y a).1⟫) _ x :=
      hZ.snd.inner ℝ (hd.clm_apply (hasFDerivAt_const a x)).fst
    have h2 : (fun y => ⟪(Z y).2, (fderiv ℝ Z y a).1⟫) = fun _ => 0 := funext fun y => by
      simpa [liouvilleOneForm] using h.liouville y a
    rw [h2] at h1
    have h3 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const 0 x)) b
    simp at h3
    linarith
  rw [canonicalForm_apply]
  have h1 := key v u
  have h2 := key u v
  rw [hs.eq u v] at h1
  linarith

/-- The second derivative of the slow potential at the end of scales. -/
theorem sliceHessian_slowFamily_zero (ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ) (W a b : Fin 2 → Fin 2 → ℂ) :
    sliceHessian (slowFamily ℓ) (0, W) a b = 2 * (ℓ a * ℓ b) := by
  have h1 : (fun W => slowFamily ℓ (0, W)) = fun W => ℓ W ^ 2 := funext fun W => by
    simp [slowFamily]
  have h2 : fderiv ℝ (fun W => ℓ W ^ 2) = fun W => (2 * ℓ W) • ℓ := funext fun W =>
    (ℓ.hasFDerivAt.pow 2).fderiv.trans (by simp)
  have h3 : HasFDerivAt (fun W => (2 * ℓ W) • ℓ) ((2 • ℓ).smulRight ℓ) W := by
    have h := ((ℓ.hasFDerivAt (x := W)).const_mul 2).smul_const ℓ
    exact h.congr_fderiv (by ext; simp)
  simp only [sliceHessian, h1, h2]
  rw [h3.fderiv]
  simp [mul_assoc]

/-- The form of a bilinear form, pulled back by a smooth map `r`, depends continuously on the
bilinear form, the point and the vectors. -/
theorem continuousAt_hessianForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℝ × (Fin 2 → Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ}
    {r : E → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {τ : ℝ} {y : E} (hS : ContinuousAt S (τ, (r y).2))
    (hr : ContDiffAt ℝ ∞ r y) (a b : E) :
    ContinuousAt (fun x : ℝ × E × E × E =>
      hessianForm (S (x.1, (r x.2.1).2)) (fderiv ℝ r x.2.1) ![x.2.2.1, x.2.2.2]) (τ, y, a, b) := by
  have hy : ContinuousAt (fun x : ℝ × E × E × E => x.2.1) (τ, y, a, b) := continuousAt_snd.fst
  have hH := ContinuousAt.comp' (g := S) (f := fun x : ℝ × E × E × E => (x.1, (r x.2.1).2)) hS
    (continuousAt_fst.prodMk (ContinuousAt.comp' (g := r) hr.continuousAt hy).snd)
  have hD := ContinuousAt.comp' (g := fderiv ℝ r)
    (hr.fderiv_right (m := ∞) (by simp)).continuousAt hy
  have ha := (hD.clm_apply continuousAt_snd.snd.fst).snd
  have hb := (hD.clm_apply continuousAt_snd.snd.snd).snd
  simp only [hessianForm_apply]
  exact ((hH.clm_apply hb).clm_apply (ha.const_smul Complex.I)).sub
    ((hH.clm_apply ha).clm_apply (hb.const_smul Complex.I))

/-- The polynomial factor does not spoil exponential decay. -/
theorem tendsto_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s => (1 + s) * exp (-δ * s)) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp (tendsto_id.const_mul_atTop hδ)
  have h2 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hδ)).const_mul δ⁻¹
  refine ((h1.add h2).congr fun s => ?_).trans (by simp)
  simp only [Function.comp_apply, id, pow_zero, pow_one, one_mul, neg_mul]
  field_simp

/-- The canonical form on the velocities of the end at a level. -/
theorem slowForm_level {ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ} {c t : ℝ}
    {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hi : IsProperSolidTorus i)
    (hL : IsLagrangianImmersion resolvedConifoldTangent (slowForm ℓ c t) i) {s : ℝ} (hs : 0 ≤ s)
    {M : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {q : ℝ × ℝ}
    (hM : DifferentiableAt ℝ M q) (hMc : ∀ p, M p ∈ cotangentSphere ∧ (M p).2 ≠ 0)
    (hMi : ∀ p, conifoldMap (liouvilleFlow s (M p)) ∈ range i) (u v : ℝ × ℝ) :
    t * hessianForm (sliceHessian (slowFamily ℓ) ((1 + s)⁻¹, (retractedMap (M q)).2))
        (fderiv ℝ retractedMap (M q)) ![fderiv ℝ M q u, fderiv ℝ M q v] =
      -((1 + s) * canonicalForm (M q) ![fderiv ℝ M q u, fderiv ℝ M q v]) -
        (1 + s) * exp (-s) * linePart c (M q) ![fderiv ℝ M q u, fderiv ℝ M q v] := by
  let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
  have hc : ∀ p, L (M p) ∈ cotangentSphere ∧ (L (M p)).2 ≠ 0 := fun p =>
    ⟨⟨(hMc p).1.1, by simp [L, real_inner_smul_right, (hMc p).1.2]⟩,
      smul_ne_zero (exp_pos s).ne' (hMc p).2⟩
  have hLM : HasFDerivAt (fun p => L (M p)) (L.comp (fderiv ℝ M q)) q :=
    L.hasFDerivAt.comp q hM.hasFDerivAt
  have hT : ∀ w, L (fderiv ℝ M q w) ∈ cotangentSphereTangent (L (M q)) := fun w => by
    have h := fderiv_mem_cotangentSphereTangent hLM.differentiableAt
      (Eventually.of_forall fun p => (hc p).1) w
    rwa [hLM.fderiv] at h
  have hC : HasFDerivAt conifoldMap (fderiv ℝ conifoldMap (L (M q))) (L (M q)) :=
    ((contDiffAt_conifoldMap (hc q).1 (hc q).2).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (fun p => conifoldMap (L (M p)))
      ((fderiv ℝ conifoldMap (L (M q))).comp (L.comp (fderiv ℝ M q))) q :=
    HasFDerivAt.comp (f := fun p => L (M p)) q hC hLM
  have h0 : slowForm ℓ c t (conifoldMap (L (M q))) ![fderiv ℝ conifoldMap (L (M q))
      (L (fderiv ℝ M q u)), fderiv ℝ conifoldMap (L (M q)) (L (fderiv ℝ M q v))] = 0 := by
    obtain ⟨z, hz⟩ := hMi q
    have h := fun w => fderiv_mem_range_of_solidTorus hi hf.differentiableAt
      (Eventually.of_forall hMi) hz w
    simp only [hf.fderiv] at h
    obtain ⟨a, ha⟩ := h u
    obtain ⟨b, hb⟩ := h v
    have h1 := hL.isotropic z a b
    rw [ha, hb, hz] at h1
    exact h1
  have h1 := congrArg (fun β => β ![fderiv ℝ M q u, fderiv ℝ M q v])
    (pullback_conifoldDiscrepancy_slowForm ℓ c t hs (mem_regularSet _ (hMc q).1 (hMc q).2))
  simp only [pullbackTwoForm_apply] at h1
  rw [show liouvilleFlow s = L from rfl, L.fderiv,
    conifoldDiscrepancy_tangent _ (hc q).1 (hc q).2 (hT u) (hT v), h0] at h1
  simp only [canonicalForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 ⊢
  simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.coe_snd', real_inner_smul_left] at h1
  have he : exp (-s) * exp s = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : (1 + s) * (1 + s)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  generalize hessianForm _ (fderiv ℝ retractedMap (M q)) _ = H at h1 ⊢
  generalize linePart _ _ _ = l at h1 ⊢
  generalize ⟪(fderiv ℝ M q u).2, (fderiv ℝ M q v).1⟫ = a at h1 ⊢
  generalize ⟪(fderiv ℝ M q v).2, (fderiv ℝ M q u).1⟫ = b at h1 ⊢
  linear_combination (-(1 + s) * exp (-s)) * h1 -
    (t * H * ((1 + s) * (1 + s)⁻¹) + (1 + s) * (a - b)) * he - t * H * h2

/-- **The levels of an end.**  A solid torus in the resolved conifold that is asymptotic to the cone
over `Λ` has levels `M s` far out which, moved back to the unit cosphere bundle, converge to a
parametrisation of `Λ`, the velocities faster than any inverse power of the radius. -/
theorem exists_levels {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : IsAsymptoticToConeInConifold Λ i) :
    ∃ Z, IsLegendrianTorus Λ Z ∧
      ∃ M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), ∀ q,
        (∀ᶠ s in atTop, DifferentiableAt ℝ (M s) q ∧ ∀ p,
          (M s p ∈ cotangentSphere ∧ (M s p).2 ≠ 0) ∧
            conifoldMap (liouvilleFlow s (M s p)) ∈ range i) ∧
        Tendsto (fun s => M s q) atTop (𝓝 (Z q)) ∧
        ∀ w, Tendsto (fun s => (1 + s) • (fderiv ℝ (M s) q w - fderiv ℝ Z q w)) atTop (𝓝 0) := by
  obtain ⟨G, ⟨j, hends, R, hR, hj, -, hjs, δ, Z, hδ, hZs, hZper, hZimm, hZinj, hZmem, hZl, hZr,
    hdec⟩, R', hG⟩ := h
  obtain ⟨r', -, hr'⟩ := hends R'
  obtain ⟨C₀, hC₀⟩ := hdec 0
  obtain ⟨C₁, hC₁⟩ := hdec 1
  let P : ℝ × ℝ × ℝ → ℝ × ℂ := fun x => (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))
  have hPs : ContDiff ℝ ∞ P := by
    have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.2.2 : ℂ) + x.2.1 * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)
    exact contDiff_fst.prodMk h.cexp
  have hPn : ∀ x, ‖(P x).2‖ = exp x.2.2 := fun x => by simp [P, Complex.norm_exp]
  set D : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
    liouvilleFlow (-x.2.2) (j (P x)) - Z (x.1, x.2.1) with hD
  let K : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  let M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun s p =>
    D (p.1, p.2, s) + Z p
  have hMj : ∀ s p, M s p = liouvilleFlow (-s) (j (P (p.1, p.2, s))) := fun s p => by simp [M, D]
  have hM : ∀ s, R < exp s → ∀ q, HasFDerivAt (M s)
      ((fderiv ℝ D (q.1, q.2, s)).comp K + fderiv ℝ Z q) q := fun s hs q => by
    have h1 : DifferentiableAt ℝ (fun x => j (P x)) (q.1, q.2, s) := by
      have hU : IsOpen {x : ℝ × ℂ | R < ‖x.2‖} := isOpen_lt continuous_const continuous_snd.norm
      refine DifferentiableAt.comp (g := j) _ ((hjs.contDiffAt (hU.mem_nhds ?_)).differentiableAt
        (by simp)) (hPs.differentiable (by simp) _)
      simpa [hPn] using hs
    have h2 : DifferentiableAt ℝ D (q.1, q.2, s) := by
      refine DifferentiableAt.sub (h1.fst.prodMk (DifferentiableAt.fun_smul ?_ h1.snd)) ?_
      · fun_prop
      · exact (hZs.differentiable (by simp) _).comp _
          (differentiableAt_fst.prodMk differentiableAt_snd.fst)
    exact (HasFDerivAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2, s)) q h2.hasFDerivAt
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const s q)))).add
        (hZs.differentiable (by simp) q).hasFDerivAt
  have hlarge : ∀ᶠ s in atTop, 0 ≤ s ∧ R < exp s ∧ r' < exp s :=
    (eventually_ge_atTop 0).and ((tendsto_exp_atTop.eventually_gt_atTop R).and
      (tendsto_exp_atTop.eventually_gt_atTop r'))
  refine ⟨Z, ⟨hZs, hZper, hZimm, hZinj, hZmem, hZl, hZr⟩, M, fun q => ⟨hlarge.mono fun s hs =>
    ⟨(hM s hs.2.1 q).differentiableAt, fun p => ⟨?_, ?_⟩⟩, ?_, fun w => ?_⟩⟩
  · have h := hj (P (p.1, p.2, s)) (by simpa [hPn] using hs.2.1)
    rw [hMj]
    exact ⟨⟨h.1.1, by simp [liouvilleFlow, real_inner_smul_right, h.1.2]⟩,
      smul_ne_zero (exp_pos _).ne' h.2⟩
  · obtain ⟨y, hy, hyG⟩ := hr' ⟨P (p.1, p.2, s), by simpa [hPn] using hs.2.2, rfl⟩
    refine ⟨y, ?_⟩
    rw [← hG y hy, hyG, hMj]
    simp [liouvilleFlow, smul_smul, ← exp_add]
  · have h1 := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C₀
    rw [mul_zero] at h1
    have h2 : Tendsto (fun s => D (q.1, q.2, s)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (hlarge.mono fun s hs => ?_) h1
      have h2 := hC₀ q.1 q.2 s hs.2.1
      rw [norm_iteratedFDeriv_zero] at h2
      simpa [neg_mul] using h2
    simpa using h2.add_const (Z q)
  · have h1 := (tendsto_mul_exp_neg hδ).const_mul (C₁ * ‖K w‖)
    rw [mul_zero] at h1
    refine squeeze_zero_norm' (hlarge.mono fun s hs => ?_) h1
    have h2 := hC₁ q.1 q.2 s hs.2.1
    rw [norm_iteratedFDeriv_one] at h2
    rw [(hM s hs.2.1 q).fderiv, norm_smul, norm_of_nonneg (by linarith),
      add_apply, add_sub_cancel_right]
    refine (mul_le_mul_of_nonneg_left (((fderiv ℝ D (q.1, q.2, s)).le_opNorm (K w)).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (by linarith)).trans_eq ?_
    ring

/-- **The limit along the end.**  If a proper solid torus is Lagrangian for the form of a slow
potential and asymptotic to the cone over `Λ`, then the limit of the form of the potential vanishes
on the tangent planes of `Λ`. -/
theorem exists_isLegendrianTorus {ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ} {c t : ℝ} (ht : t ≠ 0)
    {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hi : IsProperSolidTorus i)
    (hL : IsLagrangianImmersion resolvedConifoldTangent (slowForm ℓ c t) i)
    (h : IsAsymptoticToConeInConifold Λ i) :
    ∃ Z, IsLegendrianTorus Λ Z ∧ ∀ q u v,
      ℓ (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q v)).2 *
          ℓ (Complex.I • (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q u)).2) =
        ℓ (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q u)).2 *
          ℓ (Complex.I • (fderiv ℝ retractedMap (Z q) (fderiv ℝ Z q v)).2) := by
  obtain ⟨Z, hZ, M, hM⟩ := exists_levels h
  refine ⟨Z, hZ, fun q u v => ?_⟩
  obtain ⟨hev, hy, hE⟩ := hM q
  have hkey := (hev.and (eventually_ge_atTop 0)).mono fun s hs => slowForm_level hi hL hs.2 hs.1.1
    (fun p => (hs.1.2 p).1) (fun p => (hs.1.2 p).2) u v
  have hinv : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hV : ∀ w, Tendsto (fun s => fderiv ℝ (M s) q w) atTop (𝓝 (fderiv ℝ Z q w)) := fun w => by
    have h1 := (hinv.smul (hE w)).add_const (fderiv ℝ Z q w)
    rw [smul_zero, zero_add] at h1
    refine h1.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
    beta_reduce
    rw [inv_smul_smul₀ (by linarith), sub_add_cancel]
  -- the canonical form and the area form do not matter
  have hcan : Tendsto (fun s => (1 + s) * canonicalForm (M s q)
      ![fderiv ℝ (M s) q u, fderiv ℝ (M s) q v]) atTop (𝓝 0) := by
    have h1 := ((((hE u).snd_nhds.inner (𝕜 := ℝ) (hV v).fst_nhds).add
      ((tendsto_const_nhds (x := (fderiv ℝ Z q u).2)).inner (𝕜 := ℝ) (hE v).fst_nhds)).sub
        ((hE v).snd_nhds.inner (𝕜 := ℝ) (hV u).fst_nhds)).sub
          ((tendsto_const_nhds (x := (fderiv ℝ Z q v).2)).inner (𝕜 := ℝ) (hE u).fst_nhds)
    simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right, add_zero,
      sub_zero] at h1
    refine h1.congr fun s => ?_
    have h2 := hZ.canonicalForm_eq_zero q u v
    rw [canonicalForm_apply] at h2
    simp only [canonicalForm_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
    linear_combination -(1 + s) * h2
  have hreg : Z q ∈ regularSet := mem_regularSet _ (hZ.mem q).1 fun h0 => by
    simpa [h0] using (hZ.mem q).2
  have hev' : Continuous fun x : ((EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      [⋀^Fin 2]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) => x.1 ![x.2.1, x.2.2] :=
    (contDiff_twoForm_apply (n := 0) contDiff_fst contDiff_snd.fst contDiff_snd.snd).continuous
  have hline := (hev'.tendsto _).comp (((contDiffAt_linePart c _ hreg).continuousAt.tendsto.comp
    hy).prodMk_nhds ((hV u).prodMk_nhds (hV v)))
  have hright := hcan.neg.sub (((tendsto_mul_exp_neg one_pos).congr fun s => by
    rw [neg_one_mul]).mul hline)
  rw [neg_zero, zero_mul, sub_zero] at hright
  have hW : 1 ≤ squareSum (retractedMap (Z q)).2 := by
    rw [squareSum, retractedMap, cotangentRetraction_eq (hZ.mem q).1,
      sum_normSq_conifoldMap (hZ.mem q).1 fun h0 => by simpa [h0] using (hZ.mem q).2, (hZ.mem q).2]
    norm_num
  have hleft := ((continuousAt_hessianForm
    ((contDiffOn_sliceHessian_slowFamily ℓ).continuousOn.continuousAt (isOpen_slowDomain.mem_nhds
      (mem_slowDomain (p := (0, (retractedMap (Z q)).2)) le_rfl hW)))
    (contDiffAt_retractedMap _ hreg) (fderiv ℝ Z q u) (fderiv ℝ Z q v)).tendsto.comp
      (hinv.prodMk_nhds (hy.prodMk_nhds ((hV u).prodMk_nhds (hV v))))).const_mul t
  have h1 := (mul_eq_zero.1 (tendsto_nhds_unique (hleft.congr' hkey) hright)).resolve_left ht
  simp only [hessianForm_apply, sliceHessian_slowFamily_zero] at h1
  linarith

end FurtherProofs.ConeRate

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
