/-
Lemmas only: the common zeros of a family of cuts are carried along as a link, turning one way.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Cut
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# The suture along a family of cuts

Where the two differentials are independent a velocity with components along both gradients keeps
both functions constant, so its flow, cut off outside a neighbourhood of the common zeros, carries
the suture of the first cut to that of the last.  Along the way the tangent of the suture and the
two gradients never become dependent, so the sense of turning stays.

## Main results

* `FloerLinks.Detection.exists_zero_velocity`: the velocity.
* `FloerLinks.Detection.IsCutFamily.exists_link`: the link at the end of the family.
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff Matrix

namespace FloerLinks.Detection

/-- The determinant of three vectors in the standard basis. -/
abbrev tripleDet (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w]

/-- The determinant in the coordinates. -/
theorem tripleDet_eq (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleDet u v w = u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [tripleDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

/-- The vector of the partial derivatives of a linear form. -/
def formVector (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1),
    f (EuclideanSpace.single 2 1)]

/-- A form in the partial derivatives. -/
theorem form_apply (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    f v = v 0 * formVector f 0 + v 1 * formVector f 1 + v 2 * formVector f 2 := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [Fin.sum_univ_three, formVector]

/-- The alternating product of two forms. -/
abbrev formPair (f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f v * g w - f w * g v

/-- A pair of forms that is onto the plane has positive Gram determinant. -/
theorem formPair_pos {f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : Surjective fun v => (f v, g v)) : 0 < formPair f g (formVector f) (formVector g) := by
  obtain ⟨v, hv⟩ := h (1, 0)
  obtain ⟨w, hw⟩ := h (0, 1)
  simp only [Prod.mk.injEq, form_apply f v, form_apply g v] at hv
  simp only [Prod.mk.injEq, form_apply f w, form_apply g w] at hw
  simp only [formPair, form_apply f (formVector f), form_apply g (formVector g),
    form_apply f (formVector g), form_apply g (formVector f)]
  set a₀ := formVector f 0
  set a₁ := formVector f 1
  set a₂ := formVector f 2
  set b₀ := formVector g 0
  set b₁ := formVector g 1
  set b₂ := formVector g 2
  -- some minor is not zero
  have key : (a₀ * b₁ - a₁ * b₀) * (v 0 * w 1 - v 1 * w 0) +
      (a₀ * b₂ - a₂ * b₀) * (v 0 * w 2 - v 2 * w 0) +
      (a₁ * b₂ - a₂ * b₁) * (v 1 * w 2 - v 2 * w 1) = 1 := by
    linear_combination hv.1 * (w 0 * b₀ + w 1 * b₁ + w 2 * b₂) + hw.2 -
      (v 0 * b₀ + v 1 * b₁ + v 2 * b₂) * hw.1
  have hsq : 0 < (a₀ * b₁ - a₁ * b₀) ^ 2 + (a₀ * b₂ - a₂ * b₀) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 := by
    by_contra hle
    have e₀ := sq_nonneg (a₀ * b₁ - a₁ * b₀)
    have e₁ := sq_nonneg (a₀ * b₂ - a₂ * b₀)
    have e₂ := sq_nonneg (a₁ * b₂ - a₂ * b₁)
    have f₀ : a₀ * b₁ - a₁ * b₀ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have f₁ : a₀ * b₂ - a₂ * b₀ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have f₂ : a₁ * b₂ - a₂ * b₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    simp [f₀, f₁, f₂] at key
  calc (0 : ℝ) < _ := hsq
    _ = _ := by ring

/-- For a vector killed by two forms, the determinants with it are the alternating product. -/
theorem tripleDet_mul_tripleDet {f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hf : f u = 0) (hg : g u = 0)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    tripleDet u v w * tripleDet u (formVector f) (formVector g) =
      (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * formPair f g v w := by
  rw [form_apply f u] at hf
  rw [form_apply g u] at hg
  simp only [tripleDet_eq, formPair, form_apply f v, form_apply g w, form_apply f w,
    form_apply g v]
  set a₀ := formVector f 0
  set a₁ := formVector f 1
  set a₂ := formVector f 2
  set b₀ := formVector g 0
  set b₁ := formVector g 1
  set b₂ := formVector g 2
  linear_combination
    ((v 0 * b₀ + v 1 * b₁ + v 2 * b₂) * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) -
      (w 0 * b₀ + w 1 * b₁ + w 2 * b₂) * (v 0 * u 0 + v 1 * u 1 + v 2 * u 2)) * hf -
    ((v 0 * a₀ + v 1 * a₁ + v 2 * a₂) * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) -
      (w 0 * a₀ + w 1 * a₁ + w 2 * a₂) * (v 0 * u 0 + v 1 * u 1 + v 2 * u 2)) * hg

/-- A nonzero vector killed by two independent forms makes a frame with their vectors. -/
theorem tripleDet_formVector_ne_zero {f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hf : f u = 0) (hg : g u = 0) (hu : u ≠ 0)
    (h : Surjective fun v => (f v, g v)) :
    tripleDet u (formVector f) (formVector g) ≠ 0 := fun h0 => by
  have hpos : 0 < u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
    by_contra hle
    refine hu ?_
    have e₀ := mul_self_nonneg (u 0)
    have e₁ := mul_self_nonneg (u 1)
    have e₂ := mul_self_nonneg (u 2)
    ext j
    fin_cases j <;> simp at hle ⊢ <;> nlinarith
  have := tripleDet_mul_tripleDet hf hg (formVector f) (formVector g)
  rw [h0, mul_zero] at this
  exact (mul_pos hpos (formPair_pos h)).ne this

/-- Frames that begin with a common zero of two forms and turn as their vectors do have positive
alternating product. -/
theorem formPair_pos_of_turning {f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {u v w : EuclideanSpace ℝ (Fin 3)} (hf : f u = 0) (hg : g u = 0) {σ : ℝ}
    (hσ : 0 < σ * tripleDet u (formVector f) (formVector g))
    (hvw : 0 < σ * tripleDet u v w) : 0 < formPair f g v w := by
  by_contra hle
  have h1 := mul_pos hvw hσ
  have h2 : σ * tripleDet u v w * (σ * tripleDet u (formVector f) (formVector g)) =
      σ * σ * ((u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * formPair f g v w) := by
    rw [← tripleDet_mul_tripleDet hf hg]
    ring
  have hu : 0 ≤ u 0 * u 0 + u 1 * u 1 + u 2 * u 2 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg σ)
    (mul_nonpos_of_nonneg_of_nonpos hu (not_lt.1 hle))]

/-- The determinant of continuously moving vectors is continuous. -/
theorem continuous_tripleDet {X : Type*} [TopologicalSpace X]
    {a b c : X → EuclideanSpace ℝ (Fin 3)} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous fun x => tripleDet (a x) (b x) (c x) := by
  simp only [tripleDet_eq]
  have := fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp ha
  have := fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hb
  have := fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hc
  fun_prop

variable {H S : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The spatial differential of a family. -/
theorem fderiv_slice (hH : ContDiff ℝ ∞ (uncurry H)) (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (uncurry H) (t, x) (0, v) = fderiv ℝ (H t) x v := by
  have h := ((hH.differentiable (by simp)) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [show H t = uncurry H ∘ fun y => (t, y) from rfl]
  exact (congrArg (· v) h.fderiv).symm

/-- The spatial differential of a family is smooth. -/
theorem contDiff_slice (hH : ContDiff ℝ ∞ (uncurry H)) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (H q.1) q.2 := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  have : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (uncurry H) q (0, v) :=
    (hH.fderiv_right (by simp)).clm_apply contDiff_const
  convert this using 1
  funext q
  exact (fderiv_slice hH q.1 q.2 v).symm

/-- The vector of the spatial differential is smooth. -/
theorem contDiff_formVector (hH : ContDiff ℝ ∞ (uncurry H)) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => formVector (fderiv ℝ (H q.1) q.2) := by
  simp only [formVector]
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun j => ?_)
  fin_cases j <;> exact (contDiff_slice hH).clm_apply contDiff_const

/-- **A velocity that keeps both functions** near their common zeros. -/
theorem exists_zero_velocity (h : IsCutFamily H S) :
    ∃ w : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
        ∀ᶠ q in 𝓝 (t, x), fderiv ℝ (uncurry H) q (1, w q) = 0 ∧
          fderiv ℝ (uncurry S) q (1, w q) = 0 := by
  have hH := h.contDiff_height
  have hS := h.contDiff_sign
  let F := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (H q.1) q.2
  let G := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (S q.1) q.2
  let a := fun q => formVector (F q)
  let b := fun q => formVector (G q)
  let d := fun q => formPair (F q) (G q) (a q) (b q)
  have hF : ContDiff ℝ ∞ F := contDiff_slice hH
  have hG : ContDiff ℝ ∞ G := contDiff_slice hS
  have ha : ContDiff ℝ ∞ a := contDiff_formVector hH
  have hb : ContDiff ℝ ∞ b := contDiff_formVector hS
  have hd : ContDiff ℝ ∞ d :=
    ((hF.clm_apply ha).mul (hG.clm_apply hb)).sub ((hF.clm_apply hb).mul (hG.clm_apply ha))
  let hT := fun q => fderiv ℝ (uncurry H) q (1, 0)
  let sT := fun q => fderiv ℝ (uncurry S) q (1, 0)
  have hhT : ContDiff ℝ ∞ hT := (hH.fderiv_right (by simp)).clm_apply contDiff_const
  have hsT : ContDiff ℝ ∞ sT := (hS.fderiv_right (by simp)).clm_apply contDiff_const
  let v := fun q => (d q)⁻¹ • ((sT q * F q (b q) - hT q * G q (b q)) • a q +
    (hT q * G q (a q) - sT q * F q (a q)) • b q)
  let U := {q | d q ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hd.continuous continuous_const
  obtain ⟨C, hC, hpos⟩ := h.exists_compact
  let K := {q : ℝ × EuclideanSpace ℝ (Fin 3) | q.1 ∈ Icc 0 1 ∧ H q.1 q.2 = 0 ∧ S q.1 q.2 = 0}
  have hK : IsCompact K := (isCompact_Icc.prod hC).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq hH.continuous continuous_const).inter
        (isClosed_eq hS.continuous continuous_const)))
    fun q hq => ⟨hq.1, by_contra fun hx => (hpos q.1 hq.1 q.2 hx).ne' hq.2.1⟩
  have hsurj : ∀ q ∈ K, Surjective fun u => (F q u, G q u) := fun q hq => by
    have hd₁ : DifferentiableAt ℝ (H q.1) q.2 :=
      ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) q.2
    have hd₂ : DifferentiableAt ℝ (S q.1) q.2 :=
      ((hS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) q.2
    have := h.transverse q.1 hq.1 q.2 hq.2.1 hq.2.2
    rw [hd₁.fderiv_prodMk hd₂] at this
    exact this
  have hKU : K ⊆ U := fun q hq => (formPair_pos (hsurj q hq)).ne'
  obtain ⟨T, hT', hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) (n := (⊤ : ℕ∞)) hK.isClosed hKT
  refine ⟨fun q => χ q • v q, ?_,
    HasCompactSupport.intro hT' fun q hq => by simp [hχ0 q hq], fun t ht x hx hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · exact χ.contMDiff.contDiff.contDiffAt.smul ((hd.contDiffAt.inv hq).smul
        ((((hsT.mul (hF.clm_apply hb)).sub (hhT.mul (hG.clm_apply hb))).smul ha).add
          (((hhT.mul (hG.clm_apply ha)).sub (hsT.mul (hF.clm_apply ha))).smul hb)).contDiffAt)
    · exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq
        (eventually_of_mem (hT'.isClosed.isOpen_compl.mem_nhds fun h' => hq (hTU h'))
          fun z hz => by simp [hχ0 z hz])
  · filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) (t, x) ⟨ht, hx, hy⟩,
      hU.mem_nhds (hKU ⟨ht, hx, hy⟩)] with q hq hqU
    have split : ∀ {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (z : EuclideanSpace ℝ (Fin 3)),
        fderiv ℝ f q (1, z) = fderiv ℝ f q (1, 0) + fderiv ℝ f q (0, z) := fun z => by
      rw [← map_add]
      simp
    have hqd : d q ≠ 0 := hqU
    constructor
    · rw [split, fderiv_slice hH, hq, one_smul]
      show hT q + F q (v q) = 0
      simp only [v, map_smul, map_add, smul_eq_mul]
      field_simp
      simp only [d, formPair]
      ring
    · rw [split, fderiv_slice hS, hq, one_smul]
      show sT q + G q (v q) = 0
      simp only [v, map_smul, map_add, smul_eq_mul]
      field_simp
      simp only [d, formPair]
      ring

/-- **The suture along a family of cuts.**  A link that is the suture of the first cut, turned in
one sense, is isotopic to one that is the suture of the last, turned in the same sense. -/
theorem IsCutFamily.exists_link (h : IsCutFamily H S) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {σ : ℝ}
    (hrange : (⋃ i, range (L i)) = {x | H 0 x = 0 ∧ S 0 x = 0})
    (hturn : ∀ i t v w, 0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![deriv (L i) t, v, w] →
      0 < fderiv ℝ (H 0) (L i t) v * fderiv ℝ (S 0) (L i t) w -
        fderiv ℝ (H 0) (L i t) w * fderiv ℝ (S 0) (L i t) v) :
    ∃ L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L₁ ∧
      (⋃ i, range (L₁ i)) = {x | H 1 x = 0 ∧ S 1 x = 0} ∧
      ∀ i t v w, 0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![deriv (L₁ i) t, v, w] →
        0 < fderiv ℝ (H 1) (L₁ i t) v * fderiv ℝ (S 1) (L₁ i t) w -
          fderiv ℝ (H 1) (L₁ i t) w * fderiv ℝ (S 1) (L₁ i t) v := by
  have hH := h.contDiff_height
  have hS := h.contDiff_sign
  obtain ⟨w, hw, hwc, hkeep⟩ := exists_zero_velocity h
  obtain ⟨θ, θi, hθ, hθi, hleft, hright, hzero, -, -, -, hsign⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hw hwc
  let Ψ := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => uncurry H q * uncurry H q +
    uncurry S q * uncurry S q
  have hdH := hH.differentiable (by simp)
  have hdS := hS.differentiable (by simp)
  have hiff := hsign Ψ ((hdH.mul hdH).add (hdS.mul hdS)) univ (fun _ _ _ => trivial) 0 1
    fun s hs p _ hp => by
      obtain ⟨h₁, h₂⟩ := mul_self_add_mul_self_eq_zero.1 hp
      filter_upwards [hkeep s hs p h₁ h₂] with q hq
      have := ((hdH q).hasFDerivAt.mul (hdH q).hasFDerivAt).add
        ((hdS q).hasFDerivAt.mul (hdS q).hasFDerivAt)
      have e : fderiv ℝ Ψ q = _ := this.fderiv
      rw [e]
      simp [hq.1, hq.2]
  have hzeros : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, (H 0 p = 0 ∧ S 0 p = 0) ↔
      (H u (θ u p) = 0 ∧ S u (θ u p) = 0) := fun u hu p => by
    have := (hiff 0 (left_mem_Icc.2 zero_le_one) u hu p trivial).1
    simpa [Ψ, hzero, mul_self_add_mul_self_eq_zero] using this
  have hL : ∀ i, ContDiff ℝ ∞ (L i) := fun i => contMDiff_iff_contDiff.1 (L.contMDiff' i)
  let Γ := fun (u : ℝ) (i : Fin n) (t : ℝ) => θ u (L i t)
  have hΓ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    hθ.comp (contDiff_fst.prodMk ((hL i).comp contDiff_snd))
  have hΓu : ∀ u i, ContDiff ℝ ∞ (Γ u i) := fun u i =>
    (hΓ i).comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t =>
    congrArg (θ u) (L.periodic' i t)
  have hne : ∀ u i t, deriv (Γ u i) t ≠ 0 := fun u i t h0 => by
    refine L.mfderiv_ne_zero' i t ?_
    have hθd : DifferentiableAt ℝ (θi u) (Γ u i t) :=
      ((hθi.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
    have hback : (θi u) ∘ Γ u i = L i := funext fun s => hleft u (L i s)
    have := hθd.hasFDerivAt.comp_hasDerivAt t (((hΓu u i).differentiable (by simp)) t).hasDerivAt
    rw [hback, h0, map_zero] at this
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv, this.deriv]
    rfl
  have hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun u i j s t he => L.injective' i j s t (by simpa [Γ, hleft] using congrArg (θi u) he)
  let L₁ := Knot.Link.ofContDiff (Γ 1) (hΓu 1) (hper 1) (hne 1) (hinj 1)
  refine ⟨L₁, Knot.Link.isotopic_of_curveFamily L L₁ Γ hΓ (fun u _ => hper u) (fun u _ => hne u)
    (fun u _ => hinj u) (fun i t => hzero _) (fun i t => rfl), ?_, fun i t v w' hvw => ?_⟩
  · ext y
    simp only [mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨i, t, rfl⟩
      have : L i t ∈ ⋃ i, range (L i) := mem_iUnion.2 ⟨i, t, rfl⟩
      rw [hrange] at this
      exact (hzeros 1 (right_mem_Icc.2 zero_le_one) _).1 this
    · intro hy
      have : θi 1 y ∈ ⋃ i, range (L i) := by
        rw [hrange]
        refine (hzeros 1 (right_mem_Icc.2 zero_le_one) _).2 ?_
        rwa [hright]
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 this
      exact ⟨i, t, (congrArg (θ 1) ht).trans (hright 1 y)⟩
  · -- the turning along the family
    let τ := fun u => deriv (Γ u i) t
    let F := fun u => fderiv ℝ (H u) (Γ u i t)
    let G := fun u => fderiv ℝ (S u) (Γ u i t)
    let c := fun u => tripleDet (τ u) (formVector (F u)) (formVector (G u))
    have hon : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, H u (Γ u i s) = 0 ∧ S u (Γ u i s) = 0 :=
      fun u hu s => by
      have : L i s ∈ ⋃ i, range (L i) := mem_iUnion.2 ⟨i, s, rfl⟩
      rw [hrange] at this
      exact (hzeros u hu _).1 this
    have hkill : ∀ {Q : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ (uncurry Q) →
        ∀ u, (∀ s, Q u (Γ u i s) = 0) → fderiv ℝ (Q u) (Γ u i t) (τ u) = 0 :=
      fun {Q} hQ u hz => by
      have hQd : DifferentiableAt ℝ (Q u) (Γ u i t) :=
        ((hQ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
      have hτ : HasDerivAt (Γ u i) (τ u) t :=
        (((hΓu u i).differentiable (by simp)) t).hasDerivAt
      have hd := hQd.hasFDerivAt.comp_hasDerivAt t hτ
      rw [show Q u ∘ Γ u i = fun _ => (0 : ℝ) from funext hz] at hd
      exact hd.unique (hasDerivAt_const t 0)
    have hsur : ∀ u ∈ Icc (0 : ℝ) 1, Surjective fun v => (F u v, G u v) := fun u hu => by
      have hd₁ : DifferentiableAt ℝ (H u) (Γ u i t) :=
        ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
      have hd₂ : DifferentiableAt ℝ (S u) (Γ u i t) :=
        ((hS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
      have := h.transverse u hu _ (hon u hu t).1 (hon u hu t).2
      rw [hd₁.fderiv_prodMk hd₂] at this
      exact this
    have hcne : ∀ u ∈ Icc (0 : ℝ) 1, c u ≠ 0 := fun u hu =>
      tripleDet_formVector_ne_zero (hkill hH u fun s => (hon u hu s).1)
        (hkill hS u fun s => (hon u hu s).2) (hne u i t) (hsur u hu)
    have hcurve : Continuous fun u : ℝ => (u, Γ u i t) :=
      continuous_id.prodMk ((hΓ i).continuous.comp (continuous_id.prodMk continuous_const))
    have hτc : Continuous τ := by
      have hEq : τ = fun u => fderiv ℝ (fun q : ℝ × ℝ => Γ q.1 i q.2) (u, t) (0, 1) :=
        funext fun u => (((hΓ i).differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
      rw [hEq]
      exact (((hΓ i).fderiv_right (by simp)).clm_apply contDiff_const :
        ContDiff ℝ ∞ _).continuous.comp (continuous_id.prodMk continuous_const)
    have hFc : Continuous fun u => formVector (F u) :=
      (contDiff_formVector hH).continuous.comp hcurve
    have hGc : Continuous fun u => formVector (G u) :=
      (contDiff_formVector hS).continuous.comp hcurve
    have hcc : Continuous c := continuous_tripleDet hτc hFc hGc
    have hat0 : 0 < σ * c 0 := by
      by_contra hle
      have hσ : σ ≠ 0 := fun hσ => by
        simp [hσ] at hvw
      have hlt : σ * c 0 < 0 :=
        lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero hσ (hcne 0 (left_mem_Icc.2 zero_le_one)))
      have hflip : tripleDet (τ 0) (formVector (G 0)) (formVector (F 0)) = -c 0 := by
        simp only [c, tripleDet_eq]
        ring
      have hΓ0 : Γ 0 i = L i := funext fun s => hzero _
      have := hturn i t (formVector (G 0)) (formVector (F 0)) (by
        rw [← hΓ0]
        show 0 < σ * tripleDet (τ 0) _ _
        rw [hflip]
        linarith)
      have hp := formPair_pos (hsur 0 (left_mem_Icc.2 zero_le_one))
      simp only [formPair, F, G, hΓ0] at hp this
      linarith
    have hat1 : 0 < σ * c 1 := by
      by_contra hle
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one
        (hcc.const_mul σ).continuousOn (show (0 : ℝ) ∈ Icc (σ * c 1) (σ * c 0) from
          ⟨not_lt.1 hle, hat0.le⟩)
      exact hcne u hu ((mul_eq_zero.1 hu0).resolve_left fun hσ => by simp [hσ] at hat0)
    exact formPair_pos_of_turning (hkill hH 1 fun s => (hon 1 (right_mem_Icc.2 zero_le_one) s).1)
      (hkill hS 1 fun s => (hon 1 (right_mem_Icc.2 zero_le_one) s).2) hat1 hvw

end FloerLinks.Detection
