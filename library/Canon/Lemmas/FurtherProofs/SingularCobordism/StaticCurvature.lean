/-
The curvature of a connection over the product of a line with the three-sphere, contracted with a
multiple of the time, where the metric does not depend on the time.
-/
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilyEquation

/-!
# The curvature over a static part of a cobordism

The contraction of the curvature of a connection with the vector field `γ ∂/∂t` is the change of the
connection when it is translated by `γ`.  Over a part of the cobordism where the metric is static,
the linearised equation carries it to terms with the derivatives of `γ`, and to `γ` times the
covariant derivative of the self-dual curvature in the time.

## Main results

* `hasDerivAt_curvatureForm`: the second Bianchi identity, for the derivative in the time.
* `selfDualPart_smul_curvatureElectric`: the self-dual part of the derivative of the contraction.
-/

open Set Filter Topology SingularInstanton TranslationFamily
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCobordism

variable {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} {A : PairPath} {t : ℝ} {x : ℍ[ℝ]}

/-- The derivatives in the time and along the frame commute. -/
private theorem hasDerivAt_frameDeriv (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => f q.1 q.2) (t, x))
    (k : Fin 3) : DifferentiableAt ℝ (fun y => deriv (fun s => f s y) t) x ∧
      HasDerivAt (fun s => frameDeriv k (f s) x)
        (frameDeriv k (fun y => deriv (fun s => f s y) t) x) t := by
  set F : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun q => f q.1 q.2
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ F (t, x) := hf.isSymmSndFDerivAt (by simp)
  have hv (v : ℝ × ℍ[ℝ]) : HasFDerivAt (fun p => fderiv ℝ F p v)
      ((fderiv ℝ (fderiv ℝ F) (t, x)).flip v) (t, x) := by
    refine (hd.clm_apply (hasFDerivAt_const v (t, x))).congr_fderiv ?_
    ext p <;> simp
  have h0 : ∀ᶠ q in 𝓝 (t, x), DifferentiableAt ℝ F q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have e1 : HasFDerivAt (fun y => deriv (fun s => f s y) t) _ x :=
    ((hv (1, 0)).comp x (hasFDerivAt_prodMk_right t x)).congr_of_eventuallyEq <| by
      filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually h0] with y hy
      exact (hy.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv
  have e2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t (hv (0, x * imUnit k))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  refine ⟨e1.differentiableAt, ?_⟩
  rw [frameDeriv_eq_of_hasFDerivAt k e1]
  refine (e2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(Continuous.prodMk_left x).continuousAt.eventually h0] with s hs
    exact frameDeriv_eq_of_hasFDerivAt k (hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x))
  · simpa using hs (1, 0) (0, x * imUnit k)

private theorem frameDeriv_sub (k : Fin 3) {g h : ℍ[ℝ] → ℍ[ℝ]} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    frameDeriv k (fun y => g y - h y) x = frameDeriv k g x - frameDeriv k h x := by
  rw [frameDeriv_eq_of_hasFDerivAt k (hg.hasFDerivAt.fun_sub hh.hasFDerivAt),
    frameDeriv_eq_of_hasFDerivAt k hg.hasFDerivAt, frameDeriv_eq_of_hasFDerivAt k hh.hasFDerivAt]
  rfl

private theorem frameDeriv_lie (k : Fin 3) {g h : ℍ[ℝ] → ℍ[ℝ]} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) : frameDeriv k (fun y => ⁅g y, h y⁆) x =
      ⁅frameDeriv k g x, h x⁆ + ⁅g x, frameDeriv k h x⁆ := by
  have h1 := frameDeriv_mul k hg hh
  have h2 := frameDeriv_mul k hh hg
  have h3 := frameDeriv_sub k (hg.fun_mul hh) (hh.fun_mul hg)
  simp only [Ring.lie_def]
  rw [h3, h1, h2]
  abel

private theorem bianchi_aux {c c₀ c₁ c₂ c₁₂ c₂₁ B₀ B₁ B₂ B₁₂ B₂₁ d₀ d₁ d₂ p q : ℍ[ℝ]}
    (h : c₁₂ - c₂₁ = (2 : ℝ) • c₀) :
    p - q - (2 : ℝ) • d₀ + (⁅d₁, B₂⁆ + ⁅B₁, d₂⁆) =
      p - (c₁₂ + (⁅B₁₂, c⁆ + ⁅B₂, c₁⁆)) - (q - (c₂₁ + (⁅B₂₁, c⁆ + ⁅B₁, c₂⁆))) -
        (2 : ℝ) • (d₀ - (c₀ + ⁅B₀, c⁆)) + ⁅B₁, d₂ - (c₂ + ⁅B₂, c⁆)⁆ -
          ⁅B₂, d₁ - (c₁ + ⁅B₁, c⁆)⁆ - ⁅c, B₁₂ - B₂₁ - (2 : ℝ) • B₀ + ⁅B₁, B₂⁆⁆ := by
  obtain rfl := eq_add_of_sub_eq' h
  simp only [Ring.lie_def, two_smul]
  noncomm_ring

/-- The second Bianchi identity for functions that are smooth off the sphere. -/
private theorem hasDerivAt_curvatureForm_aux
    (hc : ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).1 q.2) (t, x))
    (hB : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k q.2) (t, x)) (a : Fin 3) :
    HasDerivAt (fun s => curvatureForm (A s).2 a x)
      (covCurl (A t).2 (curvatureElectric A t) a x - ⁅(A t).1 x, curvatureForm (A t).2 a x⁆) t := by
  have hct : ContDiffAt ℝ 2 (A t).1 x := hc.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hBt (k : Fin 3) : DifferentiableAt ℝ ((A t).2 k) x :=
    ((hB k).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hdc (k : Fin 3) : DifferentiableAt ℝ (frameDeriv k (A t).1) x :=
    (hasFDerivAt_fderiv_apply_mul hct (imUnit k)).congr_of_eventuallyEq
      (frameDeriv_eventuallyEq k hct) |>.differentiableAt
  have hBs (k : Fin 3) : HasDerivAt (fun s => (A s).2 k x) (deriv (fun s => (A s).2 k x) t) t := by
    have h1 := (hB k).comp t ((contDiffAt_id (x := t)).prodMk contDiffAt_const)
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have h1 (i k : Fin 3) := hasDerivAt_frameDeriv (f := fun s => (A s).2 k) (hB k) i
  have hE (i k : Fin 3) : frameDeriv i (curvatureElectric A t k) x =
      frameDeriv i (fun y => deriv (fun s => (A s).2 k y) t) x -
        (frameDeriv i (frameDeriv k (A t).1) x +
          (⁅frameDeriv i ((A t).2 k) x, (A t).1 x⁆ + ⁅(A t).2 k x, frameDeriv i (A t).1 x⁆)) := by
    have hc' := hct.differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (fun y => ⁅(A t).2 k y, (A t).1 y⁆) x := by
      simp only [Ring.lie_def]
      exact ((hBt k).fun_mul hc').fun_sub (hc'.fun_mul (hBt k))
    rw [← frameDeriv_lie i (hBt k) hc', ← frameDeriv_add i (hdc k) h2,
      ← frameDeriv_sub i (h1 i k).1 ((hdc k).fun_add h2)]
    rfl
  have hl {f g : ℝ → ℍ[ℝ]} {f' g' : ℍ[ℝ]} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
      HasDerivAt (fun s => ⁅f s, g s⁆) (⁅f', g t⁆ + ⁅f t, g'⁆) t := by
    simp only [Ring.lie_def]
    refine ((hf.fun_mul hg).fun_sub (hg.fun_mul hf)).congr_deriv ?_
    abel
  refine ((((h1 (a + 1) (a + 2)).2.fun_sub (h1 (a + 2) (a + 1)).2).fun_sub
    ((hBs a).fun_const_smul (2 : ℝ))).fun_add (hl (hBs (a + 1)) (hBs (a + 2)))).congr_deriv ?_
  rw [covCurl, hE, hE]
  exact bianchi_aux (frameDeriv_comm hct a)

/-- **The second Bianchi identity**: the derivative of the curvature of the slices in the time. -/
theorem hasDerivAt_curvatureForm (hx : ‖x‖ = 1)
    (hc : ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hB : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x))
    (a : Fin 3) : HasDerivAt (fun s => curvatureForm (A s).2 a x)
      (covCurl (A t).2 (curvatureElectric A t) a x - ⁅(A t).1 x, curvatureForm (A t).2 a x⁆) t := by
  let A' : PairPath := fun s => (fun y => (A s).1 (‖y‖⁻¹ • y), fun k y => (A s).2 k (‖y‖⁻¹ • y))
  have h0 (s : ℝ) (y : ℍ[ℝ]) (hy : ‖y‖ = 1) :
      (A s).1 y = (A' s).1 y ∧ ∀ k, (A s).2 k y = (A' s).2 k y := by simp [A', hy]
  have h1 {y : ℍ[ℝ]} (hy : ‖y‖ = 1) := curvature_congr_sphere hy h0
  have h2 := hasDerivAt_curvatureForm_aux (A := A') hc hB a
  have h3 : covCurl (A' t).2 (curvatureElectric A' t) a x =
      covCurl (A t).2 (curvatureElectric A t) a x := by
    simp only [covCurl, fun i k => frameDeriv_congr_sphere i (fun y hy => (h1 hy t k).1) hx,
      fun k => (h1 hx t k).1, fun k => (h0 t x hx).2 k]
  rw [h3, ← (h0 t x hx).1, ← (h1 hx t a).2] at h2
  exact h2.congr_of_eventuallyEq (.of_forall fun s => (h1 hx s a).2)

/-- The electric part of the curvature has one derivative less than the connection. -/
theorem contDiffAt_curvatureElectric (hx : ‖x‖ = 1)
    (hc : ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hB : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x))
    (k : Fin 3) : ContDiffAt ℝ 1
      (fun q : ℝ × ℍ[ℝ] => curvatureElectric A q.1 k (‖q.2‖⁻¹ • q.2)) (t, x) := by
  set C : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun q => (A q.1).1 (‖q.2‖⁻¹ • q.2)
  set D : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun q => (A q.1).2 k (‖q.2‖⁻¹ • q.2)
  have hD : ContDiffAt ℝ 2 D (t, x) := hB k
  let p : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] := fun q => (q.1, ‖q.2‖⁻¹ • q.2)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
  have hp0 : p (t, x) = (t, x) := by simp [p, hx]
  have hp : ContDiffAt ℝ 1 p (t, x) := by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℍ[ℝ] => ‖q.2‖) (t, x) :=
      (contDiffAt_norm ℝ hx0).comp (t, x) contDiffAt_snd
    exact contDiffAt_fst.prodMk ((h1.inv (by simp [hx])).smul contDiffAt_snd)
  have h1 {f : ℝ × ℍ[ℝ] → ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f (t, x)) :
      ContDiffAt ℝ 1 (fun q => f (p q)) (t, x) ∧
        ContDiffAt ℝ 1 (fun q => fderiv ℝ f (p q)) (t, x) ∧
          ∀ᶠ q in 𝓝 (t, x), DifferentiableAt ℝ f (p q) := by
    rw [← hp0] at hf
    refine ⟨(hf.of_le (by norm_num)).comp (t, x) hp,
      (hf.fderiv_right (m := 1) (by norm_num)).comp (t, x) hp, ?_⟩
    exact hp.continuousAt.eventually ((hf.eventually (by simp)).mono fun q hq =>
      hq.differentiableAt (by norm_num))
  obtain ⟨hC, hC', hC''⟩ := h1 hc
  obtain ⟨hD, hD', hD''⟩ := h1 hD
  have h2 : ContDiffAt ℝ 1 (fun q => fderiv ℝ D (p q) (1, 0) -
      (fderiv ℝ C (p q) (0, (p q).2 * imUnit k) + (D (p q) * C (p q) - C (p q) * D (p q))))
        (t, x) := by
    refine (hD'.clm_apply contDiffAt_const).sub ((hC'.clm_apply
      (contDiffAt_const.prodMk ((hp.snd).mul contDiffAt_const))).add
        ((hD.mul hC).sub (hC.mul hD)))
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (t, x), q.2 ≠ 0 :=
    continuousAt_snd.eventually_ne hx0
  filter_upwards [hC'', hD'', h3] with q hq hq' hq0
  have hn : ‖‖q.2‖⁻¹ • q.2‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0)]
  have e1 := deriv_time_eq (f := fun s => (A s).2 k) hn hq'.hasFDerivAt
  have e2 := frameDeriv_slice (f := fun s => (A s).1) hn hq.hasFDerivAt k
  rw [curvatureElectric, e1, SingularInstanton.covDeriv, e2, Ring.lie_def]
  simp only [C, D, p, hn, inv_one, one_smul]

/-- **The curvature contracted with a multiple of the time** over a part where the metric is
static. -/
theorem selfDualPart_smul_curvatureElectric {γ : ℝ → ℍ[ℝ] → ℝ} {G : Gram4} {g : Gram} (hx : ‖x‖ = 1)
    (hc : ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hB : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x))
    (hγ : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => γ q.1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hG : ∀ᶠ s in 𝓝 t, G s x = productGram (g x)) (hs : (g x).IsSymm) (hg : 0 < (g x).det)
    (k : Fin 3) :
    selfDualPart G (electric A fun s => (0, fun l y => γ s y • curvatureElectric A s l y))
        (fun s => covCurl (A s).2 fun l y => γ s y • curvatureElectric A s l y) t k x =
      deriv (fun s => γ s x) t • curvatureElectric A t k x +
        starTwo g (fun l y => frameDeriv (l + 1) (γ t) y • curvatureElectric A t (l + 2) y -
          frameDeriv (l + 2) (γ t) y • curvatureElectric A t (l + 1) y) k x +
        γ t x • (deriv (fun s => selfDualPart G (curvatureElectric A)
          (fun r => curvatureForm (A r).2) s k x) t +
            ⁅(A t).1 x, selfDualPart G (curvatureElectric A)
              (fun r => curvatureForm (A r).2) t k x⁆) := by
  have hE (l : Fin 3) := ((contDiffAt_curvatureElectric hx hc hB l).differentiableAt
    (by norm_num)).hasFDerivAt
  have h1 (l : Fin 3) : HasDerivAt (fun s => curvatureElectric A s l x)
      (deriv (fun s => curvatureElectric A s l x) t) t :=
    (hasDerivAt_comp_sphereCurve (f := fun s => curvatureElectric A s l) (hE l) (hasDerivAt_id t)
      (hasDerivAt_const t x) (fun _ => hx) rfl rfl).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s => γ s x) (deriv (fun s => γ s x) t) t :=
    (hasDerivAt_comp_sphereCurve hγ.hasFDerivAt (hasDerivAt_id t)
      (hasDerivAt_const t x) (fun _ => hx) rfl rfl).differentiableAt.hasDerivAt
  have h3 (i l : Fin 3) : frameDeriv i (fun y => γ t y • curvatureElectric A t l y) x =
      γ t x • frameDeriv i (curvatureElectric A t l) x +
        frameDeriv i (γ t) x • curvatureElectric A t l x := by
    have e := frameDeriv_slice (f := fun s y => γ s y • curvatureElectric A s l y) hx
      (hγ.hasFDerivAt.fun_smul (hE l)) i
    rw [frameDeriv_slice (f := fun s => curvatureElectric A s l) hx (hE l),
      frameDeriv_slice hx hγ.hasFDerivAt]
    refine e.trans ?_
    simp [hx]
  have h4 (β : Fin 3 → ℍ[ℝ]) (E : Fin 3 → ℍ[ℝ]) : starElectric (productGram (g x)) E β k =
      (√(g x).det)⁻¹ • ∑ l, g x k l • β l :=
    EndFraming.starElectric_productGram_apply hs hg E (fun l _ => β l) k
  have h5 : HasDerivAt (fun s => selfDualPart G (curvatureElectric A)
      (fun r => curvatureForm (A r).2) s k x) (deriv (fun s => curvatureElectric A s k x) t +
        (√(g x).det)⁻¹ • ∑ l, g x k l • (covCurl (A t).2 (curvatureElectric A t) l x -
          ⁅(A t).1 x, curvatureForm (A t).2 l x⁆)) t := by
    refine ((h1 k).fun_add ((HasDerivAt.fun_sum fun l _ => (hasDerivAt_curvatureForm hx hc hB
      l).fun_const_smul (g x k l)).fun_const_smul _)).congr_of_eventuallyEq ?_
    filter_upwards [hG] with s hs'
    rw [selfDualPart, hs', h4]
  rw [h5.deriv, selfDualPart, selfDualPart, hG.self_of_nhds, h4, h4, electric]
  have e1 : deriv (fun s => γ s x • curvatureElectric A s k x) t = _ := (h2.fun_smul (h1 k)).deriv
  have e2 : SingularInstanton.covDeriv (A t).2 (fun _ => 0) k x = 0 := by
    simp [SingularInstanton.covDeriv, frameDeriv_const, Ring.lie_def]
  have e3 (l : Fin 3) : covCurl (A t).2 (fun l y => γ t y • curvatureElectric A t l y) l x =
      γ t x • covCurl (A t).2 (curvatureElectric A t) l x +
        (frameDeriv (l + 1) (γ t) x • curvatureElectric A t (l + 2) x -
          frameDeriv (l + 2) (γ t) x • curvatureElectric A t (l + 1) x) := by
    simp only [covCurl, h3, Ring.lie_def, mul_smul_comm, smul_mul_assoc]
    module
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (· + _) e1) e2)
    (congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ (e3 l)))).trans ?_
  simp only [starTwo, Fin.sum_univ_three, Ring.lie_def, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc]
  module

end FurtherProofs.SingularCobordism
