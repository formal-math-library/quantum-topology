/-
Annular links in the closed thickened annulus and in its interior.
-/
import Canon.Knot.AnnularLink
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Links in the closed thickened annulus

The closed thickened annulus `A × I` can be pushed into its interior by a smooth family of maps that
starts with the identity. So it makes no difference for isotopy classes whether a link may touch the
boundary of `A × I`: every link in `A × I` can be pushed into the interior, and two links in the
interior that are isotopic in `A × I` are isotopic in the interior.

## Main results

* `FurtherNotions.mem_closure_thickenedAnnulus`: the closure of the interior of `A × I` is `A × I`.
* `FurtherNotions.exists_isAnnular_of_mem_closure`: a link in `A × I` is isotopic in `A × I` to an
  annular link.
* `FurtherNotions.annularIsotopic_iff_closure`: annular links are annularly isotopic if and only if
  they are isotopic in `A × I`.
-/

open scoped Manifold ContDiff
open Knot

namespace FurtherNotions

variable {n : ℕ}

/-- The factor by which the push at time `s` stretches the vectors of square length `x` of the
plane. -/
noncomputable def annulusFactor (s x : ℝ) : ℝ := 1 + s * (5 / 2 - x) / 20

/-- The push at time `s`: it moves the square radius towards `5 / 2` and the height towards
`1 / 2`. -/
noncomputable def annulusPush (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[annulusFactor s (p 0 ^ 2 + p 1 ^ 2) * p 0, annulusFactor s (p 0 ^ 2 + p 1 ^ 2) * p 1,
    p 2 + s * (1 / 2 - p 2) / 10]

theorem annulusPush_zero (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    annulusPush s p 0 = annulusFactor s (p 0 ^ 2 + p 1 ^ 2) * p 0 := rfl

theorem annulusPush_one (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    annulusPush s p 1 = annulusFactor s (p 0 ^ 2 + p 1 ^ 2) * p 1 := rfl

theorem annulusPush_two (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    annulusPush s p 2 = p 2 + s * (1 / 2 - p 2) / 10 := rfl

/-- The push starts with the identity. -/
theorem annulusPush_zero_left (p : EuclideanSpace ℝ (Fin 3)) : annulusPush 0 p = p := by
  ext i
  fin_cases i
  · simp [annulusPush_zero, annulusFactor]
  · simp [annulusPush_one, annulusFactor]
  · simp [annulusPush_two]

/-- The factor is between `0.9` and `1.1` for square lengths between `1` and `4`. -/
theorem annulusFactor_pos {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : 1 ≤ x) (hx' : x ≤ 4) :
    0.9 < annulusFactor s x ∧ annulusFactor s x < 1.1 := by
  rw [annulusFactor]
  constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 hx), mul_nonneg hs (sub_nonneg.2 hx')]

/-- The push moves the square radii between `1` and `4` away from `1` and `4`. -/
theorem annulusFactor_mem {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : 1 ≤ x) (hx' : x ≤ 4)
    (h : 0 < s ∨ 1 < x ∧ x < 4) :
    1 < annulusFactor s x ^ 2 * x ∧ annulusFactor s x ^ 2 * x < 4 := by
  obtain ⟨h₁, h₂⟩ := annulusFactor_pos hs hs' hx hx'
  rcases le_total x (5 / 2) with hx2 | hx2
  · refine ⟨?_, by nlinarith⟩
    rcases hx.eq_or_lt with rfl | hx1
    · have h₃ : 1 < annulusFactor s 1 := by
        rw [annulusFactor]
        linarith [h.resolve_right fun h => lt_irrefl _ h.1]
      nlinarith
    · have h₃ : 1 ≤ annulusFactor s x := by
        rw [annulusFactor]
        linarith [mul_nonneg hs (sub_nonneg.2 hx2)]
      nlinarith [one_le_pow₀ h₃ (n := 2)]
  · refine ⟨by nlinarith, ?_⟩
    rcases hx'.eq_or_lt with rfl | hx1
    · have h₃ : annulusFactor s 4 < 1 := by
        rw [annulusFactor]
        linarith [h.resolve_right fun h => lt_irrefl _ h.2]
      nlinarith
    · have h₃ : annulusFactor s x ≤ 1 := by
        rw [annulusFactor]
        linarith [mul_nonneg hs (sub_nonneg.2 hx2)]
      nlinarith [pow_le_one₀ (by linarith) h₃ (n := 2)]

/-- The square radius after the push. -/
theorem annulusPush_sq (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    annulusPush s p 0 ^ 2 + annulusPush s p 1 ^ 2 =
      annulusFactor s (p 0 ^ 2 + p 1 ^ 2) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
  rw [annulusPush_zero, annulusPush_one]
  ring

/-- The push is smooth in the time and the point. -/
theorem contDiff_annulusPush :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => annulusPush q.1 q.2 := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_snd) i
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 + q.1 * (5 / 2 - (q.2 0 ^ 2 + q.2 1 ^ 2)) / 20) * q.2 0
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 + q.1 * (5 / 2 - (q.2 0 ^ 2 + q.2 1 ^ 2)) / 20) * q.2 1
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      q.2 2 + q.1 * (1 / 2 - q.2 2) / 10
    fun_prop

/-- The push at a positive time moves the closed thickened annulus into its interior, and the push
at any time keeps the interior. -/
theorem annulusPush_mem {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : (1 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 4) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1)
    (h : 0 < s ∨ p ∈ thickenedAnnulus) : annulusPush s p ∈ thickenedAnnulus := by
  obtain ⟨h₁, h₂⟩ := annulusFactor_mem hs hs' hp.1.1 hp.1.2 (h.imp_right fun h => h.1)
  refine ⟨by rw [annulusPush_sq]; exact ⟨h₁, h₂⟩, ?_⟩
  rw [annulusPush_two]
  rcases h with h | h
  · constructor <;> nlinarith [mul_nonneg hs hp.2.1, mul_nonneg hs (sub_nonneg.2 hp.2.2)]
  · constructor <;> nlinarith [mul_nonneg hs h.2.1.le, mul_nonneg hs (sub_nonneg.2 h.2.2.le),
      h.2.1, h.2.2]

/-- **The closure of the interior of the thickened annulus is the closed thickened annulus.** -/
theorem mem_closure_thickenedAnnulus {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ closure thickenedAnnulus ↔
      (1 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 4) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 := by
  constructor
  · refine fun h => closure_minimal (t := {p : EuclideanSpace ℝ (Fin 3) |
      (1 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 4) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1})
      (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩) ?_ h
    have h₁ : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
    have h₂ : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
    exact ((isClosed_le continuous_const h₁).inter (isClosed_le h₁ continuous_const)).inter
      ((isClosed_le continuous_const h₂).inter (isClosed_le h₂ continuous_const))
  · intro hp
    have hc : Continuous fun s => annulusPush s p :=
      contDiff_annulusPush.continuous.comp (Continuous.prodMk_left p)
    refine mem_closure_of_tendsto (b := nhdsWithin (0 : ℝ) (Set.Ioi 0))
      ((hc.tendsto' 0 p (annulusPush_zero_left p)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    exact annulusPush_mem hs.1.le hs.2 hp (Or.inl hs.1)

/-- The push stays in the closed thickened annulus. -/
theorem annulusPush_mem_closure {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closure thickenedAnnulus) : annulusPush s p ∈ closure thickenedAnnulus := by
  rcases hs.eq_or_lt with rfl | h
  · rwa [annulusPush_zero_left]
  · exact subset_closure (annulusPush_mem hs hs' (mem_closure_thickenedAnnulus.1 hp) (Or.inl h))

/-- Different points of the closed thickened annulus are pushed to different points. -/
theorem annulusPush_injOn {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Set.InjOn (annulusPush s) (closure thickenedAnnulus) := by
  intro p hp q hq h
  obtain ⟨⟨hp₁, hp₂⟩, -⟩ := mem_closure_thickenedAnnulus.1 hp
  obtain ⟨⟨hq₁, hq₂⟩, -⟩ := mem_closure_thickenedAnnulus.1 hq
  have h₀ : annulusFactor s (p 0 ^ 2 + p 1 ^ 2) * p 0 =
    annulusFactor s (q 0 ^ 2 + q 1 ^ 2) * q 0 := congrArg (· 0) h
  have h₁ : annulusFactor s (p 0 ^ 2 + p 1 ^ 2) * p 1 =
    annulusFactor s (q 0 ^ 2 + q 1 ^ 2) * q 1 := congrArg (· 1) h
  have h₂ : p 2 + s * (1 / 2 - p 2) / 10 = q 2 + s * (1 / 2 - q 2) / 10 := congrArg (· 2) h
  have hsq : p 0 ^ 2 + p 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    have h₃ := annulusPush_sq s p
    rw [h, annulusPush_sq] at h₃
    generalize p 0 ^ 2 + p 1 ^ 2 = x at *
    generalize q 0 ^ 2 + q 1 ^ 2 = y at *
    have h₄ : (x - y) * ((1 + s / 8) ^ 2 - 2 * (1 + s / 8) * (s / 20) * (x + y) +
        (s / 20) ^ 2 * (x ^ 2 + x * y + y ^ 2)) = 0 := by
      rw [annulusFactor, annulusFactor] at h₃
      linear_combination -h₃
    refine sub_eq_zero.1 ((mul_eq_zero.1 h₄).resolve_right (ne_of_gt ?_))
    have h₅ : 0 ≤ (s / 20) ^ 2 * (x ^ 2 + x * y + y ^ 2) := by positivity
    nlinarith [mul_nonneg hs (sub_nonneg.2 hp₂), mul_nonneg hs (sub_nonneg.2 hq₂)]
  have hf : annulusFactor s (q 0 ^ 2 + q 1 ^ 2) ≠ 0 :=
    ne_of_gt (by linarith [(annulusFactor_pos hs hs' hq₁ hq₂).1])
  rw [hsq] at h₀ h₁
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hf h₀
  · exact mul_left_cancel₀ hf h₁
  · change p 2 = q 2
    have h₆ : (1 - s / 10) * (p 2 - q 2) = 0 := by linear_combination h₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 h₆).resolve_left (ne_of_gt (by linarith)))

/-- The push is an immersion on the closed thickened annulus: a curve that stops after the push
stops before. -/
theorem hasDerivAt_zero_of_annulusPush {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hp : γ t ∈ closure thickenedAnnulus)
    (h : HasDerivAt (fun t => annulusPush s (γ t)) 0 t) : v = 0 := by
  obtain ⟨⟨hp₁, hp₂⟩, -⟩ := mem_closure_thickenedAnnulus.1 hp
  have hc : ∀ i, HasDerivAt (fun t => γ t i) (v i) t := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hd : ∀ i, HasDerivAt (fun t => annulusPush s (γ t) i) 0 t := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hf := ((((((hc 0).pow 2).add ((hc 1).pow 2)).const_sub (5 / 2)).const_mul s).div_const
    20).const_add 1
  have h₀ := (hd 0).unique (hf.mul (hc 0))
  have h₁ := (hd 1).unique (hf.mul (hc 1))
  have h₂ := (hd 2).unique ((hc 2).add ((((hc 2).const_sub (1 / 2)).const_mul s).div_const 10))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.pow_apply] at h₀ h₁ h₂
  have hw : γ t 0 * v 0 + γ t 1 * v 1 = 0 := by
    have h₃ : (γ t 0 * v 0 + γ t 1 * v 1) *
        (1 + s / 8 - 3 * (s / 20) * (γ t 0 ^ 2 + γ t 1 ^ 2)) = 0 := by
      linear_combination -(γ t 0 * h₀ + γ t 1 * h₁)
    refine (mul_eq_zero.1 h₃).resolve_right (ne_of_gt ?_)
    nlinarith [mul_nonneg hs (sub_nonneg.2 hp₂)]
  have hf₀ : ∀ w, (1 + s * (5 / 2 - (γ t 0 ^ 2 + γ t 1 ^ 2)) / 20) * w = 0 → w = 0 := fun w hw =>
    (mul_eq_zero.1 hw).resolve_left
      (ne_of_gt (lt_trans (by norm_num) (annulusFactor_pos hs hs' hp₁ hp₂).1))
  ext i
  fin_cases i
  · refine hf₀ (v 0) ?_
    linear_combination -h₀ + s / 10 * γ t 0 * hw
  · refine hf₀ (v 1) ?_
    linear_combination -h₁ + s / 10 * γ t 1 * hw
  · refine (mul_eq_zero.1 (?_ : (1 - s / 10) * v 2 = 0)).resolve_left (ne_of_gt (by linarith))
    linear_combination -h₂

/-- A link in the closed thickened annulus after the push at time `s`. -/
noncomputable def annulusPushLink (s : Set.Icc (0 : ℝ) 1)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : ∀ i t, L i t ∈ closure thickenedAnnulus) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n where
  toFun i t := annulusPush s (L i t)
  contMDiff' i := (contDiff_annulusPush.comp
    (contDiff_const.prodMk (contMDiff_iff_contDiff.1 (L.contMDiff i)))).contMDiff
  periodic' i := L.periodic_comp_left _ i
  mfderiv_ne_zero' i t h := by
    have h₁ : DifferentiableAt ℝ (L i) t :=
      (contMDiff_iff_contDiff.1 (L.contMDiff i)).differentiable (by simp) t
    have h₂ : DifferentiableAt ℝ (fun t => annulusPush s (L i t)) t :=
      (contDiff_annulusPush.comp (contDiff_const.prodMk
        (contMDiff_iff_contDiff.1 (L.contMDiff i)))).differentiable (by simp) t
    have h₃ : deriv (fun t => annulusPush s (L i t)) t = 0 := by
      rw [mfderiv_eq_fderiv] at h
      exact congrArg (fun φ => φ (1 : ℝ)) h
    have h₄ := hasDerivAt_zero_of_annulusPush s.2.1 s.2.2 h₁.hasDerivAt (hL i t)
      (h₃ ▸ h₂.hasDerivAt)
    refine L.mfderiv_ne_zero i t ?_
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring h₄
  injective' i j t t' h := L.injective (annulusPush_injOn s.2.1 s.2.2 (hL i t) (hL j t') h)

/-- A smooth family of curves after the push at times that vary smoothly. -/
theorem contMDiff_annulusPush {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p => annulusPush (σ p.1) (f p) :=
  contDiff_annulusPush.contMDiff.comp ((hσ.contMDiff.comp contMDiff_fst).prodMk_space hf)

/-- **Every link in the closed thickened annulus can be pushed into its interior**: it is isotopic
in the closed thickened annulus to an annular link. -/
theorem exists_isAnnular_of_mem_closure (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t ∈ closure thickenedAnnulus) :
    ∃ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
        F 0 = L ∧ (∀ u i t, F u i t ∈ closure thickenedAnnulus) ∧ ∀ u, 0 < u → (F u).IsAnnular := by
  refine ⟨fun u => annulusPushLink ⟨Real.smoothTransition u, Real.smoothTransition.nonneg u,
    Real.smoothTransition.le_one u⟩ L hL, fun i => contMDiff_annulusPush
      Real.smoothTransition.contDiff ((L.contMDiff i).comp contMDiff_snd), Link.ext fun i t => ?_,
    fun u i t => annulusPush_mem_closure (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u) (hL i t),
    fun u hu i t => annulusPush_mem (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u) (mem_closure_thickenedAnnulus.1 (hL i t))
      (Or.inl (Real.smoothTransition.pos_of_pos hu))⟩
  change annulusPush (Real.smoothTransition 0) (L i t) = L i t
  rw [Real.smoothTransition.zero, annulusPush_zero_left]

/-- **Isotopy in the closed thickened annulus and in its interior agree**: two annular links are
annularly isotopic if and only if they can be joined by a smooth family of links that may touch the
boundary of the thickened annulus. -/
theorem annularIsotopic_iff_closure {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsAnnular) (hL' : L'.IsAnnular) :
    L.AnnularIsotopic L' ↔
      ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
          F 0 = L.reindex σ ∧ F 1 = L' ∧ ∀ u i t, F u i t ∈ closure thickenedAnnulus := by
  refine ⟨fun ⟨σ, F, hF, h₀, h₁, h⟩ => ⟨σ, F, hF, h₀, h₁, fun u i t => subset_closure (h u i t)⟩,
    fun ⟨σ, F, hF, h₀, h₁, h⟩ => ?_⟩
  let χ := Real.smoothTransition
  have hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hs : ∀ u, χ u * (1 - χ u) ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg (hχ u).1 (sub_nonneg.2 (hχ u).2), by nlinarith [hχ u]⟩
  have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have hend : ∀ u, χ u * (1 - χ u) = 0 → annulusPushLink ⟨χ u * (1 - χ u), hs u⟩ (F (χ u)) (h _) =
      F (χ u) := fun u hu => Link.ext fun i t => by
    change annulusPush (χ u * (1 - χ u)) (F (χ u) i t) = F (χ u) i t
    rw [hu, annulusPush_zero_left]
  refine ⟨σ, fun u => annulusPushLink ⟨χ u * (1 - χ u), hs u⟩ (F (χ u)) (h _), fun i =>
    contMDiff_annulusPush (hc.mul (contDiff_const.sub hc)) ((hF i).comp
      ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)), ?_, ?_, fun u => ?_⟩
  · have h : χ 0 = 0 := Real.smoothTransition.zero
    exact (hend 0 (by rw [h, zero_mul])).trans (by rw [h, h₀])
  · have h : χ 1 = 1 := Real.smoothTransition.one
    exact (hend 1 (by rw [h, sub_self, mul_zero])).trans (by rw [h, h₁])
  · rcases (hs u).1.eq_or_lt with hu | hu
    · refine (congrArg Link.IsAnnular (hend u hu.symm)).mpr ?_
      rcases mul_eq_zero.1 hu.symm with hu | hu
      · rw [hu, h₀]
        exact fun i t => hL (σ i) t
      · rw [← sub_eq_zero.1 hu, h₁]
        exact hL'
    · exact fun i t => annulusPush_mem (hs u).1 (hs u).2 (mem_closure_thickenedAnnulus.1 (h _ i t))
        (Or.inl hu)

end FurtherNotions
