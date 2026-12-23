/-
The variation of the holonomy of a flat connection over a slab with moving ends.
-/
import Canon.Lemmas.Analysis.PartialDeriv
import Canon.Lemmas.Kontsevich.Invariance.IteratedIntegral
import Canon.Lemmas.Kontsevich.Invariance.WordSeries

/-!
# The variation of the holonomy of a slab

Let `A = ∑ φ_q τ_q` and `B = ∑ ψ_q τ_q` be the coefficients of `dt` and `dξ` of a connection
with values in the elements of degree one of a graded algebra, with coefficient functions that
are jointly smooth on a product `Λ × I`.  If the connection is flat, in the form that the
coefficient forms are closed and `A` and `B` commute at every point, then the holonomy `H` in
the direction `t` from a level `b ξ` to a level `a ξ` satisfies
`d/dξ H = Δ_a H - H Δ_b`, where `Δ_c = B + c' A` at the point `(ξ, c ξ)`.

The proof compares `∂_ξ H` with `B H - H Δ_b`: their difference solves the linear equation
`∂_t X = A X` and vanishes at the lower level, so it vanishes.

## Main definitions

* `Kontsevich.Invariance.slabHol`: the holonomy of a slab, a series of iterated integrals.

## Main results

* `Kontsevich.Invariance.dHasDerivAt_slabHol`: the variation of the holonomy of a slab.
-/

open scoped ContDiff

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

section SlabVariation

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q]

/-- The holonomy of a slab: the series of the iterated integrals, from the level `b ξ` to the
level `a ξ`, of the words in the letters `q` with the functions `φ q ξ`. -/
def slabHol (τ : Q → 𝒜 1) (φ : Q → ℝ → ℝ → ℂ) (a b : ℝ → ℝ) (ξ : ℝ) : GradedCompletion 𝒜 :=
  wordSeries τ fun l => iterInt (fun q => φ q ξ) l (a ξ) (b ξ)

/-- An element `∑ f(q) τ_q` of degree one is the series of words whose coefficients are `f` on
the words of one letter and zero on the other words. -/
theorem ofHomogeneous_sum_eq_wordSeries (τ : Q → 𝒜 1) (f : Q → ℂ) :
    GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, f q • τ q) =
      wordSeries τ (consCoeff f unitCoeff) := by
  rw [← ofHomogeneous_mul_wordSeries, wordSeries_unitCoeff, mul_one]

/-- Two elements of degree one whose product in the algebra does not depend on the order
commute in the completion. -/
theorem ofHomogeneous_one_mul_comm {x y : 𝒜 1} (h : (x : A) * y = y * x) :
    GradedCompletion.ofHomogeneous 𝒜 1 x * GradedCompletion.ofHomogeneous 𝒜 1 y =
      GradedCompletion.ofHomogeneous 𝒜 1 y * GradedCompletion.ofHomogeneous 𝒜 1 x := by
  refine GradedCompletion.ext fun d => ?_
  rcases d with _ | n
  · rw [component_zero_ofHomogeneous_one_mul, component_zero_ofHomogeneous_one_mul]
  · rw [component_ofHomogeneous_one_mul, component_ofHomogeneous_one_mul,
      GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact h
    · rw [mul_zero, mul_zero]

/-- An element `∑ f(q) τ_q` of degree one whose coefficients are differentiable functions of a
real variable is differentiable, coefficient by coefficient. -/
theorem dHasDerivAt_ofHomogeneous_sum (τ : Q → 𝒜 1) {f : ℝ → Q → ℂ} {f' : Q → ℂ} {x : ℝ}
    (h : ∀ q, HasDerivAt (fun y => f y q) (f' q) x) :
    DHasDerivAt 𝒜 (fun y => GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, f y q • τ q))
      (GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, f' q • τ q)) x := by
  simp only [ofHomogeneous_sum_eq_wordSeries]
  refine dHasDerivAt_wordSeries τ fun l => ?_
  rcases l with _ | ⟨q, l⟩
  · exact hasDerivAt_const x 0
  · exact (h q).mul_const (unitCoeff l)

/-- The element of degree one with the coefficients `f + r g` is the sum of the element with the
coefficients `f` and `r` times the element with the coefficients `g`. -/
theorem ofHomogeneous_sum_add_mul (τ : Q → 𝒜 1) (f g : Q → ℂ) (r : ℂ) :
    GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, (f q + r * g q) • τ q) =
      GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, f q • τ q) +
        r • GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, g q • τ q) := by
  rw [← map_smul, ← map_add]
  congr 1
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- **Variation of the holonomy of a flat connection over a moving slab.**  Let
`A = ∑ φ_q τ_q` and `B = ∑ ψ_q τ_q` be the coefficients of `dt` and `dξ` of a connection whose
coefficient functions are jointly smooth on `Λ × I`, closed (`∂_ξ φ_q = ∂_t ψ_q`) and with
`A B = B A` at every point.  Then the holonomy in the direction `t` from the level `b ξ` to the
level `a ξ` has derivative `Δ_a H - H Δ_b` in `ξ`, where `Δ_c = B + c' A` at the level `c ξ` is
the connection along the curve `ξ ↦ (ξ, c ξ)`. -/
theorem dHasDerivAt_slabHol [∀ d, FiniteDimensional ℂ (𝒜 d)] (τ : Q → 𝒜 1) {Λ I : Set ℝ}
    (hΛ : IsOpen Λ) (hI : IsOpen I) (hΛc : Convex ℝ Λ) (hIc : Convex ℝ I)
    {φ ψ : Q → ℝ → ℝ → ℂ}
    (hφ : ∀ q, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ q p.1 p.2) (Λ ×ˢ I))
    (hψ : ∀ q, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ψ q p.1 p.2) (Λ ×ˢ I))
    (hclosed : ∀ q, ∀ ξ ∈ Λ, ∀ t ∈ I, deriv (fun x => φ q x t) ξ = deriv (fun s => ψ q ξ s) t)
    (hcomm : ∀ ξ ∈ Λ, ∀ t ∈ I,
      (∑ q, φ q ξ t • (τ q : A)) * (∑ q, ψ q ξ t • (τ q : A)) =
        (∑ q, ψ q ξ t • (τ q : A)) * ∑ q, φ q ξ t • (τ q : A))
    {a b : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a Λ) (hb : ContDiffOn ℝ ∞ b Λ)
    (haI : ∀ ξ ∈ Λ, a ξ ∈ I) (hbI : ∀ ξ ∈ Λ, b ξ ∈ I) {ξ : ℝ} (hξ : ξ ∈ Λ) :
    DHasDerivAt 𝒜 (slabHol τ φ a b)
      (GradedCompletion.ofHomogeneous 𝒜 1
            (∑ q, (ψ q ξ (a ξ) + deriv a ξ * φ q ξ (a ξ)) • τ q) * slabHol τ φ a b ξ -
        slabHol τ φ a b ξ * GradedCompletion.ofHomogeneous 𝒜 1
            (∑ q, (ψ q ξ (b ξ) + deriv b ξ * φ q ξ (b ξ)) • τ q)) ξ := by
  have hO : IsOpen (Λ ×ˢ I) := hΛ.prod hI
  -- the coefficients of the holonomy from the level `b x` to the level `t`
  set c : List Q → ℝ → ℝ → ℂ := fun l x t => iterInt (fun q => φ q x) l t (b x) with hc
  have hcs : ∀ l, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c l p.1 p.2) (Λ ×ˢ I) :=
    fun l => contDiffOn_iterInt hΛ hI hΛc hIc hφ hb hbI l
  -- the derivative of the coefficients in the level
  have hct : ∀ l, ∀ x ∈ Λ, ∀ t ∈ I, HasDerivAt (fun s => c l x s)
      (consCoeff (fun q => φ q x t) (fun l => c l x t) l) t := by
    intro l x hx t ht
    rcases l with _ | ⟨q, w⟩
    · exact hasDerivAt_const t 1
    · exact hasDerivAt_iterInt_cons hI hIc hφ q w hx ht (hbI x hx)
  -- the derivative of the coefficients in the parameter
  have hcx : ∀ l, ∀ x ∈ Λ, ∀ t ∈ I, HasDerivAt (fun x' => c l x' t)
      (deriv (fun x' => c l x' t) x) x := fun l x hx t ht =>
    Analysis.hasDerivAt_fst_of_contDiffOn (f := c l) hO (hcs l) (mk_mem_prod hx ht)
  have hφx : ∀ q, ∀ x ∈ Λ, ∀ t ∈ I, HasDerivAt (fun x' => φ q x' t)
      (deriv (fun x' => φ q x' t) x) x := fun q x hx t ht =>
    Analysis.hasDerivAt_fst_of_contDiffOn (f := φ q) hO (hφ q) (mk_mem_prod hx ht)
  -- the series
  set H : ℝ → ℝ → GradedCompletion 𝒜 := fun x t => wordSeries τ fun l => c l x t with hH
  set Hξ : ℝ → ℝ → GradedCompletion 𝒜 :=
    fun x t => wordSeries τ fun l => deriv (fun x' => c l x' t) x with hHξ
  set As : ℝ → ℝ → GradedCompletion 𝒜 :=
    fun x t => GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, φ q x t • τ q) with hAs
  set Bs : ℝ → ℝ → GradedCompletion 𝒜 :=
    fun x t => GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, ψ q x t • τ q) with hBs
  set dA : ℝ → ℝ → GradedCompletion 𝒜 := fun x t =>
    GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, deriv (fun x' => φ q x' t) x • τ q) with hdA
  -- the holonomy solves the equation of parallel transport in the level
  have hHt : ∀ x ∈ Λ, ∀ t ∈ I, DHasDerivAt 𝒜 (fun s => H x s) (As x t * H x t) t := by
    intro x hx t ht
    have h := dHasDerivAt_wordSeries (𝒜 := 𝒜) τ (c := fun s l => c l x s)
      (c' := consCoeff (fun q => φ q x t) (fun l => c l x t)) (x := t)
      fun l => hct l x hx t ht
    rw [← ofHomogeneous_mul_wordSeries] at h
    exact h
  -- the derivative of the holonomy in the parameter, at a fixed level
  have hHx : ∀ x ∈ Λ, ∀ t ∈ I, DHasDerivAt 𝒜 (fun x' => H x' t) (Hξ x t) x :=
    fun x hx t ht => dHasDerivAt_wordSeries (𝒜 := 𝒜) τ (c := fun x' l => c l x' t)
      (c' := fun l => deriv (fun x' => c l x' t) x) (x := x) fun l => hcx l x hx t ht
  -- the derivative in the level of the derivative in the parameter
  have hHξt : ∀ x ∈ Λ, ∀ t ∈ I,
      DHasDerivAt 𝒜 (fun s => Hξ x s) (dA x t * H x t + As x t * Hξ x t) t := by
    intro x hx t ht
    have hmem : (x, t) ∈ Λ ×ˢ I := mk_mem_prod hx ht
    have h := dHasDerivAt_wordSeries (𝒜 := 𝒜) τ
      (c := fun s l => deriv (fun x' => c l x' s) x)
      (c' := fun l => consCoeff (fun q => deriv (fun x' => φ q x' t) x) (fun l => c l x t) l +
        consCoeff (fun q => φ q x t) (fun l => deriv (fun x' => c l x' t) x) l) (x := t) ?_
    · rw [wordSeries_add, ← ofHomogeneous_mul_wordSeries, ← ofHomogeneous_mul_wordSeries] at h
      exact h
    · intro l
      have h1 := Analysis.hasDerivAt_snd_of_contDiffOn
        (f := fun x' s => deriv (fun x'' => c l x'' s) x') hO
        (Analysis.contDiffOn_deriv_fst (f := c l) hO (hcs l)) hmem
      have h2 : deriv (fun s => deriv (fun x'' => c l x'' s) x) t =
          deriv (fun x' => deriv (fun s => c l x' s) t) x :=
        (Analysis.deriv_deriv_comm (f := c l) hO (hcs l) hmem).symm
      have h3 : (fun x' => deriv (fun s => c l x' s) t) =ᶠ[nhds x]
          fun x' => consCoeff (fun q => φ q x' t) (fun l => c l x' t) l := by
        filter_upwards [hΛ.mem_nhds hx] with x' hx'
        exact (hct l x' hx' t ht).deriv
      have h4 : deriv (fun x' => consCoeff (fun q => φ q x' t) (fun l => c l x' t) l) x =
          consCoeff (fun q => deriv (fun x' => φ q x' t) x) (fun l => c l x t) l +
            consCoeff (fun q => φ q x t) (fun l => deriv (fun x' => c l x' t) x) l := by
        rcases l with _ | ⟨q, w⟩
        · show deriv (fun _ => (0 : ℂ)) x = 0 + 0
          rw [deriv_const, add_zero]
        · show deriv (fun x' => φ q x' t * c w x' t) x =
            deriv (fun x' => φ q x' t) x * c w x t + φ q x t * deriv (fun x' => c w x' t) x
          exact ((hφx q x hx t ht).mul (hcx w x hx t ht)).deriv
      rw [h2, h3.deriv_eq, h4] at h1
      exact h1
  -- the coefficient of `dξ` is differentiable in the level
  have hBt : ∀ x ∈ Λ, ∀ t ∈ I, DHasDerivAt 𝒜 (fun s => Bs x s) (dA x t) t := by
    intro x hx t ht
    have h := dHasDerivAt_ofHomogeneous_sum (𝒜 := 𝒜) τ (f := fun s q => ψ q x s)
      (f' := fun q => deriv (fun s => ψ q x s) t) (x := t) fun q =>
        Analysis.hasDerivAt_snd_of_contDiffOn (f := ψ q) hO (hψ q) (mk_mem_prod hx ht)
    have e : dA x t = GradedCompletion.ofHomogeneous 𝒜 1
        (∑ q, deriv (fun s => ψ q x s) t • τ q) := by
      show GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, deriv (fun x' => φ q x' t) x • τ q) = _
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hclosed q x hx t ht]
    rw [e]
    exact h
  -- the two coefficients of the connection commute
  have hAB : ∀ x ∈ Λ, ∀ t ∈ I, As x t * Bs x t = Bs x t * As x t := by
    intro x hx t ht
    refine ofHomogeneous_one_mul_comm ?_
    have h := hcomm x hx t ht
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  -- the connection along the lower level
  set Δb : ℝ → GradedCompletion 𝒜 := fun x => GradedCompletion.ofHomogeneous 𝒜 1
    (∑ q, (ψ q x (b x) + deriv b x * φ q x (b x)) • τ q) with hΔb
  have hΔb' : ∀ x, Δb x = Bs x (b x) + ((deriv b x : ℝ) : ℂ) • As x (b x) := fun x =>
    ofHomogeneous_sum_add_mul τ (fun q => ψ q x (b x)) (fun q => φ q x (b x)) _
  -- the derivative in the parameter at a fixed level is `B H - H Δ_b`
  have hX : ∀ x ∈ Λ, ∀ t ∈ I, Hξ x t - Bs x t * H x t + H x t * Δb x = 0 := by
    intro x hx
    refine eq_zero_of_linear_ode (𝒜 := 𝒜) (Ω := fun t => As x t)
      (D := fun t => Hξ x t - Bs x t * H x t + H x t * Δb x) hI hIc.isPreconnected
      (fun t _ => ?_) (fun t ht => ?_) (hbI x hx) ?_
    · rw [hAs, GradedCompletion.component_ofHomogeneous, if_neg (by norm_num)]
    · have h1 := ((hHξt x hx t ht).sub ((hBt x hx t ht).mul (hHt x hx t ht))).add
        ((hHt x hx t ht).mul_const (Δb x))
      have e : As x t * (Hξ x t - Bs x t * H x t + H x t * Δb x) =
          dA x t * H x t + As x t * Hξ x t - (dA x t * H x t + Bs x t * (As x t * H x t)) +
            As x t * H x t * Δb x := by
        rw [← mul_assoc (Bs x t), ← hAB x hx t ht, mul_add, mul_sub, mul_assoc (As x t) (Bs x t),
          mul_assoc (As x t) (H x t)]
        abel
      rw [e]
      exact h1
    · -- at the lower level
      have hb' : HasDerivAt b (deriv b x) x :=
        ((hb.contDiffAt (hΛ.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
      have hu : ∀ l, c l x (b x) = unitCoeff l := by
        intro l
        rcases l with _ | ⟨q, w⟩
        · rfl
        · exact iterInt_cons_self _ q w (b x)
      have hH1 : H x (b x) = 1 := by
        show wordSeries τ (fun l => c l x (b x)) = 1
        rw [← wordSeries_unitCoeff τ]
        congr 1
        funext l
        exact hu l
      have hHξ1 : Hξ x (b x) = (-((deriv b x : ℝ) : ℂ)) • As x (b x) := by
        show wordSeries τ (fun l => deriv (fun x' => c l x' (b x)) x) =
          (-((deriv b x : ℝ) : ℂ)) •
            GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, φ q x (b x) • τ q)
        rw [ofHomogeneous_sum_eq_wordSeries, ← wordSeries_smul]
        congr 1
        funext l
        rcases l with _ | ⟨q, w⟩
        · show deriv (fun _ => (1 : ℂ)) x = _
          rw [deriv_const]
          simp [consCoeff]
        · have h1 := Analysis.hasDerivAt_comp_graph (f := c (q :: w)) hO (hcs (q :: w)) hb'
            (mk_mem_prod hx (hbI x hx))
          have h2 : (fun x' => c (q :: w) x' (b x')) = fun _ => 0 := by
            funext x'
            exact iterInt_cons_self _ q w (b x')
          rw [h2] at h1
          have h3 := (hasDerivAt_const x (0 : ℂ)).unique h1
          have h4 := (hct (q :: w) x hx (b x) (hbI x hx)).deriv
          rw [h4] at h3
          have h5 : consCoeff (fun q => φ q x (b x)) (fun l => c l x (b x)) (q :: w) =
              consCoeff (fun q => φ q x (b x)) unitCoeff (q :: w) := by
            show φ q x (b x) * c w x (b x) = φ q x (b x) * unitCoeff w
            rw [hu w]
          rw [h5, Complex.real_smul] at h3
          linear_combination -h3
      rw [hH1, hHξ1, hΔb' x, mul_one, one_mul, neg_smul]
      abel
  -- the derivative along the upper level
  have ha' : HasDerivAt a (deriv a ξ) ξ :=
    ((ha.contDiffAt (hΛ.mem_nhds hξ)).differentiableAt (by simp)).hasDerivAt
  have hmain : DHasDerivAt 𝒜 (fun x => H x (a x))
      (Hξ ξ (a ξ) + ((deriv a ξ : ℝ) : ℂ) • (As ξ (a ξ) * H ξ (a ξ))) ξ := by
    have h := dHasDerivAt_wordSeries (𝒜 := 𝒜) τ (c := fun x l => c l x (a x))
      (c' := fun l => deriv (fun x' => c l x' (a ξ)) ξ +
        ((deriv a ξ : ℝ) : ℂ) * consCoeff (fun q => φ q ξ (a ξ)) (fun l => c l ξ (a ξ)) l)
      (x := ξ) ?_
    · rw [wordSeries_add, wordSeries_smul, ← ofHomogeneous_mul_wordSeries] at h
      exact h
    · intro l
      have h1 := Analysis.hasDerivAt_comp_graph (f := c l) hO (hcs l) ha'
        (mk_mem_prod hξ (haI ξ hξ))
      rw [(hct l ξ hξ (a ξ) (haI ξ hξ)).deriv, Complex.real_smul] at h1
      exact h1
  have hΔa : GradedCompletion.ofHomogeneous 𝒜 1
      (∑ q, (ψ q ξ (a ξ) + deriv a ξ * φ q ξ (a ξ)) • τ q) =
        Bs ξ (a ξ) + ((deriv a ξ : ℝ) : ℂ) • As ξ (a ξ) :=
    ofHomogeneous_sum_add_mul τ (fun q => ψ q ξ (a ξ)) (fun q => φ q ξ (a ξ)) _
  have hfin : Hξ ξ (a ξ) + ((deriv a ξ : ℝ) : ℂ) • (As ξ (a ξ) * H ξ (a ξ)) =
      (Bs ξ (a ξ) + ((deriv a ξ : ℝ) : ℂ) • As ξ (a ξ)) * H ξ (a ξ) - H ξ (a ξ) * Δb ξ := by
    have h := hX ξ hξ (a ξ) (haI ξ hξ)
    have h' : Hξ ξ (a ξ) = Bs ξ (a ξ) * H ξ (a ξ) - H ξ (a ξ) * Δb ξ := by
      rw [← sub_eq_zero, ← h]
      abel
    rw [add_mul, smul_mul_assoc, h']
    abel
  rw [hfin] at hmain
  rw [hΔa]
  exact hmain

end SlabVariation

end Invariance

end Kontsevich

end
