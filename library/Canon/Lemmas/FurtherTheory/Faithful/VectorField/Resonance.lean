/-
The resonant points determine the sections over a complex torus of a bundle of one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HarmonicCoefficient

/-!
# Resonant points

A point of the half-plane is resonant for given factors if these are the phases at the point.  The
holomorphic sections over a complex torus of a bundle of one-forms, with given factors, have at most
the dimension of the number of orbits of resonant points.

## Main definitions

* `FurtherTheory.Faithful.IsResonant`

## Main results

* `FurtherTheory.Faithful.IsTorusSection.exists_eq_sum`: as many sections as there are orbits of
  resonant points span all sections, if they are independent for one parameter.
-/

open Complex Set Filter Topology Function
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open Module (Basis Dual)
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {G : Type*} [Group G] {ι : G →* SL(2, ℝ)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {ψ : V → ℂ} {f g : V → ℂ → ℂ} {z : ℂ}

/-- The factors `ψ` are the phases at the point. -/
def IsResonant (Λ : Submodule ℤ V) (Ω : V → ℂ → ℂ) (ψ : V → ℂ) (z : ℂ) : Prop :=
  ∀ l ∈ Λ, ψ l = phaseAt (Ω l) z

section Sum

variable {J : Type*} [Fintype J] (c : J → ℂ)

/-- The derivative of a linear combination. -/
theorem fderiv_sum_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : J → E → ℂ} {a : E}
    (hx : ∀ j, DifferentiableAt ℝ (x j) a) (v : E) :
    fderiv ℝ (fun b => ∑ j, c j * x j b) a v = ∑ j, c j * fderiv ℝ (x j) a v := by
  rw [fderiv_fun_sum fun j _ => (hx j).const_mul (c j), sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [fderiv_const_mul (hx j)]
    rfl

theorem dz_sum_mul {e : J → ℂ → ℂ} (he : ∀ j, DifferentiableAt ℝ (e j) z) :
    dz (fun w => ∑ j, c j * e j w) z = ∑ j, c j * dz (e j) z := by
  simp only [dz, fderiv_sum_mul c he, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem torusDeriv_sum_mul {x : J → V → ℂ → ℂ}
    (hx : ∀ j, ContDiffOn ℝ ∞ (uncurry (x j)) (univ ×ˢ upperHalfPlaneSet)) (v a : V)
    (hz : z ∈ upperHalfPlaneSet) :
    torusDeriv Ω v (fun a z => ∑ j, c j * x j a z) a z = ∑ j, c j * torusDeriv Ω v (x j) a z := by
  have h1 : ∀ j, DifferentiableAt ℝ (fun a => x j a z) a := fun j =>
    (contDiff_of_univ_prod (hx j) hz).differentiable (by simp) a
  simp only [torusDeriv, cderiv, fderiv_sum_mul c h1, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem contDiffOn_sum_mul {x : J → V → ℂ → ℂ} 
    (hx : ∀ j, ContDiffOn ℝ ∞ (uncurry (x j)) (univ ×ˢ upperHalfPlaneSet)) :
    ContDiffOn ℝ ∞ (uncurry fun a z => ∑ j, c j * x j a z) (univ ×ˢ upperHalfPlaneSet) :=
  ContDiffOn.sum fun j _ => contDiffOn_const.mul (hx j)

/-- Linear combinations of sections are sections. -/
theorem IsTorusSection.sum {x : J → V → ℂ → ℂ} (hx : ∀ j, IsTorusSection ι Λ Ω R ψ (x j)) :
    IsTorusSection ι Λ Ω R ψ fun a z => ∑ j, c j * x j a z where
  contDiffOn := contDiffOn_sum_mul c fun j => (hx j).contDiffOn
  differentiableOn a := DifferentiableOn.fun_sum fun j _ =>
    (differentiableOn_const _).mul ((hx j).differentiableOn a)
  apply_moebius a γ z hz := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [mul_left_comm, (hx j).apply_moebius a γ z hz, mul_left_comm]
  apply_add l hl a z hz := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [(hx j).apply_add l hl a z hz, mul_left_comm]
  exact a v := by
    choose e he heR hez using fun j => (hx j).exact a v
    refine ⟨fun z => ∑ j, c j * e j z, ContDiffOn.sum fun j _ => contDiffOn_const.mul (he j),
      fun γ z hz => ?_, fun z hz => ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [heR j γ z hz, mul_left_comm]
    · rw [torusDeriv_sum_mul c (fun j => (hx j).contDiffOn) v a hz, dz_sum_mul c fun j =>
        ((he j).differentiableOn (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)]
      exact Finset.sum_congr rfl fun j _ => by rw [hez j z hz]

/-- Linear combinations of primitives are primitives. -/
theorem IsTorusPrimitive.sum {x y : J → V → ℂ → ℂ} {v : V}
    (hx : ∀ j, ContDiffOn ℝ ∞ (uncurry (x j)) (univ ×ˢ upperHalfPlaneSet))
    (hy : ∀ j, IsTorusPrimitive ι Λ Ω R ψ (x j) v (y j)) :
    IsTorusPrimitive ι Λ Ω R ψ (fun a z => ∑ j, c j * x j a z) v
      fun a z => ∑ j, c j * y j a z where
  contDiffOn := contDiffOn_sum_mul c fun j => (hy j).contDiffOn
  apply_moebius a γ z hz := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [(hy j).apply_moebius a γ z hz, mul_left_comm]
  apply_add l hl a z hz := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [(hy j).apply_add l hl a z hz, mul_left_comm]
  dz_eq a z hz := by
    rw [torusDeriv_sum_mul c hx v a hz, dz_sum_mul (e := fun j => y j a) c fun j =>
      ((contDiffAt_of_univ_prod (hy j).contDiffOn hz).differentiableAt (by simp)).comp z
        (hasFDerivAt_prodMk_right a z).differentiableAt]
    exact Finset.sum_congr rfl fun j _ => by rw [(hy j).dz_eq a z hz]

end Sum

/-- A section whose primitives have no coefficients at the resonant points is zero. -/
theorem eq_zero_of_resonance [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ] {b : Basis κ ℝ V}
    (h : IsProperCocompact ι) (T : IsTorusFamily ι Λ Ω R) (hf : IsTorusSection ι Λ Ω R ψ f)
    (hb : ∀ k, b k ∈ Λ) (hψ : ∀ k, ‖ψ (b k)‖ = 1)
    (hp : ∀ v, ∃ g, IsTorusPrimitive ι Λ Ω R ψ f v g)
    (h0 : ∀ z ∈ upperHalfPlaneSet, IsResonant Λ Ω ψ z → ∃ γ, ∃ y ∈ upperHalfPlaneSet,
      moebius (ι γ) y = z ∧ ∃ v g, IsTorusPrimitive ι Λ Ω R ψ f v g ∧ deriv (Ω v) y ≠ 0 ∧
        ∀ s : Dual ℝ V, (∀ a, s a = 2 * (Ω a y).im) → torusCoeff b s (fun a => g a y) = 0)
    (a : V) (hz : z ∈ upperHalfPlaneSet) : f a z = 0 := by
  refine eq_zero_of_torusCoeff_primitive h T hf hb hψ hp (fun η hη z hz => ?_) a hz
  by_cases hw : ∃ v, torusWeight Ω η v z ≠ 0
  · obtain ⟨v, hv⟩ := hw
    obtain ⟨g, hg⟩ := hp v
    exact ⟨v, g, hg, Or.inl hv⟩
  · simp only [not_exists, not_not] at hw
    obtain ⟨s, hs⟩ := T.exists_dual hz
    have h1 : s = η := LinearMap.ext fun v => by
      have h2 := congrArg im (hw v)
      rw [T.torusWeight_eq hz hs, add_im, ofReal_im, zero_add, I_mul_im, ofReal_re,
        LinearMap.sub_apply, zero_im] at h2
      exact sub_eq_zero.1 h2
    obtain ⟨γ, y, hy, rfl, v, g, hg, hv, hgy⟩ := h0 z hz fun l hl => by
      rw [← hη l hl, phaseAt_eq_exp, ← h1, hs]
    obtain ⟨t, ht, htΩ⟩ := T.exists_shift γ
    obtain ⟨u, hu⟩ := T.exists_dual hy
    have h2 : η = u + t := h1.symm.trans (LinearMap.ext fun a => by
      rw [hs, htΩ a y hy, LinearMap.add_apply, hu])
    refine ⟨v, g, hg, Or.inr ⟨?_, fun h3 => hv ?_⟩⟩
    · rw [h2, torusCoeff_moebius ht fun a => hg.apply_moebius a γ y hy, hgy u hu, mul_zero]
    · have h4 := (T.hasDerivAt_torusWeight (η := u + t) v hz).comp y
        (differentiableAt_moebius (ι γ) hy).hasDerivAt
      have h5 := h4.congr_of_eventuallyEq (f₁ := torusWeight Ω u v) (eventually_of_mem
        (isOpen_upperHalfPlaneSet.mem_nhds hy) fun w hw => (T.torusWeight_moebius htΩ u v hw).symm)
      have h6 := h5.unique (T.hasDerivAt_torusWeight v hy)
      rw [h3, mul_zero, zero_mul] at h6
      exact (mul_eq_zero.1 h6.symm).resolve_left two_ne_zero

/-- A subgroup that spans the space contains a basis. -/
theorem exists_basis_mem [FiniteDimensional ℝ V] (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ V), ∀ k, b k ∈ Λ := by
  have B := Basis.ofSpan hΛ.ge
  have hB : ∀ k, Basis.ofSpan hΛ.ge k ∈ Λ := fun k => Basis.ofSpan_subset hΛ.ge ⟨k, rfl⟩
  have := Module.Finite.finite_basis B
  exact ⟨_, (Basis.ofSpan hΛ.ge).reindex (Finite.equivFin _), fun k => by
    rw [Basis.reindex_apply]
    exact hB _⟩

/-- **The resonance lemma.**  Let the points `y r` represent the orbits of the resonant points.  If
as many sections `σ r` are independent for one parameter, they span all sections. -/
theorem IsTorusSection.exists_eq_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {ψ : V → ℂ}
    {f : V → ℂ → ℂ} (h : IsProperCocompact ι) (T : IsTorusFamily ι Λ Ω R)
    (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) (hψ : ∀ l ∈ Λ, ‖ψ l‖ = 1) {Y : Type*} [Fintype Y]
    {y : Y → ℂ} (hy : ∀ r, y r ∈ upperHalfPlaneSet) (hv : ∀ r, ∃ v, deriv (Ω v) (y r) ≠ 0)
    (hres : ∀ z ∈ upperHalfPlaneSet, IsResonant Λ Ω ψ z → ∃ r γ, moebius (ι γ) (y r) = z)
    {σ : Y → V → ℂ → ℂ} (hσ : ∀ r, IsTorusSection ι Λ Ω R ψ (σ r)) {p : V}
    (hp : ∀ c : Y → ℂ, (∀ z ∈ upperHalfPlaneSet, ∑ r, c r * σ r p z = 0) → c = 0)
    (hf : IsTorusSection ι Λ Ω R ψ f) :
    ∃ c : Y → ℂ, ∀ a, ∀ z ∈ upperHalfPlaneSet, f a z = ∑ r, c r * σ r a z := by
  obtain ⟨n, b, hb⟩ := exists_basis_mem hΛ
  choose v hv using hv
  choose s hs using fun r => T.exists_dual (hy r)
  let x : Option Y → V → ℂ → ℂ := fun j => j.elim f σ
  have hx : ∀ j, IsTorusSection ι Λ Ω R ψ (x j) := fun j => by
    cases j
    exacts [hf, hσ _]
  choose g hg using fun j r => (hx j).exists_isTorusPrimitive h T (v r)
  let A : (Option Y → ℂ) →ₗ[ℂ] (Y → ℂ) := Matrix.mulVecLin
    (Matrix.of fun r j => torusCoeff b (s r) fun a => g j r a (y r))
  have hA : LinearMap.ker A ≠ ⊥ := A.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hA
  have hcx := IsTorusSection.sum c hx
  have hsum : ∀ a, ∀ z ∈ upperHalfPlaneSet, ∑ j, c j * x j a z = 0 := fun a z hz =>
    eq_zero_of_resonance h T hcx hb (fun k => hψ _ (hb k))
      (fun v => hcx.exists_isTorusPrimitive h T v) (fun z hz hzr => by
        obtain ⟨r, γ, hγ⟩ := hres z hz hzr
        refine ⟨γ, y r, hy r, hγ, v r, _, IsTorusPrimitive.sum c (fun j => (hx j).contDiffOn)
          fun j => hg j r, hv r, fun t ht => ?_⟩
        rw [LinearMap.ext fun a => (ht a).trans (hs r a).symm, torusCoeff_sum_mul c fun j =>
          (contDiff_of_univ_prod (hg j r).contDiffOn (hy r)).continuous]
        refine Eq.trans ?_ (congrFun (LinearMap.mem_ker.1 hc) r)
        simp only [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _) a hz
  simp only [Fintype.sum_option] at hsum
  have hn : c none ≠ 0 := fun h0 => hc0 (by
    have h1 := hp (fun r => c (some r)) fun z hz => by
      have h2 := hsum p z hz
      rwa [h0, zero_mul, zero_add] at h2
    funext j
    cases j
    exacts [h0, congrFun h1 _])
  refine ⟨fun r => -(c (some r) / c none), fun a z hz => ?_⟩
  have h1 := hsum a z hz
  refine mul_left_cancel₀ hn ((eq_neg_of_add_eq_zero_left h1).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => by
    field_simp
    rfl

end FurtherTheory.Faithful
