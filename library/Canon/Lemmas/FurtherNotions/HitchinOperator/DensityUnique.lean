/-
Densities with one Levi form on a compact Kähler manifold.
-/
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciForm

/-!
# Densities with one Levi form

On a compact connected Kähler manifold a function whose Levi form vanishes in holomorphic charts is
constant, by the maximum principle.  So a density is determined up to a factor by the Levi form of
its logarithm.

## Main results

* `FurtherNotions.HitchinOperator.exists_forall_eq_of_levi_eq_zero`: functions without Levi form.
* `FurtherNotions.HitchinOperator.exists_forall_eq_add_of_levi_logDensity`: densities.
-/

open FurtherTheory.Faithful VectorField
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

variable {m r : ℕ}

/-- The second derivatives of a function without Levi form. -/
theorem add_eq_zero_of_levi_eq_zero {L : (Fin r → ℂ) → ℝ} {z : Fin r → ℂ}
    (hL : ContDiffAt ℝ ∞ L z) (h : levi L z = 0) (v : Fin r → ℂ) :
    fderiv ℝ (fderiv ℝ L) z v v +
      fderiv ℝ (fderiv ℝ L) z (Complex.I • v) (Complex.I • v) = 0 := by
  have h1 := (sum_levi_mul hL v v).trans (dBar_dHol_ofReal hL v v)
  have h2 : fderiv ℝ (fderiv ℝ L) z (Complex.I • v) v =
      fderiv ℝ (fderiv ℝ L) z v (Complex.I • v) :=
    (hL.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt
      (by simp) _ _
  rw [h, h2, sub_self, mul_zero, add_zero] at h1
  simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at h1
  exact_mod_cast (mul_eq_zero.1 h1.symm).resolve_left (by norm_num)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω}

/-- The Levi form along a vector field, of a function without Levi form in a holomorphic chart. -/
theorem leviForm_eq_zero [T2Space M] {c : OpenPartialHomeomorph M (Fin r → ℂ)}
    (hc : IsHolomorphicChart (𝓡 m) (fun x => K.J x) c) {F : M → ℝ} (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F)
    {X : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    {z : Fin r → ℂ} (hz : z ∈ c.target) (h : levi (fun y => F (c.symm y)) z = 0) :
    Manifold.leviForm K.J F X (c.symm z) = 0 := by
  have h1 : (fun y => -(mfderiv (𝓡 m) 𝓘(ℝ) F y) (K.J y (K.J y (X y)))) =
      fun y => mvfderiv (𝓡 m) F y (X y) := by
    funext y
    rw [K.J_J, map_neg, neg_neg]
    rfl
  have h2 : mvfderiv (𝓡 m) (-fun y => mvfderiv (𝓡 m) F y (K.J y (X y))) (c.symm z)
      (K.J (c.symm z) (X (c.symm z))) =
        -mvfderiv (𝓡 m) (fun y => mvfderiv (𝓡 m) F y (K.J y (X y))) (c.symm z)
          (K.J (c.symm z) (X (c.symm z))) := by
    rw [mvfderiv_neg]
    rfl
  have h3 : Manifold.ddc K F X (fun y => K.J y (X y)) (c.symm z) =
      Manifold.leviForm K.J F X (c.symm z) := by
    change mvfderiv (𝓡 m) (fun y => -(mfderiv (𝓡 m) 𝓘(ℝ) F y) (K.J y (K.J y (X y)))) (c.symm z)
        (X (c.symm z)) - mvfderiv (𝓡 m) (-fun y => mvfderiv (𝓡 m) F y (K.J y (X y))) (c.symm z)
          (K.J (c.symm z) (X (c.symm z))) - -(mvfderiv (𝓡 m) F (c.symm z) (K.J (c.symm z)
            (mlieBracket (𝓡 m) X (fun y => K.J y (X y)) (c.symm z)))) = _
    rw [h1, h2, sub_neg_eq_add, sub_neg_eq_add]
    rfl
  have h4 : coordField c (fun y => K.J y (X y)) z = Complex.I • coordField c X z :=
    hc.rawDeriv_J (c.map_target hz) (X (c.symm z))
  have h5 : ContDiffAt ℝ ∞ (fun y => F (c.symm y)) z := ((hF (c.symm z)).comp z
    (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt
  rw [← h3, ddc_eq hc hF hX (K.contMDiff_J X hX) hz, h4, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, sub_neg_eq_add, add_comm]
  exact add_eq_zero_of_levi_eq_zero h5 h _

/-- The difference of two densities with one Levi form has no Levi form. -/
theorem levi_sub_eq_zero [T2Space M] {J : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x}
    {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hJ : IsKahlerForm (𝓡 m) (fun x => J x) Ω₀) {φ φ' : M → ℝ}
    (hφ : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ) (hφ' : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ')
    {c : OpenPartialHomeomorph M (Fin r → ℂ)} (hc : IsHolomorphicChart (𝓡 m) (fun x => J x) c)
    {x : M} (hx : x ∈ c.source)
    (h : levi (logDensity (𝓡 m) Ω₀ φ c.symm) (c x) =
      levi (logDensity (𝓡 m) Ω₀ φ' c.symm) (c x)) :
    levi (fun y => φ (c.symm y) - φ' (c.symm y)) (c x) = 0 := by
  have h1 := hc.isHolomorphicParam (c.map_source hx)
  have h2 : ContDiffAt ℝ ∞ (fun y => φ (c.symm y) - φ' (c.symm y)) (c x) :=
    (((hφ.sub hφ') (c.symm (c x))).comp (c x)
      (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx)))).contDiffAt
  have h3 : logDensity (𝓡 m) Ω₀ φ c.symm =
      fun y => logDensity (𝓡 m) Ω₀ φ' c.symm y + (φ (c.symm y) - φ' (c.symm y)) :=
    funext fun y => by simp only [logDensity]; ring
  rw [h3, levi_add (hJ.contDiffAt_logDensity hφ' h1) h2] at h
  exact left_eq_add.1 h.symm

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- **Functions without Levi form** on a compact connected Kähler manifold are constant. -/
theorem exists_forall_eq_of_levi_eq_zero {F : M → ℝ} (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F)
    (h : ∀ x, ∃ c : OpenPartialHomeomorph M (Fin r → ℂ), x ∈ c.source ∧
      IsHolomorphicChart (𝓡 m) (fun x => K.J x) c ∧ levi (fun y => F (c.symm y)) (c x) = 0) :
    ∃ a, ∀ x, F x = a :=
  Manifold.exists_eq_const_of_leviForm_eq_zero K.contMDiff_J hF fun X hX x => by
    obtain ⟨c, hx, hc, h0⟩ := h x
    have h1 := leviForm_eq_zero hc hF hX (c.map_source hx) h0
    rwa [c.left_inv hx] at h1

/-- **A density** on a compact connected Kähler manifold is determined up to a factor by the Levi
form of its logarithm. -/
theorem exists_forall_eq_add_of_levi_logDensity
    {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsKahlerForm (𝓡 m) (fun x => K.J x) Ω₀) {φ φ' : M → ℝ}
    (hφ : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ) (hφ' : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ')
    (h : ∀ x, ∃ c : OpenPartialHomeomorph M (Fin r → ℂ), x ∈ c.source ∧
      IsHolomorphicChart (𝓡 m) (fun x => K.J x) c ∧
        levi (logDensity (𝓡 m) Ω₀ φ c.symm) (c x) = levi (logDensity (𝓡 m) Ω₀ φ' c.symm) (c x)) :
    ∃ a, ∀ x, φ x = φ' x + a := by
  obtain ⟨a, ha⟩ := exists_forall_eq_of_levi_eq_zero (K := K) (hφ.sub hφ') fun x => by
    obtain ⟨c, hx, hc, h0⟩ := h x
    exact ⟨c, hx, hc, levi_sub_eq_zero hK hφ hφ' hc hx h0⟩
  exact ⟨a, fun x => by rw [← ha x]; exact (add_sub_cancel _ _).symm⟩

end FurtherNotions.HitchinOperator

end
