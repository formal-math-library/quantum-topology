/-
Charts of Poisson algebras by coordinates with a nondegenerate matrix of brackets.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coordinates with a nondegenerate matrix of brackets

Let `c` be finitely many elements of a Poisson algebra `A` whose brackets form, over `A[t⁻¹]`, a
matrix with trivial kernel.  An algebraic relation between them could be differentiated by these
brackets down to a constant, so they are independent; if moreover they generate `A[t⁻¹]` with
`t⁻¹`, then `A[t⁻¹]` is the localisation of the polynomials in them.

## Main results

* `GarsideBaxter.MooreTachikawa.aeval_injective_of_bracket`: the independence.
* `GarsideBaxter.MooreTachikawa.exists_chart`: the isomorphism with the localised polynomials.
* `GarsideBaxter.MooreTachikawa.existsUnique_chartPoint`: the points of `A` on the chart.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.MooreTachikawa

variable {σ : Type}

/-- A proper ideal of polynomials over `ℂ` that is stable under the partial derivatives is zero. -/
theorem eq_bot_of_pderiv_mem {J : Ideal (MvPolynomial σ ℂ)} (hJ : J ≠ ⊤)
    (h : ∀ i, ∀ f ∈ J, pderiv i f ∈ J) : J = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  suffices H : ∀ n, ∀ f ∈ J, f.totalDegree < n → f = 0 from
    fun f hf ↦ H _ f hf (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun f _ hn ↦ absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro f hf hn
    have hd : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hne
      have hlt : (pderiv i f).totalDegree < f.totalDegree := by
        obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 hne)
          fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
        have hcoeff : coeff m (pderiv i f) ≠ 0 := mem_support_iff.1 hm
        rw [coeff_pderiv] at hcoeff
        have hle : ((m + Finsupp.single i 1).sum fun _ e ↦ e) ≤ f.totalDegree :=
          le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hcoeff))
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
          at hle
        change (pderiv i f).support.sup _ < _
        omega
      exact hne (ih _ (h i f hf) (by omega))
    have hconst : f = C (coeff 0 f) := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.2 hi)
      have := congrArg (coeff (m - Finsupp.single i 1)) (hd i)
      rw [coeff_pderiv, coeff_zero, tsub_add_cancel_of_le] at this
      · rw [coeff_C, if_neg (Ne.symm hm)]
        exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
      · exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    by_contra hne
    refine hJ (Ideal.eq_top_of_isUnit_mem _ (hconst ▸ hf) ((isUnit_iff_ne_zero.2 ?_).map C))
    exact fun h0 ↦ hne (by rw [hconst, h0, map_zero])

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A) [Fintype σ] (c : σ → A)

/-- The bracket with a fixed element is differentiation on polynomials in given elements. -/
theorem bracket_aeval (a : A) (f : MvPolynomial σ ℂ) :
    P.bracket a (aeval c f) = ∑ i, aeval c (pderiv i f) * P.bracket a (c i) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h1 : P.bracket a 1 = 0 := by
      have := P.leibniz a 1 1
      rwa [one_mul, mul_one, one_mul, left_eq_add] at this
    simp [Algebra.algebraMap_eq_smul_one, h1]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    simp only [map_mul, aeval_X, P.leibniz, hp, pderiv_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
      simp

variable {t : A}

/-- The bracket of an element that vanishes where `t` is invertible vanishes there. -/
theorem algebraMap_bracket_eq_zero {a : A}
    (ha : algebraMap A (Localization.Away t) a = 0) (b : A) :
    algebraMap A (Localization.Away t) (P.bracket b a) = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ _).1 ha
  refine (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ _).2
    ⟨⟨_, n + n, rfl⟩, ?_⟩
  have h := congrArg (P.bracket b) hn
  rw [map_zero, P.leibniz] at h
  calc t ^ (n + n) * P.bracket b a
      = t ^ n * (P.bracket b (t ^ n) * a + t ^ n * P.bracket b a) -
          P.bracket b (t ^ n) * (t ^ n * a) := by ring
    _ = 0 := by rw [h, hn]; ring

variable (hgram : ∀ d : σ → Localization.Away t,
  (∀ k, ∑ i, d i * algebraMap A _ (P.bracket (c k) (c i)) = 0) → d = 0)
include hgram

/-- Elements with a nondegenerate matrix of brackets over `A[t⁻¹]` are independent there. -/
theorem aeval_injective_of_bracket (ht : ¬IsNilpotent t) :
    Function.Injective fun f : MvPolynomial σ ℂ ↦ algebraMap A (Localization.Away t) (aeval c f) :=
  by
  have hne : Nontrivial (Localization.Away t) := by
    refine not_subsingleton_iff_nontrivial.1 ((IsLocalization.subsingleton_iff
      (M := Submonoid.powers t) (S := Localization.Away t)).not.2 fun h ↦ ?_)
    obtain ⟨n, hn⟩ := h
    exact ht ⟨n, hn⟩
  let Φ : MvPolynomial σ ℂ →+* Localization.Away t :=
    (algebraMap A (Localization.Away t)).comp (aeval c).toRingHom
  change Function.Injective Φ
  refine (RingHom.injective_iff_ker_eq_bot Φ).2 (eq_bot_of_pderiv_mem (RingHom.ker_ne_top Φ)
    fun i f hf ↦ ?_)
  have hd : (fun j ↦ Φ (pderiv j f)) = 0 := hgram _ fun k ↦ by
    rw [← algebraMap_bracket_eq_zero P (a := aeval c f) hf (c k), bracket_aeval, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; rfl
  exact congrFun hd i

variable {q : MvPolynomial σ ℂ} (hq : aeval c q = t)
  (hgen : Algebra.adjoin ℂ (insert (IsLocalization.Away.invSelf t)
    (Set.range fun i ↦ algebraMap A (Localization.Away t) (c i))) = ⊤)
include hq hgen

/-- With generators, the localisation is that of the polynomials in the coordinates. -/
theorem exists_chart (ht : ¬IsNilpotent t) :
    ∃ e : Localization.Away q ≃ₐ[ℂ] Localization.Away t,
      ∀ f, e (algebraMap (MvPolynomial σ ℂ) (Localization.Away q) f) =
        algebraMap A (Localization.Away t) (aeval c f) := by
  let Φ : MvPolynomial σ ℂ →ₐ[ℂ] Localization.Away t :=
    (IsScalarTower.toAlgHom ℂ A (Localization.Away t)).comp (aeval c)
  have hΦ : ∀ f, Φ f = algebraMap A _ (aeval c f) := fun f ↦ rfl
  have hu : ∀ y : Submonoid.powers q, IsUnit (Φ y) := fun ⟨_, n, hn⟩ ↦ by
    rw [show Φ _ = Φ (q ^ n) from congrArg Φ hn.symm, map_pow, hΦ, hq]
    exact (IsLocalization.Away.algebraMap_isUnit t).pow n
  let Θ : Localization.Away q →ₐ[ℂ] Localization.Away t := IsLocalization.liftAlgHom hu
  have hΘ : ∀ f, Θ (algebraMap _ _ f) = Φ f := fun f ↦ IsLocalization.lift_eq hu f
  refine ⟨AlgEquiv.ofBijective Θ ⟨(injective_iff_map_eq_zero Θ).2 fun z hz ↦ ?_, ?_⟩,
    fun f ↦ (hΘ f).trans (hΦ f)⟩
  · obtain ⟨⟨f, y⟩, h⟩ := IsLocalization.surj (Submonoid.powers q) z
    have := congrArg Θ h
    rw [map_mul, hz, zero_mul, hΘ, hΦ] at this
    have hf : f = 0 := (aeval_injective_of_bracket P c hgram ht) (by simpa using this.symm)
    exact (IsLocalization.map_units _ y).mul_left_eq_zero.1 (by rw [h, hf, map_zero])
  · rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen]
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · refine ⟨IsLocalization.Away.invSelf q, ?_⟩
      refine (IsLocalization.Away.algebraMap_isUnit t).mul_left_cancel ?_
      rw [IsLocalization.Away.mul_invSelf]
      conv_lhs => rw [show algebraMap A (Localization.Away t) t = Θ (algebraMap _ _ q) by
        rw [hΘ, hΦ, hq]]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_mul, IsLocalization.Away.mul_invSelf,
        map_one]
    · exact ⟨algebraMap _ _ (X i), by change Θ _ = _; rw [hΘ, hΦ, aeval_X]⟩

/-- The points of `A` where `t` is invertible are the assignments of values to the coordinates. -/
theorem existsUnique_chartPoint (ht : ¬IsNilpotent t) {K : Type} [CommRing K] [Algebra ℂ K]
    (x : σ → K) (hx : IsUnit (aeval x q)) : ∃! φ : A →ₐ[ℂ] K, ∀ i, φ (c i) = x i := by
  obtain ⟨e, he⟩ := exists_chart P c hgram hq hgen ht
  have hu : ∀ y : Submonoid.powers q, IsUnit (aeval x (y : MvPolynomial σ ℂ)) :=
    fun ⟨_, n, hn⟩ ↦ by
      rw [show aeval x _ = aeval x (q ^ n) from congrArg _ hn.symm, map_pow]
      exact hx.pow n
  let π : Localization.Away q →ₐ[ℂ] K := IsLocalization.liftAlgHom hu
  refine ⟨(π.comp e.symm.toAlgHom).comp (IsScalarTower.toAlgHom ℂ A _), fun i ↦ ?_,
    fun φ hφ ↦ ?_⟩
  · change π (e.symm (algebraMap A (Localization.Away t) (c i))) = x i
    rw [← aeval_X (R := ℂ) c i, ← he, e.symm_apply_apply]
    exact (IsLocalization.lift_eq hu (X i)).trans (aeval_X x i)
  · have hφq : ∀ f, φ (aeval c f) = aeval x f := fun f ↦ by
      rw [← AlgHom.comp_apply, comp_aeval, show (fun i ↦ φ (c i)) = x from funext hφ]
    have hv : ∀ y : Submonoid.powers t, IsUnit (φ (y : A)) := fun ⟨_, n, hn⟩ ↦ by
      rw [show φ _ = φ (t ^ n) from congrArg _ hn.symm, map_pow, ← hq, hφq]
      exact hx.pow n
    let φ' : Localization.Away t →ₐ[ℂ] K := IsLocalization.liftAlgHom hv
    have hφ' : φ'.comp e.toAlgHom = π := IsLocalization.algHom_ext (Submonoid.powers q) (by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      change φ' (e (algebraMap _ _ (X i))) = π (algebraMap _ _ (X i))
      rw [he, aeval_X]
      exact (IsLocalization.lift_eq hv (c i)).trans
        ((hφ i).trans ((IsLocalization.lift_eq hu (X i)).trans (aeval_X x i)).symm))
    ext a
    change φ a = π (e.symm (algebraMap A (Localization.Away t) a))
    rw [← hφ']
    change φ a = φ' (e (e.symm _))
    rw [e.apply_symm_apply]
    exact (IsLocalization.lift_eq hv a).symm

end GarsideBaxter.MooreTachikawa
