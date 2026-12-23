/-
Symplectic leaves and closed Poisson subvarieties.
-/
import Canon.RingTheory.Poisson.SymplecticLeaf
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall

/-!
# Symplectic leaves in closed Poisson subvarieties

A Hamiltonian flow that starts in the zero set of a Poisson ideal with finitely many generators
stays there, by Grönwall's inequality.  So this zero set is a union of symplectic leaves, and they
are the leaves of the quotient algebra.

## Main results

* `PoissonLeaf.quotient`: the Poisson algebra of a closed Poisson subvariety.
* `PoissonLeaf.forall_apply_eq_zero_iff`: a leaf that meets the subvariety lies in it.
* `PoissonLeaf.comp_mem_symplecticLeaf_iff`: the leaves of the subvariety are leaves of the
  whole variety.
* `PoissonLeaf.aeval_mem_symplecticLeaf`: solutions of Hamilton's equations in coordinates stay
  in a leaf.
-/

noncomputable section

open Set

namespace FurtherTheory

namespace PoissonLeaf

/-- A curve over the interval from `0` to `t` whose velocity is bounded by a multiple of its norm
and that starts at `0` ends at `0`. -/
theorem eq_zero_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {t K : ℝ} (hf : ∀ s ∈ uIcc 0 t, HasDerivWithinAt f (f' s) (uIcc 0 t) s)
    (hK : ∀ s ∈ uIcc 0 t, ‖f' s‖ ≤ K * ‖f s‖) (h0 : f 0 = 0) : f t = 0 := by
  have hmaps : MapsTo (fun r : ℝ => t * r) (Icc 0 1) (uIcc 0 t) := by
    intro r hr
    rcases le_total 0 t with ht | ht
    · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg ht hr.1, mul_le_of_le_one_right ht hr.2⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by nlinarith [hr.2], mul_nonpos_iff.2 (Or.inr ⟨ht, hr.1⟩)⟩)
  have hu : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => f (t * r)) (t • f' (t * r)) (Icc 0 1) r :=
    fun r hr => (hf _ (hmaps hr)).scomp r
      (by simpa using (hasDerivWithinAt_id r _).const_mul t) hmaps
  have := norm_le_gronwallBound_of_norm_deriv_right_le (K := |t| * K) (ε := 0)
    (fun r hr => (hu r hr).continuousWithinAt)
    (fun r hr => (hu r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr))
    (by simp [h0] : ‖f (t * 0)‖ ≤ 0)
    (fun r hr => by
      rw [norm_smul, Real.norm_eq_abs, add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK _ (hmaps (Ico_subset_Icc_self hr))) (abs_nonneg t))
    1 (right_mem_Icc.2 zero_le_one)
  simpa [gronwallBound_ε0_δ0] using this

section Quotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (P : PoissonAlgebra R A)
  (I : Ideal A) (hI : ∀ a, ∀ b ∈ I, P.bracket a b ∈ I)

include hI in
/-- The class of a bracket depends only on the classes of the two elements. -/
theorem mk_bracket_out (a b : A) :
    Ideal.Quotient.mk I (P.bracket (Ideal.Quotient.mk I a).out (Ideal.Quotient.mk I b).out) =
      Ideal.Quotient.mk I (P.bracket a b) := by
  have hswap : ∀ x y, P.bracket x y = -P.bracket y x := fun x y => by
    have h := P.bracket_self (x + y)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hout : ∀ x : A, x - (Ideal.Quotient.mk I x).out ∈ I := fun x =>
    Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk I x)).symm
  refine (Ideal.Quotient.eq.2 ?_).symm
  have h1 := hI a _ (hout b)
  have h2 := I.neg_mem (hI (Ideal.Quotient.mk I b).out _ (hout a))
  rw [← hswap] at h2
  have h3 := I.add_mem h1 h2
  simp only [map_sub, LinearMap.sub_apply] at h3
  simpa using h3

/-- The **Poisson algebra of a closed Poisson subvariety**: the quotient by an ideal that is
stable under brackets. -/
def quotient : PoissonAlgebra R (A ⧸ I) where
  bracket := LinearMap.mk₂ R
    (fun x y => Ideal.Quotient.mk I (P.bracket x.out y.out))
    (fun x y z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_add (Ideal.Quotient.mk I), mk_bracket_out P I hI, mk_bracket_out P I hI,
        mk_bracket_out P I hI, map_add, LinearMap.add_apply, map_add])
    (fun r x y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I (P.bracket (Ideal.Quotient.mk I (r • x)).out _) =
        r • Ideal.Quotient.mk I _
      rw [mk_bracket_out P I hI, mk_bracket_out P I hI, map_smul, LinearMap.smul_apply]
      rfl)
    (fun x y z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_add (Ideal.Quotient.mk I), mk_bracket_out P I hI, mk_bracket_out P I hI,
        mk_bracket_out P I hI, map_add, map_add])
    (fun r x y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk I (P.bracket _ (Ideal.Quotient.mk I (r • y)).out) =
        r • Ideal.Quotient.mk I _
      rw [mk_bracket_out P I hI, mk_bracket_out P I hI, map_smul]
      rfl)
  bracket_self x := by
    change Ideal.Quotient.mk I _ = 0
    rw [P.bracket_self, map_zero]
  jacobi x y z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [LinearMap.mk₂_apply, mk_bracket_out P I hI, ← map_add, P.jacobi x y z]
  leibniz x y z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [LinearMap.mk₂_apply, mk_bracket_out P I hI, ← map_mul, ← map_add, P.leibniz x y z]

/-- The bracket of two classes is the class of the bracket. -/
theorem quotient_bracket_mk (a b : A) :
    (quotient P I hI).bracket (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) =
      Ideal.Quotient.mk I (P.bracket a b) :=
  mk_bracket_out P I hI a b

end Quotient

variable {A : Type*} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A) {I : Ideal A}

/-- A Hamiltonian flow that starts in the zero set of a Poisson ideal with finitely many generators
stays in it. -/
theorem flow_apply_eq_zero (hI : ∀ a, ∀ b ∈ I, P.bracket a b ∈ I) (hfg : I.FG) {h : A}
    {γ : ℝ → A →ₐ[ℂ] ℂ} {t : ℝ} (hγ : ∀ g : A, ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun r => γ r g) (γ s (P.bracket h g)) (uIcc 0 t) s)
    (h0 : ∀ a ∈ I, γ 0 a = 0) : ∀ a ∈ I, γ t a = 0 := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hxI : ∀ i, x i ∈ I := fun i => hx ▸ Submodule.subset_span (mem_range_self i)
  -- the equation of the generators along the flow
  have hc : ∀ i, ∃ c : Fin n → A, ∑ j, c j • x j = P.bracket h (x i) := fun i =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (hx ▸ hI h _ (hxI i))
  choose c hc using hc
  have hbound : ∀ i j, ∃ K : ℝ, ∀ s ∈ uIcc 0 t, ‖γ s (c i j)‖ ≤ K := fun i j =>
    isCompact_uIcc.exists_bound_of_continuousOn fun s hs => (hγ _ s hs).continuousWithinAt
  choose K hK using hbound
  have hK0 : ∀ i j, 0 ≤ K i j := fun i j => (norm_nonneg _).trans (hK i j 0 left_mem_uIcc)
  have hzero := eq_zero_of_norm_deriv_le (E := Fin n → ℂ) (f := fun r i => γ r (x i))
    (f' := fun s i => γ s (P.bracket h (x i))) (t := t) (K := ∑ i, ∑ j, K i j)
    (fun s hs => hasDerivWithinAt_pi.2 fun i => hγ (x i) s hs) (fun s hs => by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hK0 i j) (norm_nonneg _))).2 fun i => ?_
      rw [← hc i, map_sum]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => ?_).trans (?_ : ∑ j, K i j * ‖fun i => γ s (x i)‖ ≤ _)
      · rw [smul_eq_mul, map_mul, norm_mul]
        exact mul_le_mul (hK i j s hs) (norm_le_pi_norm (fun i => γ s (x i)) j) (norm_nonneg _)
          (hK0 i j)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, K i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hK0 i j) (Finset.mem_univ i)) (norm_nonneg _))
    (funext fun i => h0 _ (hxI i))
  intro a ha
  rw [← hx] at ha
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 ha
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [smul_eq_mul, map_mul, show γ t (x j) = 0 from congrFun hzero j, mul_zero]

/-- The flow of `-h` runs backwards along the flow of `h`. -/
theorem flow_reverse {h : A} {γ : ℝ → A →ₐ[ℂ] ℂ} {t : ℝ} (hγ : ∀ g : A, ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun r => γ r g) (γ s (P.bracket h g)) (uIcc 0 t) s) (g : A) :
    ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun r => γ (t - r) g) (γ (t - s) (P.bracket (-h) g)) (uIcc 0 t) s := by
  have hmaps : MapsTo (fun r : ℝ => t - r) (uIcc 0 t) (uIcc 0 t) := by
    intro r hr
    rcases mem_uIcc.1 hr with ⟨a, b⟩ | ⟨a, b⟩
    · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  intro s hs
  refine ((hγ g _ (hmaps hs)).scomp s ((hasDerivWithinAt_id s _).const_sub t) hmaps).congr_deriv ?_
  simp

/-- **A leaf that meets a closed Poisson subvariety lies in it.** -/
theorem forall_apply_eq_zero_iff (hI : ∀ a, ∀ b ∈ I, P.bracket a b ∈ I) (hfg : I.FG)
    {χ χ' : A →ₐ[ℂ] ℂ} (h : χ' ∈ P.symplecticLeaf χ) :
    (∀ a ∈ I, χ a = 0) ↔ ∀ a ∈ I, χ' a = 0 := by
  induction h with
  | rel x y hr =>
    obtain ⟨h, γ, t, rfl, rfl, hd⟩ := hr
    refine ⟨flow_apply_eq_zero P hI hfg hd, fun h0 => ?_⟩
    have := flow_apply_eq_zero P hI hfg (h := -h) (γ := fun r => γ (t - r)) (t := t)
      (fun g s hs => flow_reverse P hd g s hs) (by simpa using h0)
    simpa using this
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The leaves of a closed Poisson subvariety are leaves of the whole variety.** -/
theorem comp_mem_symplecticLeaf_iff {B : Type*} [CommRing B] [Algebra ℂ B]
    (Q : PoissonAlgebra ℂ B) (π : A →ₐ[ℂ] B) (hπ : Function.Surjective π)
    (hfg : (RingHom.ker π).FG) (hb : ∀ a b, Q.bracket (π a) (π b) = π (P.bracket a b))
    (χ χ' : B →ₐ[ℂ] ℂ) :
    χ'.comp π ∈ P.symplecticLeaf (χ.comp π) ↔ χ' ∈ Q.symplecticLeaf χ := by
  have hI : ∀ a, ∀ b ∈ RingHom.ker π, P.bracket a b ∈ RingHom.ker π := fun a b hb' => by
    rw [RingHom.mem_ker] at hb' ⊢
    rw [← hb, hb', map_zero]
  constructor
  · -- a point of the whole variety where the ideal vanishes comes from the subvariety
    have hlift : ∀ ψ : A →ₐ[ℂ] ℂ, (∀ a ∈ RingHom.ker π, ψ a = 0) → ∃ φ : B →ₐ[ℂ] ℂ,
        φ.comp π = ψ := fun ψ hψ =>
      ⟨AlgHom.liftOfSurjective π hπ ψ fun a ha => hψ a ha,
        AlgHom.ext fun a => AlgHom.liftOfSurjective_apply π hπ ψ (fun a ha => hψ a ha) a⟩
    have key : ∀ x y : A →ₐ[ℂ] ℂ, y ∈ P.symplecticLeaf x → ∀ φ φ' : B →ₐ[ℂ] ℂ,
        φ.comp π = x → φ'.comp π = y → φ' ∈ Q.symplecticLeaf φ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        obtain ⟨h, γ, t, hγ0, hγt, hd⟩ := hr
        intro φ φ' hφ hφ'
        have hz : ∀ s ∈ uIcc 0 t, ∀ a ∈ RingHom.ker π, γ s a = 0 := fun s hs => by
          have hsub : uIcc (0 : ℝ) s ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc hs
          refine flow_apply_eq_zero P hI hfg (fun g r hr => (hd g r (hsub hr)).mono hsub) ?_
          intro a ha
          rw [hγ0, ← hφ, AlgHom.comp_apply, (RingHom.mem_ker).1 ha, map_zero]
        have hγ' : ∀ s, ∃ ψ : B →ₐ[ℂ] ℂ, s ∈ uIcc 0 t → ψ.comp π = γ s := fun s => by
          by_cases hs : s ∈ uIcc 0 t
          · obtain ⟨ψ, hψ⟩ := hlift _ (hz s hs)
            exact ⟨ψ, fun _ => hψ⟩
          · exact ⟨φ, fun h => absurd h hs⟩
        choose δ hδ using hγ'
        have hδ' : ∀ s ∈ uIcc 0 t, ∀ a, δ s (π a) = γ s a := fun s hs a =>
          DFunLike.congr_fun (hδ s hs) a
        have hinj : ∀ ψ ψ' : B →ₐ[ℂ] ℂ, ψ.comp π = ψ'.comp π → ψ = ψ' := fun ψ ψ' e =>
          (AlgHom.cancel_right hπ).1 e
        refine Relation.EqvGen.rel _ _ ⟨π h, δ, t, hinj _ _ ?_, hinj _ _ ?_, fun g s hs => ?_⟩
        · rw [hδ 0 left_mem_uIcc, hγ0, hφ]
        · rw [hδ t right_mem_uIcc, hγt, hφ']
        · obtain ⟨g, rfl⟩ := hπ g
          rw [hb, hδ' s hs]
          exact (hd g s hs).congr (fun r hr => hδ' r hr g) (hδ' s hs g)
      | refl x =>
        intro φ φ' hφ hφ'
        rw [(AlgHom.cancel_right hπ).1 (hφ.trans hφ'.symm)]
        exact Relation.EqvGen.refl _
      | symm x y _ ih => exact fun φ φ' hφ hφ' => Relation.EqvGen.symm _ _ (ih φ' φ hφ' hφ)
      | trans x y z hxy _ ih₁ ih₂ =>
        intro φ φ' hφ hφ'
        obtain ⟨ψ, hψ⟩ := hlift y ((forall_apply_eq_zero_iff P hI hfg hxy).1 fun a ha => by
          rw [← hφ, AlgHom.comp_apply, (RingHom.mem_ker).1 ha, map_zero])
        exact Relation.EqvGen.trans _ _ _ (ih₁ φ ψ hφ hψ) (ih₂ ψ φ' hψ hφ')
    exact fun h => key _ _ h χ χ' rfl rfl
  · intro h
    induction h with
    | rel x y hr =>
      obtain ⟨h, γ, t, rfl, rfl, hd⟩ := hr
      obtain ⟨h, rfl⟩ := hπ h
      refine Relation.EqvGen.rel _ _ ⟨h, fun r => (γ r).comp π, t, rfl, rfl, fun g s hs => ?_⟩
      have := hd (π g) s hs
      rwa [hb] at this
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### Polynomial algebras -/

section Polynomial

open MvPolynomial

variable {ι : Type*} (P : PoissonAlgebra ℂ (MvPolynomial ι ℂ))

/-- A curve whose coordinates solve Hamilton's equations moves every polynomial along the flow. -/
theorem hasDerivAt_eval {h : MvPolynomial ι ℂ} {u : ℝ → ι → ℂ} {s : ℝ}
    (hu : ∀ j, HasDerivAt (fun r => u r j) (eval (u s) (P.bracket h (X j))) s)
    (g : MvPolynomial ι ℂ) :
    HasDerivAt (fun r => eval (u r) g) (eval (u s) (P.bracket h g)) s := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    have h1 := P.leibniz h 1 1
    simp only [mul_one, one_mul] at h1
    rw [show (C a : MvPolynomial ι ℂ) = a • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
      (add_eq_left.1 h1.symm), smul_zero, map_zero]
    simpa using hasDerivAt_const s (eval (u s) (a • (1 : MvPolynomial ι ℂ)))
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f n hf =>
    simp only [map_mul, eval_X, P.leibniz, map_add]
    exact hf.mul (hu n)

/-- The end points of a solution of Hamilton's equations lie in one symplectic leaf. -/
theorem aeval_mem_symplecticLeaf (h : MvPolynomial ι ℂ) (u : ℝ → ι → ℂ) (t : ℝ)
    (hu : ∀ s j, HasDerivAt (fun r => u r j) (eval (u s) (P.bracket h (X j))) s) :
    (aeval (u t) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) ∈ P.symplecticLeaf (aeval (u 0)) :=
  Relation.EqvGen.rel _ _ ⟨h, fun r => aeval (u r), t, rfl, rfl, fun g s _ => by
    simpa only [aeval_eq_eval] using (hasDerivAt_eval P (hu s) g).hasDerivWithinAt⟩

end Polynomial

end PoissonLeaf

end FurtherTheory

end
