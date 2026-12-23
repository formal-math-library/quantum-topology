/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CliffordModule
import Canon.Lemmas.FurtherNotions.MathlibLinks.SpinorClifford

/-!
# The Clifford algebra as a bimodule

Let `P` and `N` be real quadratic spaces isometric to `V`.  The vectors of `P` act on the
complexified Clifford algebra of `V` by multiplication from the left, and those of `N` by
multiplication from the right, up to the sign of the degree.  So the Clifford algebra of `P - N`
acts, and it acts by all operators.

## Main results

* `KTheory.AlgebraTwist.cliffordEndEquiv`: the Clifford algebra of `P - N` is the algebra of the
  operators on that of `V`.
* `KTheory.AlgebraTwist.involute_cliffordEndEquiv_ι`: the vectors anticommute with the grade
  involution.
-/

noncomputable section

open CliffordAlgebra TensorProduct

namespace KTheory.AlgebraTwist

variable {P N V : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup V] [Module ℝ V] {Q₁ : QuadraticForm ℝ P} {Q₂ : QuadraticForm ℝ N}
  {Q : QuadraticForm ℝ V}

/-- The vectors of `P` act on the Clifford algebra of `V` from the left and those of `N` from the
right, up to the sign of the degree. -/
def bimoduleAction (f : Q₁.IsometryEquiv Q) (g : Q₂.IsometryEquiv Q) :
    P × N →ₗ[ℝ] Module.End ℂ (CliffordAlgebra (Q.baseChange ℂ)) :=
  let v : V →ₗ[ℝ] CliffordAlgebra (Q.baseChange ℂ) :=
    ((ι _).restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ _ 1)
  (((LinearMap.mul ℂ _).restrictScalars ℝ).comp (v.comp f.toLinearEquiv.toLinearMap)).coprod
    (((LinearMap.lcomp ℂ _ involute.toLinearMap).restrictScalars ℝ).comp
      (((LinearMap.mul ℂ _).flip.restrictScalars ℝ).comp (v.comp g.toLinearEquiv.toLinearMap)))

theorem bimoduleAction_apply (f : Q₁.IsometryEquiv Q) (g : Q₂.IsometryEquiv Q) (x : P × N)
    (a : CliffordAlgebra (Q.baseChange ℂ)) :
    bimoduleAction f g x a = ι (Q.baseChange ℂ) (1 ⊗ₜ f x.1) * a +
      involute a * ι (Q.baseChange ℂ) (1 ⊗ₜ g x.2) := rfl

/-- The action squares to the form of `P - N`. -/
theorem bimoduleAction_mul_self (f : Q₁.IsometryEquiv Q) (g : Q₂.IsometryEquiv Q) (x : P × N)
    (a : CliffordAlgebra (Q.baseChange ℂ)) :
    bimoduleAction f g x (bimoduleAction f g x a) = ((Q₁.prod (-Q₂)) x : ℂ) • a := by
  have h : ∀ v, ι (Q.baseChange ℂ) (1 ⊗ₜ v) * ι (Q.baseChange ℂ) (1 ⊗ₜ v) =
      algebraMap ℂ _ (Q v : ℂ) := fun v => by simp
  have h1 := h (f x.1)
  have h2 := h (g x.2)
  rw [f.map_app] at h1
  rw [g.map_app] at h2
  rw [QuadraticMap.prod_apply, neg_apply, ← sub_eq_add_neg, Complex.ofReal_sub, sub_smul,
    Algebra.smul_def, Algebra.smul_def, Algebra.commutes (Q₂ x.2 : ℂ), ← h1, ← h2]
  simp only [bimoduleAction_apply, map_add, map_mul, involute_ι, involute_involute]
  noncomm_ring

/-- The action anticommutes with the grade involution. -/
theorem involute_bimoduleAction (f : Q₁.IsometryEquiv Q) (g : Q₂.IsometryEquiv Q) (x : P × N)
    (a : CliffordAlgebra (Q.baseChange ℂ)) :
    involute (bimoduleAction f g x a) = -bimoduleAction f g x (involute a) := by
  simp only [bimoduleAction_apply, map_add, map_mul, involute_ι]
  noncomm_ring

section Bijective

/-- A nondegenerate form has no isotropic vector that is orthogonal to all others. -/
theorem eq_zero_of_map_add (hQ : Q.Nondegenerate) {x : V} {r : ℝ} (h : ∀ y, Q (x + y) = Q y + r) :
    x = 0 := by
  have h₀ := h x
  have h₁ := h 0
  rw [← two_smul ℝ, QuadraticMap.map_smul, smul_eq_mul] at h₀
  rw [add_zero, QuadraticMap.map_zero, zero_add] at h₁
  obtain rfl : r = 0 := by linarith
  have : x ∈ Q.radical := QuadraticMap.mem_radical_iff'.2 ⟨h₁, fun y => by rw [h, add_zero]⟩
  rwa [hQ.radical_eq_bot, Submodule.mem_bot] at this

variable [Module.Finite ℝ V] (f : Q₁.IsometryEquiv Q) (g : Q₂.IsometryEquiv Q)
  (hQ : Q.Nondegenerate)
include f g hQ

theorem isCentralSimple_prod_neg : BrauerWall.IsCentralSimple
    (evenOdd (QuadraticForm.baseChange ℂ (Q₁.prod (-Q₂)))) := by
  have : Module.Finite ℝ P := Module.Finite.equiv f.toLinearEquiv.symm
  have : Module.Finite ℝ N := Module.Finite.equiv g.toLinearEquiv.symm
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  refine BrauerWall.isCentralSimple_evenOdd two_ne_zero _ ?_
  rw [QuadraticForm.polarBilin_baseChange]
  refine LinearAtlas.nondegenerate_baseChange (QuadraticMap.nondegenerate_polar_iff.2
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)))
  have h := (QuadraticMap.mem_radical_iff'.1 hx).2
  simp only [QuadraticMap.prod_apply, neg_apply, Prod.fst_add, Prod.snd_add] at h
  refine Prod.ext (f.toLinearEquiv.map_eq_zero_iff.1 (eq_zero_of_map_add hQ (r := Q₂ x.2)
    fun y => ?_)) (g.toLinearEquiv.map_eq_zero_iff.1 (eq_zero_of_map_add hQ (r := Q₁ x.1)
    fun y => ?_))
  · obtain ⟨n, rfl⟩ := f.toLinearEquiv.surjective y
    have h₁ := h (n, 0)
    rw [← map_add]
    refine (f.map_app (x.1 + n)).trans (Eq.trans ?_ (congrArg (· + _) (f.map_app n).symm))
    simp only [add_zero, QuadraticMap.map_zero, neg_zero] at h₁
    linarith
  · obtain ⟨n, rfl⟩ := g.toLinearEquiv.surjective y
    have h₁ := h (0, n)
    rw [← map_add]
    refine (g.map_app (x.2 + n)).trans (Eq.trans ?_ (congrArg (· + _) (g.map_app n).symm))
    simp only [add_zero, QuadraticMap.map_zero, zero_add] at h₁
    linarith

/-- **The Clifford algebra of `P - N` acts by all operators.** -/
theorem bijective_cliffordLift_bimoduleAction :
    Function.Bijective (cliffordLift (bimoduleAction f g) (bimoduleAction_mul_self f g)) := by
  set ρ := cliffordLift (bimoduleAction f g) (bimoduleAction_mul_self f g) with hρ
  have : Module.Finite ℝ P := Module.Finite.equiv f.toLinearEquiv.symm
  have : Module.Finite ℝ N := Module.Finite.equiv g.toLinearEquiv.symm
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hfin : Module.Finite ℂ (CliffordAlgebra (Q.baseChange ℂ)) :=
    Module.finite_of_finrank_pos (by
      rw [FurtherNotions.SpinorClifford.finrank_cliffordAlgebra]
      positivity)
  have hcs := isCentralSimple_prod_neg f g hQ
  have := hcs.2.1
  have hdim : Module.finrank ℂ (CliffordAlgebra (QuadraticForm.baseChange ℂ (Q₁.prod (-Q₂)))) =
      Module.finrank ℂ (Module.End ℂ (CliffordAlgebra (Q.baseChange ℂ))) := by
    rw [Module.finrank_linearMap, FurtherNotions.SpinorClifford.finrank_cliffordAlgebra,
      FurtherNotions.SpinorClifford.finrank_cliffordAlgebra, Module.finrank_baseChange,
      Module.finrank_baseChange, Module.finrank_prod, f.toLinearEquiv.finrank_eq,
      g.toLinearEquiv.finrank_eq, ← pow_add]
  have hgr : ∀ (i : ZMod 2), ∀ a ∈ evenOdd (QuadraticForm.baseChange ℂ (Q₁.prod (-Q₂))) i, ∀ w,
      involute (ρ a w) = (-1 : ℂ) ^ i.val • ρ a (involute w) := fun i a ha w =>
    graded_of_anticommute (ε := involute.toLinearMap) involute_involute
      (fun v w => by
        rw [hρ, cliffordLift_ι]
        exact involute_bimoduleAction f g v w) i ha w
  have hker : RingHom.ker ρ = ⊥ := by
    refine (hcs.2.2.1 (RingHom.ker ρ) inferInstance fun i a ha => ?_).resolve_right fun h => ?_
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
        ((evenOdd_isCompl (QuadraticForm.baseChange ℂ (Q₁.prod (-Q₂)))).sup_eq_top ▸
          Submodule.mem_top (x := a))
      have h0 : ρ x + ρ y = 0 := by rw [← map_add]; exact ha
      have h1 : ∀ w, ρ x w = ρ y w := fun w => by
        have h2 := congrArg involute (LinearMap.congr_fun h0 (involute w))
        rw [LinearMap.add_apply, map_add, hgr 0 x hx, hgr 1 y hy, involute_involute] at h2
        simpa [add_neg_eq_zero, ZMod.val_one] using h2
      have hx0 : ρ x = 0 := LinearMap.ext fun w => by
        have h2 := LinearMap.congr_fun h0 w
        rw [LinearMap.add_apply, ← h1, ← two_smul ℂ] at h2
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      have hy0 : ρ y = 0 := LinearMap.ext fun w => (h1 w).symm.trans (LinearMap.congr_fun hx0 w)
      rw [DirectSum.decompose_add, DirectSum.decompose_of_mem _ hx, DirectSum.decompose_of_mem _ hy,
        DirectSum.add_apply]
      obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero]
        exact hx0
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), zero_add]
        exact hy0
    · have h1 : ρ 1 = 0 := (h ▸ Submodule.mem_top : (1 : CliffordAlgebra _) ∈ RingHom.ker ρ)
      rw [map_one] at h1
      exact one_ne_zero h1
  have hinj : Function.Injective ρ := (RingHom.injective_iff_ker_eq_bot _).2 hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ρ.toLinearMap) hdim).1 hinj⟩

end Bijective

variable [Module.Finite ℝ V] (f : Q₁.IsometryEquiv Q) (g : Q₂.IsometryEquiv Q)
  (hQ : Q.Nondegenerate)

/-- The Clifford algebra of `P - N` is the algebra of the operators on that of `V`. -/
def cliffordEndEquiv : CliffordAlgebra (QuadraticForm.baseChange ℂ (Q₁.prod (-Q₂))) ≃ₐ[ℂ]
    Module.End ℂ (CliffordAlgebra (Q.baseChange ℂ)) :=
  AlgEquiv.ofBijective _ (bijective_cliffordLift_bimoduleAction f g hQ)

theorem cliffordEndEquiv_ι (x : P × N) (a : CliffordAlgebra (Q.baseChange ℂ)) :
    cliffordEndEquiv f g hQ (ι _ (1 ⊗ₜ x)) a =
      ι (Q.baseChange ℂ) (1 ⊗ₜ f x.1) * a + involute a * ι (Q.baseChange ℂ) (1 ⊗ₜ g x.2) :=
  congrArg (· a) (cliffordLift_ι (bimoduleAction f g) (bimoduleAction_mul_self f g) x)

/-- The vectors act by odd operators. -/
theorem involute_cliffordEndEquiv_ι (x : P × N) (a : CliffordAlgebra (Q.baseChange ℂ)) :
    involute (cliffordEndEquiv f g hQ (ι _ (1 ⊗ₜ x)) a) =
      -cliffordEndEquiv f g hQ (ι _ (1 ⊗ₜ x)) (involute a) := by
  rw [cliffordEndEquiv_ι, cliffordEndEquiv_ι]
  exact involute_bimoduleAction f g x a

end KTheory.AlgebraTwist

end
