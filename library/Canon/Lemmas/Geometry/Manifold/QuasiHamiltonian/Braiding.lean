import Canon.Geometry.Manifold.QuasiHamiltonian.Constructions
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Fusion
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Product
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The braiding of fusion products

For quasi-Hamiltonian spaces `M₁` and `M₂` the map `(x, y) ↦ (Ψ₁ x • y, x)` is an equivariant
diffeomorphism of `M₁ ⊛ M₂` onto `M₂ ⊛ M₁` that carries the two-form and the moment map of one
to those of the other, and `x ↦ Φ x • x` is an automorphism of every space.

## Main results

* `LieGroup.IsQuasiHamiltonian.toBilin_mfderiv_smul`: the two-form on a family of translates.
* `LieGroup.IsQuasiHamiltonian.exists_twist`: the automorphism.
* `LieGroup.IsQuasiHamiltonian.exists_braiding`: the braiding.
-/

open Set Function
open scoped Manifold ContDiff

universe u v v₁ v₂ w w₁ w₂

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {m : OrthogonalStructure I G}
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {F₁ K₁ : Type w₁} {M₁ : Type v₁} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace K₁] {J₁ : ModelWithCorners ℝ F₁ K₁} [TopologicalSpace M₁]
  [ChartedSpace K₁ M₁]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a family of translates of a family of points. -/
theorem mfderiv_smul_family [ContMDiffSMul I J ∞ G M] {g : M₁ → G} {f : M₁ → M} {x : M₁}
    (hg : MDifferentiableAt J₁ I g x) (hf : MDifferentiableAt J₁ J f x) (u : TangentSpace J₁ x) :
    @id F (mfderiv J₁ J (fun z => g z • f z) x u) =
      @id F (infinitesimalAt (G := G) I J (g x • f x)
          (adjointEquiv I (g x) (momentDeriv I J₁ g x u))) +
        @id F (mfderiv J J (fun y : M => g x • y) (f x) (mfderiv J₁ J f x u)) := by
  have hs : MDifferentiableAt (I.prod J) J (fun p : G × M => p.1 • p.2) (g x, f x) :=
    ((contMDiff_fst (I := I) (J := J)).smul (I := I) contMDiff_snd).mdifferentiableAt
      (n := ∞) (by simp)
  have h := mfderiv_comp_apply x hs (hg.prodMk hf) u
  rw [(hg.hasMFDerivAt.prodMk hf.hasMFDerivAt).mfderiv] at h
  refine Eq.trans (show @id F (mfderiv J₁ J (fun z => g z • f z) x u) = _ from h) ?_
  refine (mfderiv_prod_eq_add_apply hs).trans (congrArg₂ (fun a b : F => a + b) ?_ rfl)
  refine (mfderiv_orbitMap_apply (J := J) (f x) (g x) _).trans ?_
  rw [infinitesimalAt_apply, momentDeriv_apply, adjointEquiv_apply,
    ← rightMaurerCartan_eq_adjointRep]
  rfl

omit [FiniteDimensional ℝ E] [MulAction G M] in
/-- The map `a` of a conjugate of a map. -/
theorem momentDeriv_conj {Φ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x) (g : G)
    (v : TangentSpace J x) :
    momentDeriv I J (fun y => g * Φ y * g⁻¹) x v = adjointEquiv I g (momentDeriv I J Φ x v) := by
  have h1 : MDifferentiableAt J I (fun y => g * Φ y) x :=
    (mdifferentiableAt_const_mul g _).comp x hΦ
  rw [momentDeriv_mul h1 mdifferentiableAt_const, momentDeriv_mul mdifferentiableAt_const hΦ,
    momentDeriv_const, momentDeriv_const, map_zero, zero_add, add_zero, adjointEquiv_symm_apply,
    inv_inv, adjointEquiv_apply]

variable [IsManifold J ∞ M] {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}

/-- **The two-form on two derivatives of a family of translates.** -/
theorem IsQuasiHamiltonian.toBilin_mfderiv_smul (h : IsQuasiHamiltonian J m σ Φ) {g : M₁ → G}
    {f : M₁ → M} {x : M₁} (hg : MDifferentiableAt J₁ I g x) (hf : MDifferentiableAt J₁ J f x)
    (u w : TangentSpace J₁ x) :
    (σ (g x • f x)).toBilin (mfderiv J₁ J (fun z => g z • f z) x u)
        (mfderiv J₁ J (fun z => g z • f z) x w) =
      (σ (f x)).toBilin (mfderiv J₁ J f x u) (mfderiv J₁ J f x w) + 2⁻¹ *
        (m.bilin (momentDeriv I J₁ g x u)
            ((adjointEquiv I (Φ (f x))).symm (momentDeriv I J₁ g x w)) -
          m.bilin (momentDeriv I J₁ g x u) (adjointEquiv I (Φ (f x)) (momentDeriv I J₁ g x w)) +
          m.bilin (momentDeriv I J₁ g x u) (momentDeriv I J₁ (Φ ∘ f) x w +
            adjointEquiv I (Φ (f x)) (momentDeriv I J₁ (Φ ∘ f) x w)) -
          m.bilin (momentDeriv I J₁ g x w) (momentDeriv I J₁ (Φ ∘ f) x u +
            adjointEquiv I (Φ (f x)) (momentDeriv I J₁ (Φ ∘ f) x u))) := by
  have := h.contMDiffSMul
  have hΦ := h.contMDiff_momentMap.mdifferentiable (by simp)
  let k := g x
  let A := adjointEquiv I k
  let Q := adjointEquiv I (Φ (f x))
  let z := k • f x
  let L : TangentSpace J₁ x → TangentSpace J z := fun t =>
    mfderiv J J (fun y : M => k • y) (f x) (mfderiv J₁ J f x t)
  let V : E → TangentSpace J z := fun ξ => infinitesimalAt (G := G) I J z ξ
  have hP : ∀ e, adjointEquiv I (Φ z) (A e) = A (Q e) := fun e => by
    show adjointRep I (Φ z) (adjointRep I k e) = adjointRep I k (adjointRep I (Φ (f x)) e)
    rw [show Φ z = k * Φ (f x) * k⁻¹ from h.momentMap_smul k (f x)]
    exact (adjointRep_mul (k * Φ (f x) * k⁻¹) k e).symm.trans
      ((congrArg (fun q : G => adjointRep I q e) (inv_mul_cancel_right _ _)).trans
        (adjointRep_mul k (Φ (f x)) e))
  have hP' : ∀ e, (adjointEquiv I (Φ z)).symm (A e) = A (Q.symm e) := fun e => by
    rw [LinearEquiv.symm_apply_eq, hP, Q.apply_symm_apply]
  have hAB : ∀ e e', m.bilin (A e) (A e') = m.bilin e e' := m.bilin_adjointEquiv k
  have haV : ∀ ξ, momentDeriv I J Φ z (V (A ξ)) = A (Q.symm ξ - ξ) := fun ξ => by
    rw [map_sub, ← hP']
    exact momentDeriv_infinitesimalAt (hΦ z) (fun q => h.momentMap_smul q z) _
  have haL : ∀ t, momentDeriv I J Φ z (L t) = A (momentDeriv I J₁ (Φ ∘ f) x t) := fun t => by
    refine (momentDeriv_comp (hΦ _) (mdifferentiableAt_const_smul I k (f x)) _).symm.trans ?_
    rw [show (Φ ∘ fun y : M => k • y) = fun y => k * Φ y * k⁻¹ from
      funext (h.momentMap_smul k), momentDeriv_conj (hΦ _), momentDeriv_comp (hΦ _) hf]
  have hdF : ∀ t, mfderiv J₁ J (fun q => g q • f q) x t =
      V (A (momentDeriv I J₁ g x t)) + L t := fun t => mfderiv_smul_family hg hf t
  have hLL : ∀ t t', (σ z).toBilin (L t) (L t') =
      (σ (f x)).toBilin (mfderiv J₁ J f x t) (mfderiv J₁ J f x t') := fun t t' => by
    conv_rhs => rw [← h.pullback_smul k]
    exact (pullback_toBilin _ _ _ _ _).symm
  have hVL : ∀ ξ t, (σ z).toBilin (V (A ξ)) (L t) = 2⁻¹ * m.bilin ξ
      (momentDeriv I J₁ (Φ ∘ f) x t + Q (momentDeriv I J₁ (Φ ∘ f) x t)) := fun ξ t => by
    rw [h.moment z, haL, hP, ← map_add, hAB]
  have hskew : ∀ a b, (σ z).toBilin a b = -(σ z).toBilin b a := fun a b =>
    ((ContinuousAlternatingMap.isAlt_toBilin (σ z)).neg b a).symm
  show (σ z).toBilin _ _ = _
  rw [hdF, hdF, LinearMap.map_add₂, map_add, map_add, hLL, hVL, hskew (L u) (V _), hVL,
    h.moment z, haV, hP, ← map_add, hAB, map_sub, Q.apply_symm_apply]
  simp only [map_add, map_sub]
  ring

/-- **The twist `x ↦ Φ x • x`** is an automorphism of a quasi-Hamiltonian space. -/
theorem IsQuasiHamiltonian.exists_twist (h : IsQuasiHamiltonian J m σ Φ) :
    ∃ T : M ≃ₘ⟮J, J⟯ M, (∀ x, T x = Φ x • x) ∧ (∀ (g : G) (x : M), T (g • x) = g • T x) ∧
      Manifold.pullback J J T σ = σ ∧ ∀ x, Φ (T x) = Φ x := by
  have := h.contMDiffSMul
  have hval : ∀ x, Φ (Φ x • x) = Φ x := fun x => by
    rw [h.momentMap_smul, mul_inv_cancel_right]
  have hval' : ∀ x, Φ ((Φ x)⁻¹ • x) = Φ x := fun x => by
    rw [h.momentMap_smul, inv_inv, inv_mul_cancel, one_mul]
  let T : M ≃ₘ⟮J, J⟯ M :=
    ⟨⟨fun x => Φ x • x, fun x => (Φ x)⁻¹ • x, fun x => by simp [hval],
      fun x => by simp [hval']⟩,
      h.contMDiff_momentMap.smul (I := I) contMDiff_id,
      h.contMDiff_momentMap.inv.smul (I := I) contMDiff_id⟩
  refine ⟨T, fun x => rfl, fun g x => ?_, eq_of_toBilin_eq fun x u w => ?_, hval⟩
  · show Φ (g • x) • g • x = g • Φ x • x
    rw [h.momentMap_smul, smul_smul, smul_smul, inv_mul_cancel_right]
  · rw [pullback_toBilin]
    show (σ (Φ x • x)).toBilin (mfderiv J J (fun z => Φ z • z) x u)
      (mfderiv J J (fun z => Φ z • z) x w) = _
    refine (h.toBilin_mfderiv_smul (f := fun z => z)
      ((h.contMDiff_momentMap x).mdifferentiableAt (by simp)) mdifferentiableAt_id u w).trans ?_
    rw [show (fun z : M => z) = id from rfl, mfderiv_id, comp_id]
    refine add_eq_left.2 ?_
    have hQ : ∀ a b, m.bilin b (adjointEquiv I (Φ x) a) =
        m.bilin a ((adjointEquiv I (Φ x)).symm b) := fun a b => by
      rw [← m.bilin_adjointEquiv (Φ x) a, LinearEquiv.apply_symm_apply, m.bilin_comm]
    simp only [map_add, hQ]
    rw [m.bilin_comm (momentDeriv I J Φ x w) (momentDeriv I J Φ x u)]
    ring

variable [IsManifold J₁ ∞ M₁] [MulAction G M₁]
  {σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ} {Φ₁ : M₁ → G}
  {F₂ K₂ : Type w₂} {M₂ : Type v₂} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [TopologicalSpace K₂] {J₂ : ModelWithCorners ℝ F₂ K₂} [TopologicalSpace M₂]
  [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂] [MulAction G M₂]
  {σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ} {Φ₂ : M₂ → G}

omit [MulAction G M₁] [MulAction G M₂] in
/-- The form of a fusion product on two vectors. -/
theorem pairFusionForm_toBilin (hΦ₁ : ContMDiff J₁ I ∞ Φ₁) (hΦ₂ : ContMDiff J₂ I ∞ Φ₂)
    (p : M₁ × M₂) (u w : TangentSpace (J₁.prod J₂) p) :
    (m.pairFusionForm J₁ J₂ σ₁ Φ₁ σ₂ Φ₂ p).toBilin u w =
      (σ₁ p.1).toBilin (u : F₁ × F₂).1 (w : F₁ × F₂).1 +
        (σ₂ p.2).toBilin (u : F₁ × F₂).2 (w : F₁ × F₂).2 + 2⁻¹ *
        (m.bilin (momentDeriv I J₁ Φ₁ p.1 (u : F₁ × F₂).1)
            (adjointEquiv I (Φ₂ p.2) (momentDeriv I J₂ Φ₂ p.2 (w : F₁ × F₂).2)) -
          m.bilin (momentDeriv I J₁ Φ₁ p.1 (w : F₁ × F₂).1)
            (adjointEquiv I (Φ₂ p.2) (momentDeriv I J₂ Φ₂ p.2 (u : F₁ × F₂).2))) := by
  have h1 : ∀ t : TangentSpace (J₁.prod J₂) p,
      momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Φ₁ q.1) p t =
        momentDeriv I J₁ Φ₁ p.1 (t : F₁ × F₂).1 := fun t =>
    (momentDeriv_comp (f := Prod.fst) ((hΦ₁ p.1).mdifferentiableAt (by simp))
      mdifferentiableAt_fst t).trans (by rw [mfderiv_fst]; rfl)
  have h2 : ∀ t : TangentSpace (J₁.prod J₂) p,
      momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Φ₂ q.2) p t =
        momentDeriv I J₂ Φ₂ p.2 (t : F₁ × F₂).2 := fun t =>
    (momentDeriv_comp (f := Prod.snd) ((hΦ₂ p.2).mdifferentiableAt (by simp))
      mdifferentiableAt_snd t).trans (by rw [mfderiv_snd]; rfl)
  rw [OrthogonalStructure.pairFusionForm, fusionForm_toBilin, h1, h1, h2, h2]
  refine congrArg (· + _) ?_
  show Manifold.pullback (J₁.prod J₂) J₁ Prod.fst σ₁ p ![u, w] +
    Manifold.pullback (J₁.prod J₂) J₂ Prod.snd σ₂ p ![u, w] = _
  rw [Manifold.pullback_apply, Manifold.pullback_apply, mfderiv_fst, mfderiv_snd]
  exact congrArg₂ (fun a b : ℝ => a +
      b) (congrArg (σ₁ p.1) (funext fun i => by fin_cases i <;> rfl))
    (congrArg (σ₂ p.2) (funext fun i => by fin_cases i <;> rfl))

/-- **The braiding** `(x, y) ↦ (Φ₁ x • y, x)` of `M₁ ⊛ M₂` onto `M₂ ⊛ M₁`: an equivariant
diffeomorphism that carries the two-form and the moment map of one to those of the other. -/
theorem IsQuasiHamiltonian.exists_braiding (h₁ : IsQuasiHamiltonian J₁ m σ₁ Φ₁)
    (h₂ : IsQuasiHamiltonian J₂ m σ₂ Φ₂) :
    ∃ R : (M₁ × M₂) ≃ₘ⟮J₁.prod J₂, J₂.prod J₁⟯ (M₂ × M₁),
      (∀ p, R p = (Φ₁ p.1 • p.2, p.1)) ∧ (∀ (g : G) (p : M₁ × M₂), R (g • p) = g • R p) ∧
      Manifold.pullback (J₁.prod J₂) (J₂.prod J₁) R (m.pairFusionForm J₂ J₁ σ₂ Φ₂ σ₁ Φ₁) =
        m.pairFusionForm J₁ J₂ σ₁ Φ₁ σ₂ Φ₂ ∧
      ∀ p, Φ₂ (R p).1 * Φ₁ (R p).2 = Φ₁ p.1 * Φ₂ p.2 := by
  have := h₁.contMDiffSMul
  have := h₂.contMDiffSMul
  let R : (M₁ × M₂) ≃ₘ⟮J₁.prod J₂, J₂.prod J₁⟯ (M₂ × M₁) :=
    ⟨⟨fun p => (Φ₁ p.1 • p.2, p.1), fun q => (q.2, (Φ₁ q.2)⁻¹ • q.1),
      fun p => by simp, fun q => by simp⟩,
      ((h₁.contMDiff_momentMap.comp contMDiff_fst).smul (I := I) contMDiff_snd).prodMk
        contMDiff_fst,
      contMDiff_snd.prodMk
        ((h₁.contMDiff_momentMap.comp contMDiff_snd).inv.smul (I := I) contMDiff_fst)⟩
  refine ⟨R, fun p => rfl, fun g p => ?_, eq_of_toBilin_eq fun p u w => ?_, fun p => ?_⟩
  · show (Φ₁ (g • p.1) • g • p.2, g • p.1) = (g • Φ₁ p.1 • p.2, g • p.1)
    rw [h₁.momentMap_smul, smul_smul, smul_smul, inv_mul_cancel_right]
  · let R₁ : M₁ × M₂ → M₂ := fun q => Φ₁ q.1 • q.2
    have hg : MDifferentiableAt (J₁.prod J₂) I (fun q : M₁ × M₂ => Φ₁ q.1) p :=
      ((h₁.contMDiff_momentMap p.1).mdifferentiableAt (by simp)).comp p mdifferentiableAt_fst
    have hR₁ : MDifferentiableAt (J₁.prod J₂) J₂ R₁ p :=
      ((h₁.contMDiff_momentMap.comp contMDiff_fst).smul (I := I) contMDiff_snd).mdifferentiableAt
        (n := ∞) (by simp)
    have hd : ∀ t : TangentSpace (J₁.prod J₂) p,
        @id (F₂ × F₁) (mfderiv (J₁.prod J₂) (J₂.prod J₁) R p t) =
          (@id F₂ (mfderiv (J₁.prod J₂) J₂ R₁ p t), (t : F₁ × F₂).1) := fun t =>
      DFunLike.congr_fun (hR₁.hasMFDerivAt.prodMk (hasMFDerivAt_fst p)).mfderiv t
    have ha : ∀ t : TangentSpace (J₁.prod J₂) p,
        momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Φ₁ q.1) p t =
          momentDeriv I J₁ Φ₁ p.1 (t : F₁ × F₂).1 := fun t =>
      (momentDeriv_comp (f := Prod.fst) ((h₁.contMDiff_momentMap p.1).mdifferentiableAt (by simp))
        mdifferentiableAt_fst t).trans (by rw [mfderiv_fst]; rfl)
    have hb : ∀ t : TangentSpace (J₁.prod J₂) p,
        momentDeriv I (J₁.prod J₂) (Φ₂ ∘ Prod.snd) p t =
          momentDeriv I J₂ Φ₂ p.2 (t : F₁ × F₂).2 := fun t =>
      (momentDeriv_comp (f := Prod.snd) ((h₂.contMDiff_momentMap p.2).mdifferentiableAt (by simp))
        mdifferentiableAt_snd t).trans (by rw [mfderiv_snd]; rfl)
    have hc : ∀ t : TangentSpace (J₁.prod J₂) p,
        momentDeriv I J₂ Φ₂ (R₁ p) (mfderiv (J₁.prod J₂) J₂ R₁ p t) =
          adjointEquiv I (Φ₁ p.1) ((adjointEquiv I (Φ₂ p.2)).symm
            (momentDeriv I J₁ Φ₁ p.1 (t : F₁ × F₂).1) -
              momentDeriv I J₁ Φ₁ p.1 (t : F₁ × F₂).1 +
            momentDeriv I J₂ Φ₂ p.2 (t : F₁ × F₂).2) := fun t => by
      refine (momentDeriv_comp ((h₂.contMDiff_momentMap _).mdifferentiableAt (by simp)) hR₁
        t).symm.trans ?_
      rw [show Φ₂ ∘ R₁ = fun q : M₁ × M₂ => Φ₁ q.1 * Φ₂ q.2 * (Φ₁ q.1)⁻¹ from
        funext fun q => h₂.momentMap_smul _ _]
      have h2' : MDifferentiableAt (J₁.prod J₂) I (fun q : M₁ × M₂ => Φ₂ q.2) p :=
        ((h₂.contMDiff_momentMap p.2).mdifferentiableAt (by simp)).comp p mdifferentiableAt_snd
      have h12 : MDifferentiableAt (J₁.prod J₂) I (fun q : M₁ × M₂ => Φ₁ q.1 * Φ₂ q.2) p :=
        ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp p (hg.prodMk h2')
      have hi : MDifferentiableAt (J₁.prod J₂) I (fun q : M₁ × M₂ => (Φ₁ q.1)⁻¹) p :=
        ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp p hg
      have key : ∀ (g : G) (c c' d : E),
          (adjointEquiv I g⁻¹).symm (c + c') + -adjointEquiv I g d =
            adjointEquiv I g (c - d + c') := fun g c c' d => by
        rw [adjointEquiv_symm_apply, inv_inv, ← adjointEquiv_apply, map_add, map_add, map_sub]
        abel
      rw [momentDeriv_mul h12 hi, momentDeriv_mul hg h2', momentDeriv_inv hg, ha,
        show momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Φ₂ q.2) p t = _ from hb t]
      exact key _ _ _ _
    have hR : ∀ (f : (q : M₂ × M₁) → TangentSpace (J₂.prod J₁) q [⋀^Fin 2]→L[ℝ] ℝ),
        (Manifold.pullback (J₁.prod J₂) (J₂.prod J₁) R f p).toBilin u w = (f (R p)).toBilin
          (mfderiv (J₁.prod J₂) (J₂.prod J₁) R p u) (mfderiv (J₁.prod J₂) (J₂.prod J₁) R p w) :=
      fun f => by
        rw [ContinuousAlternatingMap.toBilin_apply, ContinuousAlternatingMap.toBilin_apply,
          Manifold.pullback_apply]
        exact congrArg (f (R p)) (funext fun i => by fin_cases i <;> rfl)
    have hsnd : ∀ t : TangentSpace (J₁.prod J₂) p,
        mfderiv (J₁.prod J₂) J₂ (Prod.snd : M₁ × M₂ → M₂) p t = (t : F₁ × F₂).2 := fun t => by
      rw [mfderiv_snd]
      rfl
    rw [hR]
    refine ((congrArg₂ (fun a b : F₂ × F₁ =>
      (m.pairFusionForm J₂ J₁ σ₂ Φ₂ σ₁ Φ₁ (R p)).toBilin a b) (hd u) (hd w)).trans
        (pairFusionForm_toBilin h₂.contMDiff_momentMap h₁.contMDiff_momentMap (R p) _ _)).trans
          (Eq.trans ?_ (pairFusionForm_toBilin h₁.contMDiff_momentMap h₂.contMDiff_momentMap
            p u w).symm)
    show (σ₂ (Φ₁ p.1 • p.2)).toBilin (mfderiv (J₁.prod J₂) J₂ R₁ p u)
        (mfderiv (J₁.prod J₂) J₂ R₁ p w) + (σ₁ p.1).toBilin (u : F₁ × F₂).1 (w : F₁ × F₂).1 +
      2⁻¹ * (m.bilin (momentDeriv I J₂ Φ₂ (R₁ p) (mfderiv (J₁.prod J₂) J₂ R₁ p u))
          (adjointEquiv I (Φ₁ p.1) (momentDeriv I J₁ Φ₁ p.1 (w : F₁ × F₂).1)) -
        m.bilin (momentDeriv I J₂ Φ₂ (R₁ p) (mfderiv (J₁.prod J₂) J₂ R₁ p w))
          (adjointEquiv I (Φ₁ p.1) (momentDeriv I J₁ Φ₁ p.1 (u : F₁ × F₂).1))) = _
    rw [hc, hc, m.bilin_adjointEquiv, m.bilin_adjointEquiv,
      h₂.toBilin_mfderiv_smul hg mdifferentiableAt_snd u w, ha, ha, hb, hb, hsnd, hsnd]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    set α := momentDeriv I J₁ Φ₁ p.1 (u : F₁ × F₂).1
    set α' := momentDeriv I J₁ Φ₁ p.1 (w : F₁ × F₂).1
    set β := momentDeriv I J₂ Φ₂ p.2 (u : F₁ × F₂).2
    set β' := momentDeriv I J₂ Φ₂ p.2 (w : F₁ × F₂).2
    have hQ : ∀ a b, m.bilin ((adjointEquiv I (Φ₂ p.2)).symm a) b =
        m.bilin a (adjointEquiv I (Φ₂ p.2) b) := fun a b => by
      rw [← m.bilin_adjointEquiv (Φ₂ p.2) _ b, LinearEquiv.apply_symm_apply]
    rw [hQ, hQ, m.bilin_comm α ((adjointEquiv I (Φ₂ p.2)).symm α'), hQ, m.bilin_comm β α',
      m.bilin_comm β' α, m.bilin_comm α α']
    ring
  · show Φ₂ (Φ₁ p.1 • p.2) * Φ₁ p.1 = Φ₁ p.1 * Φ₂ p.2
    rw [h₂.momentMap_smul, inv_mul_cancel_right]

end LieGroup

end
