import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPartExists
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCartan
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopStandard
import Canon.Lemmas.Lie.TrigonometricRMatrix.Rescale
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Existence

/-!
# The triple of a loop family

A tensor with the kernel of a family that satisfies the loop equations, on the eigenspaces of an
automorphism of finite order on an entire path from the identity, is holomorphically equivalent to
the tensor of a triple on the extended diagram: constant automorphisms move the family to a frame
of the given Cartan subalgebra with standard levels and normalised partners of the labels, and an
element of the Cartan subalgebra changes the grading to the one by heights.

## Main results

* `LieAlgebra.BelavinDrinfeld.exists_isNormalisedRootVectors`: normalised root vectors.
* `LieAlgebra.BelavinDrinfeld.exists_equivalent_trigonometricRMatrix`: the extraction.
-/

noncomputable section

open Module LieModule TensorProduct Set Complex
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]

/-- Normalised root vectors exist for every invariant nondegenerate form. -/
theorem exists_isNormalisedRootVectors (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g)
    (b : (rootSystem H).Base) : ∃ e : Dual ℂ H → g, IsNormalisedRootVectors B H e := by
  classical
  let := (rootSystem H).indexNeg
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  choose x hx hx0 using fun k : H.root ↦ k.1.exists_ne_zero
  choose y hy hxy using fun k : H.root ↦
    exists_mem_rootSpace_neg_killingForm_eq_one (hx k) (hx0 k)
  let v : H.root → g := fun k ↦ if b.IsPos k then x k else c⁻¹ • y (-k)
  refine ⟨Function.extend (rootSystem H).root v 0, fun k ↦ ?_⟩
  rw [← BelavinDrinfeldTriple.root_neg, (rootSystem H).root.injective.extend_apply,
    (rootSystem H).root.injective.extend_apply, hBκ]
  have hneg : ∀ p : H.root, ((-p : H.root).1 : H → ℂ) = -(p.1 : H → ℂ) := fun p ↦
    congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg p)
  by_cases hk : b.IsPos k
  · have hk' : ¬ b.IsPos (-k) := fun h ↦ (RootPairing.Base.IsPos.neg_iff_not b k).mp h hk
    simp only [v, if_pos hk, if_neg hk', neg_neg, map_smul, smul_eq_mul, hxy]
    exact ⟨hx k, by rw [mul_one, mul_inv_cancel₀ hc]⟩
  · have hk' : b.IsPos (-k) := (RootPairing.Base.IsPos.neg_iff_not b k).mpr hk
    simp only [v, if_neg hk, if_pos hk', map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨Submodule.smul_mem _ _ ?_, by
      rw [LieModule.traceForm_comm, hxy, mul_one, mul_inv_cancel₀ hc]⟩
    have h := hy (-k)
    rw [hneg, neg_neg] at h
    exact h

variable {b : (rootSystem H).Base} {θ : H.root} {E E' : Option b.support → g}

/-- A tensor with the kernel of a loop family on the eigenspaces of an automorphism of finite
order on an entire path from the identity is holomorphically equivalent to that of a triple. -/
theorem exists_equivalent_trigonometricRMatrix (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      E' o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (E' o) = 1)
    {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}
    (hF : IsLoopCayley (killingForm ℂ g) N V F) (A : ℂ → g ≃ₗ⁅ℂ⁆ g) (hA0 : ∀ x, A 0 x = x)
    (hAd : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (A u x))
    (hAN : (A 1 : g →ₗ[ℂ] g) ^ N = 1) (hfix : ∀ x, A 1 x = x ↔ x ∈ V 0) {r : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, LinearMap.BilinForm.tensorOperator (killingForm ℂ g)
      (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u) :
    ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
      (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
        rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
      IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E E' ϑ ∧
        IsCompatibleCartanPart T r₀ ∧
        IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  have hsmul : ∀ {W : ℤ → Submodule ℂ g} {G : ℤ → Module.End ℂ g},
      IsLoopCayley (killingForm ℂ g) N W G → IsLoopCayley B N W G := fun h ↦ by
    rw [show B = c • killingForm ℂ g from LinearMap.ext₂ fun x y ↦ by simpa using hBκ x y]
    exact h.smul c
  have hex : ∀ (W : ℤ → Submodule ℂ g) (G : ℤ → Module.End ℂ g), ∃ s : ℂ → g ⊗[ℂ] g,
      ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (s u)) = loopKernel N W G u := fun W G ↦
    Classical.axiomOfChoice fun u ↦ ((LinearMap.BilinForm.tensorOperator_bijective hbij).2.comp
      (TensorProduct.comm ℂ g g).surjective) (loopKernel N W G u)
  have hmero : ∀ {W : ℤ → Submodule ℂ g} {G : ℤ → Module.End ℂ g} {s : ℂ → g ⊗[ℂ] g},
      IsLoopCayley (killingForm ℂ g) N W G →
      (∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (s u)) = loopKernel N W G u) →
      IsMeromorphicMapOn s univ := fun h hs ↦
    ((hsmul h).isTrigonometric_solution hB hB_symm hB_inv hs).1.1
  have hinvφ : ∀ (φ : g ≃ₗ⁅ℂ⁆ g) x y, B (φ x) (φ y) = B x y := fun φ x y ↦ by
    rw [hBκ, hBκ, killingForm_of_equiv_apply]
  have hscale : ∀ t : g ⊗[ℂ] g, B.tensorOperator (TensorProduct.comm ℂ g g t) =
      c • LinearMap.BilinForm.tensorOperator (killingForm ℂ g) (TensorProduct.comm ℂ g g t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact LinearMap.ext fun z ↦ by simp [hBκ, mul_smul]
    | add s t hs ht => simp only [map_add, smul_add, hs, ht]
  -- the frame, the levels, the triple and the rescaling
  obtain ⟨φ₁, hH⟩ := hF.exists_framed A hA0 hAd hF.grading.ne_zero hAN hfix H
  have hF₁ := hF.map φ₁ (killingForm_of_equiv_apply φ₁)
  obtain ⟨deg, q, hL⟩ := hH.exists_isLevelFrame hF₁ b
  obtain ⟨φ₂, deg', hL₂⟩ := hL.exists_standard hF₁ hθ
  have hF₂ := hF₁.map φ₂ (killingForm_of_equiv_apply φ₂)
  obtain ⟨T, s, hs, hout⟩ := hL₂.exists_triple hθ hEF hF₂ hB hB_inv
  obtain ⟨φ₃, f, hfixH, hf, hfs⟩ := exists_rescale hθ T s fun γ ↦ (hs γ).1
  have hF₃ := hF₂.map φ₃ (killingForm_of_equiv_apply φ₃)
  have hL₃ := hL₂.map hfixH
  set V₃ := mapGrading φ₃ (mapGrading φ₂ (mapGrading φ₁ V))
  set F₃ := conjFamily φ₃ (conjFamily φ₂ (conjFamily φ₁ F))
  have hφE : ∀ o, φ₃ (E o) = f o • E o := fun o ↦ (hf o).2 _ (hEF o).1
  have hpair : ∀ γ : T.source,
      IsLoopPair V₃ F₃ (labelDegree b θ N deg' γ) (E γ) (E (T.map γ)) := fun γ ↦ by
    have h := ((hs γ).2.2.1.map (φ := φ₃)).smul (f γ)⁻¹
    rwa [map_smul, hφE, hφE, smul_smul, smul_smul, smul_smul, mul_assoc, mul_comm (s γ), hfs,
      inv_mul_cancel₀ (hf γ).1, one_smul, one_smul] at h
  have hzero : ∀ o ∉ T.source, IsLoopPair V₃ F₃ (labelDegree b θ N deg' o) (E o) 0 := fun o ho ↦ by
    have h := ((hout o ho).map (φ := φ₃)).smul (f o)⁻¹
    rwa [map_zero, smul_zero, hφE, smul_smul, inv_mul_cancel₀ (hf o).1, one_smul] at h
  -- the Cartan part
  have hdual : ∀ (μ : Dual ℂ H) (t : H), (∀ h : H, B (t : g) (h : g) = μ h) →
      (t : g) = c⁻¹ • ((cartanEquivDual H).symm μ : g) := fun μ t ht ↦ by
    have h1 : cartanEquivDual H t = c⁻¹ • μ := LinearMap.ext fun h ↦ by
      rw [LinearMap.smul_apply, ← ht h, hBκ, smul_eq_mul, inv_mul_cancel_left₀ hc]
      rfl
    rw [← SetLike.val_smul, ← map_smul, ← h1, LinearEquiv.symm_apply_apply]
  have hmapH : ∀ t : H, F₃ 0 (t : g) ∈ H := hL₃.map_cartan hF₃
  let f₀ : H →ₗ[ℂ] H :=
    { toFun := fun t ↦ ⟨(t : g) - F₃ 0 t, sub_mem t.2 (hmapH t)⟩
      map_add' := fun t t' ↦ Subtype.ext (by
        simp only [AddMemClass.coe_add, map_add]; abel)
      map_smul' := fun a t ↦ Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, smul_sub, RingHom.id_apply]) }
  obtain ⟨r₀, hr₀, hop⟩ := exists_isCompatibleCartanPart_cartanOperator_eq hB hB_symm hB_inv T f₀
    (fun x y ↦ by
      have h := (hsmul hF₃).form_map (n := 0) (hL₃.framed.le_zero x.2)
        (by rw [neg_zero]; exact hL₃.framed.le_zero y.2)
      rw [neg_zero] at h
      simp only [f₀, LinearMap.coe_mk, AddHom.coe_mk, map_sub, LinearMap.sub_apply]
      linear_combination -h)
    (fun γ t t' ht ht' ↦ by
      have h := ((hs γ).2.2.2.map (φ := φ₃)).smul c⁻¹
      rw [hfixH, hfixH, ← hdual _ t ht, ← hdual _ t' ht'] at h
      refine Subtype.ext ?_
      change ((t : g) - t') - F₃ 0 ((t : g) - t') = -(t' : g)
      rw [h.2, sub_sub_cancel_left])
  obtain ⟨e, he⟩ := exists_isNormalisedRootVectors hB hB_inv b
  obtain ⟨ϑ, hϑ, -⟩ := existsUnique_isTripleIsomorphism hθ hEF hB hB_symm hB_inv T
  refine ⟨T, e, ϑ, r₀, he, hϑ, hr₀, ?_⟩
  -- the equivalences
  obtain ⟨a, S, hreg⟩ := hL₃.exists_isRegradingBy hθ he hEF hϑ hB hB_symm hB_inv hF₃
    (fun γ ↦ (hs γ).2.1) hpair hzero (r₀ := r₀) (fun t ↦ hop t)
  have hG := isLoopCayley_tripleOperator hθ he hEF hϑ hB hB_symm hB_inv hr₀
  obtain ⟨r₁, hr₁⟩ := hex (mapGrading φ₁ V) (conjFamily φ₁ F)
  obtain ⟨r₂, hr₂⟩ := hex (mapGrading φ₂ (mapGrading φ₁ V)) (conjFamily φ₂ (conjFamily φ₁ F))
  obtain ⟨r₃, hr₃⟩ := hex V₃ F₃
  have hr' : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (c⁻¹ • r u)) = loopKernel N V F u :=
    fun u ↦ by rw [map_smul, map_smul, hscale, hr, inv_smul_smul₀ hc]
  have h0 : IsHolomorphicallyEquivalent r fun u ↦ c⁻¹ • r u :=
    isHolomorphicallyEquivalent_smul_map LieEquiv.refl (inv_ne_zero hc) one_ne_zero fun w _ _ ↦ by
      rw [one_mul, show ((LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g) : g →ₗ[ℂ] g) = LinearMap.id from rfl,
        TensorProduct.map_id, LinearMap.id_apply]
  have h1 : IsHolomorphicallyEquivalent (fun u ↦ c⁻¹ • r u) r₁ :=
    isHolomorphicallyEquivalent_map (hsmul hF) hB φ₁ (hinvφ φ₁) (fun u _ ↦ hr' u) fun u _ ↦ hr₁ u
  have h2 : IsHolomorphicallyEquivalent r₁ r₂ :=
    isHolomorphicallyEquivalent_map (hsmul hF₁) hB φ₂ (hinvφ φ₂) (fun u _ ↦ hr₁ u) fun u _ ↦ hr₂ u
  have h3 : IsHolomorphicallyEquivalent r₂ r₃ :=
    isHolomorphicallyEquivalent_map (hsmul hF₂) hB φ₃ (hinvφ φ₃) (fun u _ ↦ hr₂ u) fun u _ ↦ hr₃ u
  have h4 : IsHolomorphicallyEquivalent r₃ (trigonometricRMatrix T e ϑ r₀) :=
    isHolomorphicallyEquivalent_regrade (hsmul hF₃) hG hB hreg hB_inv (fun u _ ↦ hr₃ u) fun u _ ↦
      tensorOperator_comm_trigonometricRMatrix T ϑ hc hBκ he r₀ hG
        (fun n β hβ k ↦ tripleStep_pow_apply_root hθ he hEF hϑ hB_symm hB_inv hβ k)
        (le_finrank_of_isSourceChain hθ he hEF hϑ hB_symm hB_inv) u
  exact (((h0.trans h1 (hmero hF hr')).trans h2 (hmero hF₁ hr₁)).trans h3 (hmero hF₂ hr₂)).trans
    h4 (hmero hF₃ hr₃)

end LieAlgebra.BelavinDrinfeld

end
