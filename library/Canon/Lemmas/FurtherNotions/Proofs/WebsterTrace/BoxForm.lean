import Canon.Lemmas.FurtherTheory.Webster.CupCoevaluation
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxPairing

/-!
# The module of a box is its own reflected dual

Let `w` be a reduced word of the longest element in finite type and `λ` a dominant weight. The
diagrams between the idempotent of the box and its reflection form a line, and this gives a
contravariant form on the module `L_λ` of the box. It pairs the degrees `n` and `-n` and is not
degenerate, so `L_λ` is isomorphic to its reflected dual.

## Main results

* `FurtherNotions.WebsterTrace.exists_boxForm`: the form.
-/

noncomputable section

universe u v

namespace FurtherNotions.WebsterTrace

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  (lam : I → ℕ)

/-- The module of the box as a vector space. -/
abbrev BoxSpace : Type _ := RestrictScalars k (Block C Q w lam (dualWeight C w lam))
  (pairModule C Q D w lam (dualWeight C w lam))

/-- The class in the module of the box of an element of the block. -/
def boxClassMap : Block C Q w lam (dualWeight C w lam) →ₗ[k] BoxSpace C Q D w lam :=
  let π := Submodule.mkQ (Submodule.span (Block C Q w lam (dualWeight C w lam))
    (killed C Q D w lam (dualWeight C w lam) : Set (Block C Q w lam (dualWeight C w lam))))
  { toFun x := (RestrictScalars.addEquiv k (Block C Q w lam (dualWeight C w lam))
      (pairModule C Q D w lam (dualWeight C w lam))).symm (π x)
    map_add' _ _ := rfl
    map_smul' r x := by
      show π (r • x) = algebraMap k (Block C Q w lam (dualWeight C w lam)) r • π x
      rw [Algebra.smul_def]
      exact π.map_smul (algebraMap k (Block C Q w lam (dualWeight C w lam)) r) x }

omit [Fintype I] [DecidableEq I] in
/-- Every element of the module of the box is such a class. -/
theorem boxClassMap_surjective : Function.Surjective (boxClassMap C Q D w lam) := fun z =>
  Submodule.mkQ_surjective _ z

omit [Fintype I] [DecidableEq I] in
/-- The class of an element is zero when the element is killed. -/
theorem boxClassMap_eq_zero_iff (x : Block C Q w lam (dualWeight C w lam)) :
    boxClassMap C Q D w lam x = 0 ↔ x ∈ killedSpan C Q D w lam :=
  Submodule.Quotient.mk_eq_zero (Submodule.span (Block C Q w lam (dualWeight C w lam))
    (killed C Q D w lam (dualWeight C w lam) : Set (Block C Q w lam (dualWeight C w lam))))

/-- A nonzero element of an algebra over a field is not in the kernel of every linear form. -/
theorem exists_linear_ne_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] {a : A} (ha : a ≠ 0) :
    ∃ ℓ : A →ₗ[k] k, ℓ a ≠ 0 :=
  Module.Projective.exists_dual_ne_zero k ha

/-- A linear map from an algebra over a field onto a space has a linear section. -/
theorem exists_linear_section {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module A M] {π : A →ₗ[k] RestrictScalars k A M} (hπ : Function.Surjective π) :
    ∃ r : RestrictScalars k A M →ₗ[k] A, ∀ x, π (r x) = x := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  let π' : A →ₗ[k] M := { toFun := π, map_add' := π.map_add, map_smul' := π.map_smul }
  obtain ⟨r, hr⟩ := π'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  exact ⟨{ toFun := r, map_add' := r.map_add, map_smul' := r.map_smul }, LinearMap.congr_fun hr⟩

/-- A bilinear form on a finite-dimensional space is perfect if it has no kernel on the left. -/
theorem bijective_of_injective {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module A M] [hf : Module.Finite k (RestrictScalars k A M)]
    {δ : RestrictScalars k A M →ₗ[k] RestrictScalars k A M →ₗ[k] k} (h : Function.Injective δ) :
    Function.Bijective δ := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  have : Module.Finite k M := hf
  let δ' : M →ₗ[k] Module.Dual k M :=
    { toFun := δ, map_add' := δ.map_add, map_smul' := δ.map_smul }
  have h' : Function.Surjective δ' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 h
  exact ⟨h, h'⟩

/-- **The contravariant form on the module of the box.** It is not degenerate, and it pairs
opposite degrees. -/
theorem exists_boxForm (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    ∃ δ : pairModule C Q D w lam (dualWeight C w lam) →+ (BoxSpace C Q D w lam →ₗ[k] k),
      (∀ (b : Block C Q w lam (dualWeight C w lam)) y
        (x : pairModule C Q D w lam (dualWeight C w lam)), δ (b • y) x =
          δ y (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] b • x :
            pairModule C Q D w lam (dualWeight C w lam))) ∧
      Function.Bijective δ ∧
      ∀ i j, i + j ≠ 0 → ∀ y ∈ (pairModule C Q D w lam (dualWeight C w lam)).deg i,
        ∀ x ∈ (pairModule C Q D w lam (dualWeight C w lam)).deg j, δ y x = 0 := by
  obtain ⟨p, hp0, hpd, hline⟩ := exists_boxPairing C Q D w lam hC hw
  set u := flipBoxElt C Q w lam * p * boxElt C Q w lam with hu
  obtain ⟨ℓ, hℓ⟩ := exists_linear_ne_zero (k := k) hp0
  have hz (z : Block C Q w lam (dualWeight C w lam)) :
      ℓ (flipBoxElt C Q w lam * z * boxElt C Q w lam) = 0 ↔
        flipBoxElt C Q w lam * z * boxElt C Q w lam = 0 := by
    obtain ⟨c, hc⟩ := hline z
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    rw [hc, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hℓ] at h
    rw [hc, h, zero_smul]
  let β : Block C Q w lam (dualWeight C w lam) →ₗ[k]
      Block C Q w lam (dualWeight C w lam) →ₗ[k] k :=
    LinearMap.mk₂ k (fun y x => ℓ (flipBoxElt C Q w lam *
      (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] y * x) * boxElt C Q w lam))
      (fun y y' x => by simp only [map_add, add_mul, mul_add])
      (fun c y x => by simp only [map_smul, smul_mul_assoc, mul_smul_comm])
      (fun y x x' => by simp only [map_add, add_mul, mul_add])
      (fun c y x => by simp only [map_smul, smul_mul_assoc, mul_smul_comm])
  have hβ (y x : Block C Q w lam (dualWeight C w lam)) : β y x = 0 ↔ flipBoxElt C Q w lam *
      (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] y * x) * boxElt C Q w lam = 0 := hz _
  -- killed elements pair to zero on both sides
  have hright (y : Block C Q w lam (dualWeight C w lam)) {x : Block C Q w lam (dualWeight C w lam)}
      (hx : x ∈ killedSpan C Q D w lam) : β y x = 0 := (hβ y x).2 <| by
    rw [← mul_assoc]
    exact flip_boxElt_mul_eq_zero C Q D w lam hC hw hx _
  have hsymm (y x : Block C Q w lam (dualWeight C w lam)) (h : β y x = 0) : β x y = 0 := by
    rw [hβ] at h ⊢
    have h' := congrArg (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam]) h
    rwa [flip_mul_mul, map_zero, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
      TensorProductAlgebra.flip_flip] at h'
  have hleft {y : Block C Q w lam (dualWeight C w lam)} (hy : y ∈ killedSpan C Q D w lam)
      (x : Block C Q w lam (dualWeight C w lam)) : β y x = 0 := hsymm _ _ (hright x hy)
  obtain ⟨r, hr⟩ := exists_linear_section (boxClassMap_surjective C Q D w lam)
  let δ : BoxSpace C Q D w lam →ₗ[k] BoxSpace C Q D w lam →ₗ[k] k := β.compl₁₂ r r
  have hrπ (x : Block C Q w lam (dualWeight C w lam)) :
      r (boxClassMap C Q D w lam x) - x ∈ killedSpan C Q D w lam := by
    rw [← boxClassMap_eq_zero_iff, map_sub, hr, sub_self]
  have hδ (y x : Block C Q w lam (dualWeight C w lam)) :
      δ (boxClassMap C Q D w lam y) (boxClassMap C Q D w lam x) = β y x := by
    have h1 := hleft (hrπ y) (r (boxClassMap C Q D w lam x))
    have h2 := hright y (hrπ x)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [map_sub, sub_eq_zero] at h2
    exact h1.trans h2
  refine ⟨δ.toAddMonoidHom, fun b y x => ?_, bijective_of_injective
    ((injective_iff_map_eq_zero δ).2 fun y hy => ?_), fun i j hij y hy x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := boxClassMap_surjective C Q D w lam y
    obtain ⟨x, rfl⟩ := boxClassMap_surjective C Q D w lam x
    refine (hδ (b * y) x).trans (Eq.trans ?_ (hδ y _).symm)
    show ℓ _ = ℓ _
    rw [TensorProductAlgebra.flip_mul, mul_assoc (TensorProductAlgebra.flip Q _ y)]
    rfl
  · obtain ⟨y, rfl⟩ := boxClassMap_surjective C Q D w lam y
    refine (boxClassMap_eq_zero_iff C Q D w lam y).2
      ((mem_killedSpan_iff C Q D w lam hC hw y).2 fun q => ?_)
    rw [mul_assoc (_ * q)]
    refine (boxElt_mem_sandwiches C Q w lam).1 _ (fun q' => ?_) q
    have h := (hβ _ y).1 (hsymm y (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] q')
      ((hδ y _).symm.trans (LinearMap.congr_fun hy _)))
    rwa [TensorProductAlgebra.flip_flip, ← mul_assoc, mul_assoc] at h
  · obtain ⟨(y : Block C Q w lam (dualWeight C w lam)), hy, rfl⟩ := hy
    obtain ⟨(x : Block C Q w lam (dualWeight C w lam)), hx, rfl⟩ := hx
    refine (hδ y x).trans ((hβ y x).2 ?_)
    by_contra hne
    obtain ⟨c, hc⟩ := hline (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] y * x)
    let G := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![lam, dualWeight C w lam] (content C w lam)
    have he : boxElt C Q w lam ∈ G 0 := boxIdem_mem_grading C Q D w lam (dualWeight C w lam)
    have h : 0 + (i - -(D * boxShift C w lam : ℤ) + (j - -(D * boxShift C w lam : ℤ))) + 0 =
        2 * ((D : ℤ) * boxShift C w lam) := DirectSum.degree_eq_of_mem_mem G
      (SetLike.mul_mem_graded (SetLike.mul_mem_graded
        (TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D) (form_comm C D) he)
        (SetLike.mul_mem_graded (TensorProductAlgebra.flip_mem_grading Q _ (form C D)
          (symmetrizer C D) (form_comm C D) hy) hx)) he) (hc ▸ Submodule.smul_mem _ c hpd) hne
    omega

end FurtherNotions.WebsterTrace
