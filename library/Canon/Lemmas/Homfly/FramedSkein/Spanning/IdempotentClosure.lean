/-
The closed idempotents span the positive part of the skein of the solid torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.PositivePart
import Canon.Lemmas.Homfly.SchurClosure

/-!
# The elements `Q_μ` and the Schur functions

The matrix units of a Hecke algebra span it, and a trace sees of them only the elements of Aiston
and Morton of their shapes.  So the closures `Q_μ` exist, are unique, span `C⁺`, and are the
images of the Schur functions under a multiplicative map from the symmetric functions.

## Main results

* `Homfly.apply_mem_of_aistonMorton`: a trace takes its values in the span of those at the
  elements of Aiston and Morton.
* `Homfly.FramedAnnulus.exists_isIdempotentClosure`: the elements `Q_μ` exist.
* `Homfly.FramedAnnulus.exists_algHom_schur`: Schur functions go to them, onto `C⁺`.
-/

noncomputable section

open Braid HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace Homfly

variable {K : Type*} [Field K] [CharZero K] {x : Kˣ} (s : Kˣ) {z : K}

/-- **A trace on a skein algebra of braids takes its values in the span of those at the elements
of Aiston and Morton.** -/
theorem apply_mem_of_aistonMorton (hs : Transcendental ℤ (s : K))
    (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ}
    (f : SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n →ₗ[K] M) (hf : ∀ u w, f (u * w) = f (w * u))
    (W : Submodule K M) (hW : ∀ (μ : YoungDiagram) (h : μ.cells.card = n),
      f (braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h)) ∈ W)
    (u : SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n) : f u ∈ W := by
  classical
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  let σ : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₗ[K] M :=
    f.comp ((heckeToSkein x s hz n).toLinearMap.comp (rev _ _))
  have hσ : ∀ a b, σ (a * b) = σ (b * a) := fun a b => by
    simp only [σ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, rev_mul, map_mul]
    exact hf _ _
  have hdiag : ∀ U : Std n, σ (matUnit ht U U) ∈ W := by
    intro U
    have hU : U.shape.cells.card = n := U.card_shape
    obtain ⟨P, α, E, hP, hα, -, -, he, htrace⟩ := exists_quasiIdempotent x s hz hs ht U.shape hU
    have e1 := matUnit_mul_matUnit ht (U := U) (V := P) (V' := P) (W := U) hP.symm hP
    have e2 := matUnit_mul_matUnit ht (U := P) (V := U) (V' := U) (W := P) hP hP.symm
    rw [if_pos rfl] at e1 e2
    rw [← e1, hσ, e2, ← inv_smul_smul₀ hα (σ (matUnit ht P P)), ← htrace σ hσ]
    refine W.smul_mem _ ?_
    have h := hW U.shape hU
    rwa [← he] at h
  have hoff : ∀ U V : Std n, U ≠ V → σ (matUnit ht U V) = 0 := by
    intro U V hne
    by_cases hUV : U.shape = V.shape
    · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl hUV
      have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) hUV rfl
      rw [if_pos rfl] at e1
      rw [if_neg hne.symm] at e2
      rw [← e1, hσ, e2, map_zero]
    · rw [matUnit_of_shape_ne ht hUV, map_zero]
  have hu : f u = σ (rev _ _ ((heckeToSkein x s hz n).symm u)) := by
    simp [σ, rev_rev]
  rw [hu, eq_sum_matUnit ht (rev _ _ ((heckeToSkein x s hz n).symm u)), map_sum]
  refine Submodule.sum_mem _ fun U _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun V _ => ?_
  rw [map_smul]
  rcases eq_or_ne U V with rfl | hne
  · exact W.smul_mem _ (hdiag U)
  · rw [hoff U V hne, smul_zero]
    exact zero_mem W

namespace FramedAnnulus

variable (v : Kˣ)

omit [CharZero K] in
/-- The class of a combination of braids is the image in the quotient by the skein relation. -/
theorem mkAlgHom_eq_braidSkeinClass {t z : K} {n : ℕ} (y : MonoidAlgebra K (BraidGroup n)) :
    (RingQuot.mkAlgHom K (skeinRel K t z n) y : SkeinAlgebra K t z n) =
      braidSkeinClass t z n y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add y y' hy hy' =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hy').trans (map_add _ _ _).symm)
  | single g c =>
    refine Eq.trans ?_ (braidSkeinClass_single _ _ g c).symm
    rw [← mul_one c, ← MonoidAlgebra.smul_single', mul_one]
    exact map_smul _ _ _

omit [CharZero K] in
/-- The element of Aiston and Morton as a class of a combination of braids. -/
theorem aistonMortonElement_eq (μ : YoungDiagram) :
    aistonMortonElement (1 : Kˣ) s μ = braidSkeinClass ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹)
      μ.cells.card (aistonMortonSum (1 : Kˣ) s μ) :=
  mkAlgHom_eq_braidSkeinClass _

omit [CharZero K] in
/-- Every element of a skein algebra of braids is a combination of words. -/
theorem exists_word_sum {n : ℕ} (u : SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n) :
    ∃ f : List (Fin (n - 1) × Bool) →₀ K, u = f.sum fun w c => c •
      SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w)) := by
  let L : (List (Fin (n - 1) × Bool) →₀ K) →ₗ[K]
      SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n :=
    Finsupp.linearCombination K fun w =>
      SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))
  suffices h : u ∈ LinearMap.range L by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, hf.symm⟩
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K _ u
  rw [show _ = braidSkeinClass _ _ n y from mkAlgHom_eq_braidSkeinClass y]
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
  | single β c =>
    obtain ⟨w, rfl⟩ := exists_braidWord β
    rw [braidSkeinClass_single]
    exact ⟨Finsupp.single w c, Finsupp.linearCombination_single K c w⟩

/-- The diagram with one row of `j + 1` cells exists. -/
theorem exists_rowDiagram (j : ℕ) :
    ∃ ν : YoungDiagram, ∀ i, ν.rowLen i = if i = 0 then j + 1 else 0 :=
  ⟨YoungDiagram.ofRowLens [j + 1] (List.pairwise_singleton _ _).sortedGE, fun i => by
    rcases i with _ | i
    · exact YoungDiagram.rowLen_ofRowLens (w := [j + 1]) ⟨0, Nat.one_pos⟩
    · refine Nat.eq_zero_of_le_zero (le_of_not_gt fun h => ?_)
      simpa using (YoungDiagram.mem_ofRowLens.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)).1⟩

omit [CharZero K] in
/-- The condition on `Q_μ` read with a family of traces. -/
theorem smul_eq_of_isIdempotentClosure
    (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
    (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)), τ n (SkeinAlgebra.ofBraid _ _
      (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w) {μ : YoungDiagram}
    {Q : AnnulusAlgebra v s} (h : IsIdempotentClosure v s μ Q) : ∃ α : K, α ≠ 0 ∧
      aistonMortonElement (1 : Kˣ) s μ * aistonMortonElement (1 : Kˣ) s μ =
        α • aistonMortonElement (1 : Kˣ) s μ ∧
      Q = α⁻¹ • τ _ (aistonMortonElement (1 : Kˣ) s μ) := by
  obtain ⟨α, f, hα, hee, hf, hQ⟩ := h
  refine ⟨α, hα, hee, ?_⟩
  rw [hf, map_finsuppSum, eq_inv_smul_iff₀ hα, hQ]
  exact Finsupp.sum_congr fun w _ => by rw [map_smul, hτ]

/-- **The elements `Q_μ` exist.** -/
theorem exists_isIdempotentClosure (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram) :
    ∃ Q, IsIdempotentClosure v s μ Q := by
  obtain ⟨-, α, hα, hee⟩ := exists_smul_mul_self (1 : Kˣ) s rfl hs μ
  rw [← aistonMortonElement_eq] at hee
  obtain ⟨f, hf⟩ := exists_word_sum s (aistonMortonElement (1 : Kˣ) s μ)
  exact ⟨α⁻¹ • f.sum fun w c => c • closure _ _ _ w, α, f, hα, hee, hf,
    smul_inv_smul₀ hα _⟩

/-- **Schur functions go to the elements `Q_μ`, and the symmetric functions go onto `C⁺`**, the
function `h_(j+1)` to a polynomial of degree `j + 1` in the curves `A_(i+1)`. -/
theorem exists_algHom_schur (hs : Transcendental ℤ (s : K)) :
    ∃ F : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s, F.range = positiveSubalgebra v s ∧
      (∀ (μ : YoungDiagram) (Q : AnnulusAlgebra v s), IsIdempotentClosure v s μ Q →
        F (SymmetricFunction.schur K μ) = Q) ∧
      ∀ j, ∃ q : MvPolynomial ℕ K, MvPolynomial.IsWeightedHomogeneous cycleWeight q (j + 1) ∧
        ∀ G : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s,
          (∀ i, G (MvPolynomial.X i) = closure _ _ _ (crossingWord (i + 1) i)) →
          F (MvPolynomial.X j) = G q := by
  obtain ⟨τ, hτ, htr, hblock⟩ :=
    exists_closureTrace (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
  let μC : AnnulusAlgebra v s →ₗ[K] AnnulusAlgebra v s →ₗ[K] AnnulusAlgebra v s :=
    FramedSkeinAlgebra.mul Skein.annulusOrientation _ _ _
  have hassoc : ∀ p q r, μC (μC p q) r = μC p (μC q r) := mul_assoc
  have hcomm : ∀ p q, μC p q = μC q p := FramedSkeinAlgebra.mul_comm_annulus _ _ _
  have hone : ∀ p, μC 1 p = p := one_mul
  have hτ0 : τ 0 1 = 1 := by
    have h := hτ 0 []
    rwa [← FreeGroup.one_eq_mk, map_one, map_one, closure_zero] at h
  obtain ⟨f, hmul, hf1, hX⟩ := exists_map_complete s hassoc hcomm hone τ hs rfl
  let F : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s := AlgHom.ofLinearMap f hf1 hmul
  have hval : ∀ (μ : YoungDiagram) (Q : AnnulusAlgebra v s), IsIdempotentClosure v s μ Q →
      F (SymmetricFunction.schur K μ) = Q := by
    intro μ Q hQ
    obtain ⟨α, -, hee, rfl⟩ := smul_eq_of_isIdempotentClosure s v τ hτ hQ
    rw [aistonMortonElement_eq] at hee ⊢
    exact apply_jacobiTrudi_eq s hassoc hcomm hone τ hτ0 htr
      (a := fun j => closure _ _ _ (crossingWord (j + 1) j)) hblock hs rfl hmul hf1 hX μ hee _
      le_rfl
  have hQmem : ∀ (μ : YoungDiagram) (Q : AnnulusAlgebra v s), IsIdempotentClosure v s μ Q →
      Q ∈ F.range := fun μ Q hQ => ⟨_, hval μ Q hQ⟩
  have hle : ∀ n u, τ n u ∈ Subalgebra.toSubmodule F.range := by
    intro n u
    refine apply_mem_of_aistonMorton s hs rfl (τ n)
      (Homfly.apply_mul_comm τ htr n) _ (fun μ h => ?_) u
    subst h
    obtain ⟨Q, hQ⟩ := exists_isIdempotentClosure s v hs μ
    obtain ⟨α, hα, -, rfl⟩ := smul_eq_of_isIdempotentClosure s v τ hτ hQ
    rw [aistonMortonAt_self, ← aistonMortonElement_eq]
    simpa [smul_smul, hα] using Subalgebra.smul_mem _ (hQmem μ _ hQ) α
  refine ⟨F, le_antisymm ?_ ?_, hval, fun j => ?_⟩
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C r => exact (F.commutes r).symm ▸ Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      obtain ⟨ν, hν⟩ := exists_rowDiagram j
      obtain ⟨-, α, -, hee⟩ := exists_smul_mul_self (1 : Kˣ) s rfl hs ν
      show f (MvPolynomial.X j) ∈ _
      rw [hX j ν α hν hee]
      refine Subalgebra.smul_mem _ ?_ _
      rw [← aistonMortonElement_eq]
      obtain ⟨g, hg⟩ := exists_word_sum s (aistonMortonElement (1 : Kˣ) s ν)
      rw [hg, map_finsuppSum]
      refine Subalgebra.sum_mem _ fun w _ => ?_
      simp only [map_smul, hτ]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, w, rfl⟩)) _
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨n, w, rfl⟩
    rw [← hτ n w]
    exact hle n _
  · obtain ⟨ν, hν⟩ := exists_rowDiagram j
    have hcard : ν.cells.card = j + 1 := by
      have h := YoungDiagram.sum_rowLen (μ := ν) (n := 1)
        (YoungDiagram.colLen_le_of_rowLen_eq_zero fun i hi => by rw [hν, if_neg (by omega)])
      simpa [hν] using h.symm
    obtain ⟨-, α, -, hee⟩ := exists_smul_mul_self (1 : Kˣ) s rfl hs ν
    let _ : CommRing (AnnulusAlgebra v s) :=
      { (inferInstance : Ring (AnnulusAlgebra v s)) with
        mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
    let A : ℕ → AnnulusAlgebra v s := fun i => closure _ _ _ (crossingWord (i + 1) i)
    obtain ⟨q, hq, hqe⟩ := (map_weightedHomogeneousSubmodule_eq_range (μ := μC)
      (f := (MvPolynomial.aeval A).toLinearMap) τ hτ0 htr hblock
      (map_mul (MvPolynomial.aeval A)) (map_one (MvPolynomial.aeval A))
      (fun i => MvPolynomial.aeval_X A i) ν.cells.card).ge
      ⟨α⁻¹ • braidSkeinClass _ _ _ (aistonMortonSum (1 : Kˣ) s ν), rfl⟩
    refine ⟨q, hcard ▸ hq, fun G hG => ?_⟩
    show f (MvPolynomial.X j) = _
    rw [hX j ν α hν hee, ← map_smul, ← hqe]
    exact congrArg (· q) (MvPolynomial.algHom_ext fun i => (MvPolynomial.aeval_X A i).trans
      (hG i).symm : MvPolynomial.aeval A = G)

end FramedAnnulus

end Homfly
