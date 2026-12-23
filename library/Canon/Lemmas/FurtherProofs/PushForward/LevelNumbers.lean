/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lemmas.KTheory.FHT.WallAction
import Canon.Lemmas.FurtherProofs.CompactFactors.RelabelVerlinde
import Canon.Lemmas.FurtherProofs.PushForward.LevelPoint
import Canon.Lemmas.FurtherProofs.PushPull.Normalised
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.RootProduct
import Canon.Lemmas.Verlinde.AlcoveComplex.Translations

/-!
# The numbers of a level of a compact group

A twisting of level `k` of a simple, simply connected compact group has monodromies along the simple
coroots of its maximal torus, the rows of a matrix.  Its determinant relates the product over the
roots at the points of the torus where the Verlinde ring is evaluated to the traces of the
projectors of this ring.

## Main results

* `KTheory.CompactOperatorBundle.HasLoopMonodromy.reindex`: renamed coordinates of a torus.
* `FurtherProofs.PushForward.exists_monodromies_prod_rootForms`
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

/-- The characters of the torus do not depend on the names of the indices. -/
theorem QuantumGroup.CartanDatum.IsRelabelled.torusCharacter_comp {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] {C : CartanDatum I} {C' : CartanDatum J} {e : J ≃ I}
    (h : IsRelabelled C C' e) (k : ℕ) (μ σ : I → ℤ) :
    Verlinde.torusCharacter C' k (μ ∘ e) (σ ∘ e) = Verlinde.torusCharacter C k μ σ := by
  rw [Verlinde.torusCharacter, Verlinde.torusCharacter, h.index_eq, h.dualCoxeterNumber_eq,
    h.highestRoot_eq, h.rootNorm_comp, ← h.scaledWeightForm_comp]
  rfl

namespace KTheory.CompactOperatorBundle

variable {G X H P ι κ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a : (ι → ℝ) → G} {a' : (κ → ℝ) → G} {γ : ℝ → X}

/-- A splitting in renamed coordinates of the torus. -/
def LoopSplitting.reindex (S : LoopSplitting τ a γ) (e : ι ≃ κ) (ha : ∀ y, a' y = a (y ∘ e)) :
    LoopSplitting τ a' γ where
  frame := S.frame
  continuous_frame := S.continuous_frame
  proj_frame := S.proj_frame
  rep s y := S.rep s (y ∘ e)
  continuous_rep v := (S.continuous_rep v).comp
    (f := fun q : ℝ × (κ → ℝ) => (q.1, q.2 ∘ e)) (by fun_prop) fun q hq => ⟨hq.1, trivial⟩
  rep_add s hs y y' := S.rep_add s hs (y ∘ e) (y' ∘ e)
  rep_int s hs m := S.rep_int s hs (m ∘ e)
  smul_frame s hs y := by rw [ha, S.smul_frame s hs]

/-- The monodromy in renamed coordinates of the torus. -/
theorem HasLoopMonodromy.reindex [Fintype ι] [Fintype κ] {ℓ : ι → ℝ}
    (h : τ.HasLoopMonodromy a γ ℓ) (e : ι ≃ κ) (ha : ∀ y, a' y = a (y ∘ e)) :
    τ.HasLoopMonodromy a' γ (ℓ ∘ e.symm) := by
  obtain ⟨h1, ⟨S⟩, hS⟩ := h
  refine ⟨h1, ⟨S.reindex e ha⟩, fun S' w hw y => ?_⟩
  have hy (y : κ → ℝ) : (y ∘ e) ∘ e.symm = y := by simp [Function.comp_assoc]
  have := hS (S'.reindex e.symm fun y => by simp [ha, Function.comp_assoc]) w hw (y ∘ e)
  simp only [LoopSplitting.reindex, hy] at this
  rw [this]
  congr 4
  exact Fintype.sum_equiv e _ _ fun i => by simp

end KTheory.CompactOperatorBundle

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling QuantumGroup LieStrata PushPull

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b₀ : (rootSystem H).Base} [DecidableEq b₀.support]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis b₀.support H} {θ : L →ₛₗ[starRingEnd ℂ] L}

/-- **The numbers of a level**: the monodromies of a twisting of the level are independent, and at
the point of the torus of a weight the roots are not one, the monodromies are, and the product over
the roots is the trace of the projector of the weight times the determinant of the monodromies. -/
theorem exists_monodromies_prod_rootForms (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
    (hA : b.A = b₀.cartanMatrix)
    (hb : ∀ i, b.h i = ((coroot ((i : H.root) : LieModule.Weight ℂ H L) : H) : L)) {N : ℕ}
    {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b₀.support}
    (hC : IsFactorDecomposition H b₀ (fun _ => C) e) {h : ℕ} {K P : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P}
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (h : ℤ) + C.dualCoxeterNumber) :
    ∃ B : Matrix b₀.support b₀.support ℤ, B.det ≠ 0 ∧
      (∀ i, τ.HasLoopMonodromy hF.torusElement
        (fun s => Conjugation.mk (hF.torusElement (Pi.single i s))) fun i' => (B i i' : ℝ)) ∧
      ∀ (w : Point C h) (t : G),
        IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => w.1) t →
        ∃ y, hF.torusElement y = t ∧
          (∀ α ∈ rootForms b, Complex.exp (2 * Real.pi * Complex.I * α y) ≠ 1) ∧
          (∀ i, ∃ k : ℤ, ∑ i', B i i' * y i' = k) ∧
          ∏ α ∈ rootForms b, (1 - Complex.exp (2 * Real.pi * Complex.I * α y)) =
            (Verlinde.projectorTrace C h w.1 * B.det : ℝ) := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple (hC.isFiniteType ())
    (hC.isIndecomposable ())
  let f : b₀.support ≃ Fin N := e.symm.trans (Equiv.uniqueSigma fun _ => Fin N)
  have hf (x : b₀.support) : e ⟨(), f x⟩ = x := e.apply_symm_apply x
  obtain ⟨D, hD⟩ := CartanDatum.exists_isRelabelled C' f
  have hDs := hD.isSimple hs
  have hDA (x y : b₀.support) : b.A x y = D.cartan y x := by
    have h1 := hC.pairing_eq () (f y) (f x)
    rw [hf, hf, ← b₀.algebraMap_cartanMatrixIn_apply ℤ] at h1
    rw [hD.cartan, hm.cartan_eq, hA]
    exact Int.cast_injective (α := ℂ) h1
  obtain ⟨a, ha, -, -, hmon⟩ := hτ.exists_monodromy
  have hae (y : b₀.support → ℝ) : hF.torusElement y = a (y ∘ e) := toMatrix_injective (by
    rw [hF.toMatrix_torusElement, ha, torusPoint, torusDir, cartanVec]
    refine congrArg NormedSpace.exp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, map_sum, map_smul, hb]
    refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
    rw [smul_comm, Function.comp_apply, Complex.coe_smul]
    rfl)
  have hBex (x : b₀.support) : ∃ B : b₀.support → ℤ, τ.HasLoopMonodromy hF.torusElement
      (fun s => Conjugation.mk (hF.torusElement (Pi.single x s))) (fun i => (B i : ℝ)) ∧
      ∀ x', (B x' : ℝ) = ((h : ℝ) + D.dualCoxeterNumber) *
        (D.rootNorm D.highestRoot / (2 * D.d x')) * D.cartan x x' := by
    obtain ⟨ℓ, hℓ, -, hmon⟩ := hmon () (f x)
    have h1 := hmon.reindex e hae
    obtain ⟨B, hB⟩ := h1.exists_intCast
    refine ⟨B, ?_, fun x' => ?_⟩
    · rw [← hB]
      convert h1 using 4 with s
      rw [hae]
      refine congrArg a (funext fun z => ?_)
      have hz : e z = x ↔ z = ⟨(), f x⟩ := by rw [← e.injective.eq_iff (a := z), hf]
      simp only [Function.comp_apply, Pi.single_apply, hz]
      split_ifs <;> rfl
    · refine ((congrFun hB x').symm.trans (hℓ (f x'))).trans ?_
      have h3 := hm.cartan_mul_rootNorm_div (f x) (f x')
      rw [hD.dualCoxeterNumber_eq, hD.highestRoot_eq, hD.rootNorm_comp, hD.cartan, hD.d_eq,
        hm.dualCoxeterNumber_eq]
      push_cast
      linear_combination -((h : ℝ) + C.dualCoxeterNumber) * h3
  choose B hB hBD using hBex
  have hdet : ((Matrix.of B).det : ℝ) =
      ((h : ℝ) + (D.dualCoxeterNumber : ℝ)) ^ Fintype.card b₀.support * (D.cartan.det : ℝ) *
        ∏ i, (D.rootNorm D.highestRoot : ℝ) / (2 * (D.d i : ℝ)) := by
    have h1 : (Int.castRingHom ℝ).mapMatrix (Matrix.of B) = Matrix.of fun x x' =>
        ((h : ℝ) + D.dualCoxeterNumber) * (D.rootNorm D.highestRoot / (2 * D.d x')) *
          (Int.castRingHom ℝ).mapMatrix D.cartan x x' := Matrix.ext fun x x' => hBD x x'
    refine ((Int.castRingHom ℝ).map_det _).trans ?_
    rw [h1, Matrix.det_mul_row, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← (Int.castRingHom ℝ).map_det]
    exact mul_right_comm _ _ _
  refine ⟨Matrix.of B, ?_, hB, fun w t ht => ?_⟩
  · rw [← Int.cast_ne_zero (α := ℝ), hdet]
    exact Verlinde.latticeIndex_ne_zero hDs h
  have hw : w.1 ∘ f ∈ Verlinde.levelWeights D h := by
    rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq, hD.comp_mem_levelWeights,
      ← Verlinde.LevelWeights.coe_eq, Finset.mem_coe, hm.levelWeights_eq]
    exact w.2
  obtain ⟨y, hy, hyw⟩ := ht
  have hchar (μ : b₀.support → ℤ) : Complex.exp (2 * Real.pi * Complex.I *
      (∑ x, (y ∘ e.symm) x * (μ x : ℝ) : ℝ)) = Verlinde.torusCharacter D h μ (w.1 ∘ f) := by
    have h1 := hyw fun _ => μ ∘ f.symm
    rw [Fintype.prod_unique, ← hm.torusCharacter_eq, ← hD.torusCharacter_comp,
      weightExp, Circle.coe_exp, weightForm_apply] at h1
    have hμ : (μ ∘ f.symm) ∘ f = μ := by simp [Function.comp_assoc]
    rw [hμ] at h1
    rw [← h1]
    refine congrArg Complex.exp ?_
    have h2 : ∑ x, (y ∘ e.symm) x * (μ x : ℝ) = ∑ p, y p * (((μ ∘ f.symm) p.2 : ℤ) : ℝ) :=
      Fintype.sum_equiv e.symm _ _ fun x =>
        congrArg (fun z => y (e.symm x) * (μ z : ℝ)) (f.symm_apply_apply x).symm
    rw [h2]
    push_cast
    ring
  refine ⟨y ∘ e.symm, ?_, ?_, ?_, ?_⟩
  · refine toMatrix_injective ?_
    rw [hae, ha, hy]
    simp
  · intro α hα
    obtain ⟨β, hβ, rfl⟩ := (hF.mem_rootForms_iff hDA).1 hα
    rw [rootForm_apply_toWeight hDA, hchar]
    exact Verlinde.torusCharacter_toWeight_ne_one hDs h hw hβ
  · intro x
    have h1 := Verlinde.AlcoveComplex.character_eq_one_of_smul_eq hDs
      (ℓ := h + D.dualCoxeterNumber) (Nat.add_pos_right h (Nat.succ_pos _)).ne' x (u := B x)
        (fun x' => ?_) (w.1 ∘ f + D.rho)
    · rw [← Verlinde.AlcoveComplex.torusCharacter_eq_character, ← hchar, Complex.exp_eq_one_iff]
        at h1
      obtain ⟨k, hk⟩ := h1
      have h2 : ((∑ x', (y ∘ e.symm) x' * (B x x' : ℝ) : ℝ) : ℂ) = (k : ℝ) :=
        mul_left_cancel₀ Complex.two_pi_I_ne_zero (hk.trans (by push_cast; ring))
      exact ⟨k, (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (Complex.ofReal_inj.1 h2)⟩
    · have h2 := hBD x x'
      have hd : (D.d x' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos x').ne'
      refine Int.cast_injective (α := ℝ) ?_
      push_cast
      rw [h2]
      field_simp
  · classical
    have hroots : rootForms b = hDs.1.finite_roots.toFinset.image (rootForm b) := by
      ext α
      rw [hF.mem_rootForms_iff hDA]
      simp
    rw [hroots, Finset.prod_image rootForm_injective.injOn, hdet, ← hm.projectorTrace_eq,
      ← hD.projectorTrace_comp, ← Verlinde.prod_one_sub_torusCharacter hDs]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [rootForm_apply_toWeight hDA, hchar]

end FurtherProofs.PushForward
