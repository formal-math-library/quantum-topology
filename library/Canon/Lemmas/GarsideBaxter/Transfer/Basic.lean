/-
The modes of the quasi R-matrix as operators on a tensor product of modules.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Transfer.NodeDegree
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The modes of the quasi R-matrix on `V ⊗ W`

For a module `V` over the Borel algebra and a type 1 module `W` the element `Θ_β` acts on
`V ⊗ W`; the mode `θ_m` is the sum of these operators over the `β` with `m` letters `0`, a finite
sum because `W` has finitely many weights.  The relations of an R-matrix family become relations
of the modes with the generators: for `i ∈ I`
`θ_m (1 ⊗ e_i) + θ_m (e_i ⊗ k_i⁻¹) = (1 ⊗ e_i) θ_m + (e_i ⊗ k_i) θ_m`,
and for the node `0` the second term on each side has `θ_{m-1}`.

## Main declarations

* `GarsideBaxter.Transfer.pairEnd`, `GarsideBaxter.Transfer.thetaMode`.
* `GarsideBaxter.Transfer.finite_pairEnd_ne_zero`.
* `GarsideBaxter.Transfer.thetaMode_relation_some`, `thetaMode_relation_none`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] (W : TypeOneModule C q)

/-- The action of `U_q(𝔟) ⊗ U` on `V ⊗ W`. -/
noncomputable def pairEnd :
    borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd)

/-- The mode `θ_m` of a family `Θ` on `V ⊗ W`: the sum of the `Θ_β` with `m` letters `0`. -/
noncomputable def thetaMode (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (m : ℕ) :
    End ℂ (V ⊗[ℂ] W) :=
  ∑ᶠ β ∈ {β : Option I → ℕ | β none = m}, pairEnd V W (Θ β)

variable {V W}

/-- The value of `pairEnd` on pure tensors. -/
@[simp]
theorem pairEnd_tmul (b : borel C q) (x : QuantumLoop C q) (v : V) (w : W) :
    pairEnd V W (b ⊗ₜ x) (v ⊗ₜ w) = (b • v) ⊗ₜ W.loopEnd x w := by
  simp [pairEnd, Module.endTensorEndAlgHom_apply]

omit [DecidableEq I] in
/-- An element of weight `μ` moves the weight spaces of a type 1 module by `μ`. -/
theorem loopEnd_mem_weightSpace {μ : I → ℤ} {a : QuantumLoop C q}
    (ha : a ∈ adWeight C (qPow C q) (loopK C q) μ) {y : I → ℤ} {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W y) :
    W.loopEnd a w ∈ QuantumAffine.weightSpace C q W (y + C.toWeight μ) := by
  intro i
  have hk : ∀ u : W, QuantumAffine.k C q 1 i • u = W.loopEnd (loopK C q i : QuantumLoop C q) u :=
    fun u => (Baxter.loopEnd_toLoop_apply W _ u).symm
  rw [hk, ← Module.End.mul_apply, ← map_mul, mem_adWeight.1 ha i, map_smul, LinearMap.smul_apply,
    map_mul, Module.End.mul_apply, ← hk, hw i, map_smul, smul_smul, Pi.add_apply, zpow_add,
    Units.val_mul, mul_comm]

variable (C) in
/-- A degree is determined by its root and its number of letters `0`. -/
theorem degreeRoot_injOn (m : ℕ) :
    Set.InjOn (degreeRoot C) {β : Option I → ℕ | β none = m} := by
  intro β hβ β' hβ' h
  funext o
  cases o with
  | none => exact hβ.trans hβ'.symm
  | some i =>
    have h' := congrFun h i
    simp only [Set.mem_ofPred_eq] at hβ hβ'
    simp only [degreeRoot, Loop.affineRoot, Fintype.sum_option, Finset.sum_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hβ, hβ', add_right_inj, Nat.cast_inj] at h'
    exact h'

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- A component of an R-matrix family that acts nontrivially has the difference of two weights of
`W` as its weight. -/
theorem exists_weight_of_pairEnd_ne_zero (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {β : Option I → ℕ}
    (h : pairEnd V W (Θ β) ≠ 0) :
    ∃ y : I → ℤ, QuantumAffine.weightSpace C q W y ≠ ⊥ ∧
      QuantumAffine.weightSpace C q W (y - C.toWeight (degreeRoot C β)) ≠ ⊥ := by
  by_contra hne
  push Not at hne
  refine h ?_
  refine (Submodule.span_le (p := LinearMap.ker (pairEnd V W).toLinearMap)).2 ?_
    (rMatrix_mem_span hΘ β)
  rintro _ ⟨l, l', -, hl', rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  refine TensorProduct.ext' fun v w => ?_
  rw [pairEnd_tmul, LinearMap.zero_apply]
  suffices W.loopEnd (l'.map (nodeF C q f₀)).prod = 0 by simp [this]
  have hW : (l'.map (nodeF C q f₀)).prod ∈ adWeight C (qPow C q) (loopK C q) (-degreeRoot C β) :=
    mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ) (Submodule.subset_span ⟨l', hl', rfl⟩)
  refine LinearMap.ext fun u => ?_
  have hu : u ∈ ⨆ y, QuantumAffine.weightSpace C q W y := W.typeOne.2.symm ▸ Submodule.mem_top
  refine LinearMap.mem_ker.1 ((iSup_le fun y u hu => ?_ :
    (⨆ y, QuantumAffine.weightSpace C q W y) ≤ LinearMap.ker _) hu)
  have hmem := loopEnd_mem_weightSpace hW hu
  rw [C.toWeight_neg, ← sub_eq_add_neg] at hmem
  rw [LinearMap.mem_ker]
  by_cases hy : QuantumAffine.weightSpace C q W y = ⊥
  · rw [hy, Submodule.mem_bot] at hu
    rw [hu, map_zero]
  · rwa [hne y hy, Submodule.mem_bot] at hmem

/-- Only finitely many components with `m` letters `0` act nontrivially. -/
theorem finite_pairEnd_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (m : ℕ) :
    ({β : Option I → ℕ | β none = m} ∩ Function.support fun β => pairEnd V W (Θ β)).Finite := by
  have hS : {y : I → ℤ | QuantumAffine.weightSpace C q W y ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep
      (QuantumAffine.iSupIndep_weightSpace fun i h => hq (IsOfFinOrder.of_pow h (C.d_pos i).ne'))
  refine Set.Finite.of_finite_image (f := fun β => C.toWeight (degreeRoot C β))
    ((hS.prod hS).image (fun p => p.1 - p.2) |>.subset ?_)
    ((hC.toWeight_injective.comp_injOn (degreeRoot_injOn C m)).mono Set.inter_subset_left)
  rintro _ ⟨β, ⟨-, hβ⟩, rfl⟩
  obtain ⟨y, hy, hy'⟩ := exists_weight_of_pairEnd_ne_zero hΘ hβ
  exact ⟨(y, y - C.toWeight (degreeRoot C β)), ⟨hy, hy'⟩, sub_sub_cancel y _⟩

omit [Fintype I] in
/-- The components shifted by the node `o` sum to the mode of the shifted number of letters `0`. -/
theorem finsum_mem_shift {M : Type*} [AddCommMonoid M] (f : (Option I → ℕ) → M) (o : Option I)
    {m m' : ℕ} (hm : ∀ γ : Option I → ℕ,
      (γ + Pi.single o 1 : Option I → ℕ) none = m ↔ γ none = m') :
    ∑ᶠ β ∈ {β : Option I → ℕ | β none = m},
        (if β o = 0 then 0 else f (β - Pi.single o 1)) =
      ∑ᶠ γ ∈ {γ : Option I → ℕ | γ none = m'}, f γ := by
  set δ : Option I → ℕ := Pi.single o 1 with hδ
  set g : (Option I → ℕ) → M := fun β => if β o = 0 then 0 else f (β - δ) with hg
  have hgf : ∀ γ, g (γ + δ) = f γ := fun γ => by
    simp only [hg, hδ, Pi.add_apply, Pi.single_eq_same, Nat.succ_ne_zero, if_false]
    exact congrArg f (funext fun p => Nat.add_sub_cancel _ _)
  rw [← finsum_mem_congr rfl fun γ _ => hgf γ,
    ← finsum_mem_image (f := g) (g := (· + δ)) (fun _ _ _ _ h => add_right_cancel h)]
  refine finsum_mem_inter_support_eq g _ _ (Set.ext fun β =>
    ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩)
  · have ho : β o ≠ 0 := fun h0 => h.2 (by simp [hg, h0])
    have hβ : β - δ + δ = β := by
      funext p
      rcases eq_or_ne p o with rfl | hp
      · simp [hδ]; omega
      · simp [hδ, hp]
    exact ⟨β - δ, (hm _).1 (by rw [hβ]; exact h.1), hβ⟩
  · obtain ⟨γ, hγ, rfl⟩ := h.1
    exact (hm γ).2 hγ

/-- Summing the relation of an R-matrix family over a slice. -/
theorem relation_finsum (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (o : Option I) (m m' : ℕ)
    (hm : ∀ γ : Option I → ℕ,
      (γ + Pi.single o 1 : Option I → ℕ) none = m ↔ γ none = m') :
    thetaMode V W Θ m *
        pairEnd V W ((1 : borel C q) ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q)) +
      thetaMode V W Θ m' *
        pairEnd V W (nodeE C q e₀ o ⊗ₜ (nodeK C q (-1) o : QuantumLoop C q)) =
    pairEnd V W ((1 : borel C q) ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q)) * thetaMode V W Θ m +
      pairEnd V W (nodeE C q e₀ o ⊗ₜ (nodeK C q 1 o : QuantumLoop C q)) *
        thetaMode V W Θ m' := by
  set T : (Option I → ℕ) → End ℂ (V ⊗[ℂ] W) := fun β => pairEnd V W (Θ β) with hT
  set S : (Option I → ℕ) → End ℂ (V ⊗[ℂ] W) :=
    fun β => if β o = 0 then 0 else T (β - Pi.single o 1) with hS
  set s := {β : Option I → ℕ | β none = m}
  have hTf : (s ∩ Function.support T).Finite := finite_pairEnd_ne_zero hC hq hΘ m
  have hSf : (s ∩ Function.support S).Finite := by
    refine ((finite_pairEnd_ne_zero (V := V) (W := W) hC hq hΘ m').image
      (· + Pi.single o 1)).subset fun β hβ => ?_
    have ho : β o ≠ 0 := fun h0 => hβ.2 (by simp [hS, h0])
    have hadd : β - Pi.single o 1 + Pi.single o 1 = β := by
      funext p
      rcases eq_or_ne p o with rfl | hp
      · simp; omega
      · simp [hp]
    refine ⟨β - Pi.single o 1, ⟨(hm _).1 (by rw [hadd]; exact hβ.1), ?_⟩, hadd⟩
    have h2 := hβ.2
    simp only [hS, Function.mem_support, if_neg ho] at h2
    exact h2
  have hTsum : thetaMode V W Θ m = ∑ᶠ β ∈ s, T β := rfl
  have hSsum : thetaMode V W Θ m' = ∑ᶠ β ∈ s, S β := (finsum_mem_shift T o hm).symm
  set A := pairEnd V W ((1 : borel C q) ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q))
  set B := pairEnd V W (nodeE C q e₀ o ⊗ₜ (nodeK C q (-1) o : QuantumLoop C q))
  set B' := pairEnd V W (nodeE C q e₀ o ⊗ₜ (nodeK C q 1 o : QuantumLoop C q))
  have hrel : ∀ β, T β * A + S β * B = A * T β + B' * S β := fun β => by
    have h := congrArg (pairEnd V W) (rMatrix_exchange hΘ β o)
    simp only [map_add, map_mul, apply_ite (pairEnd V W), map_zero] at h
    exact h
  have hl : ∀ (f : (Option I → ℕ) → End ℂ (V ⊗[ℂ] W)) (X : End ℂ (V ⊗[ℂ] W)),
      (s ∩ Function.support f).Finite →
      (∑ᶠ β ∈ s, f β) * X = ∑ᶠ β ∈ s, f β * X ∧ X * (∑ᶠ β ∈ s, f β) = ∑ᶠ β ∈ s, X * f β :=
    fun f X hf => ⟨(AddMonoidHom.mulRight X).map_finsum_mem' hf,
      (AddMonoidHom.mulLeft X).map_finsum_mem' hf⟩
  have hsub : ∀ (f : (Option I → ℕ) → End ℂ (V ⊗[ℂ] W))
      (g : End ℂ (V ⊗[ℂ] W) → End ℂ (V ⊗[ℂ] W)), g 0 = 0 →
      (s ∩ Function.support f).Finite → (s ∩ Function.support (g ∘ f)).Finite :=
    fun f g hg hf => hf.subset (Set.inter_subset_inter_right _ (Function.support_comp_subset hg f))
  rw [hTsum, hSsum, (hl T A hTf).1, (hl T A hTf).2, (hl S B hSf).1, (hl S B' hSf).2]
  refine (finsum_mem_add_distrib' (hsub T (· * A) (zero_mul A) hTf)
    (hsub S (· * B) (zero_mul B) hSf)).symm.trans ((finsum_mem_congr rfl fun β _ => hrel β).trans
      (finsum_mem_add_distrib' (hsub T (A * ·) (mul_zero A) hTf)
        (hsub S (B' * ·) (mul_zero B') hSf)))

/-- The relation of the modes with `e_i`, `i ∈ I`. -/
theorem thetaMode_relation_some (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (i : I) (m : ℕ) :
    thetaMode V W Θ m *
        pairEnd V W ((1 : borel C q) ⊗ₜ (Borel.e C q i : QuantumLoop C q)) +
      thetaMode V W Θ m *
        pairEnd V W (Borel.e C q i ⊗ₜ (Borel.k C q (-1) i : QuantumLoop C q)) =
    pairEnd V W ((1 : borel C q) ⊗ₜ (Borel.e C q i : QuantumLoop C q)) * thetaMode V W Θ m +
      pairEnd V W (Borel.e C q i ⊗ₜ (Borel.k C q 1 i : QuantumLoop C q)) *
        thetaMode V W Θ m :=
  relation_finsum hC hq hΘ (some i) m m fun γ => by simp

/-- The relation of the modes with `e_0`, from `m + 1` to `m`. -/
theorem thetaMode_relation_none (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (m : ℕ) :
    thetaMode V W Θ (m + 1) * pairEnd V W ((1 : borel C q) ⊗ₜ (e₀ : QuantumLoop C q)) +
      thetaMode V W Θ m *
        pairEnd V W (e₀ ⊗ₜ (Borel.kZero C q (-1) : QuantumLoop C q)) =
    pairEnd V W ((1 : borel C q) ⊗ₜ (e₀ : QuantumLoop C q)) * thetaMode V W Θ (m + 1) +
      pairEnd V W (e₀ ⊗ₜ (Borel.kZero C q 1 : QuantumLoop C q)) * thetaMode V W Θ m :=
  relation_finsum hC hq hΘ none (m + 1) m fun γ => by simp

/-- The zeroth mode commutes with `1 ⊗ e_0`. -/
theorem thetaMode_zero_commute (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    Commute (thetaMode V W Θ 0) (pairEnd V W ((1 : borel C q) ⊗ₜ (e₀ : QuantumLoop C q))) := by
  have hs : ({β : Option I → ℕ | β none = 0} ∩
      Function.support fun β => pairEnd V W (Θ β)).Finite := finite_pairEnd_ne_zero hC hq hΘ 0
  have key : ∀ β : Option I → ℕ, β none = 0 →
      Commute (pairEnd V W (Θ β)) (pairEnd V W ((1 : borel C q) ⊗ₜ (e₀ : QuantumLoop C q))) :=
    fun β hβ => by
      have h := rMatrix_exchange hΘ β none
      rw [if_pos hβ, zero_mul, mul_zero, add_zero, add_zero] at h
      exact (show Commute (Θ β) ((1 : borel C q) ⊗ₜ (e₀ : QuantumLoop C q)) from h).map _
  rw [Commute, SemiconjBy]
  refine ((AddMonoidHom.mulRight _).map_finsum_mem' hs).trans ?_
  refine (finsum_mem_congr rfl fun β hβ => ?_).trans
    ((AddMonoidHom.mulLeft _).map_finsum_mem' hs).symm
  exact (key β hβ).eq

end GarsideBaxter.Transfer
