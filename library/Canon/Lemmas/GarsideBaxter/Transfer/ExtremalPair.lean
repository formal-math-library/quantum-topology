/-
The modes on a pair of extremal weight vectors.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor
import Canon.Lemmas.GarsideBaxter.Transfer.Reversed

/-!
# Extremal pairs

If the weights `y` of `V` and `z` of `W` are simple and `(y, z)` is the only pair of weights that
differs from `(y, z)` by a root moved from one factor to the other, then `v ⊗ w` is an eigenvector
of the modes and of the exchanged modes, with eigenvalue `1` in degree `0`.

## Main declarations

* `GarsideBaxter.Transfer.exists_thetaMode_eigen`.
* `GarsideBaxter.Transfer.exists_reversedMode_eigen`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V W : TypeOneModule C q} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} {y z : I → ℤ} {v : V} {w : W}

/-- A component is a scalar on an extremal pair, zero off the imaginary degrees. -/
theorem exists_pairEnd_eigen (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hv : QuantumAffine.weightSpace C q V y = ℂ ∙ v)
    (hw : QuantumAffine.weightSpace C q W z = ℂ ∙ w)
    (hline : ∀ γ : I → ℤ, QuantumAffine.weightSpace C q V (y + C.toWeight γ) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (z - C.toWeight γ) ≠ ⊥ → γ = 0)
    (β : Option I → ℕ) :
    ∃ c : ℂ, pairEnd (Borel.restrict C q V) W (Θ β) (Baxter.toRestrict V v ⊗ₜ w) =
      c • (Baxter.toRestrict V v ⊗ₜ w) ∧ (degreeRoot C β ≠ 0 → c = 0) := by
  set x : Borel.restrict C q V ⊗[ℂ] W := Baxter.toRestrict V v ⊗ₜ w
  have hv' : v ∈ QuantumAffine.weightSpace C q V y := hv ▸ Submodule.mem_span_singleton_self v
  have hw' : w ∈ QuantumAffine.weightSpace C q W z := hw ▸ Submodule.mem_span_singleton_self w
  suffices h : pairEnd (Borel.restrict C q V) W (Θ β) x ∈
      if degreeRoot C β = 0 then ℂ ∙ x else ⊥ by
    by_cases h0 : degreeRoot C β = 0
    · rw [if_pos h0] at h
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact ⟨c, hc.symm, fun h' => absurd h0 h'⟩
    · rw [if_neg h0, Submodule.mem_bot] at h
      exact ⟨0, by rw [h, zero_smul], fun _ => rfl⟩
  refine (Submodule.span_le (p := Submodule.comap
    ((LinearMap.applyₗ x).comp (pairEnd (Borel.restrict C q V) W).toLinearMap)
      (if degreeRoot C β = 0 then ℂ ∙ x else ⊥))).2 ?_ (rMatrix_mem_span hΘ β)
  rintro _ ⟨l, l', hl, hl', rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply, pairEnd_tmul]
  set a := (l.map (nodeE C q e₀)).prod
  set b := (l'.map (nodeF C q f₀)).prod
  have ha := loopEnd_mem_weightSpace
    (mem_adWeight_of_mem_raisingSpan (rMatrix_nodePair hΘ) (Submodule.subset_span ⟨l, hl, rfl⟩)) hv'
  have hb := loopEnd_mem_weightSpace
    (mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ)
      (Submodule.subset_span ⟨l', hl', rfl⟩)) hw'
  rw [C.toWeight_neg, ← sub_eq_add_neg] at hb
  rw [show a • Baxter.toRestrict V v = Baxter.toRestrict V (V.loopEnd a v) from rfl]
  by_cases hb0 : W.loopEnd b w = 0
  · simp [hb0]
  by_cases ha0 : V.loopEnd a v = 0
  · simp [ha0]
  have hγ : degreeRoot C β = 0 := hline _ (Submodule.ne_bot_iff _ |>.2 ⟨_, ha, ha0⟩)
    (Submodule.ne_bot_iff _ |>.2 ⟨_, hb, hb0⟩)
  rw [if_pos hγ]
  rw [hγ, C.toWeight_zero, add_zero, hv] at ha
  rw [hγ, C.toWeight_zero, sub_zero, hw] at hb
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hb
  exact Submodule.mem_span_singleton.2 ⟨c * d, by
    rw [← hc, ← hd, map_smul, TensorProduct.smul_tmul_smul]⟩

/-- **An extremal pair is an eigenvector of the modes**, with eigenvalue `1` in degree `0`. -/
theorem exists_thetaMode_eigen (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hv : QuantumAffine.weightSpace C q V y = ℂ ∙ v)
    (hw : QuantumAffine.weightSpace C q W z = ℂ ∙ w)
    (hline : ∀ γ : I → ℤ, QuantumAffine.weightSpace C q V (y + C.toWeight γ) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (z - C.toWeight γ) ≠ ⊥ → γ = 0) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ m, thetaMode (Borel.restrict C q V) W Θ m
      (Baxter.toRestrict V v ⊗ₜ w) = c m • (Baxter.toRestrict V v ⊗ₜ w) := by
  choose d hd hd' using exists_pairEnd_eigen hΘ hv hw hline
  set x : Borel.restrict C q V ⊗[ℂ] W := Baxter.toRestrict V v ⊗ₜ w
  have hsum : ∀ m, thetaMode (Borel.restrict C q V) W Θ m x =
      pairEnd (Borel.restrict C q V) W (Θ (imaginaryDegree C m)) x := fun m => by
    refine ((LinearMap.applyₗ x).toAddMonoidHom.map_finsum_mem'
      (finite_pairEnd_ne_zero (V := Borel.restrict C q V) (W := W) hC hq hΘ m)).trans ?_
    rw [finsum_mem_def, finsum_eq_single _ (imaginaryDegree C m) fun β hβ => ?_,
      Set.indicator_of_mem (show imaginaryDegree C m ∈ {β : Option I → ℕ | β none = m} from rfl)]
    · rfl
    by_cases hm : β none = m
    · rw [Set.indicator_of_mem (show β ∈ {β : Option I → ℕ | β none = m} from hm)]
      change pairEnd (Borel.restrict C q V) W (Θ β) x = 0
      rw [hd, hd' β fun h0 => hβ
        (degreeRoot_injOn C m hm rfl (h0.trans (degreeRoot_imaginaryDegree C m).symm)), zero_smul]
    · exact Set.indicator_of_notMem (s := {β : Option I → ℕ | β none = m}) hm _
  refine ⟨fun m => if m = 0 then 1 else d (imaginaryDegree C m), if_pos rfl, fun m => ?_⟩
  change _ = (if m = 0 then 1 else d (imaginaryDegree C m)) • x
  split_ifs with hm
  · have h0 : imaginaryDegree C 0 = 0 := by
      funext o
      cases o <;> simp [imaginaryDegree]
    rw [hm, hsum, h0, rMatrix_zero hΘ, map_one, End.one_apply, one_smul]
  · rw [hsum, hd]

/-- **An extremal pair is an eigenvector of the exchanged modes.** -/
theorem exists_reversedMode_eigen (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hv : QuantumAffine.weightSpace C q V y = ℂ ∙ v)
    (hw : QuantumAffine.weightSpace C q W z = ℂ ∙ w)
    (hline : ∀ γ : I → ℤ, QuantumAffine.weightSpace C q V (y + C.toWeight γ) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (z - C.toWeight γ) ≠ ⊥ → γ = 0) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ m, reversedMode V W Θ m
      (Baxter.toRestrict V v ⊗ₜ w) = c m • (Baxter.toRestrict V v ⊗ₜ w) := by
  obtain ⟨c, hc0, hc⟩ := exists_thetaMode_eigen (V := W) (W := V) hC hq hΘ hw hv fun γ h₁ h₂ =>
    neg_eq_zero.1 (hline (-γ) (by rwa [C.toWeight_neg, ← sub_eq_add_neg])
      (by rwa [C.toWeight_neg, sub_neg_eq_add]))
  have hx : flipPair V W (Baxter.toRestrict W w ⊗ₜ v) = Baxter.toRestrict V v ⊗ₜ w := by
    simp [flipPair]
  refine ⟨c, hc0, fun m => ?_⟩
  rw [reversedMode, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← hx, LinearEquiv.symm_apply_apply, hc, map_smul]

end GarsideBaxter.Transfer
