/-
The Kirby colour of a level on the framed unknots.
-/
import Canon.Lemmas.Export.Invariant.QuantumDimensionTrace
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.QuantumInvariant.WRT.Level

/-!
# The Kirby colour of a level on the framed unknots

Coloured by a module `V_μ` the unknot with framing `f` has as its invariant the quantum dimension
times the power `f` of the twist scalar.  So the Kirby colour of a level gives it the sum of the
squares of the quantum dimensions times these powers.

## Main results

* `FurtherNotions.LensSeries.braidValue_unknot`
* `FurtherNotions.LensSeries.linkValue_unknot`
* `FurtherNotions.LensSeries.eval_quantumDim_mul_qWeylProduct`
-/

noncomputable section

open scoped Manifold
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie

namespace FurtherNotions.LensSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The unknot with framing `f` coloured by `V_μ`. -/
theorem braidValue_unknot {K : Type*} [Field K] {s : Kˣ} {N : ℕ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K}
    {col : Fin N → I → ℤ} (hs : ¬ IsOfFinOrder s) (hρ : IsHighestWeightSum C s ρ col)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    {μ : I → ℤ} (hμ : μ ∈ Set.range col) :
    braidValue C s ρ col (braiding C s ρ ρ w₀) w (fun _ ν => if μ = ν then 1 else 0) =
      ((s ^ (f * IsKnotValue.scaledCasimir C μ) : Kˣ) : K) *
        IsStrongKirbyLevel.quantumDim C s ρ col μ := by
  have h0 : IsLinkValue C s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => μ) (IsStrongKirbyLevel.quantumDim C s ρ col μ) := by
    refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
      Braid.isFramedClosure_nil_unknot, N, ρ, col, hρ, fun _ => hμ, w₀, hw₀, ?_⟩
    rw [quantumDim_eq_braidValue_nil C s ρ (braiding C s ρ ρ w₀) μ, braidValue_nil_one,
      braidValue_nil_one]
    exact Finset.sum_congr rfl fun a _ => by
      congr 1
      exact if_congr ⟨fun h => ⟨0, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩ rfl rfl
  have h1 := h0.of_framing fun _ => f
  rw [Fin.prod_univ_one, sub_zero, ← zpow_mul, mul_comm _ f] at h1
  refine IsLinkValue.unique ⟨hs, n, w, e, hw, N, ρ, col, hρ, fun _ => hμ, w₀, hw₀, ?_⟩ h1
  congr 1
  funext k ν
  exact if_congr ⟨fun h => ⟨0, (hw.component_eq_of_one k).symm, h⟩, fun ⟨_, _, h⟩ => h⟩ rfl rfl

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}

/-- **The value of a quantum dimension** at a number, times Weyl's product at `ρ`, is Weyl's product
at the highest weight moved by `ρ`. -/
theorem eval_quantumDim_mul_qWeylProduct (hC : C.IsFiniteType)
    (hρ : IsHighestWeightSum C ratParam ρ col) {μ : I → ℤ} (hμ : μ ∈ Set.range col) (ξ : ℂˣ) :
    RatFunc.eval (RingHom.id ℂ) (ξ : ℂ) (IsStrongKirbyLevel.quantumDim C ratParam ρ col μ) *
        C.qWeylProduct (ξ ^ C.index) C.rho =
      C.qWeylProduct (ξ ^ C.index) (μ + C.rho) := by
  have hz : ∀ a : ℤ, ((ratParam ^ a : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun a => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing a
  have hW : ∀ y, ∃ x : laurentRing ℂ, (x : RatFunc ℂ) = C.qWeylProduct (ratParam ^ C.index) y ∧
      laurentEval (ξ : ℂ) ξ.ne_zero x = C.qWeylProduct (ξ ^ C.index) y := fun y => by
    refine ⟨∏ β ∈ hC.finite_positiveRoots.toFinset,
      (⟨_, hz (C.index * C.form β y)⟩ - ⟨_, hz (C.index * -C.form β y)⟩), ?_, ?_⟩
    · rw [C.qWeylProduct_eq_prod _ hC]
      push_cast
      simp only [zpow_mul]
    · rw [C.qWeylProduct_eq_prod _ hC, map_prod]
      refine Finset.prod_congr rfl fun β _ => ?_
      rw [map_sub, laurentEval_ratParam_zpow, laurentEval_ratParam_zpow]
      simp only [zpow_mul, Units.val_zpow_eq_zpow_val]
  obtain ⟨a, ha, ha'⟩ := hW C.rho
  obtain ⟨b, hb, hb'⟩ := hW (μ + C.rho)
  have hd := sum_K_neg_twoRho_mem_laurentRing hC hρ μ
  have h := Export.quantumDim_mul_qWeylProduct C ratParam ρ hC not_isOfFinOrder_ratFuncX hρ hμ
  rw [← ha, ← hb] at h
  have h' := congrArg (laurentEval (ξ : ℂ) ξ.ne_zero) (show (⟨_, hd⟩ : laurentRing ℂ) * a = b from
    Subtype.ext h)
  rw [map_mul, ha', hb'] at h'
  exact h'

/-- **The Kirby colour of a level** on the unknot with framing `f`: the sum of the squares of the
quantum dimensions times the powers `f` of the twist scalars. -/
theorem linkValue_unknot {k : ℕ} {L : AddSubgroup (I → ℤ)} {w₀ : List I}
    (h : IsLevelValue.IsModule C k ρ col w₀) {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    {S : Finset (I → ℤ)} (hS : ∀ μ, μ ∈ S ↔ μ ∈ C.levelWeights k ∧ μ ∈ L) :
    IsLevelValue.linkValue C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      ∑ μ ∈ S, IsLevelValue.param C k ^ (f * IsKnotValue.scaledCasimir C μ) *
        RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
          (IsStrongKirbyLevel.quantumDim C ratParam ρ col μ) ^ 2 := by
  classical
  obtain ⟨hρ, hw₀, hlev⟩ := h
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hξ : IsLevelValue.param C k ≠ 0 := Complex.exp_ne_zero _
  have hz : ∀ a : ℤ, ((ratParam ^ a : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun a => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing a
  have hd : ∀ μ, IsStrongKirbyLevel.quantumDim C ratParam ρ col μ ∈ laurentRing ℂ :=
    sum_K_neg_twoRho_mem_laurentRing hC hρ
  have hv : braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
      (fun _ => IsLevelValue.colour C k L ρ col) =
        ((∑ μ ∈ S, ⟨_, hd μ⟩ * (⟨_, hz (f * IsKnotValue.scaledCasimir C μ)⟩ * ⟨_, hd μ⟩) :
          laurentRing ℂ) : RatFunc ℂ) := by
    rw [braidValue_const_eq_sum C ratParam ρ col _ w (e 0) hw.component_eq_of_one _ S fun μ hμ => by
      rw [IsLevelValue.colour, if_neg fun h => hμ ((hS μ).2 h)]]
    push_cast
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [IsLevelValue.colour, if_pos ((hS μ).1 hμ),
      braidValue_unknot (s := ratParam) not_isOfFinOrder_ratFuncX hρ hw₀ hw
        (hlev ((hS μ).1 hμ).1), Units.val_zpow_eq_zpow_val]
  rw [IsLevelValue.linkValue, hv, ← laurentEval_apply _ hξ, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, map_mul, laurentEval_ratParam_zpow hξ, laurentEval_apply]
  ring

end FurtherNotions.LensSeries

end
