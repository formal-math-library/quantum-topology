import Canon.AlgebraicTopology.KTheory.Global.Connective.Real
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.KuLevels
import Canon.Lemmas.GlobalKTheory.Examples

/-!
# The levels of `ko` and of its rank filtration

The inclusion of `ko` in `ku` is a morphism of ultra-commutative ring spectra which, at each
level, is a closed embedding onto the configurations fixed by conjugation; the unit is a
bijection from `S⁰` to `ko(0)`; the zeroth step of the rank filtration is the basepoint, the
sequence increases strictly at every positive level, and ranks multiply under the product.
-/

open MvPolynomial GlobalKTheory
open scoped InnerProductSpace OnePoint Matrix

noncomputable section

namespace FoundationalLemmas.KoLevels

variable {n : ℕ}

/-- The complexification `ko → ku` is a morphism of ultra-commutative ring spectra and, at each
level, a closed embedding whose image is the fixed set of the conjugation of `ku`. -/
theorem exists_complexification :
    ∃ c : ko ⟶ ku, (∀ (n : ℕ) (x : ko.obj.X n),
        c.hom.f n x = (x : {E : Level n // IsRealConfiguration E}).1) ∧
      ∀ n, @Topology.IsClosedEmbedding (ko.obj.X n) (ku.obj.X n) (ko.obj.top n) (ku.obj.top n)
          (c.hom.f n) ∧
        Set.range (c.hom.f n) = {E : Level n | levelConj E = E} := by
  refine ⟨CategoryTheory.ObjectProperty.homMk
    { f := fun _ => Subtype.val
      continuous_f := fun _ => continuous_subtype_val
      f_base := fun _ => rfl
      f_act := fun _ _ _ => rfl
      f_σ := fun _ _ _ _ _ _ => rfl
      f_μ := fun _ _ _ _ _ _ => rfl
      f_ι := rfl }, fun _ _ => rfl, fun n => ⟨?_, ?_⟩⟩
  · exact (isClosed_setOf_isRealConfiguration n).isClosedEmbedding_subtypeVal
  · exact Subtype.range_val.trans (Set.ext fun E => (levelConj_eq_self_iff E).symm)

/-- The unit `S⁰ → ko(0)` is bijective: `ko(0)` consists of the basepoint and the line of `1`. -/
theorem bijective_unit_zero : Function.Bijective fun v : OnePoint (Fin 0 → ℝ) =>
    ko.obj.σ 0 0 0 (Nat.zero_add 0) ko.obj.ι v := by
  have h : ∀ v, (ko.obj.σ 0 0 0 (Nat.zero_add 0) ko.obj.ι v :
      {E : Level 0 // IsRealConfiguration E}).1 = unitPoint 0 v := fun v => by
    show levelMul (Nat.zero_add 0) (unitPoint 0 _) (unitPoint 0 v) = _
    rw [levelMul_unit_left]
  refine ⟨fun v w hvw => KuLevels.bijective_unitPoint_zero.1 ?_, fun x => ?_⟩
  · rw [← h, ← h]
    exact congrArg Subtype.val hvw
  · obtain ⟨v, hv⟩ := KuLevels.bijective_unitPoint_zero.2 x.1
    exact ⟨v, Subtype.ext ((h v).trans hv)⟩

/-- The zeroth step of the rank filtration consists of the basepoint alone. -/
theorem level_zero (n : ℕ) : koRankFiltration.level 0 n = {ko.obj.base n} := by
  refine Set.ext fun E => ⟨fun hE => Subtype.ext (level_ext fun w => ?_), fun h => ?_⟩
  · have := E.1.finiteDimensional_iSup
    have h0 : Module.finrank ℂ ↥(⨆ a, E.1.space a) = 0 := Nat.le_zero.1 hE
    have hb : E.1.space (w : OnePoint (Fin n → ℝ)) = ⊥ :=
      le_bot_iff.1 ((le_iSup E.1.space _).trans (Submodule.finrank_eq_zero.1 h0).le)
    exact hb.trans (space_empty (w : OnePoint (Fin n → ℝ))).symm
  · rw [Set.mem_singleton_iff.1 h]
    exact koRankFiltration.base_mem 0 n

/-- The product of `ko` maps `ko[a] × ko[b]` into `ko[a * b]`. -/
theorem μ_mem_level {a b m k : ℕ} (h : n + m = k) {x : ko.obj.X n} {y : ko.obj.X m}
    (hx : x ∈ koRankFiltration.level a n) (hy : y ∈ koRankFiltration.level b m) :
    ko.obj.μ n m k h x y ∈ koRankFiltration.level (a * b) k :=
  (totalDim_levelMul_le h _ _).trans (Nat.mul_le_mul hx hy)

/-- At every positive level each step of the rank filtration of `ko` is larger than the one
before it: the lines of the first `m + 1` powers of a variable are real. -/
theorem exists_mem_level_succ_not_mem (n m : ℕ) :
    ∃ E : ko.obj.X (n + 1), E ∈ koRankFiltration.level (m + 1) (n + 1) ∧
      E ∉ koRankFiltration.level m (n + 1) := by
  have hv : ∀ a b : Fin (m + 1), a ≠ b →
      ⟪varPow (0 : Fin (n + 1)) a.1, varPow (0 : Fin (n + 1)) b.1⟫_ℂ = 0 := fun a b h => by
    rw [inner_varPow, if_neg fun e => h (Fin.ext e)]
  set F : Level (n + 1) := labelledLines (fun a : Fin (m + 1) => varPow 0 a.1) hv fun _ => 0
  have hd : totalDim F = m + 1 :=
    finrank_labelledLines _ hv (fun a => varPow_ne_zero 0 a.1) _
  have hreal : IsRealConfiguration F := by
    intro w x hx
    induction w using OnePoint.rec with
    | infty =>
      rw [F.space_basepoint, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    | coe w =>
      have hle : F.space (w : OnePoint (Fin (n + 1) → ℝ)) ≤
          (F.space (w : OnePoint (Fin (n + 1) → ℝ))).comap (Fock.conj (n + 1)) := by
        show (labelledLines _ hv _).space _ ≤ Submodule.comap _ ((labelledLines _ hv _).space _)
        rw [space_labelledLines]
        refine iSup₂_le fun a ha => (Submodule.span_singleton_le_iff_mem _ _).2 ?_
        have e : Fock.conj (n + 1) (varPow 0 a.1) = varPow 0 a.1 := by
          show MvPolynomial.map (starRingEnd ℂ) ((X 0 : MvPolynomial (Fin (n + 1)) ℂ) ^ a.1) =
            X 0 ^ a.1
          rw [map_pow, map_X]
        rw [Submodule.mem_comap, e]
        exact le_iSup₂ (f := fun b (_ : (0 : Fin (n + 1) → ℝ) = w) =>
          ℂ ∙ varPow (0 : Fin (n + 1)) (b : Fin (m + 1)).1) a ha
          (Submodule.mem_span_singleton_self _)
      exact hle hx
  refine ⟨⟨F, hreal⟩, hd.le, fun h => ?_⟩
  have h' : totalDim F ≤ m := h
  omega

end FoundationalLemmas.KoLevels

end
