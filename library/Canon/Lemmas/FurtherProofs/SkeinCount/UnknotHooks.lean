/-
The coloured HOMFLY-PT invariants of the unknot.
-/
import Canon.Homfly.Coloured
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.LMOV.Cable.Evaluation
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumInvariant.TorusKnot.TypeAValues
import Canon.Lemmas.QuantumInvariant.UnknotValue

/-!
# The coloured invariants of the unknot

Coloured by a partition, the unknot has as its invariant the product over the cells of the quotients
of a bracket of the content by the bracket of the hook length.

## Main results

* `SkeinCount.isLinkValue_unknot`: at every rank the value is the quantum dimension.
* `SkeinCount.isColouredHomfly_unknot`: the product.
-/

noncomputable section

open scoped Manifold

namespace SkeinCount

open Homfly QuantumGroup QuantumInvariant

/-- **The value of the unknot** with framing zero is the quantum dimension of its colour. -/
theorem isLinkValue_unknot {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*}
    [Field K] {s : Kˣ} (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {wt : I → ℤ}
    (hwt : C.IsDominant wt) :
    IsLinkValue C s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => wt) (weylQuantumDim C s wt) := by
  classical
  obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C s hC
    (pow_index_pow_ne_one C s hC hs) hwt
  obtain ⟨w₀, hw₀⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, N, ρ, fun _ => wt, hρ, fun _ => ⟨⟨0, hN⟩, rfl⟩, w₀, hw₀, ?_⟩
  rw [braidValue_nil_one, ← trace_K_neg_twoRho_eq_weylQuantumDim hC hs hwt hρ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos ⟨0, rfl, rfl⟩, one_mul]
  rfl

/-- **The value at each rank** is the product of the brackets of hooks and contents. -/
theorem weylQuantumDim_eq_prod {K : Type*} [Field K] {s : Kˣ} (hs : ¬ IsOfFinOrder s) {n : ℕ}
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) :
    weylQuantumDim (CartanDatum.typeA n) s
        (fun i : Fin n => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1)) =
      ∏ c ∈ μ.cells, TorusKnot.bracket (s ^ (n + 1)) (((n + 1 : ℕ) : ℤ) + ((c.2 : ℤ) - c.1)) /
        TorusKnot.bracket (s ^ (n + 1)) (μ.hookLength c) := by
  have hu : ∀ m : ℤ, m ≠ 0 → (s ^ (n + 1))⁻¹ ^ m ≠ 1 := fun m hm h => hs
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨-((n + 1 : ℕ) * m), by
      rw [neg_ne_zero, mul_ne_zero_iff]; exact ⟨by exact_mod_cast n.succ_ne_zero, hm⟩, by
      rw [zpow_neg, zpow_mul, zpow_natCast, ← inv_zpow, h]⟩)
  have h1 := TorusKnot.jtDet_principal_eq_hookContent hu μ hn
  have h2 := weylQuantumDim_typeAWeight hs (n := n) (a := fun i => μ.rowLen i)
    fun i j h => μ.rowLen_anti _ _ h
  have hb : ∀ m : ℤ, TorusKnot.bracket (s ^ (n + 1))⁻¹ m = - TorusKnot.bracket (s ^ (n + 1)) m :=
    fun m => by simp [TorusKnot.bracket]
  simp only [hb, neg_div_neg_eq] at h1
  rw [← h1]
  refine (congrArg (weylQuantumDim _ s) (funext fun i => ?_)).trans (h2.trans ?_)
  · rw [CartanDatum.typeAWeight_apply]
    rfl
  · congr 2
    funext j
    rw [inv_zpow', ← zpow_natCast]
    congr 2
    push_cast
    ring

/-- **The coloured invariants of the unknot**: the product over the cells of the quotients of the
brackets of the content, shifted by `a`, and of the hook length. -/
theorem isColouredHomfly_unknot :
    IsColouredHomfly Knot.unknot fun A => ∏ c ∈ (A 0).cells,
      TorusKnot.bracket (AQField.a * AQField.q ^ ((c.2 : ℤ) - c.1)) 1 /
        TorusKnot.bracket AQField.q ((A 0).hookLength c) := by
  intro A
  filter_upwards [Filter.eventually_ge_atTop ((A 0).colLen 0)] with n hn
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with ht
  have hs : ¬ IsOfFinOrder t := not_isOfFinOrder_of_transcendental t SymColour.transcendental_t.1
  have hA : (fun (i : Fin 1) (j : Fin n) => ((A i).rowLen j : ℤ) - (A i).rowLen ((j : ℕ) + 1)) =
      fun _ (j : Fin n) => ((A 0).rowLen j : ℤ) - (A 0).rowLen ((j : ℕ) + 1) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  refine ⟨_, hA ▸ isLinkValue_unknot (CartanDatum.isFiniteType_typeA n) hs
    (SymColour.isDominant_rows (A 0) n), ?_⟩
  rw [show linkingCorrection Knot.unknot A = 0 by simp [linkingCorrection], zpow_zero, one_mul,
    weylQuantumDim_eq_prod hs (by omega)]
  refine LMOV.Cable.hasValueAtRank_of_specialises (SymColour.Specialises.prod _ fun c hc => ?_)
  have hu : ∀ m : ℤ, m ≠ 0 → (t ^ (n + 1)) ^ m ≠ 1 := fun m hm h => hs
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨(n + 1 : ℕ) * m,
      mul_ne_zero (by exact_mod_cast n.succ_ne_zero) hm, by rwa [zpow_mul, zpow_natCast]⟩)
  have hb : ∀ i j m : ℤ, SymColour.Specialises (SymColour.powHom (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ))
      (TorusKnot.bracket (AQField.a ^ i * AQField.q ^ j) m)
      (TorusKnot.bracket (t ^ (n + 1)) ((((n + 1 : ℕ) : ℤ) * i + j) * m)) := fun i j m => by
    have h := fun k : ℤ =>
      SymColour.specialises_zpow_mul (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ) (i * k) (j * k)
    refine cast ?_ ((h m).sub (h (-m)))
    congr 1
    · simp only [TorusKnot.bracket, mul_zpow, zpow_mul]
    · simp only [TorusKnot.bracket]
      congr 4 <;> ring
  have h1 := hb 1 ((c.2 : ℤ) - c.1) 1
  have h2 := hb 0 1 ((A 0).hookLength c)
  rw [zpow_one, mul_one, mul_one] at h1
  rw [zpow_zero, one_mul, zpow_one, mul_zero, zero_add, one_mul] at h2
  refine h1.div h2 (TorusKnot.bracket_ne_zero hu ?_)
  obtain ⟨i, j⟩ := c
  have h3 := YoungDiagram.mem_iff_lt_rowLen.1 hc
  have h4 := YoungDiagram.mem_iff_lt_colLen.1 hc
  show (((A 0).rowLen i + (A 0).colLen j - i - j - 1 : ℕ) : ℤ) ≠ 0
  omega

end SkeinCount
