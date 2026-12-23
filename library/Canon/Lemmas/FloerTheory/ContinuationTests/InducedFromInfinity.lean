/-
The maps of complexes of minus and plus as parts of that of the infinity flavour.
-/
import Canon.Lemmas.FloerTheory.ContinuationU.Commutes
import Canon.Lemmas.HeegaardFloer.Involutive.CoefficientMap

/-!
# Continuation on `-` and `+` comes from continuation on `∞`

As no strip has negative multiplicity, the map of complexes of a family on all levels carries the
negative levels to themselves.  Its restriction is the map on `CF⁻` and the map that it gives on
the quotient by them is the map on `CF⁺` (Ozsváth and Szabó, p.49).

## Main results

* `FloerTheory.ContinuationTests.continuationChainMap_minus_eq_restrict`: the case of `-`.
* `FloerTheory.ContinuationTests.continuationChainMap_plus_eq_quotient`: the case of `+`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.ContinuationTests

section Shift

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

end Shift

/-- A map given by coefficients on all levels restricts to that on the negative levels. -/
private theorem levelMap_levelShift_minus {G G' : Type*} [Finite G'] {c : G → G' → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfin : ∀ L, IsSummable c L)
    (v : G × Flavour.minus.levels →₀ ZMod 2) :
    levelMap c Flavour.infinity.levels
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) =
      levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels
        (levelMap c Flavour.minus.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply]
    simp only [levelShift, Finsupp.linearCombination_single]
    rw [dif_pos (show (i : ℤ) + 0 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
      smul_eq_mul, mul_one, levelMap_single_apply (hfin _)]
    split_ifs with h
    · rw [levelMap_single_apply (hfin _)]
      simp
    · have hi : (i : ℤ) < 0 := i.2
      have hk : ¬(k : ℤ) - 0 < 0 := h
      show r * c x y ((i : ℤ) + 0 - k) = 0
      rw [hneg _ _ _ (show (i : ℤ) + 0 - k < 0 by omega), mul_zero]

/-- A map given by coefficients on the levels `i ≥ 0` is that on all levels followed by the
projection. -/
theorem levelMap_levelShift_plus {G G' : Type*} [Finite G'] {c : G → G' → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfin : ∀ L, IsSummable c L)
    (v : G × Flavour.infinity.levels →₀ ZMod 2) :
    levelMap c Flavour.plus.levels
        (levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels v) =
      levelShift (ZMod 2) G' 0 Flavour.infinity.levels Flavour.plus.levels
        (levelMap c Flavour.infinity.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply, dif_pos (show (k : ℤ) - 0 ∈ Flavour.infinity.levels from trivial),
      levelMap_single_apply (hfin _)]
    simp only [levelShift, Finsupp.linearCombination_single]
    split_ifs with h
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one, levelMap_single_apply (hfin _)]
      simp
    · have hk : (0 : ℤ) ≤ k := k.2
      have hi : ¬(0 : ℤ) ≤ (i : ℤ) + 0 := h
      simp only [smul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, sub_zero]
      rw [hneg _ _ _ (show (i : ℤ) - k < 0 by omega), mul_zero]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}

/-- No strip of a family of the data of a diagram is counted at a negative multiplicity, and the
sums over finitely many multiplicities are finite. -/
theorem continuationCount_nonneg_and_summable
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K)
    (hfin : ∀ x y : D.spinGenerators s, {n | continuationCount (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint K x.1.1 y.1.1 n ≠ 0}.Finite) :
    (∀ (x y : D.spinGenerators s) n, n < 0 → continuationCount (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint K x.1.1 y.1.1 n = 0) ∧ Finite (D.spinGenerators s) ∧
      ∀ L, IsSummable (fun x y : D.spinGenerators s => continuationCount (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint K x.1.1 y.1.1) L := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have := (finite_generators ha hb hab).to_subtype
  have : Finite D.Generator := this
  exact ⟨fun x y n hn => ContinuationU.continuationCount_eq_zero_of_neg
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed)
    D.meetsEveryRegion D.basepoint_mem_marked hK x.1.1 y.1.1 hn, Subtype.finite,
    fun L => isSummable_of_finite hfin L⟩

/-- **The map on `CF⁻` is the restriction of that on `CF^∞`.** -/
theorem continuationChainMap_minus_eq_restrict
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K)
    (hfin : ∀ x y : D.spinGenerators s, {n | continuationCount (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint K x.1.1 y.1.1 n ≠ 0}.Finite)
    (v : D.spinGenerators s × Flavour.minus.levels →₀ ZMod 2) :
    continuationChainMap D .infinity s K
        (levelShift (ZMod 2) _ 0 Flavour.minus.levels Flavour.infinity.levels v) =
      levelShift (ZMod 2) _ 0 Flavour.minus.levels Flavour.infinity.levels
        (continuationChainMap D .minus s K v) := by
  obtain ⟨hneg, hG, hsum⟩ := continuationCount_nonneg_and_summable hK hfin
  exact levelMap_levelShift_minus hneg hsum v

/-- **The map on `CF⁺` is that of `CF^∞` on the quotient by the negative levels.** -/
theorem continuationChainMap_plus_eq_quotient
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K)
    (hfin : ∀ x y : D.spinGenerators s, {n | continuationCount (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint K x.1.1 y.1.1 n ≠ 0}.Finite)
    (v : D.spinGenerators s × Flavour.infinity.levels →₀ ZMod 2) :
    continuationChainMap D .plus s K
        (levelShift (ZMod 2) _ 0 Flavour.infinity.levels Flavour.plus.levels v) =
      levelShift (ZMod 2) _ 0 Flavour.infinity.levels Flavour.plus.levels
        (continuationChainMap D .infinity s K v) := by
  obtain ⟨hneg, hG, hsum⟩ := continuationCount_nonneg_and_summable hK hfin
  exact levelMap_levelShift_plus hneg hsum v

end FloerTheory.ContinuationTests

end
