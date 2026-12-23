/-
Solutions of low energy under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HighData
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Charge

/-!
# Solutions of low energy under equivalences over orbifolds

Connections which correspond under an equivalence of bundles have the same charge.  So the solutions
of isomorphic problems have the same energy: if the solutions up to some energy are known for one
problem, then they are known for the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.setIntegral_chargeDensity_carry`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.charge_carry`: **the charge**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.hasLowest`: the solutions of low
  energy.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.mem_highData`: equations without
  solutions of low energy.
-/

open scoped Quaternion Matrix
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace valueTurn)
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_valueTurn_cons
  valueTurn_mul_transpose)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] {T : MetricFrame I M 4}
  {T' : MetricFrame I' L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set L}

variable [T2Space L]

/-- **The charge** of connections which correspond, on sets which correspond. -/
theorem QuaternionBundle.IsEquivalence.setIntegral_chargeDensity_carry
    (h : F'.IsEquivalence F j U K) {A : M → FormSpace} (hA : F.IsConnection A) {B : Set M}
    (hB : MeasurableSet B) : ∫ x in j ⁻¹' B, F'.chargeDensity (h.carry A) x ∂T'.volume =
      ∫ y in B, F.chargeDensity A y ∂T.volume := by
  set G : T.Stretch := 1
  have hG := h.isIsometry_comap G
  set G' := h.comap G
  have h1 := h.isBundleMap.stretch G' G (R := h.turn G' G) fun x _ => (h.turn_mul G' G x).symm
  have h2 (x : L) : (F'.stretch G').chargeDensity (G'.components (h.carry A)) x =
      (F.stretch G).chargeDensity (G.components A) (j x) := by
    refine (congrArg (fun B => (F'.stretch G').chargeDensity B x) (funext fun x => ?_)).trans
      (h1.chargeDensity_eq (fun x hx => h1.mem_specialOrthogonalGroup hG hx) (h.mem_source x)
        (((F.isSmooth_components G).2 hA.1).isDiffAt (j x)))
    exact IsBundleMap.components_eq (h.turn_mul G' G x).symm A
  rw [← setIntegral_chargeDensity_stretch G' (h.isConnection_carry.2 hA)
    (h.continuous.measurable hB), ← setIntegral_chargeDensity_stretch G hA hB,
    ← (hG.measurePreserving h.source_eq h.target_eq).setIntegral_preimage_emb
      h.homeomorph.measurableEmbedding]
  simp only [h2]

/-- **The charge** of connections which correspond. -/
theorem QuaternionBundle.IsEquivalence.charge_carry (h : F'.IsEquivalence F j U K)
    {A : M → FormSpace} (hA : F.IsConnection A) : F'.charge (h.carry A) = F.charge A := by
  have h1 := h.setIntegral_chargeDensity_carry hA .univ
  rw [preimage_univ, setIntegral_univ, setIntegral_univ] at h1
  rw [charge, charge, h1]

variable [T2Space M] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Fintype κ] {S : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε} {R e : ℝ} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {X : Set (∀ k, (S k).CriticalClass)}

/-- **The solutions of low energy correspond.** -/
theorem QuaternionBundle.IsEquivalence.IsImage.hasLowest {h : F'.IsEquivalence F j U K}
    {P : Problem F.theory Λ Unit} {P' : Problem F'.theory Λ Unit} (hP : h.IsImage P P')
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x)
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hX : W.HasLowest P e X) : W'.HasLowest P' e X := by
  let i := (hP.transfer hc hc').isomorphism
  have h1 {x} {z : Λ × (M → FormSpace)} : i.pairs z ∈ P'.solutions {z | z.2 ∈ W'.withLimits x} ↔
      z ∈ P.solutions {z | z.2 ∈ W.withLimits x} :=
    and_congr (i.isSolution_iff z.1 z.2) (h.carry_mem_withLimits hj)
  have h2 {x} {z : Λ × (M → FormSpace)} (hz : P.IsSolution z) :
      W'.limitEnergy x (F'.charge (i.pairs z).2) = W.limitEnergy x (F.charge z.2) :=
    congrArg (W.limitEnergy x) (h.charge_carry hz.isField.1)
  refine ⟨fun {x z} hz he => ?_, fun {x} hx => ?_, fun {x z z'} hz hz' he he' => ?_⟩
  · obtain ⟨z, rfl⟩ := i.pairs.surjective z
    replace hz := h1.1 hz
    rw [h2 hz.1] at he ⊢
    exact (hX.of_le hz he).imp_right fun h => h.imp_right (i.isRegular_iff hz.1).2
  · obtain ⟨z, hz, he⟩ := hX.exists_le hx
    exact ⟨i.pairs z, h1.2 hz, (h2 hz.1).trans_le he⟩
  · obtain ⟨z, rfl⟩ := i.pairs.surjective z
    obtain ⟨z', rfl⟩ := i.pairs.surjective z'
    replace hz := h1.1 hz
    replace hz' := h1.1 hz'
    rw [h2 hz.1] at he
    rw [h2 hz'.1] at he'
    exact (hX.eq hz hz' he he').imp_right h.isGaugeEquivalent_carry.2

/-- **Equations without solutions of low energy correspond.** -/
theorem QuaternionBundle.IsEquivalence.mem_highData (h : F'.IsEquivalence F j U K)
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {G : T.Stretch} {G' : T'.Stretch} (hG : (T'.stretch G').IsIsometry (T.stretch G) j)
    {τ : (M → FormSpace) → M → FormSpace} {τ' : (L → FormSpace) → L → FormSpace}
    (hτ : ∀ A, F.IsConnection A → ∀ x, τ' (h.carry A) x =
      formMap (valueTurn (h.turn G' G x)) (U x).symm (τ A (j x)))
    (hGτ : (G, τ) ∈ W.highData e) : (G', τ') ∈ W'.highData e := by
  intro A' hA' hs x hx
  obtain ⟨A, rfl⟩ := h.carry.surjective A'
  have hA := h.isConnection_carry.1 hA'
  rw [h.charge_carry hA]
  refine hGτ A hA (fun y i => ?_) x ((h.carry_mem_withLimits hj).1 hx)
  obtain ⟨z, rfl⟩ : ∃ z, j z = y := ⟨_, h.apply_symm_apply y⟩
  have h1 := h.isBundleMap.stretch G' G (R := h.turn G' G) fun x _ => (h.turn_mul G' G x).symm
  have hR (x : L) := h1.mem_specialOrthogonalGroup hG (h.mem_source x)
  -- the first components of the values are only turned
  set w : FormSpace := F'.theory.equation G' (h.carry A) z + τ' (h.carry A) z
  have h2 : formMap (valueTurn (h.turn G' G z)) (U z).symm
      (F.theory.equation G A (j z) + τ A (j z)) = w := by
    rw [map_add, ← h.equation_carry hR (fun x => (h.turn_mul G' G x).symm) hA.1 z, ← hτ A hA z]
  have h3 : WithLp.toLp 2 (Fin.cons ((U z).symm (U z (w 0))) 0) = w := by
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact PiLp.ext (Fin.cases rfl fun i => (hs z i).symm)
  have h4 : Function.LeftInverse (formMap (valueTurn (h.turn G' G z))ᵀ (U z : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
      (formMap (valueTurn (h.turn G' G z)) (U z).symm) := fun a => by
    rw [formMap_formMap, mul_eq_one_comm.1 (valueTurn_mul_transpose (hR z))]
    simp
  exact congrArg (fun a : FormSpace => a i.succ)
    (h4.injective (h2.trans (h3.symm.trans (formMap_valueTurn_cons _ _ _).symm)))

end FurtherProofs.Orbifold
