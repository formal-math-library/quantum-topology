/-
Solutions on long necks between critical points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.NeckSystem

/-!
# Solutions between critical points

On a long neck let a solution start near one critical point of the slice term and end near another
one.  It contributes to the index twice its charge and the difference of the levels of the critical
points.  If this is at least one for all solutions but those which stay near one critical point,
then energy is lost on long necks only at the cost of the index.

## Main definitions

* `FurtherProofs.PropertyP.IsNearSlice q hf B x t ε`: a slice is near the connection `x`.
* `FurtherProofs.PropertyP.SliceTerm.IsSteep S x m`: solutions which leave a critical point raise
  the index.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsSteep.exists_forall`: solutions on product ends.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ} {κ : Type*}

variable (q hf) in
/-- At the time `t` the connection `B` on the cylinder is within `ε` of the connection `x` on the
slice, up to a gauge transformation, and its curvature is at most `ε`. -/
structure IsNearSlice (B : Fin 4 → ℝ × N → ℍ[ℝ]) (x : Fin 3 → N → ℍ[ℝ]) (t ε : ℝ) : Prop where
  exists_gauge : ∃ w ∈ gaugeGroup J q, ∀ i y,
    ‖gaugeTransform f w (fun i y => B i.succ (t, y)) i y - x i y‖ ≤ ε
  energyDensity_le (y : N) : √(energyDensity (isLocalFrameOn_cylinderFrame hf) B (t, y)) ≤ ε

/-- Let the solution `B` of the equation with the slice term `S` run from the critical point `x k`
to `x l`.  Then either these are the same and `B` has little energy, or twice the charge of `B` and
the difference of the levels `m` add up to at least one. -/
def SliceTerm.IsSteep (S : SliceTerm hf q) (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∀ (O : Set ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a b : ℝ) (k l : κ), IsOpen O →
    a ≤ b → Icc a b ⊆ O → IsConnectionOver J q O B →
    (∀ t ∈ Icc a b, ∀ i y, curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
        S.toFun (fun i y => B i.succ (t, y)) i y = 0) →
    IsNearSlice q hf B (x k) a ε → IsNearSlice q hf B (x l) b ε →
    (k = l ∧ ∫⁻ t in Ioc a b, ∫⁻ y, ENNReal.ofReal (energyDensity
      (isLocalFrameOn_cylinderFrame hf) B (t, y)) ∂frameVolume f ≤ ENNReal.ofReal δ) ∨
    1 - δ ≤ 2 * ((2 * Real.pi ^ 2)⁻¹ * ∫ t in Ioc a b, ∫ y, chargeDensity
      (isLocalFrameOn_cylinderFrame hf) B (t, y) ∂frameVolume f) + m l - m k

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E' ∞ e univ} {s : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  [BoundarylessManifold J N] [CompactSpace N]

/-- **Solutions on a product end** between critical points. -/
theorem SliceTerm.IsSteep.exists_forall {S : SliceTerm hf q} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
    (hS : S.IsSteep x m) (h : IsProductEnd G f e s R j) (hs : Continuous s) (ht : IsTwist e q)
    (ht' : IsTwist f q) {P : Perturbation (I := I) e q} (hP : P.IsEndTerm S s R j fun _ => 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (a b : ℝ) (k l : κ), IsConnection I q A → 0 < a → a ≤ b →
      (∀ z, s z ∈ Icc a b → ∀ i, selfDualCurvature he A i z + P.toFun A i z = 0) →
      IsNearSlice q hf (productForm R j A) (x k) a ε →
      IsNearSlice q hf (productForm R j A) (x l) b ε →
      (k = l ∧ ∫⁻ z in s ⁻¹' Ioc a b, ENNReal.ofReal (energyDensity he A z) ∂frameVolume e ≤
        ENNReal.ofReal δ) ∨
      1 - δ ≤ 2 * ((2 * Real.pi ^ 2)⁻¹ *
        ∫ z in s ⁻¹' Ioc a b, chargeDensity he A z ∂frameVolume e) + m l - m k := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨ε, hε, H⟩ := hS δ hδ
  refine ⟨ε, hε, fun A a b k l hA ha hab h0 hk hl => ?_⟩
  have hd (k x) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x := (hA k).1.mdifferentiable (by simp) _
  have hab0 : Ioc a b ⊆ Ioi 0 := fun t ht => ha.trans ht.1
  have h1 := H (Ioi 0) (productForm R j A) a b k l isOpen_Ioi hab (fun t ht => ha.trans_le ht.1)
    (h.isProductPart.isConnectionOver he ht ht' hA) (fun t hta i y => ?_) hk hl
  · have hc : IntegrableOn (chargeDensity he A) (s ⁻¹' Ioc a b) (frameVolume e) :=
      ((hA.continuous_chargeDensity (he := he)).continuousOn.integrableOn_compact
        (h.isProductPart.isCompact_preimage (K := Icc a b) isCompact_Icc
          fun t ht => ha.trans_le ht.1)).mono_set (preimage_mono Ioc_subset_Icc_self)
    have h2 := h.setLIntegral_eq hf he measurableSet_Ioc hab0 hs.measurable
      (hA.continuous_energyDensity (he := he)).measurable.ennreal_ofReal
    have h3 := (h.setIntegral_eq hf he measurableSet_Ioc hab0 hs.measurable hc).2
    rw [h2, h3]
    refine h1.imp (fun h2 => ⟨h2.1, (le_of_eq ?_).trans h2.2⟩) fun h2 => h2.trans_eq ?_
    · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => lintegral_congr fun y => ?_
      rw [h.energyDensity_productForm hf he (p := (t, y)) (hab0 ht) fun k => hd k _]
    · congr 4
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => integral_congr_ae (.of_forall ?_)
      exact fun y => h.chargeDensity_productForm hf he (p := (t, y)) (hab0 ht) fun k => hd k _
  · have ht0 : 0 < t := ha.trans_le hta.1
    have h2 := h.selfDualCurvature_productForm hf he (p := (t, y)) ht0 (fun k => hd k _) i
    have h3 := hP.toFun_eq i y hA ht0
    rw [one_smul] at h3
    have h4 : ∀ k, selfDualCurvature he A k (j (t, y)) = -P.toFun A k (j (t, y)) := fun k =>
      eq_neg_of_add_eq_zero_left (h0 _ (by rwa [h.height (t, y) ht0]) k)
    simp only [h4, smul_neg, Finset.sum_neg_distrib, h3] at h2
    rw [selfDualCurvature, selfDual] at h2
    exact add_eq_zero_iff_eq_neg.2 h2

end FurtherProofs.PropertyP
