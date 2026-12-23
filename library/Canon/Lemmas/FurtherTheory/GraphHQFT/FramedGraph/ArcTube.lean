/-
Tubes around the arcs of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Normal
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.PositiveFrame
import Canon.Lemmas.Manifold.OutwardFlow
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tubes around arcs

An arc of a framed graph whose framing is a smooth field is the middle line of a tube: from the arc
the tube follows the flow of a field across it and then that of the framing.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.exists_isTangentField_arc`: the field across the arc.
* `FurtherTheory.GraphHQFT.FramedGraph.exists_tube`: the tube.
-/

open Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- The flow of a smooth field tangent to the boundary keeps the boundary. -/
theorem flow_mem_boundary_iff {Θ : ℝ → W.W → W.W}
    (hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × W.W => Θ p.1 p.2))
    (hΘ₀ : ∀ x, Θ 0 x = x) (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (t : ℝ) (x : W.W) :
    Θ t x ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ x ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  have hs : ∀ t, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Θ t) := fun t =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : Diffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) W.W W.W ∞ :=
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hΘa, neg_add_cancel, hΘ₀]
      right_inv := fun x => by rw [← hΘa, add_neg_cancel, hΘ₀]
      contMDiff_toFun := hs t
      contMDiff_invFun := hs (-t) }
  exact ((Φ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm

/-- Two transversal vectors, at the boundary only the second one tangent to it, are completed to a
positive frame by a vector tangent to the boundary. -/
theorem exists_isPositiveFrame {x : W.W} {a b : TangentSpace (𝓡∂ (2 + 1)) x}
    (h : LinearIndependent ℝ ![a, b])
    (hb : x ∈ (𝓡∂ (2 + 1)).boundary W.W → chartCoords a 0 ≠ 0 ∧ chartCoords b 0 = 0) :
    ∃ v : TangentSpace (𝓡∂ (2 + 1)) x,
      (x ∈ (𝓡∂ (2 + 1)).boundary W.W → chartCoords v 0 = 0) ∧ IsPositiveFrame ![v, a, b] := by
  classical
  set A := chartCoords a with hA
  set B := chartCoords b with hB
  set s : ℝ := ((W.orientation.sign x : ℤ) : ℝ) with hs
  have hs₂ : s * s = 1 := by
    rw [hs]
    exact_mod_cast Int.units_coe_mul_self (W.orientation.sign x)
  have hdet : ∀ v : EuclideanSpace ℝ (Fin (2 + 1)), IsPositiveFrame (x := x) ![v, a, b] ↔
      0 < s * (v 0 * (A 1 * B 2 - A 2 * B 1) - v 1 * (A 0 * B 2 - A 2 * B 0) +
        v 2 * (A 0 * B 1 - A 1 * B 0)) := by
    intro v
    rw [IsPositiveFrame, Matrix.det_fin_three]
    have h₁ : (v 0 * A 1 * B 2 - v 0 * A 2 * B 1 - v 1 * A 0 * B 2 + v 1 * A 2 * B 0 +
        v 2 * A 0 * B 1 - v 2 * A 1 * B 0) = (v 0 * (A 1 * B 2 - A 2 * B 1) -
          v 1 * (A 0 * B 2 - A 2 * B 0) + v 2 * (A 0 * B 1 - A 1 * B 0)) := by ring
    rw [← h₁]
    rfl
  have hAB : ![A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2, A 0 * B 1 - A 1 * B 0] ≠ 0 := by
    have h₁ : LinearIndependent ℝ ![A.ofLp, B.ofLp] := by
      refine LinearIndependent.of_comp
        (WithLp.linearEquiv 2 ℝ (Fin (2 + 1) → ℝ)).symm.toLinearMap ?_
      convert (show LinearIndependent ℝ ![A, B] from h) using 1
      ext i : 1
      fin_cases i <;> rfl
    have h₂ := crossProduct_ne_zero_iff_linearIndependent.2 h₁
    rwa [cross_apply] at h₂
  by_cases hx : x ∈ (𝓡∂ (2 + 1)).boundary W.W
  · obtain ⟨ha₀, hb₀⟩ := hb hx
    refine ⟨(WithLp.toLp 2 ![0, -s * A 0 * B 2, s * A 0 * B 1] : EuclideanSpace ℝ (Fin (2 + 1))),
      fun _ => rfl, (hdet _).2 ?_⟩
    have h₁ : 0 < A 0 ^ 2 * (B 1 ^ 2 + B 2 ^ 2) := by
      have h₂ : B 1 ≠ 0 ∨ B 2 ≠ 0 := by
        by_contra! h₃
        exact hAB (by simp [hb₀, h₃.1, h₃.2])
      rcases h₂ with h₂ | h₂ <;> positivity
    refine h₁.trans_eq ?_
    simp [hb₀]
    linear_combination (-A 0 ^ 2 * (B 1 ^ 2 + B 2 ^ 2)) * hs₂
  · refine ⟨(WithLp.toLp 2 ![s * (A 1 * B 2 - A 2 * B 1), s * (A 2 * B 0 - A 0 * B 2),
      s * (A 0 * B 1 - A 1 * B 0)] : EuclideanSpace ℝ (Fin (2 + 1))), fun h => (hx h).elim,
      (hdet _).2 ?_⟩
    have h₁ : 0 < (A 1 * B 2 - A 2 * B 1) ^ 2 + (A 2 * B 0 - A 0 * B 2) ^ 2 +
        (A 0 * B 1 - A 1 * B 0) ^ 2 := by
      by_contra! h₂
      refine hAB ?_
      have h₃ : A 1 * B 2 - A 2 * B 1 = 0 := by nlinarith
      have h₄ : A 2 * B 0 - A 0 * B 2 = 0 := by nlinarith
      have h₅ : A 0 * B 1 - A 1 * B 0 = 0 := by nlinarith
      rw [h₃, h₄, h₅]
      simp
    refine h₁.trans_eq ?_
    simp
    linear_combination (-((A 1 * B 2 - A 2 * B 1) ^ 2 + (A 2 * B 0 - A 0 * B 2) ^ 2 +
        (A 0 * B 1 - A 1 * B 0) ^ 2)) * hs₂

/-- The derivative of a map of space in the direction of a curve. -/
theorem mfderivWithin_apply_curve {T : ℝ × ℝ × ℝ → W.W} {S : Set (ℝ × ℝ × ℝ)} {c : ℝ → ℝ × ℝ × ℝ}
    {γ : ℝ → W.W} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {σ : ℝ} (hs : UniqueDiffOn ℝ s) (hσ : σ ∈ s)
    (hT : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T S (c σ)) (hc : HasDerivAt c v σ)
    (hcS : MapsTo c s S) (hγ : ∀ σ ∈ s, γ σ = T (c σ)) {L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ s σ L) :
    chartCoords (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T S (c σ) v) = L 1 := by
  let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T S (c σ)
  have h₁ := HasMFDerivWithinAt.congr_of_eventuallyEq
    (hT.hasMFDerivWithinAt.comp σ hc.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hcS)
    (eventually_nhdsWithin_of_forall hγ) (hγ σ hσ)
  have h₂ := (hs σ hσ).uniqueMDiffWithinAt.eq h₁ hL
  exact (congrArg D (one_smul ℝ v).symm).trans
    (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) h₂)

namespace FramedGraph

/-- The velocity of an arc is continuous. -/
theorem continuousOn_arcDeriv (Ω : FramedGraph W ι κ) (r : ι) : ContinuousOn
    (fun τ => (⟨Ω.arc r τ, arcDeriv (Ω.arc r) τ⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) (Icc 0 1) := by
  refine ((Ω.contMDiffOn_arc r).continuousOn_tangentMapWithin (by simp)
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn).comp
      (f := fun τ : ℝ => (⟨τ, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) ?_ fun τ hτ => hτ
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun τ : ℝ => (⟨τ, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact h.continuous.continuousOn

/-- A vector that is constant in a chart is continuous. -/
theorem continuousAt_tangentCoordChange (x₀ : W.W) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    ContinuousAt (fun x => (⟨x, tangentCoordChange (𝓡∂ (2 + 1)) x₀ x x v⟩ :
      TangentBundle (𝓡∂ (2 + 1)) W.W)) x₀ := by
  refine (FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin (2 + 1))) _).2
    ⟨continuousAt_id, ?_⟩
  refine (continuousAt_const (y := v)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) x₀] with x hx
  exact ((tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
    (tangentCoordChange_self hx)).symm

/-- There is a smooth field that completes the direction of an arc, run backwards, and the framing
to a positive frame. -/
theorem exists_isTangentField_arc (Ω : FramedGraph W ι κ) (hV : IsTangentField Ω.framing) (r : ι)
    (ht : ∀ e, Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W →
      chartCoords (arcDeriv (Ω.arc r) (1 - level e)) 0 ≠ 0) :
    ∃ X : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x, IsTangentField X ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      IsPositiveFrame ![X (Ω.arc r τ), -arcDeriv (Ω.arc r) τ, Ω.framing (Ω.arc r τ)] := by
  have hemb : Topology.IsClosedEmbedding fun τ : Icc (0 : ℝ) 1 => Ω.arc r τ :=
    (Ω.contMDiffOn_arc r).continuousOn.domRestrict.isClosedEmbedding fun τ τ' h =>
      Subtype.ext (Ω.arc_injective r r τ τ.2 τ' τ'.2 h).2
  let t (x : W.W) : Set (EuclideanSpace ℝ (Fin (2 + 1))) :=
    {v | (x ∈ (𝓡∂ (2 + 1)).boundary W.W → v 0 = 0) ∧ ∀ τ : Icc (0 : ℝ) 1, Ω.arc r τ = x →
      IsPositiveFrame (x := Ω.arc r τ) ![v, -arcDeriv (Ω.arc r) τ, Ω.framing (Ω.arc r τ)]}
  have hconv : ∀ x, Convex ℝ (t x) := by
    intro x v hv v' hv' a b ha hb hab
    refine ⟨fun hx => ?_, fun τ hτ => ?_⟩
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hv.1 hx, hv'.1 hx, smul_zero, smul_zero,
        add_zero]
    · have h₁ := hv.2 τ hτ
      have h₂ := hv'.2 τ hτ
      rw [IsPositiveFrame, Matrix.det_fin_three] at h₁ h₂ ⊢
      have h₃ := (convex_Ioi (0 : ℝ)) h₁ h₂ ha hb hab
      refine lt_of_lt_of_eq h₃ ?_
      simp [chartCoords]
      ring
  have hloc : ∀ x₀, ∃ v, ∀ᶠ x in 𝓝 x₀, tangentCoordChange (𝓡∂ (2 + 1)) x₀ x x v ∈ t x := by
    intro x₀
    by_cases hx₀ : x₀ ∈ range fun τ : Icc (0 : ℝ) 1 => Ω.arc r τ
    · obtain ⟨τ₀, rfl⟩ := hx₀
      have hl : LinearIndependent ℝ ![-arcDeriv (Ω.arc r) τ₀, Ω.framing (Ω.arc r τ₀)] :=
        LinearIndependent.pair_neg_left_iff.2 (Ω.linearIndependent_arc r τ₀ τ₀.2)
      obtain ⟨v, hv, hvp⟩ := exists_isPositiveFrame hl fun hb => by
        refine ⟨neg_ne_zero.2 ?_, hV.apply_zero _ hb⟩
        obtain ⟨e, he⟩ : ∃ e, (τ₀ : ℝ) = 1 - level e := by
          rcases ((Ω.arc_mem_boundary_iff r τ₀ τ₀.2).1 hb).1 with h | h
          · exact ⟨true, by simp [h, level]⟩
          · exact ⟨false, by simp [h, level]⟩
        rw [he] at hb ⊢
        exact ht e hb
      refine ⟨v, ?_⟩
      let u (i : Fin (2 + 1)) (τ : Icc (0 : ℝ) 1) : TangentSpace (𝓡∂ (2 + 1)) (Ω.arc r τ) :=
        ![tangentCoordChange (𝓡∂ (2 + 1)) (Ω.arc r τ₀) (Ω.arc r τ) (Ω.arc r τ) v,
          -arcDeriv (Ω.arc r) τ, Ω.framing (Ω.arc r τ)] i
      have h₁ : ∀ᶠ τ in 𝓝 τ₀, IsPositiveFrame fun i => u i τ := by
        refine eventually_isPositiveFrame (fun i => ?_) ?_
        · fin_cases i
          · exact ContinuousAt.comp (f := fun τ : Icc (0 : ℝ) 1 => Ω.arc r τ) (x := τ₀)
              (continuousAt_tangentCoordChange _ v) hemb.continuous.continuousAt
          · exact (Manifold.continuousOn_tangent_neg
              (Ω.continuousOn_arcDeriv r)).domRestrict.continuousAt
          · exact (hV.contMDiff.continuous.comp hemb.continuous).continuousAt
        · have h₂ : tangentCoordChange (𝓡∂ (2 + 1)) (Ω.arc r τ₀) (Ω.arc r τ₀) (Ω.arc r τ₀) v = v :=
            tangentCoordChange_self (mem_extChartAt_source _)
          convert hvp using 1
          funext i
          fin_cases i
          · exact h₂
          · rfl
          · rfl
      rw [hemb.isInducing.nhds_eq_comap, eventually_comap] at h₁
      filter_upwards [h₁, Manifold.eventually_tangentCoordChange_apply_zero hv] with x hx hx'
      exact ⟨hx', fun τ hτ => hτ ▸ hx τ hτ⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hemb.isClosed_range.isOpen_compl.mem_nhds hx₀] with x hx
      rw [map_zero]
      exact ⟨fun _ => rfl, fun τ hτ => (hx ⟨τ, hτ⟩).elim⟩
  obtain ⟨X, hX, hXt⟩ := Manifold.exists_field_mem (M := W.W) hconv hloc
  exact ⟨X, ⟨hX, fun x hx => (hXt x).1 hx⟩, fun τ hτ => (hXt _).2 ⟨τ, hτ⟩ rfl⟩

/-- **A tube around an arc.** -/
theorem exists_tube (Ω : FramedGraph W ι κ) (hV : IsTangentField Ω.framing) (r : ι)
    (ht : ∀ e, Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W →
      chartCoords (arcDeriv (Ω.arc r) (1 - level e)) 0 ≠ 0) :
    ∃ T : ℝ × ℝ × ℝ → W.W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ T (within univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, T (1 / 2, t, 0) = Ω.arc r (1 - t)) ∧
      (∀ p ∈ within univ, T p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
        Ω.arc r (1 - p.2.1) ∈ (𝓡∂ (2 + 1)).boundary W.W) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        IsPositiveFrame (fun i => mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within univ)
          (1 / 2, t, 0) (coordVector i)) ∧
        mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within univ) (1 / 2, t, 0) (0, 0, 1) =
          Ω.framing (T (1 / 2, t, 0)) := by
  obtain ⟨X, hX, hXp⟩ := Ω.exists_isTangentField_arc hV r ht
  obtain ⟨Θ, hΘ, hΘ₀, hΘi, hΘa⟩ :=
    FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent hV.contMDiff hV.apply_zero
  obtain ⟨θ, hθ, hθ₀, hθi, hθa⟩ :=
    FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent hX.contMDiff hX.apply_zero
  have hmem : ∀ p ∈ within univ, 1 - p.2.1 ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.2 (mem_univ _)], by linarith [hp.1 (mem_univ _)]⟩
  set T : ℝ × ℝ × ℝ → W.W := fun p => Θ p.2.2 (θ (p.1 - 1 / 2) (Ω.arc r (1 - p.2.1))) with hTd
  have hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ T (within univ) := by
    have h₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ × ℝ => Ω.arc r (1 - p.2.1))
        (within univ) := (Ω.contMDiffOn_arc r).comp (f := fun p : ℝ × ℝ × ℝ => 1 - p.2.1)
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 - p.2.1).contMDiff.contMDiffOn hmem
    refine hΘ.comp_contMDiffOn (contDiff_snd.snd.contMDiff.contMDiffOn.prodMk
      (hθ.comp_contMDiffOn (ContMDiffOn.prodMk ?_ h₁)))
    exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 - 1 / 2).contMDiff.contMDiffOn
  refine ⟨T, hT, fun t _ => by simp [hTd, hΘ₀, hθ₀], fun p _ => ?_, fun t ht => ?_⟩
  · rw [flow_mem_boundary_iff hΘ hΘ₀ hΘa, flow_mem_boundary_iff hθ hθ₀ hθa]
  · have hp : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ within univ := ⟨fun _ => ht.1, fun _ => ht.2⟩
    have hT₀ : T (1 / 2, t, 0) = Ω.arc r (1 - t) := by simp [hTd, hΘ₀, hθ₀]
    have hτ := hmem _ hp
    have hD := (hT _ hp).mdifferentiableWithinAt (by simp)
    let D (v : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) := chartCoords
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within univ) (1 / 2, t, 0) v)
    have hw : ∀ {s z : ℝ}, (s, t, z) ∈ within univ := ⟨fun _ => ht.1, fun _ => ht.2⟩
    have hcc : ∀ (V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x) {x y : W.W}, x = y →
        chartCoords (V x) = chartCoords (V y) := by
      rintro V x _ rfl
      rfl
    have h₀ : D (1, 0, 0) = chartCoords (X (Ω.arc r (1 - t))) := by
      refine (mfderivWithin_apply_curve (c := fun σ => (σ, t, 0)) uniqueDiffOn_univ (mem_univ _) hD
        ((hasDerivAt_id _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
        (fun _ _ => hw) (fun σ _ => ?_)
        ((hθi (Ω.arc r (1 - t))).comp_add (-(1 / 2)) (1 / 2)).hasMFDerivWithinAt).trans ?_
      · simp [hTd, hΘ₀, sub_eq_add_neg]
      · exact (one_smul ℝ _).trans (hcc X (by simp [hθ₀]))
    have h₁ : D (0, 1, 0) = chartCoords (-arcDeriv (Ω.arc r) (1 - t)) := by
      have h₂ := (((Ω.contMDiffOn_arc r _ hτ).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt).comp t (((hasDerivAt_id t).const_sub
          1).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Icc 0 1))
            fun σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      refine (mfderivWithin_apply_curve (c := fun σ => (1 / 2, σ, 0))
        (uniqueDiffOn_Icc zero_lt_one) ht hD
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
        (fun σ hσ => ⟨fun _ => hσ.1, fun _ => hσ.2⟩) (fun σ _ => ?_) h₂).trans ?_
      · simp [hTd, hΘ₀, hθ₀]
      · let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
          mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (Ω.arc r) (Icc 0 1) (1 - t)
        change A ((1 : ℝ) • (-1 : ℝ)) = -A 1
        rw [one_smul, map_neg]
    have h₂ : D (0, 0, 1) = chartCoords (Ω.framing (Ω.arc r (1 - t))) := by
      refine (mfderivWithin_apply_curve (c := fun σ => (1 / 2, t, σ)) uniqueDiffOn_univ (mem_univ _)
        hD ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
        (fun _ _ => hw) (fun σ _ => ?_) (hΘi (Ω.arc r (1 - t)) 0).hasMFDerivWithinAt).trans ?_
      · simp [hTd, hθ₀]
      · exact (one_smul ℝ _).trans (hcc Ω.framing (hΘ₀ _))
    refine ⟨?_, ?_⟩
    · have h := hXp (1 - t) hτ
      rw [IsPositiveFrame] at h ⊢
      rw [hT₀]
      convert h using 4
      refine funext fun i => congrArg WithLp.ofLp ?_
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    · rw [hT₀]
      exact h₂

end FramedGraph

end FurtherTheory.GraphHQFT
