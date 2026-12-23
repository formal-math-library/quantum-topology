/-
An exact propagator for which the boundary operator does not annihilate the state.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.SeamState

/-!
# An exact propagator

On a four-manifold with two parts of the boundary there is an exact form on the pairs of points,
with the boundary conditions of a propagator, for which the boundary operator does not annihilate
the state of BF theory for the rotations.

## Main results

* `FurtherProofs.SeamWheel.exists_boundaryDeRham_ne_zero`: **the form.**
-/

open BVBFV Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The sign of the coordinates is constant near `s` and `t`. -/
theorem exists_straightSign_eq (Q : PolarisedManifold 3) (s t : Q.N) :
    ∃ U ∈ 𝓝 (Q.incl s), ∃ V ∈ 𝓝 (Q.incl t), ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ v ∈ straightRegion Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t,
        (∀ u, pointAt Q s t v (Sum.inl u) ∈ U) → (∀ j, pointAt Q s t v (Sum.inr j) ∈ V) →
          straightSign Q (fun _ : Fin 3 => Q.incl s) (fun _ : Fin 3 => t) v = σ := by
  set φ := extChartAt (𝓡∂ (3 + 1)) (Q.incl s)
  set ψ := extChartAt (𝓡∂ (3 + 1)) (Q.incl t)
  set v₀ := straightBase Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_straightSign_eq
    (straightBase_mem_region Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t))
  refine ⟨{x | dist (φ x) (φ (Q.incl s)) < r}, ?_,
    {x | dist (horizontalProj 3 (ψ x)) (horizontalProj 3 (ψ (Q.incl t))) < r}, ?_,
      straightSign Q (fun _ : Fin 3 => Q.incl s) (fun _ : Fin 3 => t) v₀, fun h0 => ?_,
        fun v hv h1 h2 => h ⟨?_, hv⟩⟩
  · exact (continuousAt_extChartAt (Q.incl s)).eventually (Metric.ball_mem_nhds _ hr)
  · exact ((horizontalProj 3).continuous.continuousAt.comp
      (continuousAt_extChartAt (Q.incl t))).eventually (Metric.ball_mem_nhds _ hr)
  · have h1 := abs_straightSign (P := Q) (x₀ := fun _ : Fin 3 => Q.incl s)
      (y₀ := fun _ : Fin 3 => t) v₀
    rw [h0, abs_zero] at h1
    exact zero_ne_one h1
  · refine max_lt ((dist_pi_lt_iff hr).2 fun u => ?_) ((dist_pi_lt_iff hr).2 fun j => ?_)
    · have h3 : φ (pointAt Q s t v (Sum.inl u)) = v.1 u := φ.right_inv (hv.1 u)
      rw [← h3]
      exact h1 u
    · have h3 : horizontalProj 3 (ψ (pointAt Q s t v (Sum.inr j))) = v.2 j := by
        rw [pointAt, straightPoint, straightPoint_eq hv]
        refine (congrArg (horizontalProj 3) (ψ.right_inv (hv.2 j))).trans ?_
        rw [horizontalProj_eq_horizontalPart, horizontalPart_horizontalLift]
      rw [← h3]
      have h4 := h2 j
      rw [mem_ofPred_eq, horizontalProj_eq_horizontalPart (ψ (Q.incl t))] at h4
      exact h4

/-- **An exact propagator for which the boundary operator does not annihilate the state.** -/
theorem exists_boundaryDeRham_ne_zero {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {B : Basis (Fin 3) ℝ 𝔤} (hB : ∀ i j k, B.repr ⁅B j, B k⁆ i = letterSign i j k)
    {Q : PolarisedManifold 3} {s t : Q.N} (hs : s ∈ Q.bPart) (ht : t ∈ Q.aPart)
    {G : GaugeData 3 Q.M Q.N} (hincl : G.incl = Q.incl) (hA : G.aPart = Q.aPart) :
    ∃ lam : Q.PairForm 2, IsSmoothOnTwoPoints Q lam ∧ VanishesOnParts Q univ lam ∧
      let G₁ : GaugeData 3 Q.M Q.N :=
        { G with eta := Manifold.extDeriv ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) lam }
      ∃ (q : Fin 3 → ℕ) (α : ∀ a, sideForms 3 Q.N G₁.aPart (q a)),
        (∀ a a', a ≠ a' → ∀ y, (∀ᶠ z in 𝓝 y, (α a).1 z = 0) ∨ ∀ᶠ z in 𝓝 y, (α a').1 z = 0) ∧
        PowerSeries.coeff 3 (boundaryDeRhamOperator G₁ (feynmanState (Interaction.bf 3 Q.M B) G₁
          Q.orientation Q.boundaryOrientation) (threeFields G₁ id q α)) ≠ 0 := by
  obtain ⟨U, hU, V, hV, σ, hσ₀, hσ⟩ := exists_straightSign_eq Q s t
  have ht' : (extChartAt (𝓡 3) t).source ∩ Q.aPart ∈ 𝓝 t :=
    inter_mem (extChartAt_source_mem_nhds t) (Q.isClopen_aPart.isOpen.mem_nhds ht)
  rw [Q.isBoundary.2.1.isInducing.nhds_eq_comap, mem_comap] at ht'
  obtain ⟨V', hV', hVt⟩ := ht'
  obtain ⟨c, c', a, b, ha, hb, hab, hbV, lam, hlam, hparts, hd⟩ :=
    exists_seamForm hs ht hU (inter_mem hV hV')
  let G₁ : GaugeData 3 Q.M Q.N :=
    { G with eta := Manifold.extDeriv ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) lam }
  have h : IsSeam Q G₁ s t c c' a b := ⟨hincl, ha, hb, fun x hx => (hab x hx).2, hd⟩
  have heta : IsSmoothOnTwoPoints Q G₁.eta := isSmoothOnTwoPointsIn_univ_iff.1
    (IsSmoothOnTwoPointsIn.extDeriv isOpen_univ (isSmoothOnTwoPointsIn_univ_iff.2 hlam))
  have hbt : ∀ y, ‖b (Q.incl y)‖ < 1000 → y ∈ (extChartAt (𝓡 3) t).source ∩ Q.aPart :=
    fun y hy => hVt (hbV _ hy).2
  obtain ⟨α₀, α₁, α₂, δ₀, δ₁, δ₂, ε, hε, hdis, h0, h1, h2, hδ₀, hδ₁, hδ₂, hF⟩ :=
    exists_boundaryFields hb (fun z hz => not_lt.1 fun hz' => hz (hbt z hz').2) G₁ hA id
  have f0 : ∀ y, 1000 ≤ ‖b (Q.incl y)‖ → α₀.1 y = 0 := fun y hy =>
    ContinuousAlternatingMap.ext fun v => (h0 y v).trans (slopeBox_eq_zero hy)
  have f1 : ∀ y, 1000 ≤ ‖b (Q.incl y)‖ → α₁.1 y = 0 := fun y hy =>
    ContinuousAlternatingMap.ext fun v => (h1 y v).trans (slopeBox_eq_zero hy)
  have f2 : ∀ y, 1000 ≤ ‖b (Q.incl y)‖ → α₂.1 y = 0 := fun y hy =>
    by_contra fun h' => h2 y h' ((box_eq_zero hy).2.1 2)
  refine ⟨lam, hlam, hparts, _, tripleForms α₀ α₁ α₂, hdis, hF _ ?_ ?_ ?_⟩
  · refine h.coeff_feynmanState_eq_zero B heta (fun y hy => (hbt y hy).1) id (j := 0)
      (fun i y hy => ?_) (by decide) hδ₀
    match i with
    | 0 => exact by_contra fun h' => (hδ₀ y h').1 (slopeBox_eq_zero hy)
    | 1 => exact f1 y hy
    | 2 => exact f2 y hy
  · refine h.coeff_feynmanState_eq_zero B heta (fun y hy => (hbt y hy).1) id (j := 1)
      (fun i y hy => ?_) (by decide) hδ₁
    match i with
    | 0 => exact f0 y hy
    | 1 => exact by_contra fun h' => (hδ₁ y h').1 (slopeBox_eq_zero hy)
    | 2 => exact f2 y hy
  · exact h.coeff_feynmanState_ne_zero heta (fun y hy => (hbt y hy).1) hσ₀ (fun v hv hn =>
      hσ v hv.1.1 (fun u => (hab _ (hn.1 u)).1) fun j => (hbV _ (hn.2 j)).1) hB hε h0 h1 hδ₂

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
