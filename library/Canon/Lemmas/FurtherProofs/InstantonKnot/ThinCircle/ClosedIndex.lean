/-
The index on a closed manifold which consists of a tube about a circle and a part of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ClosedPrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.FlatCount
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides

/-!
# The index for a filled cylinder

Four manifolds consist of the same parts, as in the excision of the index.  The second one is
closed, its lower part is a tube about a circle and its upper part is that of a cylinder, and the
bundles over both parts are flat.  Then the index of the deformation operator over the second
manifold is not positive.

## Main result

* `FurtherProofs.InstantonKnot.IsBundlePasting.index_nonpos`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [IsManifold I₁ ∞ N₁] {T₁ : MetricFrame I₁ N₁ 4} {F₁ : MetricBundle T₁ ℍ[ℝ]}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z]
  [IsManifold (𝓡 4) ∞ Z] [T2Space Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {T₂ : MetricFrame (𝓡 4) Z 4} {F₂ : QuaternionBundle T₂}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {T₃ : MetricFrame (𝓡 3) Y 3}
  {F₃ : QuaternionBundle T₃}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [IsManifold (𝓡 4) ∞ L] {T₄ T' : MetricFrame (𝓡 4) L 4} {F₄ : QuaternionBundle T₄}
  {h₁ : N₁ → ℝ} {h₂ : Z → ℝ} {h₃ : ℝ × Y → ℝ} {h₄ : L → ℝ}
  {lower₁₃ : OpenPartialHomeomorph N₁ (ℝ × Y)} {lower₂₄ : OpenPartialHomeomorph Z L}
  {upper₁₄ : OpenPartialHomeomorph N₁ L} {upper₂₃ : OpenPartialHomeomorph Z (ℝ × Y)}
  {ℓ c ρ s R : ℝ} {U : FlatTube T' ℓ c (-1) ρ}

/-- **The index is not positive** if the lower part is a flat tube about a circle, and the upper one
is that of a cylinder. -/
theorem IsBundlePasting.index_nonpos (P : IsBundlePasting F₁ F₂.toMetricBundle
      F₃.cylinder.toMetricBundle F₄.toMetricBundle h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃)
    (hc : c ≠ 0) (hsρ : s ≤ ρ) (hUs : ∀ v, ‖v.2‖ < s → h₄ (U.map v) < 1)
    (hU : ∀ p, h₄ p ≤ 1 / 2 → p ∈ U.map '' {v | ‖v.2‖ < s})
    (hn : ∃ p, h₄ p < 0) (h0 : IsPreconnected {q | h₃ q < 0}) (hR : ∀ t y, t < R → h₃ (t, y) < 0)
    (f₃ : ∀ q, -1 < h₃ q → ∀ i j, F₃.cylinder.curvatureMap i j q = 0)
    (f₄ : ∀ p, h₄ p < 1 → ∀ i j, F₄.curvatureMap i j p = 0) :
    (F₂.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index ≤ 0 := by
  have h24 {x : Z} : x ∈ lower₂₄.source ↔ h₂ x < 1 := by rw [P.isLowerPart₂₄.source_eq]; rfl
  have h24' {p : L} : p ∈ lower₂₄.target ↔ h₄ p < 1 := by rw [P.isLowerPart₂₄.target_eq]; rfl
  -- the bundle is flat
  have hflat (i j : Fin 4) (x : Z) : F₂.curvatureMap i j x = 0 := by
    by_cases hx : h₂ x < 1
    · rw [P.isIdentification₂₄.curvatureMap_eq (h24.2 hx),
        f₄ _ ((P.isLowerPart₂₄.apply_eq x hx).trans_lt hx)]
    · have hx' : -h₂ x < 1 := by linarith
      have h1 : x ∈ upper₂₃.source := by
        rw [P.isLowerPart₂₃.source_eq]
        exact hx'
      have h2 := P.isLowerPart₂₃.apply_eq x hx'
      rw [P.isIdentification₂₃.curvatureMap_eq h1, f₃ _ (by linarith)]
  -- the cover of the tube
  let X := {v : ℝ × EuclideanSpace ℝ (Fin 3) | ‖v.2‖ < s}
  have hX : IsOpen X := isOpen_lt continuous_snd.norm continuous_const
  have hXc : Convex ℝ X := by
    simpa [X, preimage, mem_ball_zero_iff] using
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) s).linear_preimage
        (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  have hXρ (v : X) : v.1 ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), lt_of_lt_of_le v.2 hsρ⟩
  have hXt (v : X) : U.map v.1 ∈ lower₂₄.target := h24'.2 (hUs v.1 v.2)
  obtain ⟨p, hp⟩ := hn
  obtain ⟨v₀, hv₀, rfl⟩ := hU p (by linarith)
  have h1 : ContractibleSpace X := hXc.contractibleSpace ⟨v₀, hv₀⟩
  have h2 : LocallyPathConnectedSpace X := hX.locallyPathConnectedSpace
  let f (v : X) : Z := lower₂₄.symm (U.map v)
  let r (v : X) : X := ⟨(v.1.1 + ℓ, v.1.2), v.2⟩
  have hlf (v : X) : lower₂₄ (f v) = U.map v := lower₂₄.right_inv (hXt v)
  refine QuaternionBundle.index_imaginaryForms_nonpos_of_monodromy (f := f) (r := r)
    finrank_euclideanSpace_fin hflat ?_ ?_ ?_ ?_ ?_ ⟨v₀, hv₀⟩ ?_
  · exact continuous_iff_continuousAt.2 fun v => (lower₂₄.symm.continuousAt (hXt v)).comp
      (f := fun v : X => U.map v)
      ((U.contMDiffAt_map (hXρ v)).continuousAt.comp continuousAt_subtype_val)
  · refine IsOpenMap.of_nhds_le fun v => ge_of_eq ?_
    rw [show f = lower₂₄.symm ∘ U.map ∘ Subtype.val from rfl, ← map_map, ← map_map,
      hX.isOpenEmbedding_subtypeVal.map_nhds_eq, U.map_nhds hc (hXρ v),
      lower₂₄.symm.map_nhds_eq (hXt v)]
    rfl
  · exact ((continuous_fst.comp continuous_subtype_val).add continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val) |>.subtype_mk _
  · refine funext fun v => congrArg lower₂₄.symm ?_
    simpa using U.map_add_period (hXρ v) 1
  · intro u hu v w hvw
    have h3 : U.map v.1 = U.map w.1 := by rw [← hlf, hvw, hlf]
    obtain ⟨h4, n, h5⟩ := (U.map_eq_iff (hXρ v) (hXρ w)).1 h3
    have h6 : Function.Periodic (fun t => u ⟨(t, v.1.2), v.2⟩) ℓ := fun t =>
      congrFun hu ⟨(t, v.1.2), v.2⟩
    refine (h6.int_mul n v.1.1).symm.trans (congrArg u (Subtype.ext (Prod.ext h5.symm h4)))
  · intro a t ha hd ht
    obtain ⟨σ, hσ, hσa, hσt⟩ := MetricBundle.exists_gradient_eq_of_lowerPart (s := t)
      (F' := F₃.toMetricBundle) P.isLowerPart₂₃ P.isIdentification₂₃ P.contMDiff₂
      P.contMDiff₃.continuous h0 (fun t ht y => hR t y ht) hflat ha hd fun x hx => by
        have hx' : h₂ x < 1 := by linarith
        obtain ⟨v, hv, hvx⟩ := hU (lower₂₄ x) ((P.isLowerPart₂₄.apply_eq x hx').trans_le hx)
        have h3 : f ⟨v, hv⟩ = x := (congrArg lower₂₄.symm hvx).trans (lower₂₄.left_inv (h24.2 hx'))
        exact h3 ▸ ht ⟨v, hv⟩
    refine ⟨σ, hσ, hσa, hσt _ ?_⟩
    have h3 := P.isLowerPart₂₄.apply_eq (f ⟨v₀, hv₀⟩) (h24.1 (lower₂₄.map_target (hXt ⟨v₀, hv₀⟩)))
    rwa [← h3, hlf]

end FurtherProofs.InstantonKnot
