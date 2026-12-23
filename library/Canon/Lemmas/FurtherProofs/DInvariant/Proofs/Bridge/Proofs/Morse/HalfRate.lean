import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Export.Manifold.DiagonalQuadratic

/-!
# Half of a field of rate two

If the field `X` is the gradient of `f` in Morse coordinates at each of its zeros, so that it has
rate two there, then half of it is a gradient-like field of rate one, whose flow is the flow of
`X` at half speed and whose linear zeros have for index the Morse index of `f`.

## Main results

* `FurtherProofs.DInvariant.Manifold.morseIndexB_eq_of_isMorseChart`
-/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A chart of the maximal atlas is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt_chart {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {p : M} (hp : p ∈ χ.source) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ χ p :=
  ⟨{ toPartialEquiv := χ.toPartialEquiv
     open_source := χ.open_source
     open_target := χ.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hχ
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hχ }, hp, fun _ _ => rfl⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a Morse chart the Morse index is the number of negative squares. -/
theorem morseIndexB_eq_of_isMorseChart {p : M} {i : ℕ} (hi : i ≤ n)
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsMorseChart f p i χ) :
    morseIndexB (𝓡 n) f p = i := by
  obtain ⟨hχ, hp, h0, hf⟩ := h
  have hd := isLocalDiffeomorphAt_chart hχ hp
  let w : Fin n → ℝ := fun l => morseSign i l
  have hw : ∀ l, w l ≠ 0 := fun l => by rcases morseSign_eq_or i l with h | h <;> simp [w, h]
  let q := Export.Manifold.DiagQuadratic.quad w
  have hq : ContDiff ℝ ∞ fun y => f p + q y :=
    contDiff_const.add (Export.Manifold.DiagQuadratic.contDiff_quad w)
  have hq0 : fderiv ℝ q 0 = 0 := ((isCriticalPoint_iff_fderiv).1
    ((Export.Manifold.DiagQuadratic.isCriticalPoint_quad_iff w hw 0).2 rfl)).2
  rw [morseIndex_of_eventuallyEq_comp (g := fun y => f p + q y) (ι := χ)
    BoundarylessManifold.isInteriorPoint (hd.contMDiffAt.of_le (by norm_cast))
    (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
    (hq.contDiffAt.of_le (by norm_cast)) (by rw [h0, fderiv_const_add, hq0])
    (Filter.eventually_of_mem (χ.open_source.mem_nhds hp) fun x hx => by
      simp [q, w, hf x hx, Export.Manifold.DiagQuadratic.quad_apply])]
  rw [show fderiv ℝ (fun y => f p + q y) = fderiv ℝ q from
      funext fun y => fderiv_const_add (f p), h0,
    ← morseIndex_eq_sigNeg_fderiv,
    Export.Manifold.DiagQuadratic.morseIndexB_quad]
  have : {l : Fin n | w l < 0} = range (Fin.castLE hi) := by
    rw [Fin.range_castLE]
    ext l
    by_cases hl : (l : ℕ) < i <;> simp [w, morseSign, hl]
  rw [this, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hi), ncard_univ,
    Nat.card_fin]

end FurtherProofs.DInvariant.Manifold

end
