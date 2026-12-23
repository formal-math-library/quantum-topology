/-
Change of the tube of a 2-handlebody with smooth corners.
-/
import Canon.Lemmas.Kirby.SmoothTwoHandlebody
import Canon.Lemmas.Kirby.TwoHandlebodyTransfer

/-!
# Change of the tube of a 2-handlebody with smooth corners

A diffeomorphism of `ℝ⁴` that keeps the norms and carries one tube onto another, the coordinates of
the handles moved by linear isometries, carries the maps of a 2-handlebody with smooth corners to
such maps for the other tube.

## Main results

* `Kirby.IsSmoothTwoHandlebodyData.exists_transfer`: this transfer.
* `Kirby.IsSmoothTwoHandlebodyData.exists_of_isotopicB`: transfer to every tube with the same
  framings of an isotopic link, its components possibly renumbered and reversed.
-/

open Metric Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

/-- The linear map `(z, w) ↦ (α z, β w)` of `ℝ⁴ = ℂ²`. -/
def partsMap (α β : ℂ ≃ₗᵢ[ℝ] ℂ) : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  toR4.symm.trans ((α.toContinuousLinearEquiv.prodCongr β.toContinuousLinearEquiv).trans toR4)

/-- The map of the two parts in the coordinates. -/
theorem partsMap_toR4 (α β : ℂ ≃ₗᵢ[ℝ] ℂ) (q : ℂ × ℂ) :
    partsMap α β (toR4 q) = toR4 (α q.1, β q.2) := by simp [partsMap]

/-- The map of the two parts keeps the norms. -/
theorem norm_partsMap (α β : ℂ ≃ₗᵢ[ℝ] ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖partsMap α β x‖ = ‖x‖ := by
  obtain ⟨q, rfl⟩ := toR4.surjective x
  rw [partsMap_toR4, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toR4_sq, norm_toR4_sq]
  simp

/-- The coordinates of the rounded handle commute with isometries of the two parts. -/
theorem handlePoint_isometry (α β : ℂ ≃ₗᵢ[ℝ] ℂ) (q : ℂ × ℂ) :
    DualHandles.handlePoint (α q.1, β q.2) = partsMap α β (DualHandles.handlePoint q) := by
  simp only [DualHandles.handlePoint, DualHandles.ballScale, DualHandles.coreMap,
    DualHandles.blendMap, partsMap_toR4, map_smul, norm_smul, LinearIsometryEquiv.norm_map]

/-- A linear map that keeps the norms keeps the neighbourhoods in the closed ball. -/
theorem map_partsMap_nhdsWithin (α β : ℂ ≃ₗᵢ[ℝ] ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    map (partsMap α β) (𝓝[closedBall 0 1] x) = 𝓝[closedBall 0 1] (partsMap α β x) := by
  have h := (partsMap α β).toHomeomorph.isEmbedding.map_nhdsWithin_eq (closedBall 0 1) x
  rw [show (partsMap α β).toHomeomorph '' closedBall 0 1 = closedBall 0 1 from ?_] at h
  · exact h
  · ext y
    obtain ⟨z, rfl⟩ := (partsMap α β).surjective y
    rw [mem_closedBall_zero_iff, norm_partsMap, ← mem_closedBall_zero_iff]
    exact (partsMap α β).injective.mem_set_image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W} {m n : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube K} {φ : Trace (attachingMap T) ≃ₜ W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {h : Fin n → EuclideanSpace ℝ (Fin 4) → W}

/-- **Change of the tube.**  A diffeomorphism of `ℝ⁴` that keeps the norms and carries the tube
`T'` onto the renumbered tube `T`, the coordinates of the solid tori moved by linear isometries,
carries maps of a 2-handlebody with smooth corners for `T` to such maps for `T'`. -/
theorem IsSmoothTwoHandlebodyData.exists_transfer (hd : IsSmoothTwoHandlebodyData o T φ g h)
    (T' : Knot.Tube K') (e : Fin m ≃ Fin n)
    {Ψ Ψ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨ' : ContDiff ℝ ∞ Ψ') (hl : LeftInverse Ψ' Ψ)
    (hr : RightInverse Ψ' Ψ) (hn : ∀ x, ‖Ψ x‖ = ‖x‖) (hdet : ∀ x, 0 < (fderiv ℝ Ψ' x).det)
    (α β : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ)
    (hT : ∀ k (a : Circle) (b : ℂ), ‖b‖ ≤ 1 →
      Ψ' (T' k (Complex.arg (a : ℂ), b) : EuclideanSpace ℝ (Fin 4)) =
        T (e k) (Complex.arg (α k a), β k b)) :
    ∃ φ' : Trace (attachingMap T') ≃ₜ W, IsSmoothTwoHandlebodyData o T' φ' (g ∘ Ψ')
      fun k => h (e k) ∘ partsMap (α k) (β k) := by
  obtain ⟨hd, hgd, hhd⟩ := hd
  have hn' : ∀ x, ‖Ψ' x‖ = ‖x‖ := fun x => by conv_rhs => rw [← hr x, hn]
  obtain ⟨φ', h'⟩ := hd.exists_transfer T' e hΨ hΨ' hl hr hn hdet α β hT
  refine ⟨φ', ?_, fun p hp => (hgd (Ψ' p) (by simpa [hn'] using hp)).comp_source hΨ'
    (bijective_fderiv_of_inverse hΨ' hΨ hr hl p) fun x hx => by simpa [hn'] using hx,
    fun k q hq => ?_⟩
  · convert! h' using 3 with k q
    exact congrArg (h (e k)) (handlePoint_isometry (α k) (β k) q).symm
  · have h1 := hhd (e k) (α k q.1, β k q.2) (by simpa using hq)
    rw [handlePoint_isometry, ← map_partsMap_nhdsWithin, eventually_map] at h1
    filter_upwards [h1] with p hp
    refine ⟨hp.1.comp_source (partsMap (α k) (β k)).contDiff
      (by rw [(partsMap (α k) (β k)).fderiv]; exact (partsMap (α k) (β k)).bijective)
      fun x hx => by simpa [norm_partsMap] using hx, ?_⟩
    rw [← Filter.map_map, map_partsMap_nhdsWithin, hp.2]
    rfl

/-- **Maps of a 2-handlebody with smooth corners depend only on the framed link up to isotopy.**
Let `K'` be isotopic to `K` with its components renumbered by `e` and reversed by `ε`, and let the
parallels of a tube `T'` of `K'` link the components as often as those of the tube `T` of `K`.  Then
maps for `T` give maps for `T'`, on the same manifold. -/
theorem IsSmoothTwoHandlebodyData.exists_of_isotopicB (hd : IsSmoothTwoHandlebodyData o T φ g h)
    (T' : Knot.Tube K') (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (hiso : ((K.sublink e.toEmbedding).reorient ε).IsotopicB K')
    (hlk : ∀ k, (T'.corePair k).sphereLinkingNumber 0 1 =
      (T.corePair (e k)).sphereLinkingNumber 0 1) :
    ∃ (φ' : Trace (attachingMap T') ≃ₜ W) (g' : EuclideanSpace ℝ (Fin 4) → W)
      (h' : Fin m → EuclideanSpace ℝ (Fin 4) → W), IsSmoothTwoHandlebodyData o T' φ' g' h' := by
  obtain ⟨Ψ, Ψ', α, β, hΨ, hΨ', hl, hr, hn, hdet, hT⟩ := exists_ballMap T T' e ε hiso hlk
  obtain ⟨φ', h'⟩ := hd.exists_transfer T' e hΨ hΨ' hl hr hn hdet α β hT
  exact ⟨φ', _, _, h'⟩

end Kirby

end
