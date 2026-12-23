/-
Values of fillings with renamed balls.
-/
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.TwoHandle.Inverse
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy

/-!
# Renamed balls keep values

Two fillings with the same surface and, through a renumbering that keeps the order, the same
balls have the same values.

## Main results

* `Lasagna.HandleChart.HasValue.of_renamed`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T} {A : Theory.{v} R N} {ι ι' : Type} [Fintype ι]
  [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {Ls : ι → SphereLink} {Ls' : ι' → SphereLink}

omit [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] in
/-- A label seen as a label of an equal link, as a transport by the identity. -/
theorem label_congr (A : Theory.{v} R N) {K K' : SphereLink} (hK : K' = K) {p p' : ℤ × ℤ}
    (hp : p' = p) {x : A.space K p} {x' : A.space K' p'} (hx : HEq x' x)
    (h : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))
    (h' : K.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K') :
    DirectSum.of (fun q => A.space K' q) p' x' =
      DirectSum.of (fun q => A.space K' q) p (A.transport _ h K K' h' p x) := by
  subst hK hp
  cases hx
  exact A.of_transport_refl h h' _ _

namespace HandleChart

/-- **Renamed balls keep values.** -/
theorem HasValue.of_renamed (e : ι ≃ ι') (he : StrictMono e)
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'} (hL : ∀ i, Ls' (e i) = Ls i)
    (hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F'.ball (e i)).toFun p = (F.ball i).toFun p)
    (hS : F'.surface = F.surface) {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ}
    {v : ∀ i, A.space (Ls i) (d i)} {v' : ∀ i, A.space (Ls' i) (d' i)}
    (hd : ∀ i, d' (e i) = d i) (hv : ∀ i, HEq (v' (e i)) (v i)) {x}
    (h : H.HasValue A F' d' v' x) : H.HasValue A F d v x := by
  obtain ⟨k, r, D', G', ⟨ψ, hψ, htr⟩, hD', rfl⟩ := h
  have himg : ∀ i, (F'.ball (e i)).image = (F.ball i).image := fun i =>
    image_congr fun p hp => hball i p hp
  obtain ⟨G, hG, -, -⟩ := F.exists_isIsotopyTo hψ.1 hψ.2.1 hψ.2.2.1
  have hFG : H.TransverseIsotopic F G := ⟨ψ, hG, fun u hu => ⟨fun i => by
    show Disjoint (ψ u '' (F.ball i).image) _
    rw [← himg i]; exact (htr u hu).1 (e i), hS ▸ (htr u hu).2⟩⟩
  let D : Diagram Ls (cable T k) :=
    { ball := fun i => D'.ball (e i)
      surface := D'.surface
      disjoint' := fun i j hij => D'.disjoint' (e.injective.ne hij)
      inter_image' := fun i => hL i ▸ D'.inter_image' (e i)
      crosses' := fun i => hL i ▸ D'.crosses' (e i)
      image_subset' := fun i => D'.image_subset' (e i)
      carrier_subset' := D'.carrier_subset'
      crosses_standard' := D'.crosses_standard'
      boundary_eq' := by
        rw [D'.boundary_eq', ← e.surjective.iUnion_comp]
        simp only [hL] }
  obtain ⟨hr, hDb, hDc, hDf, hDn⟩ := hD'
  have hD : H.IsStandard r D G := by
    refine ⟨hr, fun i p hp => ?_, ?_, ?_, ?_⟩
    · rw [← hG.2.2.2.1 i p hp, ← hball i p hp, hψ.2.2.2.1 (e i) p hp, hDb (e i) p hp]
    · rw [← hG.2.2.2.2.1, ← hS, hψ.2.2.2.2.1]; exact hDc
    · rw [← hG.2.2.2.2.2.1, ← hS, hψ.2.2.2.2.2.1]; exact hDf
    · rw [← hG.2.2.2.2.2.2, ← hS, hψ.2.2.2.2.2.2]; exact hDn
  have hpres : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :=
    Manifold.Orientation.preserves_diffeomorph_refl _
  have hmap : ∀ i, (Ls i).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (Ls' (e i)) := fun i => by
    rw [hL]
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  have hC : IsCarriedTo (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) e
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      D.ball Ls D.surface D'.ball Ls' D'.surface := by
    refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => rfl, fun _ => hpres, hmap⟩ <;>
      simp [D, Diffeomorph.coe_refl, tangentMap_id]
  refine ⟨k, r, D, G, hFG, hD, ?_⟩
  refine (cabledValue_natural D D' _ e _ hC (Manifold.Orientation.preserves_diffeomorph_refl _)
    (image_id _) (fun _ => rfl) d d' v v' fun i => ?_).trans
      (by rw [koszulSign_of_strictMono he, Units.val_one, one_smul])
  exact label_congr A (hL i) (hd i) (hv i) _ _

end HandleChart

end Lasagna

end
