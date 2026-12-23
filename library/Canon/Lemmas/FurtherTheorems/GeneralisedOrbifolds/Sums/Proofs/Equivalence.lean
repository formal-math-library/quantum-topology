/-
Equivalences of bordisms keep the maps of coloured systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Naturality
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation

/-!
# Coloured systems in equivalent bordisms

A homeomorphism of bordisms that keeps the ends carries a coloured system of tetrahedra to one with
the same map.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_of_isReindex`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB Set DefectTQFT TetraSystem SurgeryHQFT
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {S S' : DecoratedSurface C} {V V' : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {T' : TetraSystem V'.carrier ((𝓡∂ (2 + 1)).boundary V'.carrier)}

/-- **A homeomorphism that keeps the ends keeps the map of a coloured system.** -/
theorem isGraphMap_of_isReindex (hZ : IsGraphFunctor obj map μ ε) (Φ : V.carrier ≃ₜ V'.carrier)
    (hΦ : Φ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier)
    (hin : ∀ y, Φ (V.inEnd y) = V'.inEnd y) (hout : ∀ y, Φ (V.outEnd y) = V'.outEnd y)
    {σ : Fin T.card ≃ Fin T'.card} (hσ : IsReindex (T.map Φ hΦ) T' σ) {d : T.DualData C}
    {d' : T'.DualData C} (ho : ∀ a, d'.obj (σ a.1, a.2) = d.obj a)
    (hc : ∀ t, Arrow.mk (d'.coupon (σ t)) = Arrow.mk (d.coupon t))
    (hT' : T'.IsOriented V'.orientation) (hd' : HasSmoothEnds d') {n : ℤ} {f : obj S ⟶ obj S'}
    (hf : d.IsGraphMap map n f) : d'.IsGraphMap map n f := by
  obtain ⟨f', hf'⟩ := hd'.exists_isGraphMap map hT' n
  suffices h : f = f' by rwa [h]
  obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin', hout', hG, rfl⟩ := hf'
  have hΦ' : (Φ.trans e) '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V'.carrier :=
    (image_comp e Φ _).trans ((congrArg (image e) hΦ).trans hB)
  have hσ' : IsReindex (T.map (Φ.trans e) hΦ') (T'.map e hB) σ := fun t =>
    ⟨ContinuousMap.ext fun y => congrArg e (DFunLike.congr_fun (hσ t).1 y), (hσ t).2⟩
  have key := transport_comp_map hZ (d' := d) (d := d'.map e hB) hT hd G hG
    (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (SurfaceIso.refl S).preserves
    (SurfaceIso.refl S).image_marks (Or.inr (keepsLagrangian_refl S))
    (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) (SurfaceIso.refl S').preserves
    (SurfaceIso.refl S').image_marks (Or.inr (keepsLagrangian_refl S')) (Φ.trans e) hΦ' hq hq'
    (fun y => (congrArg e (hin y)).trans (hin' y)) (fun y => (congrArg e (hout y)).trans (hout' y))
    hσ' ho hc (Or.inr rfl) hf
  have hrefl : ∀ R : DecoratedSurface C, (diffeoTransport hZ
      (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) (SurfaceIso.refl R).preserves
      (SurfaceIso.refl R).image_marks (Or.inr (keepsLagrangian_refl R))).hom = 𝟙 (obj R) :=
    fun R => congrArg Iso.hom (diffeoTransport_refl hZ (fun _ => rfl) _ _ _)
  exact ((Category.comp_id f).symm.trans (congrArg (f ≫ ·) (hrefl S')).symm).trans
    (key.trans ((congrArg (· ≫ map ⟨V', G, n⟩) (hrefl S)).trans (Category.id_comp _)))

end FurtherTheorems.GeneralisedOrbifolds

end
