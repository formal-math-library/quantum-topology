/-
Lifting maps into a smooth chart of bundles along deformations of families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Lifting
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps

/-!
# Deformations of families are pulled back from a smooth chart

Let the bundle of a family `T` over `S` be a chart affine and smooth over the stack of bundles,
and let `φ` be a map of `T` to a family `D` over `R`.  Every deformation of `D` over a nilpotent
thickening of `R`, for instance a glued one, receives a lift of `φ` from `T`.

## Main results

* `ClassicalLanglands.BunG.Model.exists_hom_lift`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG.Model

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {S R R' : Type u} [CommRing S] [Algebra k S] [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- **Every deformation of a family is pulled back from a smooth chart.** -/
theorem exists_hom_lift {T : TwoChartTorsor H C.toTwoChartCurve S} (M : Model T)
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hz : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z) (u : M.obj ⟶ z) [IsIso u]
    {f : R' →ₐ[k] R} (hf : Function.Surjective f) (hf' : IsNilpotent (RingHom.ker f))
    {x : S →ₐ[k] R} {D : TwoChartTorsor H C.toTwoChartCurve R}
    (φ : TwoChartTorsor.Hom x T D) {E : TwoChartTorsor H C.toTwoChartCurve R'}
    (q : TwoChartTorsor.Hom f E D) :
    ∃ (x' : S →ₐ[k] R') (φ' : TwoChartTorsor.Hom x' T E),
      f.comp x' = x ∧ (q.comp φ').maps = φ.maps := by
  obtain ⟨MD⟩ := nonempty_model D
  obtain ⟨ME⟩ := nonempty_model E
  obtain ⟨v, hv⟩ := exists_lift_of_isSchematicAt hz f hf hf' (ME.map MD q) (ME.map_base MD q)
    (M.map MD φ ≫ u)
  obtain ⟨x', φ', hφ'⟩ := M.exists_map ME (v ≫ inv u)
  obtain ⟨h, h₀, h₁, h₂⟩ := M.map_injective MD (q.comp φ') φ (by
    rw [M.map_comp ME MD, hφ', ← Category.assoc, hv, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id])
  exact ⟨x', φ', h, Prod.ext h₀ (Prod.ext h₁ h₂)⟩

end ClassicalLanglands.BunG.Model

end
