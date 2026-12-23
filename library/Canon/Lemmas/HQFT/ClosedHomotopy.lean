import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Empty

/-!
# Closed X-cobordisms in a homotopy quantum field theory

The homomorphism of an X-cobordism without bases is an endomorphism of `A_∅ = K`, the multiplication
by a scalar. Without boundary every homotopy is relative to the boundary, so this scalar depends only
on the homotopy class of the characteristic map.

## Main statements

* `HQFT.unitIso_τ_eq_of_homotopic`: the scalar of a closed X-cobordism is a homotopy invariant of
  its characteristic map.
-/

open scoped Manifold ContDiff
open Set

universe v w

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]

/-- **The scalar of a closed X-cobordism is a homotopy invariant** of its characteristic map. -/
theorem unitIso_τ_eq_of_homotopic (H : HQFT.{0} X x n K) {W : Cobordism.{0} n}
    (hW₀ : IsEmpty W.base₀.M) (hW₁ : IsEmpty W.base₁.M) {g g' : C(W.W, X)} (h : g.Homotopic g')
    (r : K) :
    H.unitIso (XCobordism.mk W g (fun p => hW₀.elim p) fun p => hW₁.elim p).xBase₁ hW₁
        (H.τ (XCobordism.mk W g (fun p => hW₀.elim p) fun p => hW₁.elim p)
          ((H.unitIso _ hW₀).symm r)) =
      H.unitIso (XCobordism.mk W g' (fun p => hW₀.elim p) fun p => hW₁.elim p).xBase₁ hW₁
        (H.τ (XCobordism.mk W g' (fun p => hW₀.elim p) fun p => hW₁.elim p)
          ((H.unitIso _ hW₀).symm r)) := by
  let V : XCobordism.{0} X x n := ⟨W, g, fun p => hW₀.elim p, fun p => hW₁.elim p⟩
  let V' : XCobordism.{0} X x n := ⟨W, g', fun p => hW₀.elim p, fun p => hW₁.elim p⟩
  have hb : (𝓡∂ (n + 1)).boundary W.W = ∅ := by
    rw [← W.range_union, range_eq_empty, range_eq_empty, union_empty]
  have hrel : V.charMap.HomotopicRel g' ((𝓡∂ (n + 1)).boundary V.W) :=
    h.map fun F => ⟨F, fun _ w hw => absurd hw (hb ▸ notMem_empty w)⟩
  let e₀ : V.xBase₀.XHomeomorph V'.xBase₀ :=
    ⟨Diffeomorph.refl _ _ _, ManifoldOrientation.isPreserving_id _, image_id _,
      fun m => hW₀.elim m⟩
  let e₁ : V.xBase₁.XHomeomorph V'.xBase₁ :=
    ⟨Diffeomorph.refl _ _ _, ManifoldOrientation.isPreserving_id _, image_id _,
      fun m => hW₁.elim m⟩
  have key := LinearMap.congr_fun (H.τ_homotopy V g' _ _ hrel e₀ e₁ (fun _ => rfl) fun _ => rfl)
    ((H.unitIso V.xBase₀ hW₀).symm r)
  have he₀ : H.act e₀ ((H.unitIso V.xBase₀ hW₀).symm r) = (H.unitIso V'.xBase₀ hW₀).symm r :=
    (H.unitIso V'.xBase₀ hW₀).injective <| by
      rw [FieldTheoryResults.HQFTUnique.unitIso_act H e₀ hW₀ hW₀, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
  have key' : H.τ V' (H.act e₀ ((H.unitIso V.xBase₀ hW₀).symm r)) =
      H.act e₁ (H.τ V ((H.unitIso V.xBase₀ hW₀).symm r)) := key
  rw [he₀] at key'
  exact (FieldTheoryResults.HQFTUnique.unitIso_act H e₁ hW₁ hW₁ _).symm.trans (congrArg _ key'.symm)

end HQFT
