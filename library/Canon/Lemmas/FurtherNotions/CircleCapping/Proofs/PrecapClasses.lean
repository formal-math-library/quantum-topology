/-
Composition with a surface that caps incoming closed boundaries, on classes of families.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Precaps
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenClasses

/-!
# Capping incoming boundaries on classes

## Main results

* `FurtherNotions.CircleCapping.IsPrecapping.injective_comp`
-/

open CategoryTheory ChainFactorization Function Set Simplicial StatementNotions.OpenModuli
open OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OrientedFamily)

variable {L : Type u} {α β : OpenClosedBoundary L} {γ : OpenBoundary L} {n : ℕ}
  {w : OrientedFamily γ.1 α 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → w.1.carrier}

/-- Oriented families are isomorphic if they are so after capping their incoming boundaries. -/
theorem IsPrecapping.isIso_of_isComposite (hw : IsPrecapping w.1 e g)
    (θ : Fin (n + 1) → Fin (0 + 1)) {x x' : OrientedFamily α β n} {z z' : OrientedFamily γ.1 β n}
    (h : (w.comap θ).IsComposite x z) (h' : (w.comap θ).IsComposite x' z') (hz : z.IsIso z') :
    x.IsIso x' := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨i', j', h', H'⟩ := h'
  obtain ⟨φ, hφ, Hφ⟩ := OrientedFamily.isIso_iff.1 hz
  obtain ⟨ψ, hψ, e₁, e₂⟩ := hw.exists_isIso h h' hφ
  have hp := OrientedFamily.isPairIso_totalMap hψ
  have Hψ : PairOrientation.IsPullback (totalMap hψ.isEmbeddingFamily)
    (x'.2.pull _ hp.mapsTo hp.bijective) x'.2 := ⟨hp.mapsTo, hp.bijective, rfl⟩
  have key := (OpenClosedModuli.isPairGluing_composite h').isGlued_of_isPullback
    (OpenClosedModuli.isPairGluing_composite h) (u := .id _) (v := totalMap hψ.isEmbeddingFamily)
    (fun q => Prod.ext rfl (e₂ q.1 q.2)) (fun q => Prod.ext rfl (e₁ q.1 q.2))
    (PairOrientation.isPullback_of_eq_id (fun _ => rfl) _) Hψ Hφ H'
  refine OrientedFamily.isIso_iff.2 ⟨ψ, hψ, ?_⟩
  rwa [← (OpenClosedModuli.isPairGluing_composite h).eq_right_of_isGlued key H]

/-- Composition with a surface that caps incoming boundaries is injective on classes. -/
theorem IsPrecapping.injective_comp (hw : IsPrecapping w.1 e g) (θ : ⦋n⦌ ⟶ ⦋0⦌)
    (β : OpenClosedBoundary L) :
    Injective fun σ => ((OpenClosedModuli.surfaceCategory L).comp γ.1 α β).toFun n σ
      (((OpenClosedModuli.surfaceCategory L).hom γ.1 α).simplices.map θ.op w.cls) := by
  intro σ σ' h
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
  obtain ⟨x', rfl⟩ := OrientedFamily.cls_surjective σ'
  obtain ⟨z, hz⟩ := OrientedFamily.exists_isComposite (w.comap θ.toOrderHom) x
  obtain ⟨z', hz'⟩ := OrientedFamily.exists_isComposite (w.comap θ.toOrderHom) x'
  dsimp only at h
  rw [OpenClosedModuli.OrientedFamily.map_cls, OpenClosedModuli.OrientedFamily.comp_cls hz,
    OpenClosedModuli.OrientedFamily.comp_cls hz'] at h
  exact OpenClosedModuli.OrientedFamily.cls_eq_cls.2
    (hw.isIso_of_isComposite _ hz hz' (OpenClosedModuli.OrientedFamily.cls_eq_cls.1 h))

end FurtherNotions.CircleCapping
