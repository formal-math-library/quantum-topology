import Canon.Bridge.Proofs.CGP.State.Translation

/-!
# Reading the incoming end of a decorated cobordism through a diffeomorphism

The proofs read the incoming surface of a decorated cobordism through a relabelling: the manifold,
the graph and the class stay, and the surface is identified with the incoming boundary after the
relabelling. The official counterpart is the composition with a mapping cylinder. The two agree up
to diffeomorphism and the translation between the two presentations.

## Main results

* `Published2.Links.DecoratedCobordism.isDiffeomorphic_relabelIn_iff`
-/

open Canon.DecoratedCobordism (isComposite_identityCylinder_left isDiffeomorphic_refl)

namespace Published2.Links.DecoratedCobordism

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S T U : CGP.DecoratedSurface r}

/-- **Reading the incoming end through a relabelling.**  The decorated cobordisms diffeomorphic to
`M`, read with its incoming surface relabelled by `L`, are the gluings of a mapping cylinder of `L`
with `M`. -/
theorem isDiffeomorphic_relabelIn_iff (M : CGP.DecoratedCobordism T U)
    (L : Canon.DecoratedSurface.Relabelling S.toOther T.toOther) {C : CGP.DecoratedCobordism S T}
    (hC : C.IsMappingCylinder L.toDiffeomorph)
    (W : Canon.DecoratedCobordism S.toOther U.toOther) :
    W.IsDiffeomorphic (M.toOther.relabelIn L) ↔
      ∃ X : CGP.DecoratedCobordism S U, C.IsGluing M X ∧ W.IsDiffeomorphic X.toOther := by
  have key : ∀ X, C.IsGluing M X → X.toOther.IsDiffeomorphic (M.toOther.relabelIn L) := fun X hX ↦
    hX.isComposite_toOther.isDiffeomorphic
      ((Canon.DecoratedCobordism.IsComposite.relabel_left L
        (isComposite_identityCylinder_left _)).of_isDiffeomorphic
          (CGP.isDiffeomorphic_toOther_relabel C _ hC L rfl).symm (isDiffeomorphic_refl _)
          (isDiffeomorphic_refl _))
  refine ⟨fun h ↦ ?_, fun ⟨X, hX, h⟩ ↦ h.trans (key X hX)⟩
  obtain ⟨X, hX⟩ := C.exists_isGluing M
  exact ⟨X, hX, h.trans (key X hX).symm⟩

end Published2.Links.DecoratedCobordism
