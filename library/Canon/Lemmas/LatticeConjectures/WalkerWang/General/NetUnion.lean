import Canon.Lemmas.LatticeConjectures.WalkerWang.General.WordFamily

/-!
# The nets of two disjoint selections of curves

The open vertices of two disjoint selections of curves, one pushed in after the other, are the
open vertex of the curves of both, once the two bundles on each edge are interleaved sheet by
sheet. The interleavings are unitary and do not depend on the vertex, so they cancel along the
edges.

## Main definitions and results

* `LatticeConjectures.Modular.netShuffle`: the interleaving of two bundles on an edge.
* `LatticeConjectures.Modular.netFamily_union`: two layers at a vertex as one.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act₁ act₂ : P → Bool) (dir : E → D) (lab : P → M)

/-- The interleaving of the bundles of two selections on an edge, sheet by sheet, the first
selection passing over in the top sheet and under in the bottom one. -/
noncomputable def netShuffle (B : T.Braiding) (e : E) :
    netBundle L act₁ dir T lab e ⊗ netBundle L act₂ dir T lab e ⟶
      netBundle L (fun p => act₁ p || act₂ p) dir T lab e :=
  bundleShuffle B (pointLabel L lab) _ _ _

variable {L act₁ act₂ dir lab} (hd : ∀ p, act₁ p = true → act₂ p = false)
include hd

/-- The points of two disjoint selections in a list split those of both. -/
theorem splits_selectPoints (l : List (Γ.SidePoint L.mid L.corner)) :
    Splits (selectPoints L act₁ l) (selectPoints L act₂ l)
      (selectPoints L (fun p => act₁ p || act₂ p) l) := by
  refine ⟨fun x => act₁ (pointCurve L x), ?_, ?_⟩ <;>
    simp only [selectPoints, List.filter_filter]
  · exact List.filter_congr fun x _ => by cases act₁ (pointCurve L x) <;> rfl
  · refine List.filter_congr fun x _ => ?_
    cases h : act₁ (pointCurve L x)
    · rfl
    · simp [hd _ h]

/-- The interleaving on an edge followed by its adjoint is the identity. -/
theorem netShuffle_comp_adjointHom (B : T.Braiding) (e : E) :
    netShuffle L act₁ act₂ dir lab B e ≫ adjointHom (netShuffle L act₁ act₂ dir lab B e) = 𝟙 _ :=
  (bundleShuffle_unitary B (pointLabel L lab) fun top =>
    splits_selectPoints hd (edgeWord L dir e top)).1

/-- The adjoint of the interleaving on an edge followed by it is the identity. -/
theorem adjointHom_netShuffle_comp (B : T.Braiding) (e : E) :
    adjointHom (netShuffle L act₁ act₂ dir lab B e) ≫ netShuffle L act₁ act₂ dir lab B e = 𝟙 _ :=
  (bundleShuffle_unitary B (pointLabel L lab) fun top =>
    splits_selectPoints hd (edgeWord L dir e top)).2

/-- **Two layers at a vertex.** The open vertices of two disjoint selections, the first one
outside, are the open vertex of both, up to the interleavings on the edges. -/
theorem netFamily_union (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) (B : T.Braiding) (A A' : T.Obj) :
    netShuffle L act₁ act₂ dir lab B (Γ.edge r) ▷ (A ⊗ A') ≫
        (netFamily L (fun p => act₁ p || act₂ p) dir lab B r out).app A A' =
      ((netFamily L act₁ dir lab B r out).comp (netFamily L act₂ dir lab B r out)).app A A' ≫
        ((netShuffle L act₁ act₂ dir lab B (Γ.edge (Γ.firstLeg dir r)) ▷ A) ⊗ₘ
          (netShuffle L act₁ act₂ dir lab B (Γ.edge (Γ.secondLeg dir r)) ▷ A')) := by
  have hW : ∀ act, (VertexWords.mk (bundleWord L act dir (Γ.edge r))
      (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)))
      (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))) (cornerWord L act r out)).HasCups T
        joinPoint (pointLabel_vertexChord lab out) := fun act top =>
    have h := isCups_vertexCups (T := T) (lab := lab) (act := act) hdir hr hout top
    ⟨h.1, _, h.2⟩
  exact wordFamily_union (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out)
    (involutive_vertexChord out) B (hW act₁) (hW act₂)
    (hW fun p => act₁ p || act₂ p) (fun _ => splits_selectPoints hd _)
    (fun _ => splits_selectPoints hd _) (fun _ => splits_selectPoints hd _)
    (fun _ => splits_selectPoints hd _) A A'

end LatticeConjectures.Modular
