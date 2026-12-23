/-
Faces of the double of a based surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPair
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCocycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Tower

/-!
# Faces of a double

The double of a based surface consists of two copies of the surface without a disc, and it is the
boundary of a handlebody, the lens between them. One map to the surface folds the double, another
one is the same on one face and collapses the other one. When the circles of a complete system of a
handlebody are copied to the collapsed face, surgery on the copies gives the surface back.

## Main definitions

* `FurtherProofs.FloerNaturality.foldHom`: the loops of the double, seen in the surface and in a
  handlebody;
* `FurtherProofs.FloerNaturality.IsFace`: faces of a double;
* `FurtherProofs.FloerNaturality.HasFaces`: the two faces of a double.
-/

noncomputable section

open Set Canon FloerAnalysis
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' D : BasedSurface}

/-- The loops of the double in the surface, where one face is collapsed, and in a handlebody, where
the double is folded. -/
def foldHom (p q : FundamentalGroup D D.point →* FundamentalGroup F F.point) (X : Body F)
    [X.Normal] : FundamentalGroup D D.point →*
      FundamentalGroup F F.point × (FundamentalGroup F F.point ⧸ X) :=
  p.prod ((QuotientGroup.mk' X).comp q)

/-- The map `u` copies the open part `O` of the surface `F` to a face of the double `D`. On loops
`p` collapses this face and `q` folds the double, and `U` is the lens. -/
structure IsFace (O : Set F) (u : F → D)
    (p q : FundamentalGroup D D.point →* FundamentalGroup F F.point) (U : Body D) : Prop where
  injOn : InjOn u O
  point_notMem : D.point ∉ u '' O
  exists_copy (γ : SimpleClosedCurve (𝓡 2) F) (h : γ.range ⊆ O) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) D, ∀ t, γ' t = u (γ t)
  isTransverse {γ δ : SimpleClosedCurve (𝓡 2) F} {γ' δ' : SimpleClosedCurve (𝓡 2) D}
    (h : γ.range ⊆ O) (h' : δ.range ⊆ O) (hγ : ∀ t, γ' t = u (γ t)) (hδ : ∀ t, δ' t = u (δ t))
    (ht : γ.IsTransverse δ) : γ'.IsTransverse δ'
  isConnected_compl {S : Set F} (hS : IsCompact S) (h : S ⊆ O) (hc : IsConnected Sᶜ) :
    IsConnected (u '' S)ᶜ
  /-- A loop that dies in the lens dies when the double is folded. -/
  lens_le : U ≤ q.ker
  /-- A copied circle has a dual one that bounds in the lens and is off other copies. -/
  exists_dual {S : Set F} (hS : IsCompact S) (h : S ⊆ O) (hc : IsConnected Sᶜ)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ S) {γ' : SimpleClosedCurve (𝓡 2) D}
    (hγ' : ∀ t, γ' t = u (γ t)) {s : ℝ} (hs : γ s ∉ closure (S \ γ.range)) :
    ∃ δ : SimpleClosedCurve (𝓡 2) D, D.point ∉ δ.range ∧ U.Bounds δ ∧ γ'.IsTransverse δ ∧
      δ.range ∩ u '' S = {γ' s}
  /-- A local cocycle with potentials on the copies of a complete system has one on the copy of every
  circle that bounds in the handlebody. -/
  killed {X : Body F} {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : X.IsCompleteSystem a)
    (haO : ∀ i, (a i).range ⊆ O) {G : Type} [Group G] {ψ : D → D → G} (hψ : D.IsCocycle ψ)
    (hk : ∀ i, Killed ψ (u '' (a i).range)) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ O)
    (hX : X.Bounds γ) : Killed ψ (u '' γ.range)
  /-- Surgery on the copies of a complete system gives the surface back. -/
  exists_tower {X : Body F} [X.Normal] {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (ha : X.IsCompleteSystem a) (haO : ∀ i, (a i).range ⊆ O) : ∃ t : Tower F D,
      t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' X)) (MonoidHom.snd _ _) (foldHom p q X) ∧
        ∀ {G : Type} [Group G] {ψ : D → D → G}, D.IsCocycle ψ →
          (t.Extends ψ ↔ ∀ i, Killed ψ (u '' (a i).range))

/-- The surface `D` is the double of `F`, with a copy `u` of the open part `O` on one face and a
copy `v` on the other one. The second face is that of the surface `F'`, which is `F` with the other
orientation. -/
structure HasFaces (σ : F' → F) (O : Set F) (u : F → D) (v : F' → D)
    (p q : FundamentalGroup D D.point →* FundamentalGroup F F.point)
    (p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point) (U : Body D) : Prop where
  upper : IsFace O u p q U
  lower : IsFace (σ ⁻¹' O) v p' q' U
  disjoint : Disjoint (u '' O) (v '' (σ ⁻¹' O))
  /-- Circles on the second face are those of the surface when the first one is collapsed. -/
  bounds_lower {X : Body F} (hX : X.Normal) {γ' : SimpleClosedCurve (𝓡 2) F'}
    (h : γ'.range ⊆ σ ⁻¹' O) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : ∀ t, γ t = σ (γ' t))
    {δ : SimpleClosedCurve (𝓡 2) D} (hδ : ∀ t, δ t = v (γ' t)) :
    Body.Bounds (X.comap p) δ ↔ X.Bounds γ
  /-- Circles on the first face are those of the surface when the second one is collapsed. -/
  bounds_upper {X : Body F'} (hX : X.Normal) {γ' : SimpleClosedCurve (𝓡 2) F'}
    (h : γ'.range ⊆ σ ⁻¹' O) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : ∀ t, γ t = σ (γ' t))
    {δ : SimpleClosedCurve (𝓡 2) D} (hδ : ∀ t, δ t = u (γ t)) :
    Body.Bounds (X.comap p') δ ↔ X.Bounds γ'

end FurtherProofs.FloerNaturality

end
