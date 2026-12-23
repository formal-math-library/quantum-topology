/-
The isomorphisms of the colours of an end of a coloured G-graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Degree
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours

/-!
# Isomorphisms of colours on an end of a coloured `G`-graph

The isomorphisms of the colours of a surface with those of the arcs that end there are determined by
one of them for every marked point.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.colourIso_eq`, `eq_of_colourIso`
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

open MarkedSurface (MapsTrack)

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)
  {p : M.Point} {a : M.marks}

/-- The isomorphisms of colours are determined by one of them for every marked point. -/
theorem colourIso_eq {F : ∀ {p : M.Point} {q : P.Point} {a : M.marks} (γ : M.Track p a)
      (τ : P.Track q (.inl (r.tip a).1)) (_ : MapsTrack r.toFun γ τ),
      M.colour γ ≅ P.colouring.colour τ} {hF}
    {q : P.Point} {t : M.Track p a} {τ : P.Track q (.inl (r.tip a).1)} {ht}
    (h : F t τ ht = r.colourIso t τ ht) {p' : M.Point} {q' : P.Point} (γ : M.Track p' a)
    (τ' : P.Track q' (.inl (r.tip a).1)) (hγ) :
    ({ r with colourIso := F, colourIso_comp := hF } : M.EndIso P o).colourIso γ τ' hγ =
      r.colourIso γ τ' hγ := by
  obtain rfl := t.point_eq γ
  obtain rfl := r.eq_point ht
  obtain rfl := r.eq_point hγ
  have ht' := r.mapsTrack_iff.1 ht
  have hγ' := r.mapsTrack_iff.1 hγ
  let β := t.quot γ
  have hβ : t.comp β = γ := t.comp_quot γ
  have e : (r.loop β).trans τ = τ' := by rw [← ht', ← hγ', ← r.track_comp, hβ]
  have h₁ := r.colourIso_comp β (r.loop β) (r.mapsLoop_iff.2 rfl) t γ τ τ' hβ e ht hγ _ rfl
    (r.elem_loop β)
  have h₂ := hF β (r.loop β) (r.mapsLoop_iff.2 rfl) t γ τ τ' hβ e ht hγ _ rfl (r.elem_loop β)
  rw [h, ← h₁] at h₂
  exact Iso.ext ((cancel_mono (P.colouring.iso (r.loop β) τ τ' e _ (r.elem_loop β)).hom).1
    (congrArg Iso.hom h₂))

/-- An isomorphism onto an end is determined by its map and by the isomorphism of the colours for
one track of every marked point. -/
theorem eq_of_colourIso {r s : M.EndIso P o} (h : r.toDiffeomorph = s.toDiffeomorph)
    (h' : ∀ a, ∃ (p : M.Point) (γ : M.Track p a) (q : P.Point) (τ : P.Track q (.inl (r.tip a).1))
      (q' : P.Point) (τ' : P.Track q' (.inl (s.tip a).1)) (hτ : MapsTrack r.toFun γ τ)
      (hτ' : MapsTrack s.toFun γ τ'), HEq (r.colourIso γ τ hτ) (s.colourIso γ τ' hτ')) : r = s := by
  have ht := tip_eq h
  obtain ⟨f, hp, hb, hm, tip, ha, hd, hs, hc, F, hF⟩ := r
  obtain ⟨f', hp', hb', hm', tip', ha', hd', hs', hc', F', hF'⟩ := s
  obtain rfl : f = f' := h
  obtain rfl : tip = tip' := ht
  let r : M.EndIso P o := ⟨f, hp, hb, hm, tip, ha, hd, hs, hc, F, hF⟩
  have e : @F' = @F := by
    funext p q a γ τ hγ
    obtain ⟨p₀, γ₀, q₀, τ₀, q₁, τ₁, h₀, h₁, e⟩ := h' a
    obtain rfl := r.eq_point h₀
    obtain rfl := r.eq_point h₁
    obtain rfl := (r.mapsTrack_iff.1 h₀).symm.trans (r.mapsTrack_iff.1 h₁)
    exact r.colourIso_eq (F := F') (hF := hF') (eq_of_heq e).symm γ τ hγ
  subst e
  rfl

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
