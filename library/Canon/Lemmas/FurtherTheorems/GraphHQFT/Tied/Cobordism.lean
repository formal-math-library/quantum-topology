/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Boundary
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Colouring

/-!
# Coloured `G`-cobordisms without coupons that carry no arcs

Without the coupons that carry no arcs a coloured `G`-cobordism is a coloured `G`-cobordism between
the same surfaces, for a target `K(G, 1)`.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.tied`: the reduced cobordism.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

/-- A path off the reduced graph that is off the graph. -/
theorem RibbonGraph.exists_mk_eq_liftTied {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    {w v : ↥Γ.supportᶜ} (δ : Path (Γ.offTied w) (Γ.offTied v)) (h : ∀ s, (δ s : W.W) ∈ Γ.supportᶜ) :
    ∃ δ' : Path w v, .mk δ' = liftTied (.mk δ) ∧ ∀ s, (δ' s : W.W) = δ s :=
  ⟨⟨⟨fun s => ⟨δ s, h s⟩, by fun_prop⟩, Subtype.ext (congrArg Subtype.val δ.source :),
    Subtype.ext (congrArg Subtype.val δ.target :)⟩, (liftTied_mk _ _ fun s => rfl).symm,
    fun s => rfl⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {T : PointedEilenbergMacLaneOne G X x}

namespace MarkedSurface

variable {M : MarkedSurface X x} {P : GGraph X x} {i : M.M → P.space.W}
  (hi : ∀ m, i m ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {p : M.Point} {q : (P.tied T).Point}

include hi in
/-- The loops of the surface have the same images off both graphs. -/
theorem MapsLoop.liftDetour {β : M.Loop p} {β' : (P.tied T).Detour q q}
    (h : MapsLoop (P := P.tied T) i β β') : MapsLoop (P := P) i β (liftDetour β') := by
  obtain ⟨δ, δ', rfl, rfl, h⟩ := h
  obtain ⟨δ'', h', h''⟩ := RibbonGraph.exists_mk_eq_liftTied (w := (old q).1) (v := (old q).1) δ'
    fun s hs => (δ' s).2 ((P.graph.mem_support_dropLone_iff (h s ▸ hi _)).2 hs)
  exact ⟨δ, δ'', rfl, h', fun s => (h'' s).trans (h s)⟩

include hi in
/-- The tracks of the surface determine the same tracks off both graphs. -/
theorem MapsTrack.liftTrack {a : M.marks} {r : Fin P.graph.arcs} {γ : M.Track p a}
    {τ : (P.tied T).Track q (.inl r)} (h : MapsTrack (P := P.tied T) i γ τ) :
    MapsTrack i γ (liftTrack τ) := by
  obtain ⟨δ, δ', t₀, ht₀, rfl, rfl, h₁, h₂⟩ := h
  obtain ⟨δ'', h', h''⟩ := RibbonGraph.exists_mk_eq_liftTied (w := (old q).1)
    (v := P.graph.copy (.inl r)) δ' fun s => by
      obtain hs | hs := le_total s t₀
      · exact fun h => (δ' s).2 ((P.graph.mem_support_dropLone_iff (h₁ s hs ▸ hi _)).2 h)
      · obtain ⟨w, ⟨hw, hz⟩, e⟩ := (h₂ s hs).1
        exact e ▸ P.graph.thick_notMem (.inl r) hw hz.ne'
  exact ⟨δ, δ'', t₀, ht₀, rfl, h', fun t ht => (h'' t).trans (h₁ t ht), fun t ht =>
    ⟨h'' t ▸ (h₂ t ht).1, (h₂ t ht).2⟩⟩

end MarkedSurface

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- An isomorphism of a coloured surface onto an end of a coloured graph is one onto an end of the
reduced graph. -/
def ColouredSurface.EndIso.tied {M : ColouredSurface S T.fundamentalGroupEquiv}
    {P : ColouredXGraph S T.fundamentalGroupEquiv} {o : Bool} (f : M.EndIso P o) :
    M.EndIso P.tied o where
  toDiffeomorph := f.toDiffeomorph
  isPreserving := f.isPreserving
  image_basepoints := f.image_basepoints
  mem_marks m :=
    (P.graph.mem_support_dropLone_iff (endIncl_mem _ _ _)).trans (f.mem_marks m)
  tip := f.tip
  apply_mark := f.apply_mark
  direction_eq := f.direction_eq
  sign_eq := f.sign_eq
  mapClass_eq := by
    obtain ⟨g, h, H⟩ := f.mapClass_eq
    obtain ⟨h', hh⟩ := P.exists_rep_tied T h
    refine ⟨g, h', fun m w hw => ?_⟩
    have hb : w.1 ∈ (𝓡∂ (2 + 1)).boundary P.space.W := hw ▸ endIncl_mem _ _ _
    have hw' : w.1 ∈ P.graph.supportᶜ :=
      fun h => w.2 ((P.graph.mem_support_dropLone_iff hb).2 h)
    exact (H m ⟨w.1, hw'⟩ hw).trans (hh.fst_eq_snd (x := ⟨w.1, hw'⟩) (.inl hb))
  colourIso γ τ h := f.colourIso γ (liftTrack τ)
    (.liftTrack (P := P.toXGraph) f.mem_boundary h)
  colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h h' b hb hb' :=
    f.colourIso_comp β (liftDetour β')
      (.liftDetour (P := P.toXGraph) f.mem_boundary hβ)
      γ γ' (liftTrack τ) (liftTrack τ') hγ ((liftDetour_trans_track β' τ).trans (congrArg _ hτ))
        _ _ b hb ((elem_liftDetour β').trans hb')

/-- **The coloured `G`-cobordism without the coupons that carry no arcs.** -/
def ColouredCobordism.tied {M N : ColouredSurface S T.fundamentalGroupEquiv}
    (P : ColouredCobordism M N) : ColouredCobordism M N :=
  ⟨P.toColouredXGraph.tied, P.source.tied, P.target.tied⟩

end FurtherTheory.GraphHQFT
