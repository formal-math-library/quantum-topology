/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyUnion

/-!
# Disjoint unions with empty manifolds

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.refl`: a coloured graph is a part of itself.
* `FurtherTheory.GraphHQFT.ColouredCobordism.unionOfIsEmpty`: a coloured graph in a closed manifold
  is its disjoint union with the empty manifold.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The element by which two classes of paths to one point differ is that of a detour. -/
theorem GGraph.elem_of_differsBy {P : GGraph X x} {h : P.mapClass.Rep} {q p : P.Point}
    {w : ↥P.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w} {γ : Path.Homotopic.Quotient p.1 w}
    {a : G} (ha : DiffersBy φ h h γ' γ a) :
    elem φ (p := q) (q := p) (γ'.trans γ.symm) = a := by
  obtain ⟨e, rfl⟩ := ha
  rw [elem_eq h.2]
  obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ'
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath (.mk γ))))
    (Path.ext (funext fun t => ?_))
  simp [Path.trans_apply]

theorem GGraph.trans_symm_trans {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (γ' : Path.Homotopic.Quotient a c) (γ : Path.Homotopic.Quotient b c) :
    (γ'.trans γ.symm).trans γ = γ' := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable {P : GGraph X x} (u : Precolouring S φ P) (h : P.mapClass.Rep)

/-- The isomorphism of the colours of two tracks of an arc. -/
def Precolouring.betweenTracks {q p : P.Point} {r' r : Fin P.graph.arcs} (γ' : P.Track q (.inl r'))
    (γ : P.Track p (.inl r)) (hr : r' = r) (a : G) (ha : GGraph.DiffersBy φ h h γ' γ a) :
    u.colour γ' ≅ (S.action.F a).obj (u.colour γ) := by
  subst hr
  exact u.iso (γ'.trans γ.symm) γ γ' (GGraph.trans_symm_trans _ _) a (GGraph.elem_of_differsBy ha)

/-- It is that of every detour from one track to the other. -/
theorem Precolouring.exists_betweenTracks_eq {q p : P.Point} {r : Fin P.graph.arcs}
    {γ' : P.Track q (.inl r)} {γ : P.Track p (.inl r)} {a : G} (ha : GGraph.DiffersBy φ h h γ' γ a)
    {β : P.Detour q p} (hβ : β.trans γ = γ') :
    ∃ hb, u.betweenTracks h γ' γ rfl a ha = u.iso β γ γ' hβ a hb := by
  obtain rfl : β = γ'.trans γ.symm := by
    rw [← hβ, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  exact ⟨GGraph.elem_of_differsBy ha, rfl⟩

theorem Precolouring.betweenTracks_detour {q q' p : P.Point} {r' r : Fin P.graph.arcs}
    (β : P.Detour q' q) (γ' : P.Track q (.inl r')) (γ'' : P.Track q' (.inl r'))
    (hγ : β.trans γ' = γ'') (γ : P.Track p (.inl r)) (hr : r' = r) (a b : G)
    (hb : GGraph.elem φ β = b) (ha hba) :
    u.betweenTracks h γ'' γ hr (b * a) hba = u.iso β γ' γ'' hγ b hb ≪≫
      (S.action.F b).mapIso (u.betweenTracks h γ' γ hr a ha) ≪≫
        (S.action.γ b a).app (u.colour γ) := by
  subst hr
  obtain ⟨_, e⟩ := u.exists_betweenTracks_eq h hba (β := β.trans (γ'.trans γ.symm)) (by
    rw [← hγ, Path.Homotopic.Quotient.trans_assoc, GGraph.trans_symm_trans])
  exact e.trans (u.iso_trans ..)

theorem Precolouring.betweenTracks_detour' {q p p' : P.Point} {r' r : Fin P.graph.arcs}
    (γ' : P.Track q (.inl r')) (β : P.Detour p' p) (γ : P.Track p (.inl r))
    (γ'' : P.Track p' (.inl r)) (hγ : β.trans γ = γ'') (hr : r' = r) (a b : G)
    (hb : GGraph.elem φ β = b) (ha hab) :
    u.betweenTracks h γ' γ hr (a * b) hab = u.betweenTracks h γ' γ'' hr a ha ≪≫
      (S.action.F a).mapIso (u.iso β γ γ'' hγ b hb) ≪≫ (S.action.γ a b).app (u.colour γ) := by
  subst hr
  obtain ⟨_, e⟩ := u.exists_betweenTracks_eq h hab (β := (γ'.trans γ''.symm).trans β) (by
    rw [Path.Homotopic.Quotient.trans_assoc, hγ, GGraph.trans_symm_trans])
  exact e.trans (u.iso_trans ..)

theorem GGraph.isPart_id : GGraph.IsPart h h id id id :=
  ⟨fun _ _ => (List.map_id _).symm, fun _ _ _ => rfl,
    fun _ p hp => ⟨p.2.1, hp.2.1, rfl, .inl rfl⟩, fun _ _ hw => congrArg h.1.1 (Subtype.ext hw)⟩

variable [RightRigidCategory C]

/-- A coloured `G`-graph is a part of itself. -/
def ColouredXGraph.Part.refl (P : ColouredXGraph S φ) (h : P.mapClass.Rep) : P.Part P h id where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  isPreserving := P.space.orientation.isPreserving_id
  keepsBoundary := .of_mapsTo (mapsTo_id _) fun _ => .rfl
  mapsTo_points := mapsTo_id _
  map := h
  arc := id
  coupon := id
  isPart := GGraph.isPart_id h
  colourIso γ' _ _ γ hr a ha := P.colouring.betweenTracks h γ' γ hr a ha
  colourIso_detour β γ' γ'' hγ _ _ γ hr := P.colouring.betweenTracks_detour h β γ' γ'' hγ γ hr
  colourIso_detour' γ' _ _ _ β γ γ'' hγ hr :=
    P.colouring.betweenTracks_detour' h γ' β γ γ'' hγ hr
  hom_eq {q p c} γ' γ a ha := by
    let u := P.colouring
    let Y (top) := fun i => signed (((P.graph.legs c top).get i).2 != top)
      (u.colour (GGraph.leg γ top i))
    have key : ∀ {κ : ∀ top i, u.colour (GGraph.leg γ' top i) ≅
        (S.action.F a).obj (u.colour (GGraph.leg γ top i))},
        (∀ top i, ∃ h₁ h₂, κ top i = u.iso (γ'.trans γ.symm) (GGraph.leg γ top i)
          (GGraph.leg γ' top i) h₁ a h₂) →
        u.hom γ' ≫ (tensorIso (Y := Y true) (S.action.F a) rfl fun i =>
            signedIso _ (κ true i) rfl).hom =
          (tensorIso (Y := Y false) (S.action.F a) rfl fun i =>
            signedIso _ (κ false i) rfl).hom ≫ (S.action.F a).map (u.hom γ) := by
      intro κ hκ
      obtain rfl : κ = fun top i => u.iso (γ'.trans γ.symm) (GGraph.leg γ top i)
          (GGraph.leg γ' top i) (by rw [GGraph.trans_leg, GGraph.trans_symm_trans]) a
          (GGraph.elem_of_differsBy ha) :=
        funext₂ fun top i => (hκ top i).choose_spec.choose_spec
      exact u.hom_natural _ γ γ' (GGraph.trans_symm_trans _ _) a (GGraph.elem_of_differsBy ha)
    exact key (κ := fun top i => u.betweenTracks h _ _ rfl a
      ((GGraph.isPart_id h).differsBy_leg ha top i)) fun top i =>
        ⟨by rw [GGraph.trans_leg, GGraph.trans_symm_trans], u.exists_betweenTracks_eq h _
          (by rw [GGraph.trans_leg, GGraph.trans_symm_trans])⟩

/-- A coloured `G`-graph without points is a part of every other one. -/
def ColouredXGraph.Part.ofIsEmpty (P Q : ColouredXGraph S φ) [IsEmpty P.space.W]
    (h : Q.mapClass.Rep) (j : P.space.W → Q.space.W) : P.Part Q h j :=
  have hr : Fin P.graph.arcs → False := fun r => P.isEmpty_stratum.false (.inl r)
  have hc : Fin P.graph.coupons → False := fun c => P.isEmpty_stratum.false (.inr c)
  { isClosedEmbedding := ⟨.of_subsingleton j, range_eq_empty j ▸ isClosed_empty⟩
    contMDiff := fun w => isEmptyElim w
    isPreserving := fun w => isEmptyElim w
    keepsBoundary := fun w => isEmptyElim w
    mapsTo_points := fun w => isEmptyElim w
    map := (Quotient.exists_rep P.mapClass).choose_spec ▸ ⟨_, rfl⟩
    arc := fun r => (hr r).elim
    coupon := fun c => (hc c).elim
    isPart := ⟨fun c => (hc c).elim, fun c => (hc c).elim, fun r => (hr r).elim,
      fun w => isEmptyElim w.1⟩
    colourIso := fun {_ _} _ {_ r} => (hr r).elim
    colourIso_detour := fun {_ _ _} _ _ _ _ {_ r} => (hr r).elim
    colourIso_detour' := fun {_ _} _ {_ _ r} => (hr r).elim
    hom_eq := fun {_ _ c} => (hc c).elim }

/-- A coloured graph in a closed manifold is its disjoint union with one without points. -/
def ColouredCobordism.unionOfIsEmpty {L L' L'' M M' M'' : ColouredSurface S φ} [IsEmpty L.M]
    [IsEmpty L'.M] [IsEmpty M.M] [IsEmpty M'.M] (D₀ : L.DisjointUnion L' L'')
    (D₁ : M.DisjointUnion M' M'') (E : ColouredCobordism L M) [hE : IsEmpty E.space.W]
    (P : ColouredXGraph S φ) (a₀ : L'.EndIso P false) (a₁ : M'.EndIso P true)
    (b₀ : L''.EndIso P false) (b₁ : M''.EndIso P true) :
    DisjointUnion D₀ D₁ E ⟨P, a₀, a₁⟩ ⟨P, b₀, b₁⟩ :=
  have hE' : IsEmpty E.bare.W := hE
  have h₀ : IsEmpty E.bare.xBase₀.M := ⟨fun m => isEmptyElim (E.bare.incl₀ m)⟩
  have h₁ : IsEmpty E.bare.xBase₁.M := ⟨fun m => isEmptyElim (E.bare.incl₁ m)⟩
  let h : P.mapClass.Rep := ⟨(Quotient.exists_rep P.mapClass).choose,
    (Quotient.exists_rep P.mapClass).choose_spec⟩
  { i := isEmptyElim
    j := id
    isLocalDiffeomorph_i := fun w => isEmptyElim w
    isLocalDiffeomorph_j := (Diffeomorph.refl (𝓡∂ (2 + 1)) P.space.W ∞).isLocalDiffeomorph
    injective_i := fun w => isEmptyElim w
    injective_j := Function.injective_id
    isPreserving_i := fun w => isEmptyElim w
    isPreserving_j := P.space.orientation.isPreserving_id
    isCompl_range := by
      rw [range_id, range_eq_empty]
      exact isCompl_bot_top
    charMap_i := fun _ => rfl
    charMap_j := fun _ => rfl
    base₀ := .ofIsEmpty E.bare.xBase₀ P.bare.xBase₀
    base₁ := .ofIsEmpty E.bare.xBase₁ P.bare.xBase₁
    incl₀_i := fun m => isEmptyElim (α := E.bare.xBase₀.M) m
    incl₀_j := fun _ => rfl
    incl₁_i := fun m => isEmptyElim (α := E.bare.xBase₁.M) m
    incl₁_j := fun _ => rfl
    unionMap := h
    part₀ := .ofIsEmpty _ _ _ _
    part₁ := .refl P h
    bijective_arc := ⟨fun
      | .inl r, _, _ => (E.isEmpty_stratum.false (.inl r)).elim
      | _, .inl r, _ => (E.isEmpty_stratum.false (.inl r)).elim
      | .inr _, .inr _, h => congrArg Sum.inr h, fun r => ⟨.inr r, rfl⟩⟩
    bijective_coupon := ⟨fun
      | .inl c, _, _ => (E.isEmpty_stratum.false (.inr c)).elim
      | _, .inl c, _ => (E.isEmpty_stratum.false (.inr c)).elim
      | .inr _, .inr _, h => congrArg Sum.inr h, fun c => ⟨.inr c, rfl⟩⟩
    points_eq := ext fun w => ⟨fun hw => .inr ⟨w, hw, rfl⟩,
      Or.rec (fun ⟨w, _⟩ => hE.elim w) fun ⟨_, hw, h⟩ => h ▸ hw⟩
    source_i := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩
    source_j := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩
    target_i := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩
    target_j := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩ }

end FurtherTheory.GraphHQFT

end
