/-
The colours at the marked points of a refinement.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartColours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Ends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Refinement

/-!
# The colours at the marked points of a refinement

A refinement of coloured graphs respects the identifications of the boundary together with the
isomorphisms of the colours.  The condition on the colours applies at every marked point: the
tracks that its chosen track gives in both graphs correspond.  So the isomorphisms of the colours
of the arcs that end in the boundary are determined, and a multiple of them is no refinement.

## Main results

* `FurtherTheorems.GraphHQFT.Refinement.follows_of_carries`: the tracks of a marked point correspond.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.Carries.colourIso_eq`: the condition on the
  colours.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.Carries.iso_eq`: the isomorphisms of the colours
  at the boundary are determined.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {F : Refinement P Q}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {M : LabelledSurface S φ}
  {u : Colouring S φ P} {v : Colouring S φ Q} {B B' : XManifold.{0} PUnit.{1} PUnit.unit 2}
  {i : B.M → P.space.W} {i' : B'.M → Q.space.W} {f : {m // i m ∉ P.graph.support} → X}
  {f' : {m // i' m ∉ Q.graph.support} → X} {o : Bool} {E : M.EndIso u B i f o}
  {E' : M.EndIso v B' i' f' o} (hc : Continuous i') (hi : Function.Injective i')
  (hb : range i' ⊆ (𝓡∂ (2 + 1)).boundary Q.space.W)
  (hB : i' '' B'.basepoints ⊆ boundaryPoints Q.space) {a : Fin M.marks}

include hc hi hb hB in
/-- **The tracks of a marked point** in a graph and in its refinement correspond. -/
theorem follows_of_carries
    (hF : ∀ m, F.toDiffeomorph (i (E.toDiffeomorph m)) = i' (E'.toDiffeomorph m))
    {p : P.Point} {r : Fin P.graph.arcs × Bool} {γ : P.TipTrack p r}
    (hγ : Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ)
    {q : Q.Point} {r' : Fin Q.graph.arcs × Bool} {γ' : Q.TipTrack q r'}
    (hγ' : Carries (i' ∘ E'.toDiffeomorph) (M.track a).2 γ') :
    F.Follows φ γ'.track γ.track 1 := by
  obtain ⟨(δ : Path (M.track a).1.1 (M.pushed a)), ε, hδ, rfl, H⟩ := hγ
  -- the same path in the surface gives the track in the refinement
  obtain ⟨ε', rfl, H'⟩ : ∃ ε' : Path q.1 (Q.graph.copyPoint (.inl r'.1)
      (RibbonGraph.endPlace r'.2)), .mk ε' = γ' ∧
        ∀ s, (ε' s : Q.space.W) = i' (E'.toDiffeomorph (δ s).1) := by
    obtain rfl := E'.eq_tip hγ'
    have h := E'.eq_of_carries hc hi hb hγ' (p' := ⟨E'.off hc hi hb (M.track a).1.1,
        .inl (hB ⟨_, E'.image_basepoints ▸ ⟨_, (M.track a).1.2, rfl⟩, rfl⟩)⟩)
      (γ' := .mk ((δ.map (E'.off hc hi hb).continuous).cast rfl (Subtype.ext (E'.copyPoint_eq a))))
      ⟨δ, _, hδ, rfl, fun _ => rfl⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    exact ⟨_, (eq_of_heq h).symm, fun _ => rfl⟩
  have hε : ∀ s, (ε' s : Q.space.W) = F.toDiffeomorph (ε s).1 := fun s =>
    (H' s).trans ((hF _).symm.trans (congrArg F.toDiffeomorph (H s).symm))
  -- the end of the arc lies on the arc of which it is a piece
  obtain ⟨r', e'⟩ := r'
  obtain ⟨r, e⟩ := r
  have hp : ∀ b : unitSquare, ∃ b' : unitSquare, (Q.graph.copyPoint (.inl r') b : Q.space.W) =
      F.toDiffeomorph (P.graph.copyPoint (.inl (F.arc r')) b').1 := fun b => by
    obtain ⟨t, ht, h⟩ := F.arc_eq r' (b.1.1, b.1.2, 1) ⟨b.2.1, b.2.2, by norm_num⟩
    exact ⟨⟨(b.1.1, t), b.2.1, ht⟩, h⟩
  have h₁ : (Q.graph.copyPoint (.inl r') (RibbonGraph.endPlace e') : Q.space.W) =
      F.toDiffeomorph (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e)).1 := by
    have h := hε 1
    rwa [ε.target, ε'.target] at h
  obtain rfl : F.arc r' = r := by
    obtain ⟨b, h⟩ := hp (RibbonGraph.endPlace e')
    by_contra hr
    exact (P.graph.arc_disjoint _ _ hr).ne_of_mem
      (mem_image_of_mem _ ⟨b.2.1, b.2.2, by norm_num⟩) (mem_image_of_mem _
        ⟨(RibbonGraph.endPlace e).2.1, (RibbonGraph.endPlace e).2.2, by norm_num⟩)
      (F.toDiffeomorph.injective (h.symm.trans h₁))
  obtain ⟨b, hb⟩ := hp RibbonGraph.centre
  obtain ⟨η, hη, hη'⟩ := RibbonGraph.exists_path_eq_copyPath (V := P.space) (W := Q.space)
    F.toDiffeomorph.continuous F.toDiffeomorph.injective (.inl (F.arc r'))
    (Q.graph.copyPath (.inl r') (RibbonGraph.endPlace e') RibbonGraph.centre) (fun s => hp _) h₁ hb
  refine ⟨b, Path.Homotopic.Quotient.trans (.mk ε) (.mk η), hb, ?_,
    (GGraph.differsBy_one fun s => F.map_eq _ _ (hε s)).trans_mk _ _ fun s => F.map_eq _ _ (hη' s)⟩
  rw [Path.Homotopic.Quotient.trans_assoc, hη, RibbonGraph.copyPath_trans]
  rfl

variable {Φ Ψ : F.ColouringIso u v} {p : P.Point} {r : Fin P.graph.arcs × Bool}
  (γ : P.TipTrack p r) (hγ : GraphHQFT.Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ)
  {q : Q.Point} {r' : Fin Q.graph.arcs × Bool} (γ' : Q.TipTrack q r')
  (hγ' : GraphHQFT.Carries (i' ∘ E'.toDiffeomorph) (M.track a).2 γ')

/-- **The condition on the colours** of a refinement applies to every track that the chosen track
of a marked point gives. -/
theorem ColouringIso.Carries.colourIso_eq (h : Φ.Carries E E') :
    E'.colourIso γ' hγ' =
      Φ.iso γ'.track γ.track 1 (follows_of_carries hc hi hb hB h.1 hγ hγ') ≪≫
        S.action.unitIso.app _ ≪≫ E.colourIso γ hγ :=
  h.2 γ hγ γ' hγ' _

/-- **The isomorphisms of the colours at the boundary are determined** by the identifications with
the coloured surface, so that a multiple of them does not respect these. -/
theorem ColouringIso.Carries.iso_eq (h : Φ.Carries E E') (h' : Ψ.Carries E E') :
    Φ.iso γ'.track γ.track 1 (follows_of_carries hc hi hb hB h.1 hγ hγ') =
      Ψ.iso γ'.track γ.track 1 (follows_of_carries hc hi hb hB h.1 hγ hγ') :=
  Iso.ext ((cancel_mono (S.action.unitIso.app _ ≪≫ E.colourIso γ hγ).hom).1 (congrArg Iso.hom
    ((h.colourIso_eq hc hi hb hB γ hγ γ' hγ').symm.trans
      (h'.colourIso_eq hc hi hb hB γ hγ γ' hγ'))))

end FurtherTheorems.GraphHQFT.Refinement
