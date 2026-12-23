/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MapChange
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.MapMove
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrackFilling

/-!
# Readings for two maps in a homotopy class

A coloured graph with a map in its class is read along a system of tracks.  For another map in the
class, the reading along the same tracks has the same colours and morphisms, and its tracks in the
target are followed by the homotopy.

## Main results

* `FurtherTheory.GraphHQFT.Moved.of_eq`: colourings with equal colours and homotopic tracks.
* `FurtherTheory.GraphHQFT.ColouredXGraph.homOfTracks_heq`: the morphisms do not depend on the map.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A colouring is moved to one with equal colours and morphisms and homotopic tracks. -/
theorem Moved.of_eq [PathConnectedSpace X] {W : HQFT.Cobordism.{0} 2}
    {Γ : SurgeryHQFT.RibbonGraph W} {g : C(↥Γ.supportᶜ, X)} {u u' : SurgeryHQFT.Colouring S φ Γ g}
    (hA : ∀ a, (u'.arcTrack a).Homotopic (u.arcTrack a))
    (hT : ∀ c, (u'.couponTrack c).Homotopic (u.couponTrack c)) (hd : ∀ a, u'.degree a = u.degree a)
    (hc : ∀ a, u'.colour a = u.colour a) (hi : ∀ c i, u'.inElem c i = u.inElem c i)
    (ho : ∀ c i, u'.outElem c i = u.outElem c i) (hm : ∀ c, u'.hom c ≍ u.hom c) : Moved u u' := by
  obtain ⟨A, T, d, h₁, V, h₂, a, h₃, b, h₄, m⟩ := u'
  obtain rfl : d = u.degree := funext hd
  obtain rfl : V = u.colour := funext hc
  obtain rfl : a = u.inElem := funext fun c => funext (hi c)
  obtain rfl : b = u.outElem := funext fun c => funext (ho c)
  obtain rfl : m = u.hom := funext fun c => eq_of_heq (hm c)
  exact .of_tracks u hA hT h₁ h₃ h₄

variable [RightRigidCategory C] {P : ColouredXGraph S φ} (g g' : P.mapClass.Rep) (t : P.TrackSystem)

/-- The morphism of a coupon along its track does not depend on the map in the homotopy class. -/
theorem ColouredXGraph.homOfTracks_heq (c : Fin P.graph.coupons) :
    (P.withMap g).colouring.homOfTracks (P := (P.withMap g).toMappedGraph) (fun e => (t e).2) c ≍
      (P.withMap g').colouring.homOfTracks (P := (P.withMap g').toMappedGraph)
        (fun e => (t e).2) c := by
  have cancel : ∀ {A B B' : C} (_ : B = B') {a : A ≅ (S.action.F 1).obj B}
      {a' : A ≅ (S.action.F 1).obj B'}
      (_ : a ≪≫ S.action.unitIso.app B ≍ a' ≪≫ S.action.unitIso.app B'), a ≍ a' := by
    rintro A B _ rfl a a' h
    exact heq_of_eq (by simpa using congrArg (· ≪≫ (S.action.unitIso.app B).symm) (eq_of_heq h))
  have key : ∀ {m n : ℕ} {ε : Fin m → Bool} {δ : Fin n → Bool} {Y Z Z₁ : Fin m → C}
      {Y' Z' Z₁' : Fin n → C} {a : ∀ i, Y i ≅ (S.action.F 1).obj (Z i)}
      {a₁ : ∀ i, Y i ≅ (S.action.F 1).obj (Z₁ i)} {b : ∀ i, Y' i ≅ (S.action.F 1).obj (Z' i)}
      {b₁ : ∀ i, Y' i ≅ (S.action.F 1).obj (Z₁' i)} (_ : Z = Z₁) (_ : Z' = Z₁')
      (_ : ∀ i, a i ≍ a₁ i) (_ : ∀ i, b i ≍ b₁ i)
      (h : tensorObj (fun i => signed (ε i) (Y i)) ⟶ tensorObj fun i => signed (δ i) (Y' i)),
      S.action.unitIso.inv.app (tensorObj fun i => signed (ε i) (Z i)) ≫
          (tensorIso (S.action.F 1) rfl fun i => signedIso (S.action.F 1) (a i) rfl).inv ≫ h ≫
          (tensorIso (S.action.F 1) rfl fun i => signedIso (S.action.F 1) (b i) rfl).hom ≫
            S.action.unitIso.hom.app (tensorObj fun i => signed (δ i) (Z' i)) ≍
        S.action.unitIso.inv.app (tensorObj fun i => signed (ε i) (Z₁ i)) ≫
          (tensorIso (S.action.F 1) rfl fun i => signedIso (S.action.F 1) (a₁ i) rfl).inv ≫ h ≫
          (tensorIso (S.action.F 1) rfl fun i => signedIso (S.action.F 1) (b₁ i) rfl).hom ≫
            S.action.unitIso.hom.app (tensorObj fun i => signed (δ i) (Z₁' i)) := by
    rintro m n ε δ Y Z _ Y' Z' _ a a₁ b b₁ rfl rfl ha hb h
    obtain rfl : a = a₁ := funext fun i => eq_of_heq (ha i)
    obtain rfl : b = b₁ := funext fun i => eq_of_heq (hb i)
    rfl
  have hz : ∀ top (i : Fin (P.graph.legs c top).length), _ = _ := fun top i =>
    congrArg (fun a => (S.action.F a).obj
        (P.colouring.colour (t (.inl ((P.graph.legs c top).get i).1)).2))
      ((ColouredMappedGraph.elem_leg_track (P := P.withMap g) t c top i).symm.trans
        (ColouredMappedGraph.elem_leg_track (P := P.withMap g') t c top i))
  have hl := fun top i => cancel (hz top i)
    ((ColouredMappedGraph.leg_heq (P := P.withMap g) t c top i).trans
      (ColouredMappedGraph.leg_heq (P := P.withMap g') t c top i).symm)
  exact key (funext (hz false)) (funext (hz true)) (hl false) (hl true) _

/-- The morphism of a coupon in a filling that is read is that of the reading. -/
theorem ColouredMappedGraph.Reading.hom_toFilling {P : ColouredMappedGraph S φ} (r : P.Reading)
    (hP : P.IsFilling) (c : Fin P.graph.coupons) : (r.toFilling hP).colouring.hom c ≍ r.hom c := by
  have key : ∀ {A A' B B' : C} {i : A ≅ A'} {o : B ≅ B'} (_ : ∃ e, i = eqToIso e)
      (_ : ∃ e, o = eqToIso e) (m : A ⟶ B), i.inv ≫ m ≫ o.hom ≍ m := by
    rintro A _ B _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ m
    exact heq_of_eq (by simp)
  exact key (rowIso_eqToIso ..) (rowIso_eqToIso ..) _

variable {g g' t} (H : g.1.1.HomotopyRel g'.1.1
  (Subtype.val ⁻¹' (range P.space.incl₁ ∪ P.points))) (hP : P.IsFilling)

/-- A homotopy relative to the boundary between two maps in the class of a graph moves the fillings
that are read. -/
def mapMove (r : (P.withMap g).Reading) : MapMove (r.toFilling hP) where
  map := g'.1.1.comp ⟨hP.2.complement, hP.2.complement.continuous⟩
  homotopy :=
    { toHomotopy := H.toHomotopy.compContinuousMap ⟨hP.2.complement, hP.2.complement.continuous⟩
      prop' := by
        rintro s _ ⟨m, rfl⟩
        exact H.eq_fst s (.inl ⟨m, rfl⟩) }

variable {A : ∀ r, Path x (g.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image g (t (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap g).toMappedGraph) r)))
  {T : ∀ c, Path x (g.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image g (t (.inr c)).2)
  {A' : ∀ r, Path x (g'.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA' : ∀ r, .mk (A' r) = (GGraph.image g' (t (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap g').toMappedGraph) r)))
  {T' : ∀ c, Path x (g'.1.1 (P.graph.copy (.inr c)))}
  (hT' : ∀ c, .mk (T' c) = GGraph.image g' (t (.inr c)).2)

/-- **The readings along the same tracks for two maps** in the class of a graph differ by the
homotopy. -/
theorem moved_mapMove [PathConnectedSpace X] :
    Moved (mapMove H hP (.ofTracks hA hT)).filling.colouring
      ((ColouredMappedGraph.Reading.ofTracks (P := P.withMap g') hA' hT').toFilling
        hP).colouring := by
  have hp : ∀ (p : P.Point) s, H (s, p.1) = x := fun p s => by
    refine (H.eq_fst s ?_).trans (g.1.2 _ p.2)
    rcases p.2 with (⟨m, -, -⟩ | ⟨m, -, h⟩) | h
    exacts [(hP.1.false m).elim, .inl ⟨m, h⟩, .inr h]
  refine Moved.of_eq (fun a => Path.Homotopic.Quotient.eq.1 ?_)
    (fun c => Path.Homotopic.Quotient.eq.1 ?_) (fun a => ?_) (fun _ => rfl) (fun c i => ?_)
    (fun c i => ?_) fun c => ?_
  · have h : ∀ (g : P.mapClass.Rep) r, GGraph.image g ((t (.inl r)).2.trans
        (.mk (P.graph.copyPath (.inl r) RibbonGraph.centre (RibbonGraph.endPlace true)))) = _ :=
      fun g r => GGraph.image_trans g _ _
    refine (hA' _).trans ((h g' _).symm.trans
      ((GGraph.image_eq_trans_evalAt H.toHomotopy (hp _) _).trans ?_))
    exact congrArg (Path.Homotopic.Quotient.trans · _) ((h g _).trans (hA _).symm)
  · exact (hT' c).trans ((GGraph.image_eq_trans_evalAt H.toHomotopy (hp _) _).trans
      (congrArg (Path.Homotopic.Quotient.trans · _) (hT c).symm))
  · exact (MappedGraph.imageDegree_image (P := (P.withMap g').toMappedGraph) _).trans
      (MappedGraph.imageDegree_image (P := (P.withMap g).toMappedGraph) _).symm
  · exact (ColouredMappedGraph.elem_leg_track (P := P.withMap g') t c false i).symm.trans
      (ColouredMappedGraph.elem_leg_track (P := P.withMap g) t c false i)
  · exact (ColouredMappedGraph.elem_leg_track (P := P.withMap g') t c true _).symm.trans
      (ColouredMappedGraph.elem_leg_track (P := P.withMap g) t c true _)
  · have h := (ColouredMappedGraph.Reading.ofTracks (P := P.withMap g) hA hT).hom_toFilling hP c
    have h' := (ColouredMappedGraph.Reading.ofTracks (P := P.withMap g') hA' hT').hom_toFilling hP c
    exact h'.trans ((P.homOfTracks_heq g' g t c).trans h.symm)

end FurtherTheory.GraphHQFT
