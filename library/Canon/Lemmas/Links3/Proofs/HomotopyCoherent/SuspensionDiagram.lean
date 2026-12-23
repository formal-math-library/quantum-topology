import Canon.Lemmas.HomotopyCoherent.HocolimOfSuspension
import Canon.Published3.HomotopyCoherent.DiagramMap
import Canon.Published3.HomotopyCoherent.SuspensionDiagram

/-!
# Homotopy colimits of diagrams of suspensions

The proofs allow any homotopy coherent diagram `G'` whose spaces and maps are, by given
homeomorphisms, the reduced suspensions of those of a diagram `G`.  Such a diagram is isomorphic to
the official suspension of `G`, and the homeomorphism of the proofs from the suspension of the
homotopy colimit of `G` to the homotopy colimit of `G'` is the official one, followed by the
homeomorphism of homotopy colimits that the isomorphism induces.
-/

universe v u w

open CategoryTheory HomotopyCoherentDiagram PointedTopCat unitInterval

namespace Published3.Links.SuspensionDiagram

variable {C : Type u} [Category.{v} C] {X X' : C → Type w} [∀ c, TopologicalSpace (X c)]
  [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  (G : HomotopyCoherentDiagram X pt) (G' : HomotopyCoherentDiagram X' pt')
  (h : ∀ c, (suspension.obj (PointedTopCat.of (X c) (pt c))).right ≃ₜ X' c)
  (hpt : ∀ c, h c (suspension.obj (PointedTopCat.of (X c) (pt c))).pt = pt' c)
  (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I) (a : X x) (s : I),
    G'.map p (t, h x (Quot.mk _ (a, s))) = h y (Quot.mk _ (G.map p (t, a), s)))

/-- The isomorphism from the official suspension of `G` to a diagram whose spaces and maps are the
suspensions of those of `G`. -/
def toDiagram : CoherentDiagramMap (suspensionDiagram G) G' :=
  StrictMap.ofHomeomorph _ _ h hpt fun p t => Quot.ind fun a => hmap p t a.1 a.2

/-- The homeomorphism of the proofs is the official one, up to the isomorphism of the diagrams of
suspensions. -/
theorem suspensionHomeomorph_eq :
    Hocolim.suspensionHomeomorph G G' h hpt hmap = (hocolimSuspensionHomeomorph G).trans
      (hocolimHomeomorph (toDiagram G G' h hpt hmap) fun c => (h c).isHomeomorph) := by
  refine Homeomorph.ext fun z => ?_
  obtain ⟨⟨z, s⟩, rfl⟩ := Quot.exists_rep z
  induction z using Hocolim.induction_on G with
  | base => rfl
  | mk p t a => rfl

end Published3.Links.SuspensionDiagram
