import Canon.Lemmas.Jacobi.Wheeling.Tree

/-!
# Rooted trees on a strand: the shared definitions

A tree with legs of plain colours and one further leg, its root, is read from the root as a Lie
word in the colours. To compare trees with Lie words the root is put on a strand: the sites are
`Option S`, the new site `none` is the strand and the sites `some s` are the colours.

## Main definitions

* `Jacobi.strandRootKinds κ`: the kinds of the sites `Option S` in which `none` is a strand.
* `Jacobi.TangleDiagram.rootAt D l`: the diagram `D` with its leg `l` moved to the strand.
* `Jacobi.Forest.strutLie k S`: the map from the free Lie algebra on the colours to the space of
  diagrams with a strand that sends a colour to the strut from the strand to the colour and a
  bracket to the commutator for the stacking product.
-/

noncomputable section

namespace Jacobi

/-- The kinds of the sites `Option S`: the new site `none` is a strand, and the sites of `S`
keep their kinds. -/
def strandRootKinds {S : Type} (κ : S → SiteKind) : Option S → SiteKind :=
  fun o => o.elim SiteKind.interval κ

/-- The new site is a strand. -/
theorem strandRootKinds_none {S : Type} (κ : S → SiteKind) :
    strandRootKinds κ none = SiteKind.interval :=
  rfl

/-- The original sites keep their kinds. -/
theorem strandRootKinds_some {S : Type} (κ : S → SiteKind) (s : S) :
    strandRootKinds κ (some s) = κ s :=
  rfl

/-- A strand and plain colours are strands and plain colours. -/
instance strandRootKinds.fact (S : Type) :
    Fact (∀ o, strandRootKinds (fun _ : S => SiteKind.asterisk) o = SiteKind.interval ∨
      strandRootKinds (fun _ : S => SiteKind.asterisk) o = SiteKind.asterisk) :=
  ⟨fun o => by
    cases o with
    | none => exact Or.inl rfl
    | some s => exact Or.inr rfl⟩

namespace TangleDiagram

variable {S : Type}

/-- The diagram on the sites `Option S` in which the leg `l` has been moved to the new site
`none`, where it is the only leg; the graph and the other legs are unchanged. -/
def rootAt (D : TangleDiagram S) (l : D.L) : TangleDiagram (Option S) where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun o => o.elim [l] fun s => (D.legs s).filter (· ≠ l)
  legs_nodup := fun o => by
    cases o with
    | none => exact List.nodup_singleton l
    | some s => exact (D.legs_nodup s).filter _
  legs_disjoint := fun o o' h a ha hb => by
    cases o with
    | none =>
      cases o' with
      | none => exact h rfl
      | some t =>
        rw [show a = l from List.mem_singleton.mp ha] at hb
        simpa using (List.mem_filter.mp hb).2
    | some s =>
      cases o' with
      | none =>
        rw [show a = l from List.mem_singleton.mp hb] at ha
        simpa using (List.mem_filter.mp ha).2
      | some t =>
        exact D.legs_disjoint s t (fun e => h (congrArg some e)) (List.mem_filter.mp ha).1
          (List.mem_filter.mp hb).1
  legs_cover := fun a => by
    by_cases ha : a = l
    · exact ⟨none, by simp [ha]⟩
    · obtain ⟨s, hs⟩ := D.legs_cover a
      exact ⟨some s, List.mem_filter.mpr ⟨hs, by simpa using ha⟩⟩
  linked_leg := D.linked_leg

/-- The moved leg is the only leg on the strand. -/
@[simp]
theorem rootAt_legs_none (D : TangleDiagram S) (l : D.L) : (D.rootAt l).legs none = [l] :=
  rfl

/-- The other legs stay at their colours. -/
@[simp]
theorem rootAt_legs_some (D : TangleDiagram S) (l : D.L) (s : S) :
    (D.rootAt l).legs (some s) = (D.legs s).filter (· ≠ l) :=
  rfl

/-- Moving a leg to the strand does not change the graph. -/
@[simp]
theorem rootAt_graph (D : TangleDiagram S) (l : D.L) : (D.rootAt l).graph = D.graph :=
  rfl

end TangleDiagram

namespace Forest

open TangleDiagram

attribute [local instance] LieRing.ofAssociativeRing

variable (k : Type*) [CommRing k] (S : Type) [DecidableEq S]

/-- The map from the free Lie algebra on the colours `S` to the space of diagrams on a strand
and the plain colours `S`: a colour goes to the strut from the strand to the colour, and a
bracket to the commutator for the stacking product. -/
def strutLie : FreeLieAlgebra k S →ₗ[k]
    TangleSpace k (strandRootKinds fun _ : S => SiteKind.asterisk) :=
  (FreeAlgebra.lift k fun s : S =>
      TangleSpace.of k (strandRootKinds fun _ : S => SiteKind.asterisk)
        (struts none (some s) (Option.some_ne_none s).symm 1)).toLinearMap ∘ₗ
    (FreeLieAlgebra.toFreeAlgebra k S : FreeLieAlgebra k S →ₗ[k] FreeAlgebra k S)

variable {k S}

/-- A colour goes to the strut from the strand to the colour. -/
@[simp]
theorem strutLie_of (s : S) :
    strutLie k S (FreeLieAlgebra.of k s)
      = TangleSpace.of k (strandRootKinds fun _ : S => SiteKind.asterisk)
        (struts none (some s) (Option.some_ne_none s).symm 1) := by
  change FreeAlgebra.lift k _ (FreeLieAlgebra.toFreeAlgebra k S (FreeLieAlgebra.of k s)) = _
  rw [FreeLieAlgebra.toFreeAlgebra_of, FreeAlgebra.lift_ι_apply]

/-- A bracket goes to the commutator for the stacking product. -/
theorem strutLie_lie (a b : FreeLieAlgebra k S) :
    strutLie k S ⁅a, b⁆ = strutLie k S a * strutLie k S b - strutLie k S b * strutLie k S a := by
  change FreeAlgebra.lift k _ (FreeLieAlgebra.toFreeAlgebra k S ⁅a, b⁆) = _
  rw [FreeLieAlgebra.toFreeAlgebra_lie, map_sub, map_mul, map_mul]
  rfl

/-- The Lie monomial of a bracketing pattern of colours goes to the class of the rooted tree of
the pattern, with its root on the strand. -/
theorem strutLie_monomial (t : FreeMagma S) :
    strutLie k S (FreeLieAlgebra.monomial k S t)
      = TangleSpace.of k (strandRootKinds fun _ : S => SiteKind.asterisk)
        ((RootedDiagram.ofMagma some t).place none) :=
  (TangleSpace.of_place_ofMagma (k := k) (strandRootKinds fun _ : S => SiteKind.asterisk)
    (some : S → Option S) (z := none) rfl (fun _ => rfl)
    (fun s => (Option.some_ne_none s).symm) t).symm

end Forest

end Jacobi

end
