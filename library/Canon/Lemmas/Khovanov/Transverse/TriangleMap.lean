/-
The isomorphism of a transverse third move exists.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.Transverse.RelabellingMap
import Canon.Lemmas.Khovanov.Transverse.TriangleIdentification
import Canon.Lemmas.Khovanov.Transverse.TriangleImage
import Canon.Lemmas.Khovanov.Transverse.TrianglePositionEquiv

/-!
# The isomorphism of a transverse third move

In the position of a transverse third move the relation of chains of Lee's proof induces
isomorphisms of Khovanov homology in all bidegrees.  The relation of three letters with one
negative at the end of a braid word is such a move of the closure diagrams.

## Main results

* `KhovanovB.exists_triangleInduced`: the isomorphisms in position.
* `KhovanovB.exists_isTriangleMap_relation`: those of the relation of three letters.
-/

open Diagram

namespace KhovanovB

variable {D' : PD} {o' : D'.Orientation}

/-- The relation of a third move induces an isomorphism. -/
theorem exists_triangleInduced {D : PD} {o : D.Orientation} {a b c : D.Crossing}
    {x y z : D.Dart} {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    {Ψ : D.Dart → D'.Dart} (hpos : IsTrianglePosition D o a b c x y z)
    (hf : ∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hΨ : D.IsOmega3At D' x y z f r Ψ)
    (hout : ∀ k i, o'.out (f k, i + r k) = o.out (k, i))
    (b₁ : (D.resolve c false).Crossing) (hb₁ : (b₁ : ℕ) = b)
    (a₂ : ((D.resolve c false).resolve b₁ false).Crossing) (ha₂ : (a₂ : ℕ) = a) :
    ∃ μ : HomologyIso ⟨D, o⟩ ⟨D', o'⟩,
      IsInducedBy (fun _ => triangleRelation D D' a b c x y z f r Ψ b₁ a₂) μ := by
  choose J e hJ _ _ hrep he using fun i j =>
    exists_triangleEquiv_of_position hpos hf hΨ hout b₁ hb₁ a₂ ha₂ i j
  have hopp : oppositeCorner f r x = (f b, x.2 + 2 + r b) := by
    rw [oppositeCorner, hpos.2.2.2.1]
  refine ⟨e, fun i j => ⟨fun q => ?_, fun ζ ζ' hζ => ?_⟩⟩
  · obtain ⟨ζ, rfl⟩ : ∃ ζ, cycleClass ℤ D o i j ζ = q := Submodule.Quotient.mk_surjective _ q
    obtain ⟨ζ₀, v, w, hv, hw, hζ₀, hcls⟩ := hrep i j ζ
    obtain ⟨h, -⟩ := he i j ζ₀ v hv w hw hζ₀
    exact ⟨ζ₀, ⟨_, h⟩, ⟨J i j, v, w, hJ i j, hv, hw, hζ₀, by rw [hopp]⟩, hcls⟩
  · obtain ⟨J', v, w, hJ', hv, hw, hζ₀, hζ'⟩ := hζ
    obtain ⟨h, hx⟩ := he i j ζ v hv w hw hζ₀
    refine hx.trans (congrArg _ (Subtype.ext ?_))
    rw [hζ', hopp,
      hJ'.apply_eq hpos hf hΨ (hJ i j) (support_of_mem_range hpos hb₁ ha₂ hv),
      hJ'.apply_eq hpos hf hΨ (hJ i j) (support_of_mem_range_resolveIncl hw)]

/-- Diagrams with a relabelling that keeps the directions have an isomorphism of a planar
isotopy. -/
theorem exists_isRelabellingMap_of_isoCarrying {X Y : Σ D : PD, D.Orientation}
    (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out) : ∃ e : HomologyIso X Y, IsRelabellingMap e := by
  obtain ⟨hl, f, r, he, hov, hout⟩ := h
  exact exists_isRelabellingMap ⟨hl, he, hov⟩ hout

variable {n : ℕ}

/-- The relation of three letters with one negative at the end of a word has the isomorphism of
a third move. -/
theorem exists_isTriangleMap_relation (w : List (Fin (n - 1) × Bool))
    (k l : Fin (n - 1)) (hkl : k.val + 1 = l.val) :
    ∃ Φ : HomologyIso
      ⟨Braid.closureDiagram (w ++ [(k, true), (l, true), (k, false)]), Braid.closureOrientation _⟩
      ⟨Braid.closureDiagram (w ++ [(l, false), (k, true), (l, true)]), Braid.closureOrientation _⟩,
      IsTriangleMap Φ := by
  obtain ⟨f₁, h₁⟩ := Braid.isIsoVia_triangleDiagram w k l
  obtain ⟨f₃, h₃⟩ := Braid.isIsoVia_triangleDiagram' w k l
  obtain ⟨ρ, hρ⟩ := exists_isRelabellingMap_of_isoCarrying (X := ⟨_, Braid.closureOrientation _⟩)
    (Y := ⟨Braid.triangleDiagram w k l, Braid.triangleOrientation w k l⟩)
    ⟨h₁.1, _, _, h₁.2.1, h₁.2.2, fun c r => by
      show decide (r + 0 = 0 ∨ r + 0 = 3) = decide (r = 0 ∨ r = 3)
      rw [add_zero]⟩
  obtain ⟨ρ', hρ'⟩ := exists_isRelabellingMap_of_isoCarrying
    (X := ⟨Braid.triangleDiagram' w k l, Braid.triangleOrientation' w k l⟩)
    (Y := ⟨_, Braid.closureOrientation _⟩)
    (PD.IsoCarrying.symm ⟨h₃.1, _, _, h₃.2.1, h₃.2.2, fun c r => by
      show decide (r + 0 = 0 ∨ r + 0 = 3) = decide (r = 0 ∨ r = 3)
      rw [add_zero]⟩)
  have hlen : (w ++ [(k, true), (l, true), (k, true)]).length = w.length + 3 := by simp
  have ha : (Braid.Triple.first w k l k : ℕ) + 3 = (Braid.triangleDiagram w k l).numCrossings :=
    hlen.symm
  have hb : (Braid.Triple.second w k l k : ℕ) + 2 =
      (Braid.triangleDiagram w k l).numCrossings := by
    rw [Braid.Triple.second_val]
    exact (Nat.add_assoc _ 1 2).trans hlen.symm
  have hc : (Braid.Triple.third w k l k : ℕ) + 1 =
      (Braid.triangleDiagram w k l).numCrossings := by
    rw [Braid.Triple.third_val]
    exact (Nat.add_assoc _ 2 1).trans hlen.symm
  have hf : ∀ x : Fin (w ++ [(k, true), (l, true), (k, true)]).length,
      (Braid.triangleEquiv w k l x : ℕ) =
      if x = Braid.Triple.first w k l k then (Braid.Triple.second w k l k : ℕ)
      else if x = Braid.Triple.second w k l k then (Braid.Triple.first w k l k : ℕ) else x := by
    intro x
    show ((Equiv.swap (Braid.Triple.first w k l k) (Braid.Triple.second w k l k) x : Fin _) : ℕ) = _
    rw [Equiv.swap_apply_def]
    split_ifs <;> rfl
  let b₁ : ((Braid.triangleDiagram w k l).resolve (Braid.Triple.third w k l k) false).Crossing :=
    ⟨w.length + 1, by
      show _ < (Braid.triangleDiagram w k l).numCrossings - 1
      rw [show (Braid.triangleDiagram w k l).numCrossings = w.length + 3 from hlen]
      omega⟩
  let a₂ : (((Braid.triangleDiagram w k l).resolve (Braid.Triple.third w k l k) false).resolve b₁
      false).Crossing :=
    ⟨w.length, by
      show _ < (Braid.triangleDiagram w k l).numCrossings - 1 - 1
      rw [show (Braid.triangleDiagram w k l).numCrossings = w.length + 3 from hlen]
      omega⟩
  have hpos : IsTrianglePosition (Braid.triangleDiagram w k l) (Braid.triangleOrientation w k l)
      (Braid.Triple.first w k l k) (Braid.Triple.second w k l k) (Braid.Triple.third w k l k)
      (Braid.triangleOver w k l) (Braid.triangleUnder w k l) (Braid.triangleUnder' w k l) :=
    ⟨ha, hb, hc, rfl, Or.inl ⟨rfl, rfl⟩, Braid.isOver_triangleOver w k l,
      Braid.isOver_triangleUnder w k l, Braid.isOver_triangleUnder' w k l,
      (Braid.sign_triangleDiagram w k l).2.2⟩
  have hout : ∀ (x : (Braid.triangleDiagram w k l).Crossing) (t : ZMod 4),
      (Braid.triangleOrientation' w k l).out (Braid.triangleEquiv w k l x, t + 0) =
        (Braid.triangleOrientation w k l).out (x, t) := fun x t => by
    show decide (t + 0 = 0 ∨ t + 0 = 3) = decide (t = 0 ∨ t = 3)
    rw [add_zero]
  have hΨ := Braid.isOmega3At_triangleDiagram w k l hkl
  obtain ⟨μ, hμ⟩ := exists_triangleInduced hpos hf hΨ hout b₁
    (Braid.Triple.second_val w k l k).symm a₂ (Braid.Triple.first_val w k l k).symm
  have hmove : PD.IsTransverseReidemeisterMove
      ⟨Braid.triangleDiagram w k l, Braid.triangleOrientation w k l⟩
      ⟨Braid.triangleDiagram' w k l, Braid.triangleOrientation' w k l⟩ :=
    ⟨.inr (.inr (false, true, true)), fun h => absurd h (by decide),
      Braid.isOrientedReidemeisterMove_triangleDiagram w k l hkl⟩
  exact ⟨ρ.trans (μ.trans ρ'), ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, b₁, a₂, μ,
    hmove, hpos, hf, fun _ _ _ _ => rfl, hΨ, hout, (Braid.Triple.second_val w k l k).symm,
    (Braid.Triple.first_val w k l k).symm, hμ, ρ, ρ', hρ, hρ', rfl⟩⟩

/-- The relation of three letters with one negative at the end of a word is realised by a third
move. -/
theorem exists_isTransverseStepMap_relation (w : List (Fin (n - 1) × Bool))
    (k l : Fin (n - 1)) (hkl : k.val + 1 = l.val) :
    ∃ Φ : HomologyIso
      ⟨Braid.closureDiagram (w ++ [(k, true), (l, true), (k, false)]), Braid.closureOrientation _⟩
      ⟨Braid.closureDiagram (w ++ [(l, false), (k, true), (l, true)]), Braid.closureOrientation _⟩,
      IsTransverseStepMap Φ :=
  (exists_isTriangleMap_relation w k l hkl).imp fun _ h => .inr (.inr (.inr h))

end KhovanovB
