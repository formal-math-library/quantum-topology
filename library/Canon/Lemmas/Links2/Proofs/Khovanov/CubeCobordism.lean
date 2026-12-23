/-
The cobordisms between the smoothings of a link diagram: the version of the proofs and the official
one.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovEdge
import Canon.Lemmas.BarNatan.WireAct

/-!
# The cobordisms between the smoothings of a link diagram

The official `BarNatan.TangleDiagram.cubeCob` is the cobordism between two smoothings of a tangle
diagram in a disk, and `BarNatan.ArcDiagram.stateCobordism` is the cobordism between two smoothings
of the code of a link diagram. A tangle diagram without ends is the code of a link diagram together
with the regions of the disk, and on it the two cobordisms are equal, for any two states.

## Main results

* `Published2.Links.CubeCobordism.cubeCob_ofCode`: the two cobordisms are equal.
* `Published2.Links.CubeCobordism.exists_isRegions_ofCode`,
  `Published2.Links.CubeCobordism.exists_eq_ofCode`: every code gives a tangle diagram without ends,
  and every tangle diagram without ends comes from a code.
-/

open BarNatan

namespace Published2.Links.CubeCobordism

/-- The tangle diagram without ends that the code `Q` of a link diagram and its regions give. -/
def ofCode (Q : Diagram.PD) {n : ℕ} {region : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 → Fin n}
    {base : Option (Fin Q.numCrossings) → Fin n} {sides : Fin Q.loops → Sym2 (Fin n)}
    (h : (ArcDiagram.ofPD Q).IsRegions n region base sides) : TangleDiagram 0 :=
  ⟨Q.numCrossings, ArcDiagram.ofPD Q, Q.oddOver, n, region, base, sides, h⟩

/-- **The two cobordisms are equal.** On the tangle diagram given by the code of a link diagram,
with any choice of its regions, the official cobordism between the smoothings of two states is the
one of the proofs. -/
theorem cubeCob_ofCode (Q : Diagram.PD) {n : ℕ}
    {region : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 → Fin n}
    {base : Option (Fin Q.numCrossings) → Fin n} {sides : Fin Q.loops → Sym2 (Fin n)}
    (h : (ArcDiagram.ofPD Q).IsRegions n region base sides) (s t : Q.State) :
    (ofCode Q h).cubeCob s t = ArcDiagram.stateCobordism Q s t :=
  rfl

/-- Every code of a link diagram has regions, and so gives a tangle diagram without ends. -/
theorem exists_isRegions_ofCode (Q : Diagram.PD) :
    ∃ (n : ℕ) (region : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 → Fin n)
      (base : Option (Fin Q.numCrossings) → Fin n) (sides : Fin Q.loops → Sym2 (Fin n)),
      (ArcDiagram.ofPD Q).IsRegions n region base sides :=
  (ArcDiagram.isDrawable_ofPD Q).exists_isRegions

/-- Every tangle diagram without ends comes from the code of a link diagram. -/
theorem exists_eq_ofCode (T : TangleDiagram 0) :
    ∃ (Q : Diagram.PD) (n : ℕ) (region : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 → Fin n)
      (base : Option (Fin Q.numCrossings) → Fin n) (sides : Fin Q.loops → Sym2 (Fin n))
      (h : (ArcDiagram.ofPD Q).IsRegions n region base sides), T = ofCode Q h := by
  obtain ⟨m, A, o, n, region, base, sides, h⟩ := T
  let Q : Diagram.PD :=
    { numCrossings := m
      edge := fun d => OrientedTangleDiagram.dartOf (A.pair (Sum.inr ⟨d.1, d.2⟩))
      edge_edge := A.dartPair_dartPair
      edge_ne := fun d h => A.pair_ne (Sum.inr ⟨d.1, d.2⟩) (by
        have h2 := OrientedTangleDiagram.inr_dartOf (A.pair (Sum.inr ⟨d.1, d.2⟩))
        rw [h] at h2
        exact h2.symm)
      isOver := Diagram.PD.overOfOdd o
      isOver_rot := Diagram.PD.overOfOdd_rot _
      loops := A.loops
      planar := ⟨⟨A.dartPair_dartPair, h.1.faceCount_dartPair _⟩⟩ }
  have hA : ArcDiagram.ofPD Q = A := ArcDiagram.ext (fun x => by
    refine (OrientedTangleDiagram.inr_dartOf (A.pair _)).trans (congrArg A.pair ?_)
    exact OrientedTangleDiagram.inr_dartOf x) rfl
  have key : ∀ (A' : ArcDiagram (Fin m) (fun _ => 4) 0) (o' : Fin m → Bool), A' = A → o' = o →
      ∃ (n' : ℕ) (region' : _) (base' : _) (sides' : Fin A'.loops → Sym2 (Fin n'))
        (h' : A'.IsRegions n' region' base' sides'),
        (⟨m, A, o, n, region, base, sides, h⟩ : TangleDiagram 0) =
          ⟨m, A', o', n', region', base', sides', h'⟩ := by
    rintro _ _ rfl rfl
    exact ⟨_, _, _, _, h, rfl⟩
  exact ⟨Q, key (ArcDiagram.ofPD Q) Q.oddOver hA (funext fun c => by
    show Diagram.PD.overOfOdd o (c, 1) = o c
    simp [Diagram.PD.overOfOdd])⟩

end Published2.Links.CubeCobordism
