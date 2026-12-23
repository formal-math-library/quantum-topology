/-
Cells of two triangulations one of which crushes to the other.
-/
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Tracks
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# Cells across a crushing

The edge between two corners, in the two ways in which the library writes it; the face of a side;
a criterion for a family of sides to name every face once; and the injective map of the vertices
that a crushing induces on the points at the corners.

## Main results

* `SpineCalculus.edgeOf_eq_joinEdge`: the two ways of writing an edge agree.
* `SpineCalculus.exists_equiv_face`: sides naming every face once.
* `SpineCalculus.exists_vertexEmbedding_of_crushesTo`: the map of the vertices.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The edge between two distinct corners is the join of the two. -/
theorem edgeOf_eq_joinEdge {t : T.Tet} {a b : Fin 4} (h : a ≠ b) :
    edgeOf T t a b = T.joinEdge t a b := by
  rw [edgeOf_eq h]
  exact congrArg (T.edge t) (Subtype.ext (by simp [TetEdge.join, TetEdge.mk', h]))

/-- The face of a side of a tetrahedron. -/
def faceAt (T : GluedTetrahedra M) (x : T.Tet × Fin 4) : T.Face :=
  (T.side.symm x).1

/-- Glued sides have one face. -/
theorem faceAt_neighbourSide (x : T.Tet × Fin 4) :
    faceAt T (T.neighbourSide x.1 x.2) = faceAt T x := by
  simp [faceAt, neighbourSide]

/-- Two sides have one face only if they are equal or glued. -/
theorem eq_or_eq_neighbourSide_of_faceAt_eq {x y : T.Tet × Fin 4}
    (h : faceAt T y = faceAt T x) : y = x ∨ y = T.neighbourSide x.1 x.2 := by
  obtain ⟨⟨f, s⟩, rfl⟩ := T.side.surjective x
  obtain ⟨⟨g, u⟩, rfl⟩ := T.side.surjective y
  obtain rfl : g = f := by simpa [faceAt] using h
  have h2 : u = s ∨ u = !s := by cases u <;> cases s <;> simp
  rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp [neighbourSide])

/-- Every face is the face of a side. -/
theorem exists_faceAt_eq (f : T.Face) : ∃ x, faceAt T x = f :=
  ⟨T.side (f, false), by simp [faceAt]⟩

/-- Sides `r` and names `name` of all sides that are the same for glued sides, inverse to `r` and
naming each side's face by a side of that face: the faces correspond to the names. -/
theorem exists_equiv_face {ι : Sort*} (r : ι → T.Tet × Fin 4) (name : T.Tet × Fin 4 → ι)
    (hglue : ∀ x, name (T.neighbourSide x.1 x.2) = name x) (hr : ∀ i, name (r i) = i)
    (hname : ∀ x, faceAt T (r (name x)) = faceAt T x) :
    ∃ E : ι ≃ T.Face, (∀ i, E i = faceAt T (r i)) ∧ ∀ x, E (name x) = faceAt T x := by
  refine ⟨Equiv.ofBijective (fun i => faceAt T (r i)) ⟨fun i j h => ?_, fun f => ?_⟩,
    fun _ => rfl, hname⟩
  · rcases eq_or_eq_neighbourSide_of_faceAt_eq h with e | e
    · rw [← hr i, e, hr]
    · rw [← hr i, e, hglue, hr]
  · obtain ⟨x, rfl⟩ := exists_faceAt_eq f
    exact ⟨name x, hname x⟩

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'}

/-- A crushing that keeps corners at one point together gives an injective map of the vertices,
carrying each old corner to the like corner of its kept tetrahedron. -/
theorem exists_vertexEmbedding_of_crushesTo {keep : H.tri.Tet → H'.tri.Tet}
    (hc : CrushesTo H'.tri H.tri keep)
    (hsame : ∀ t u a b, cornerPoint H.quasiRegular t a = cornerPoint H.quasiRegular u b →
      cornerPoint H'.quasiRegular (keep t) a = cornerPoint H'.quasiRegular (keep u) b) :
    ∃ e : cornerSet H ↪ cornerSet H',
      ∀ t a, e (cornerVertex H t a) = cornerVertex H' (keep t) a := by
  obtain ⟨f, -, hf, -⟩ := exists_map_of_crushesTo (G := ℤ) hc
  have hsurj : ∀ x : cornerSet H, ∃ p : H.tri.Tet × Fin 4, cornerVertex H p.1 p.2 = x :=
    fun ⟨_, p, rfl⟩ => ⟨p, rfl⟩
  choose p hp using hsurj
  refine ⟨⟨fun x => cornerVertex H' (keep (p x).1) (p x).2, fun x y h => ?_⟩, fun t a => ?_⟩
  · rw [← hp x, ← hp y]
    refine Subtype.ext ?_
    exact ((hf _ _).symm.trans (congrArg f (congrArg Subtype.val h))).trans (hf _ _)
  · exact Subtype.ext (hsame _ _ _ _ (congrArg Subtype.val (hp (cornerVertex H t a))))

end SpineCalculus

end
