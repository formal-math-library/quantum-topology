import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreBalls
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.MouthDisc
import Canon.Lemmas.LatticeConjectures.Skein.Model.BodyFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarPieces

/-!
# The boxes at the vertices as the links of the vertices

The link of a vertex is glued from one triangle for each flag at the vertex, with coordinates for
the edge, the two-cell and the three-cell. A vertex surface lays each link onto the boundary of
the box of a vertex body, the parts next to the edges onto the mouths of the legs by the formula
of the mouths.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.LinkSpace`: the links of all vertices.
* `LatticeConjectures.PlaquetteCurves.linkVertex`: the vertex of a point of a link.
* `LatticeConjectures.Skein.ThickGraph.IsVertexSurface`: the vertex surfaces.

## Main results

* `LatticeConjectures.PlaquetteCurves.vert_change_succ`: these changes keep the vertex.
-/

namespace LatticeConjectures

open CombinatorialMapB Function Set SimplexGluing

noncomputable section

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*}

namespace PlaquetteCurves

variable (L : PlaquetteCurves Γ P)

/-- The links of all vertices, glued by the changes of the edge, the two-cell and the
three-cell. -/
abbrev LinkSpace : Type u :=
  SimplexGluing.Space fun i : Fin 3 => L.change i.succ

/-- The changes of edge, two-cell and three-cell keep the vertex. -/
theorem vert_change_succ (i : Fin 3) (f : L.Flag) :
    Γ.vert (L.change i.succ f).1.1.1 = Γ.vert f.1.1.1 := by
  fin_cases i
  · change Γ.vert (L.otherEdge f).1.1.1 = _
    obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
    rw [L.otherEdge_eq f hk hend, L.chord_vert]
    have key : ∀ n, n ≤ k → Γ.vert (L.next^[n] f.1.1).1 = Γ.vert f.1.1.1 := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have hc := hk n (by omega)
        rw [iterate_succ_apply'] at hc ⊢
        rw [next, joinPoint_side] at hc
        rw [next, show (joinPoint (L.chord (L.next^[n] f.1.1))).1 = (L.chord (L.next^[n] f.1.1)).1
          from ?_, L.chord_vert, ih (by omega)]
        revert hc
        generalize L.chord (L.next^[n] f.1.1) = y
        intro hc
        obtain ⟨d, c, t, j⟩ := y
        obtain rfl : c = true := hc
        rfl
    exact key k le_rfl
  · exact congrArg Γ.vert (L.otherCell_dart f)
  · rfl

/-- The vertex of a point of a link. -/
def linkVertex : L.LinkSpace → V :=
  Quot.lift (fun a => Γ.vert a.1.1.1.1) fun _ _ ⟨i, hb, _⟩ => by
    simp only [hb, L.vert_change_succ i]

/-- The vertex at a point of the triangle of a flag. -/
theorem linkVertex_mk (f : L.Flag) (u : stdSimplex ℝ (Fin 3)) :
    L.linkVertex (SimplexGluing.mk _ f u) = Γ.vert f.1.1.1 :=
  rfl

end PlaquetteCurves

namespace Skein.ThickGraph

variable (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The offset of the loops across a mouth, on the scale of its rim. -/
def mouthOffset : ℝ :=
  32 / 7 * G.collarWidth L

/-- A vertex surface: the link of every vertex laid onto the boundary of the box of a body, with
the part next to an edge on the mouth of its leg. -/
structure IsVertexSurface (H : L.LinkSpace → ℝ × ℝ × ℝ) : Prop where
  continuous : Continuous H
  injOn : ∀ y y', L.linkVertex y = L.linkVertex y' → H y = H y' → y = y'
  image : ∀ v, H '' {y | L.linkVertex y = v} = bodyBox \ bodyBoxOpen
  mouth : ∀ (f : L.Flag) (u : stdSimplex ℝ (Fin 3)), 1 / 2 ≤ (u : Fin 3 → ℝ) 0 →
    H (SimplexGluing.mk _ f u) =
      (legPosition Γ G.base f.1.1.1 +
          (L.mouthPoint (G.mouthOffset L) f (2 * (u : Fin 3 → ℝ) 1, 2 * (u : Fin 3 → ℝ) 2)).1, 1,
        (L.mouthPoint (G.mouthOffset L) f (2 * (u : Fin 3 → ℝ) 1, 2 * (u : Fin 3 → ℝ) 2)).2)

/-- The offsets suit the points of every leg. -/
theorem isRimOffset_mouthOffset (d : D) (top : Bool) (h : 0 < L.mid (Γ.edge d) top) :
    IsRimOffset (G.mouthOffset L) (L.mid (Γ.edge d) top) := by
  obtain ⟨h₀, h₁, hsep, -⟩ := G.collarGap_spec L
  obtain ⟨hw, hw'⟩ := G.collarWidth_pos L
  refine ⟨mul_pos (by norm_num) hw, by simp only [mouthOffset]; linarith, fun h2 => ?_⟩
  have hs := hsep ⟨d, false, top, ⟨0, h⟩⟩ ⟨d, false, top, ⟨1, h2⟩⟩ rfl rfl (by simp)
  have hpos : (0 : ℝ) < (L.mid (Γ.edge d) top : ℝ) + 1 := by positivity
  have e : G.pointAcross (⟨d, false, top, ⟨0, h⟩⟩ : Γ.SidePoint L.mid L.corner) -
      G.pointAcross (⟨d, false, top, ⟨1, h2⟩⟩ : Γ.SidePoint L.mid L.corner) =
      1 / 4 / ((L.mid (Γ.edge d) top : ℝ) + 1) := by
    have hm : (Γ.sidePoints L.mid L.corner d false top : ℕ) = L.mid (Γ.edge d) top := rfl
    simp only [pointAcross, Bool.false_eq_true, if_false, hm]
    push_cast
    field_simp
    ring
  rw [e, abs_of_pos (by positivity)] at hs
  simp only [mouthOffset, collarWidth]
  have e' : (4 : ℝ) / 7 / ((L.mid (Γ.edge d) top : ℝ) + 1) =
      16 / 7 * (1 / 4 / ((L.mid (Γ.edge d) top : ℝ) + 1)) := by ring
  linarith

end Skein.ThickGraph

end

end LatticeConjectures
