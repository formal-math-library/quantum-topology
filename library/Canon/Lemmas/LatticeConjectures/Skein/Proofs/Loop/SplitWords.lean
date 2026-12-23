/-
The lists of the rows of a vertex whose root comes in.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MirrorWords

/-!
# The words of a vertex whose root comes in

At a vertex whose root comes in, with the ribbons along the branching and the root as first leg,
the labels of the corners and of the windows of the rows are the words of the net of the curve.

## Main results

* `LatticeConjectures.Skein.ThickGraph.cornerLabels_map_wordPoint`,
  `LatticeConjectures.Skein.ThickGraph.rootWindow_map_wordPoint`: the words of the net.
* `LatticeConjectures.Skein.ThickGraph.loopWord_eq_netWord`: the word of a sheet (as labels it is
  `LatticeConjectures.Skein.map_inl_loopWord_mirror`).
-/

open CombinatorialMapB
open LatticeConjectures.Modular (bundleWord cornerSheet cornerWord)

noncomputable section

namespace LatticeConjectures.Skein

universe u w

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {G : ThickGraph Γ}

namespace ThickGraph

variable [DecidableEq P] {p : P} {dir : E → D} {M : Type w} (s : M) (up : E → Bool) (col : E → M)

/-- A corner has the word of the net. -/
theorem cornerLabels_map_wordPoint (r : D) (i : Fin 3) :
    (cornerLabels L p (Modular.wordCorner Γ r false i)).map (G.wordPoint s up col) =
      (cornerWord L (fun q => decide (q = p)) r false i).map (Modular.pointLabel L fun _ => s) := by
  rw [map_wordPoint_map_inl, ← cornerSheet_false_eq r i false]
  rfl

/-- The side of the loop at a head has the mirrored word of the bundle. -/
theorem rootWindow_map_wordPoint (hdir : Γ.IsBranching dir) {d : D} (h : dir (Γ.edge d) ≠ d)
    (top : Bool) :
    ((loopSide L p d false top).map Sum.inl).map (G.wordPoint s up col) =
      ((bundleWord L (fun q => decide (q = p)) dir (Γ.edge d) top).map joinPoint).reverse.map
        (Modular.pointLabel L fun _ => s) := by
  rw [map_wordPoint_map_inl, reverse_map_bundleWord hdir h]

variable {s up col}

/-- **The word of a sheet at a root that comes in** is the word of the net. -/
theorem loopWord_eq_netWord (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r)
    (ho : dir (Γ.edge r) ≠ r) (top : Bool) :
    loopWord L p r top =
      (cornerSheet L (fun q => decide (q = p)) r false 0 top ++
        (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)) top ++
          (cornerSheet L (fun q => decide (q = p)) r false 1 top ++
            (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)) top ++
              cornerSheet L (fun q => decide (q = p)) r false 2 top)))) ++
        ((bundleWord L (fun q => decide (q = p)) dir (Γ.edge r) top).map joinPoint).reverse := by
  obtain ⟨h1, h2⟩ := hr
  have l1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := not_not.1 fun h => ho (h1.2 h)
  have l2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := not_not.1 fun h => ho (h2.2 h)
  simp only [CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg, if_neg ho,
    cornerSheet_false_eq, bundleWord_eq l1, bundleWord_eq l2, reverse_map_bundleWord hdir ho,
    loopWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

variable (G) in
/-- The tails of the edges at a root that comes in. -/
theorem tail_rot_of_isRoot (htail : G.tail = dir) {r : D} (hr : Γ.IsRoot dir r)
    (ho : dir (Γ.edge r) ≠ r) :
    G.tail (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) ∧
      G.tail (Γ.edge (Γ.rot r)) = Γ.rot r ∧ G.tail (Γ.edge r) ≠ r := by
  subst htail
  exact ⟨not_not.1 fun h => ho (hr.2.2 h), not_not.1 fun h => ho (hr.1.2 h), ho⟩

end ThickGraph

end LatticeConjectures.Skein
