/-
The words of the rows at a fusion vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackWords

/-!
# The words at a fusion vertex

At a root that goes out, seen from across the sides, the corners and the bundles of the word of a
vertex of the selected curves are the sides of the loop of the plaquette, in the order in which
the points stand in the rows of the layers. With labels of the rows for points, these are the
equalities of lists under which the content of a fusion vertex is read in junctions.

## Main results

* `LatticeConjectures.Skein.map_wordPoint_cornerLabels`: the labels of a corner.
* `LatticeConjectures.Skein.map_wordPoint_bundle_second`,
  `LatticeConjectures.Skein.map_wordPoint_bundle_first`,
  `LatticeConjectures.Skein.map_wordPoint_bundle_root`: the labels of the three windows.
* `LatticeConjectures.Skein.map_inl_loopWord_mirror`, `LatticeConjectures.Skein.loopWord_mirror`:
  the points of the loop in one sheet as that word.
-/

open CombinatorialMapB
open LatticeConjectures.Modular (bundleWord cornerSheet cornerWord)

noncomputable section

namespace LatticeConjectures.Skein

open ThickGraph

universe u w

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} [DecidableEq P] {p : P} {dir : E → D}

/-- The legs of a root that goes out are the next darts. -/
theorem legs_of_root_tail {r : D} (ho : dir (Γ.edge r) = r) :
    Γ.firstLeg dir r = Γ.rot r ∧ Γ.secondLeg dir r = Γ.rot (Γ.rot r) := by
  simp [CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg, ho]

omit [DecidableEq D] in
/-- At a root that goes out the other two ribbons come in. -/
theorem heads_of_root_tail {r : D} (hr : Γ.IsRoot dir r) (ho : dir (Γ.edge r) = r) :
    dir (Γ.edge (Γ.rot r)) ≠ Γ.rot r ∧
      dir (Γ.edge (Γ.rot (Γ.rot r))) ≠ Γ.rot (Γ.rot r) :=
  ⟨hr.1.1 ho, hr.2.1 ho⟩

/-- A corner seen from across it is the side of the loop. -/
theorem reverse_map_cornerSheet (r : D) (i : Fin 3) (top : Bool) :
    ((cornerSheet L (fun q => decide (q = p)) r true i top).map joinPoint).reverse =
      loopSide L p (Modular.wordCorner Γ r true i) true top := by
  cases top <;>
    simp [cornerSheet, cornerWord, loopSide, ← Modular.selectPoints_map_joinPoint,
      Modular.map_joinPoint_sideWord, Modular.reverse_selectPoints, Modular.reverse_sideWord]

/-- The word of a loop at a root that goes out, by the corners and bundles seen from across. -/
theorem loopWord_mirror (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r)
    (ho : dir (Γ.edge r) = r) (top : Bool) :
    loopWord L p r top =
      (((cornerSheet L (fun q => decide (q = p)) r true 2 top).map joinPoint).reverse ++
        (((bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)) top).map
            joinPoint).reverse ++
          (((cornerSheet L (fun q => decide (q = p)) r true 1 top).map joinPoint).reverse ++
            (((bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)) top).map
                joinPoint).reverse ++
              ((cornerSheet L (fun q => decide (q = p)) r true 0 top).map joinPoint).reverse)))) ++
        bundleWord L (fun q => decide (q = p)) dir (Γ.edge r) top := by
  obtain ⟨h₁, h₂⟩ := heads_of_root_tail hr ho
  rw [(legs_of_root_tail ho).1, (legs_of_root_tail ho).2, reverse_map_bundleWord hdir h₂,
    reverse_map_bundleWord hdir h₁, bundleWord_eq ho]
  simp [loopWord, reverse_map_cornerSheet, Modular.wordCorner]

/-- The points of the loop in one sheet as labels, by corners and windows. -/
theorem map_inl_loopWord_mirror (r : D) (top : Bool) :
    (loopWord L p r top).map (Sum.inl : Γ.SidePoint L.mid L.corner → WordLabel L) =
      ((bif top then (cornerLabels L p (Γ.rot (Γ.rot r))).map wordPartner
          else cornerLabels L p (Γ.rot (Γ.rot r))) ++
        ((loopSide L p (Γ.rot (Γ.rot r)) false top).map Sum.inl ++
          ((bif top then (cornerLabels L p (Γ.rot r)).map wordPartner
              else cornerLabels L p (Γ.rot r)) ++
            ((loopSide L p (Γ.rot r) false top).map Sum.inl ++
              bif top then (cornerLabels L p r).map wordPartner else cornerLabels L p r)))) ++
        (loopSide L p r false top).map Sum.inl := by
  have hp : ∀ d : D, (cornerLabels L p d).map wordPartner =
      (loopSide L p d true true).map Sum.inl := fun d => by
    rw [show loopSide L p d true true = _ from (map_joinPoint_loopSide_corner d false).symm,
      List.map_map, List.map_map]
    rfl
  cases top <;> simp [loopWord, hp]

/-- The labels of the points in one sheet fill that sheet of the row of corners and windows. -/
theorem labels_restPair_loopWord (r : D) (top : Bool) :
    (loopWord L p r top).map Sum.inl = LabelledLanes.labels (bif top then
        (restPair wordPartner (windowPair L p (Γ.rot (Γ.rot r))) (windowPair L p (Γ.rot r))
          (cornerLabels L p (Γ.rot (Γ.rot r))) (cornerLabels L p (Γ.rot r))
          (cornerLabels L p r)).2.tensor (windowPair L p r).2
      else (restPair wordPartner (windowPair L p (Γ.rot (Γ.rot r))) (windowPair L p (Γ.rot r))
          (cornerLabels L p (Γ.rot (Γ.rot r))) (cornerLabels L p (Γ.rot r))
          (cornerLabels L p r)).1.tensor (windowPair L p r).1) := by
  rw [map_inl_loopWord_mirror r top]
  cases top <;> simp only [cond_true, cond_false, LabelledLanes.labels, labels_listTree]

variable (G : ThickGraph Γ)

/-- The points of a loop in one sheet of a vertex are told apart. -/
theorem nodup_loopWord (v : V) (top : Bool) : (loopWord L p (G.base v) top).Nodup :=
  (G.pairwise_loopWord v top).imp fun h e => absurd (congrArg G.pointAcross e) h.ne

variable {M : Type w} (s : M) (up : E → Bool) (col : E → M)

omit [DecidableEq P] in
/-- The labels of points are their labels on the curves. -/
theorem map_wordPoint_map_inl (l : List (Γ.SidePoint L.mid L.corner)) :
    (l.map (Sum.inl : Γ.SidePoint L.mid L.corner → WordLabel L)).map (G.wordPoint s up col) =
      l.map (Modular.pointLabel L fun _ => s) := by
  rw [List.map_map]
  rfl

/-- **The labels of a corner** are those of the corner seen from across it. -/
theorem map_wordPoint_cornerLabels (r : D) (i : Fin 3) :
    (cornerLabels L p (Modular.wordCorner Γ r true i)).map (G.wordPoint s up col) =
      ((cornerWord L (fun q => decide (q = p)) r true i).map joinPoint).reverse.map
        (Modular.pointLabel L fun _ => s) := by
  rw [map_wordPoint_map_inl, ← reverse_map_cornerSheet r i false]
  rfl

variable (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) (ho : dir (Γ.edge r) = r)

include hdir hr ho in
/-- The labels of the window at the second leg of a root that goes out. -/
theorem map_wordPoint_bundle_second (top : Bool) :
    ((loopSide L p (Γ.rot (Γ.rot r)) false top).map Sum.inl).map (G.wordPoint s up col) =
      ((bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)) top).map
        joinPoint).reverse.map (Modular.pointLabel L fun _ => s) := by
  rw [map_wordPoint_map_inl, (legs_of_root_tail ho).2,
    reverse_map_bundleWord hdir (heads_of_root_tail hr ho).2]

include hdir hr ho in
/-- The labels of the window at the first leg of a root that goes out. -/
theorem map_wordPoint_bundle_first (top : Bool) :
    ((loopSide L p (Γ.rot r) false top).map Sum.inl).map (G.wordPoint s up col) =
      ((bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)) top).map
        joinPoint).reverse.map (Modular.pointLabel L fun _ => s) := by
  rw [map_wordPoint_map_inl, (legs_of_root_tail ho).1,
    reverse_map_bundleWord hdir (heads_of_root_tail hr ho).1]

include ho in
/-- The labels of the window at a dart with the ribbon out of it. -/
theorem map_wordPoint_bundle_root (top : Bool) :
    ((loopSide L p r false top).map Sum.inl).map (G.wordPoint s up col) =
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r) top).map
        (Modular.pointLabel L fun _ => s) := by
  rw [map_wordPoint_map_inl, bundleWord_eq ho]

end LatticeConjectures.Skein
