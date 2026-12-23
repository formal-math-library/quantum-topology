import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Cover
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Pinned

/-!
# Bisimplicial spaces with marked objects

* `IsMarked`: a bisimplicial Segal space with a levelwise equivalence from its row of objects to a
  constant discrete space.
* `isMarked_pinned`: the pinned space of a Segal space in both directions is marked.
* `isPinned`: a marked space is pinned.
* `exists_two`: two edges with agreeing middle marks are, up to paths, the short sides of a
  triangle.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}

/-- A bisimplicial Segal space with a levelwise equivalence from its row of objects to a
constant discrete space. -/
structure IsMarked (σ : W _⦋0⦌ ⟶ discreteSpace S) : Prop where
  row : ∀ a, IsSegalSpace (W.obj a)
  column : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)
  mark : ∀ b, IsWeakEquivalence (σ.app b)

/-- The pinned space of a Segal space in both directions is marked. -/
theorem isMarked_pinned {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) : IsMarked (pinnedMark Y) :=
  ⟨isSegalSpace_pinned_row hrows, isSegalSpace_pinned_column hrows hcols,
    isWeakEquivalence_pinnedMark hrows⟩

/-- The mark of a point of level `(0, 0)`. -/
abbrev markOf (σ : W _⦋0⦌ ⟶ discreteSpace S) (x : levelPoint W 0) : S :=
  (σ.app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The first end of an edge. -/
abbrev startOf (f : levelPoint W 1) : levelPoint W 0 :=
  levelMap (SimplexCategory.δ (1 : Fin 2)) f

/-- The second end of an edge. -/
abbrev endOf (f : levelPoint W 1) : levelPoint W 0 :=
  levelMap (SimplexCategory.δ (0 : Fin 2)) f

namespace IsMarked

variable {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ)

include h in
/-- A marked space is pinned. -/
theorem isPinned : IsPinned W where
  segal a := h.row _
  thin x y := ⟨fun c c' => by
    have e : (⟨x, y, c⟩ : HoArrow (W _⦋0⦌)) = ⟨x, y, c'⟩ :=
      arrow_ext_of_discrete σ (h.row _) h.mark rfl rfl
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2⟩
  bijective_two s t := by
    have hb := bijective_mapπ₀_of_discrete σ h.mark h.row h.column 1 1 s t
    rwa [show SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 by
        decide,
      show SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 by
        decide] at hb
  bijective_three s t := by
    have hb := bijective_mapπ₀_of_discrete σ h.mark h.row h.column 1 2 s t
    rwa [show SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega) =
        SimplexCategory.mkOfLe (n := 3) 0 1 (by decide) by decide,
      show SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl = SimplexCategory.δ 0 by
        decide] at hb

include h in
/-- Points with the same mark are in one path component. -/
theorem π₀_eq_of_mark_eq {x y : levelPoint W 0} (e : markOf σ x = markOf σ y) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  refine (h.mark (op ⦋0⦌)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk e

include h in
/-- Points with the same mark are joined by an invertible cell. -/
theorem nonempty_iso_of_mark_eq {x y : levelPoint W 0} (e : markOf σ x = markOf σ y) :
    Nonempty ((⟨x⟩ : HoPoint (h.isPinned.segal 0)) ≅ ⟨y⟩) :=
  HoPoint.nonempty_iso_of_π₀_eq (p := ⟨x⟩) (q := ⟨y⟩) (h.π₀_eq_of_mark_eq e)

/-- Images of points in one path component are in one path component. -/
theorem π₀_levelMap_eq {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a}
    (e : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (levelMap θ x) = SSet.π₀.mk (levelMap θ y) :=
  π₀_mk_app_eq ((W.map θ.op).app (op ⦋0⦌)) e

/-- Points in one path component have the same mark. -/
theorem mark_eq_of_π₀_eq (σ : W _⦋0⦌ ⟶ discreteSpace S) {x y : levelPoint W 0}
    (e : SSet.π₀.mk x = SSet.π₀.mk y) : markOf σ x = markOf σ y := by
  obtain ⟨f⟩ : Nonempty (SSet.Edge (X := (discreteSpace S).obj (op ⦋0⦌)) (markOf σ x)
      (markOf σ y)) :=
    have : SSet.KanComplex ((discreteSpace S).obj (op ⦋0⦌)) := discrete_kanComplex S
    nonempty_edge_of_π₀_mk_eq _ (π₀_mk_app_eq (σ.app (op ⦋0⦌)) e)
  exact f.src_eq.symm.trans f.tgt_eq

include h in
/-- Two edges with agreeing middle marks are, up to paths, the short sides of a triangle. -/
theorem exists_two (f g : levelPoint W 1) (e : markOf σ (endOf f) = markOf σ (startOf g)) :
    ∃ s : levelPoint W 2, SSet.π₀.mk (edgeOf W s 0 1) = SSet.π₀.mk f ∧
      SSet.π₀.mk (edgeOf W s 1 2) = SSet.π₀.mk g := by
  have e' : SSet.π₀.mk
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)) f) =
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) g) := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) by decide,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) by decide]
    exact h.π₀_eq_of_mark_eq e
  obtain ⟨s, hs₁, hs₂⟩ := exists_point_of_cover (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.row _).kanComplex_obj b) (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.column b).2 1 1) f g e'
  refine ⟨s, Eq.trans ?_ hs₁, Eq.trans ?_ hs₂⟩ <;>
  · refine congrArg SSet.π₀.mk (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ s) ?_)
    decide

include h in
/-- Four edges with agreeing marks are, up to paths, the spine of a 4-simplex. -/
theorem exists_four (e₀ e₁ e₂ e₃ : levelPoint W 1)
    (m₁ : markOf σ (endOf e₀) = markOf σ (startOf e₁))
    (m₂ : markOf σ (endOf e₁) = markOf σ (startOf e₂))
    (m₃ : markOf σ (endOf e₂) = markOf σ (startOf e₃)) :
    ∃ ω : levelPoint W 4, SSet.π₀.mk (edgeOf W ω 0 1) = SSet.π₀.mk e₀ ∧
      SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk e₁ ∧
      SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk e₂ ∧
      SSet.π₀.mk (edgeOf W ω 3 4) = SSet.π₀.mk e₃ := by
  obtain ⟨s, hs₀, hs₁⟩ := h.exists_two e₀ e₁ m₁
  obtain ⟨t, ht₂, ht₃⟩ := h.exists_two e₂ e₃ m₃
  have e : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)) s) =
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)) t) := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left by
          decide,
      show SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left by
          decide,
      ← IsPinned.levelMap_levelMap rfl s, ← IsPinned.levelMap_levelMap rfl t]
    exact (π₀_levelMap_eq _ hs₁).trans
      ((h.π₀_eq_of_mark_eq m₂).trans (π₀_levelMap_eq _ ht₂).symm)
  obtain ⟨ω, hω₁, hω₂⟩ := exists_point_of_cover (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.row _).kanComplex_obj b) (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.column b).2 2 2) s t e
  have key : ∀ (i j : Fin 3) (i' j' : Fin 5) (θ : ⦋2⦌ ⟶ ⦋4⦌) {z : levelPoint W 2}
      {f : levelPoint W 1}, SSet.π₀.mk (levelMap θ ω) = SSet.π₀.mk z →
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ θ =
        SimplexCategory.mkOfLe i' (i' ⊔ j') le_sup_left →
      SSet.π₀.mk (edgeOf W z i j) = SSet.π₀.mk f →
      SSet.π₀.mk (edgeOf W ω i' j') = SSet.π₀.mk f := by
    intro i j i' j' θ z f hz hθ hf
    refine Eq.trans ?_ ((π₀_levelMap_eq _ hz).trans hf)
    exact congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap hθ ω).symm
  exact ⟨ω, key 0 1 0 1 _ hω₁ (by decide) hs₀, key 1 2 1 2 _ hω₁ (by decide) hs₁,
    key 0 1 2 3 _ hω₂ (by decide) ht₂, key 1 2 3 4 _ hω₂ (by decide) ht₃⟩

include h in
/-- Points joined by a cell are in one path component. -/
theorem π₀_eq_of_cell {x y : levelPoint W 0} (c : h.isPinned.Cell x y) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  refine h.π₀_eq_of_mark_eq ?_
  obtain ⟨e, he⟩ := HoArrow.exists_eq_ofEdge (X := discreteSpace S) (hasConstantPaths_discrete S)
    ((HoPoint.arrow c).map σ)
  exact (congrArg HoArrow.src he).trans (congrArg HoArrow.tgt he).symm

end IsMarked

/-- The pinned space of a Segal space in both directions is pinned. -/
theorem isPinned_pinned {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) : IsPinned (pinned Y) :=
  (isMarked_pinned hrows hcols).isPinned

end HigherCat.Bridge

end FurtherTheory.FusionLoops
