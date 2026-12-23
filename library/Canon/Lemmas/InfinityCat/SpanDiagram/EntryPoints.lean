import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.SpanDiagram.InertPoints
import Canon.Lemmas.InfinityCat.SpanDiagram.LevelPoints

/-!
# The points of the entries among the points of a tuple

The inert points of a tuple retract, over the base of a position, to the points of the entry
there that may stop being live.  So sections over that base are sections on the entry.

## Main definitions and results

* `InfinityCat.PointedTuple.entryPoints X i`: the entry at a position among the points.
* `InfinityCat.IsCoCartesianFamily.descends_entryInert`.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

/-- A homotopy of nerves into a thin category that keeps the objects is constant. -/
theorem nerveHomotopy_comp_nerveMap_of_thin {J D D' : Type w} [Category.{0} J] [Category.{0} D]
    [Category.{0} D'] [Quiver.IsThin D'] {F F' : J ⥤ D} (α : F ⟶ F') (L : D ⥤ D')
    (h : ∀ j, L.obj (F'.obj j) = L.obj (F.obj j)) :
    nerveHomotopy α ≫ nerveMap L = fst _ _ ≫ nerveMap (F ⋙ L) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
  refine CategoryTheory.Functor.ext (C := Fin (d.unop.len + 1)) (D := D') (fun l => ?_)
    fun _ _ _ => Subsingleton.elim _ _
  change L.obj (((ComposableArrows.mk₁ α).obj ((stdSimplex.objEquiv t).toOrderHom l)).obj
    (x.obj l)) = L.obj (F.obj (x.obj l))
  generalize (stdSimplex.objEquiv t).toOrderHom l = b
  fin_cases b
  · rfl
  · exact h _

/-- Maps into a product agree after two maps with equal components. -/
theorem comp_lift_comp_eq {Z I B C D : SSet.{w}} (H f : Z ⟶ I) (b : I ⟶ B) (c : I ⟶ C) (m : C ⟶ D)
    (hb : H ≫ b = f ≫ b) (hc : H ≫ c = f ≫ c) :
    H ≫ CartesianMonoidalCategory.lift b (c ≫ m) = f ≫ CartesianMonoidalCategory.lift b (c ≫ m) := by
  rw [comp_lift, comp_lift, hb, ← Category.assoc, hc, Category.assoc]

namespace PointedTuple

variable {B : SSet.{w}} (X : PointedTuple (Over B)) (i : Fin X.index.card)

instance : Quiver.IsThin Level.{w} := fun a b =>
  inferInstanceAs (Subsingleton (a ⟶ b))

/-- The inert points project to the points of an entry with a level. -/
def toLevel : X.inertPoints ⟶ levelPoints (X.obj i) :=
  livePoints.map (level i) (fun _ => some i)
    (fun _ _ h => eqToHom (congrArg X.obj (Option.some.inj h).symm))
    fun _ c h => ⟨i, rfl, (level_obj_eq_zero_iff i c).1 h⟩

/-- The selection of a position. -/
def atPosition {n : ℕ} (i : Fin n) (j : Fin n) : Option (Fin 1) :=
  if j = i then some 0 else none

/-- Only the position is selected. -/
theorem eq_of_atPosition {n : ℕ} {i j : Fin n} {l : Fin 1} (h : atPosition i j = some l) :
    j = i := by
  by_contra hne
  exact absurd ((if_neg hne).symm.trans h) nofun

/-- The points of an entry with a level, among the inert points. -/
def fromLevel : levelPoints (X.obj i) ⟶ X.inertPoints :=
  livePoints.map (atLevel i) (atPosition i)
    (fun _ _ h => eqToHom (congrArg X.obj (eq_of_atPosition h).symm))
    fun j a h => ⟨0, if_pos ((liveAt_atLevel_iff i j a).1 h).1, ((liveAt_atLevel_iff i j a).1 h).2⟩

/-- A point projected to a level. -/
theorem toLevel_point {d m : SimplexCategoryᵒᵖ} (z : X.inertPoints.obj d) (θ : d ⟶ m) (h) (h') :
    (livePoints.toPoint ((toLevel X i).app d z)).point 0 θ h =
      (livePoints.toPoint z).point i θ h' :=
  (livePoints.liftValue_point (𝟙 X.inertPoints) _ _ _
    (fun _ _ _ h => ⟨i, rfl, (level_obj_eq_zero_iff i _).1 h⟩) z
    (rfl : (fun _ : Fin 1 => some i) 0 = some i) θ h h').trans rfl

/-- A point with a level among the inert points. -/
theorem fromLevel_point {d m : SimplexCategoryᵒᵖ} (z : (levelPoints (X.obj i)).obj d) (θ : d ⟶ m)
    (h) (h') :
    (livePoints.toPoint ((fromLevel X i).app d z)).point i θ h =
      (livePoints.toPoint z).point 0 θ h' :=
  (livePoints.liftValue_point (𝟙 (levelPoints (X.obj i))) _ _ _
    (fun _ j _ h => ⟨0, if_pos ((liveAt_atLevel_iff i j _).1 h).1,
      ((liveAt_atLevel_iff i j _).1 h).2⟩) z
    (if_pos rfl : atPosition i i = some 0) θ h h').trans rfl

/-- The points with a level are a retract of the inert points. -/
theorem fromLevel_toLevel : fromLevel X i ≫ toLevel X i = 𝟙 _ := by
  refine livePoints.hom_ext ?_ rfl fun {d m} z l θ h h' => ?_
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact congrArg (fun G => (livePoints.toPoint z).chain ⋙ G) (atLevel_level i)
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    have hl : ∀ k, inertLive i ((livePoints.toPoint ((fromLevel X i).app d z)).chain.obj
        (θ.unop.toOrderHom k)) := fun k => (level_obj_eq_zero_iff i _).1 (h k)
    exact (toLevel_point X i _ θ h hl).trans (fromLevel_point X i z θ hl h')

/-- The base of the projection to an entry. -/
def entryBase : X.inertPoints ⟶ B ⊗ NFin.{w} :=
  toLevel X i ≫ levelBase (X.obj i)

/-- The entry, among the inert points. -/
def entryInert : (X.obj i).left ⟶ X.inertPoints :=
  aliveEnd (X.obj i) ≫ fromLevel X i

/-- The entry at a position, among the points of a tuple. -/
def entryPoints : (X.obj i).left ⟶ X.points :=
  entryInert X i ≫ X.inertInclusion

/-- An entry lies over one point. -/
theorem entryPoints_base :
    entryPoints X i ≫ X.pointsBase =
      CartesianMonoidalCategory.lift (X.obj i).hom (SSet.const (NFin.pt 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rfl
  · rw [lift_snd]
    ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq <|
      (levelPositions.map_id _).trans rfl

/-- An entry, at the base of its projection. -/
theorem entryInert_entryBase :
    entryInert X i ≫ entryBase X i = aliveEnd (X.obj i) ≫ levelBase (X.obj i) := by
  rw [entryInert, entryBase, Category.assoc, ← Category.assoc (fromLevel X i),
    fromLevel_toLevel, Category.id_comp]

variable [Quasicategory B] {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

omit [Quasicategory B] in
/-- The positions live at the level of a position are live before. -/
theorem live_of_toAtLevel {j : Fin X.index.card} {c : InertPattern.{w} X.index.card}
    (h : inertLive j ((level i ⋙ atLevel i).obj c)) : inertLive j c := by
  obtain ⟨rfl, h0⟩ := (liveAt_atLevel_iff i j _).1 h
  exact (level_obj_eq_zero_iff j c).1 h0

/-- The homotopy from the inert points to those of one entry. -/
def levelHomotopy : X.inertPoints ⊗ Δ[1] ⟶ X.inertPoints :=
  livePoints.homotopy (toAtLevel i) some
    (fun _ _ h => eqToHom (congrArg X.obj (Option.some.inj h).symm))
    (fun j _ h => ⟨j, rfl, h⟩) fun j _ h => ⟨j, rfl, live_of_toAtLevel X i h⟩

omit [Quasicategory B] in
/-- The homotopy starts at the identity. -/
theorem ι₀_levelHomotopy : ι₀ ≫ levelHomotopy X i = 𝟙 _ :=
  (livePoints.ι₀_homotopy _ _ _ _ _).trans livePoints.mapShape_id

omit [Quasicategory B] in
/-- The homotopy ends at the points of the entry. -/
theorem ι₁_levelHomotopy : ι₁ ≫ levelHomotopy X i = toLevel X i ≫ fromLevel X i := by
  refine (livePoints.ι₁_homotopy _ _ _ _ _).trans ?_
  refine livePoints.hom_ext ?_ ?_ fun {d m} z j θ h h' => ?_
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · obtain ⟨rfl, -⟩ := (liveAt_atLevel_iff i j _).1 (h' 0)
    have hl : ∀ k, ((livePoints.toPoint ((toLevel X j).app d z)).chain.obj
        (θ.unop.toOrderHom k)).down = 0 := fun k => ((liveAt_atLevel_iff j j _).1 (h' k)).2
    have hz : ∀ k, inertLive j ((livePoints.toPoint z).chain.obj (θ.unop.toOrderHom k)) :=
      fun k => (level_obj_eq_zero_iff j _).1 (hl k)
    refine (livePoints.mapShape_point (P := X.obj) (live := inertLive.{w} (n := X.index.card))
      (live' := inertLive.{w} (n := X.index.card)) (level j ⋙ atLevel j)
      (fun _ _ h => live_of_toAtLevel X j h) z j θ h hz).trans (Eq.symm ?_)
    exact (fromLevel_point X j _ θ h' hl).trans (toLevel_point X j z θ hl hz)

omit [Quasicategory B] in
/-- The homotopy keeps the level. -/
theorem levelHomotopy_chain :
    levelHomotopy X i ≫ livePoints.chainMap _ _ ≫ nerveMap (level i) =
      fst _ _ ≫ livePoints.chainMap _ _ ≫ nerveMap (level i) := by
  have e : nerveHomotopy (toAtLevel.{w} i) ≫ nerveMap (level i) = fst _ _ ≫ nerveMap (level i) :=
    nerveHomotopy_comp_nerveMap_of_thin (toAtLevel i) (level i) fun c =>
      congrArg (fun G => G.obj ((level i).obj c)) (atLevel_level i)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact congrArg (fun φ : nerve (InertPattern.{w} X.index.card) ⊗ Δ[1] ⟶ nerve Level.{w} =>
    φ.app d ((livePoints.toPoint z.1).chain, z.2)) e

omit [Quasicategory B] in
/-- The homotopy keeps the base. -/
theorem levelHomotopy_base :
    levelHomotopy X i ≫ livePoints.baseMap _ _ = fst _ _ ≫ livePoints.baseMap _ _ :=
  livePoints.homotopy_baseMap _ _ _ _ _

omit [Quasicategory B] in
/-- The projection to an entry has the level as chain. -/
theorem toLevel_levelBase :
    toLevel X i ≫ levelBase (X.obj i) = CartesianMonoidalCategory.lift (livePoints.baseMap _ _)
      ((livePoints.chainMap _ _ ≫ nerveMap (level i)) ≫ nerveMap levelPositions) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  rfl

/-- Sections over the base of a position descend to the points with a level. -/
theorem descends_toLevel (hq : InnerFibration q) :
    MarkedPair.Descends q (levelBase (X.obj i)) (toLevel X i) := by
  have := quasicategory_tensor_NFin B
  refine MarkedPair.descends_of_section hq (toLevel X i) (fromLevel X i) (fromLevel_toLevel X i)
    (toLevel X i ≫ fromLevel X i) (levelHomotopy X i) (fst _ _ ≫ toLevel X i ≫ fromLevel X i) ?_ ?_
    (ι₀_levelHomotopy X i) (ι₁_levelHomotopy X i) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  · refine (congrArg (levelHomotopy X i ≫ ·) (toLevel_levelBase X i)).trans
      (Eq.trans ?_ (congrArg (fst _ _ ≫ ·) (toLevel_levelBase X i)).symm)
    exact comp_lift_comp_eq _ _ _ _ _ (levelHomotopy_base X i) (levelHomotopy_chain X i)
  · rw [Category.assoc, Category.assoc, ← Category.assoc (fromLevel X i) (toLevel X i),
      fromLevel_toLevel, Category.id_comp]

/-- **Sections over the base of a position are sections on the entry there.** -/
theorem _root_.InfinityCat.IsCoCartesianFamily.descends_entryInert (hq : IsCoCartesianFamily q) :
    MarkedPair.Descends q (entryBase X i) (entryInert X i) := by
  have := quasicategory_tensor_NFin B
  have e : fromLevel X i ≫ entryBase X i = levelBase (X.obj i) := by
    rw [entryBase, ← Category.assoc, fromLevel_toLevel, Category.id_comp]
  have h : MarkedPair.Descends q (entryBase X i) (fromLevel X i) :=
    (descends_toLevel X i hq.1.1).of_comp_left
      (by rw [fromLevel_toLevel]; exact MarkedPair.descends_id hq.1.1 _)
  exact h.comp (by rw [e]; exact hq.descends_aliveEnd (X.obj i))

end PointedTuple

end InfinityCat
