import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.SpanDiagram.InertPatterns
import Canon.Lemmas.InfinityCat.SpanDiagram.LivePointsHomotopy

/-!
# Sections on the inert points of a tuple

The points of a tuple at inert pointed maps are a deformation retract of all points, along the
coreflection to the live positions.  So coCartesian sections on all points are those on the inert
ones.

## Main results

* `InfinityCat.PointedTuple.descends_inertInclusion`
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

namespace livePoints

variable {B : SSet.{w}} {L L' L'' : Type w} [Category.{0} L] [Category.{0} L'] [Category.{0} L'']
  {ι : Type} {live : ι → L → Prop} {live' : ι → L' → Prop} {live'' : ι → L'' → Prop}
  {P : ι → Over B}

/-- The map of live points of a functor of shapes, the members staying. -/
def mapShape (G : L ⥤ L') (hG : ∀ i c, live' i (G.obj c) → live i c) :
    livePoints live P ⟶ livePoints live' P :=
  map G some (fun _ _ h => eqToHom (congrArg P (Option.some.inj h).symm))
    fun i c h => ⟨i, rfl, hG i c h⟩

/-- Changing shapes keeps the points. -/
theorem mapShape_point (G : L ⥤ L') (hG : ∀ i c, live' i (G.obj c) → live i c)
    {d m : SimplexCategoryᵒᵖ} (z : (livePoints live P).obj d) (i : ι) (θ : d ⟶ m) (h) (h') :
    (toPoint ((mapShape G hG).app d z)).point i θ h = (toPoint z).point i θ h' :=
  (liftValue_point (𝟙 (livePoints live P)) (chainMap live P ≫ nerveMap G) some
    (fun _ _ h => eqToHom (congrArg P (Option.some.inj h).symm))
    (fun _ i _ h => ⟨i, rfl, hG i _ h⟩) z (rfl : some i = some i) θ h h').trans rfl

/-- Changes of shape compose. -/
theorem mapShape_comp (G : L ⥤ L') (hG : ∀ i c, live' i (G.obj c) → live i c) (H : L' ⥤ L'')
    (hH : ∀ i c, live'' i (H.obj c) → live' i c) :
    mapShape (P := P) G hG ≫ mapShape H hH =
      mapShape (G ⋙ H) fun i c h => hG i c (hH i _ h) := by
  refine hom_ext rfl rfl fun {d m} z i θ h h' => ?_
  have hl : ∀ k, live' i ((toPoint ((mapShape G hG).app d z)).chain.obj (θ.unop.toOrderHom k)) :=
    fun k => hH i _ (h k)
  refine (mapShape_point H hH ((mapShape G hG).app d z) i θ h hl).trans ?_
  exact (mapShape_point G hG z i θ hl fun k => hG i _ (hl k)).trans
    (mapShape_point (G ⋙ H) _ z i θ h' _).symm

/-- The identity change of shape. -/
theorem mapShape_id :
    mapShape (P := P) (live := live) (live' := live) (𝟭 L) (fun _ _ h => h) = 𝟙 _ := by
  refine hom_ext rfl rfl fun {d m} z i θ h h' => ?_
  exact (mapShape_point (𝟭 L) _ z i θ h h').trans rfl

/-- A homotopy of changes of shape keeps the points. -/
theorem homotopy_point {G H : L ⥤ L'} (τ : G ⟶ H) (hG : ∀ i c, live' i (G.obj c) → live i c)
    (hH : ∀ i c, live' i (H.obj c) → live i c) {d m : SimplexCategoryᵒᵖ}
    (z : (livePoints live P ⊗ Δ[1] : SSet.{w}).obj d) (i : ι) (θ : d ⟶ m) (h) (h') :
    (toPoint ((homotopy τ some (fun _ _ h => eqToHom (congrArg P (Option.some.inj h).symm))
      (fun i c h => ⟨i, rfl, hG i c h⟩) (fun i c h => ⟨i, rfl, hH i c h⟩)).app d z)).point i θ h =
      (toPoint z.1).point i θ h' :=
  (liftValue_point (fst (livePoints live P) Δ[1]) ((chainMap live P ▷ Δ[1]) ≫ nerveHomotopy τ)
    some (fun _ _ h => eqToHom (congrArg P (Option.some.inj h).symm))
    (fun z i k h => exists_live_homotopy τ some (fun i c h => ⟨i, rfl, hG i c h⟩)
      (fun i c h => ⟨i, rfl, hH i c h⟩) z i k h) z (rfl : some i = some i) θ h h').trans rfl

end livePoints

namespace PointedTuple

variable {B : SSet.{w}} {n : ℕ}

/-- A position live at an inert map. -/
abbrev inertLive (i : Fin n) (c : InertPattern.{w} n) : Prop :=
  liveAt i c.obj

/-- The points of a tuple at inert pointed maps. -/
def inertPoints (X : PointedTuple (Over B)) : SSet.{w} :=
  livePoints (inertLive.{w} (n := X.index.card)) X.obj

/-- The inert points among all points. -/
def inertInclusion (X : PointedTuple (Over B)) : X.inertPoints ⟶ X.points :=
  livePoints.mapShape (ObjectProperty.ι _) fun _ _ h => h

/-- The retraction of the points to the inert ones. -/
def inertRetraction (X : PointedTuple (Over B)) : X.points ⟶ X.inertPoints :=
  livePoints.mapShape (core X.index.card) fun i c h => (liveAt_core_iff c i).1 h

/-- The counit of the coreflection, at the inert maps. -/
def coreCounitInert (n : ℕ) : ObjectProperty.ι _ ⋙ core n ⟶ 𝟭 (InertPattern.{w} n) where
  app c := ObjectProperty.homMk ((coreCounit n).app c.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((coreCounit n).naturality f.hom)

/-- The two counits agree at the inert maps. -/
theorem nerveHomotopy_coreCounitInert (n : ℕ) :
    nerveHomotopy (coreCounitInert.{w} n) ≫ nerveMap (ObjectProperty.ι _) =
      (nerveMap (ObjectProperty.ι _) ▷ Δ[1]) ≫ nerveHomotopy (coreCounit n) := by
  ext d ⟨x, t⟩
  refine CategoryTheory.Functor.hext (fun l => ?_) fun l l' φ => ?_
  · change (((ComposableArrows.mk₁ (coreCounitInert n)).obj
      ((stdSimplex.objEquiv t).toOrderHom l)).obj (x.obj l)).obj =
      ((ComposableArrows.mk₁ (coreCounit n)).obj
        ((stdSimplex.objEquiv t).toOrderHom l)).obj (x.obj l).obj
    generalize (stdSimplex.objEquiv t).toOrderHom l = b
    fin_cases b <;> rfl
  · have key : ∀ (b b' : Fin 2) (g : b ⟶ b') (i i' : InertPattern.{w} n) (f : i ⟶ i'),
        HEq (((ComposableArrows.mk₁ (coreCounitInert n)).map g).app i ≫
          ((ComposableArrows.mk₁ (coreCounitInert n)).obj b').map f).hom
          (((ComposableArrows.mk₁ (coreCounit n)).map g).app i.obj ≫
            ((ComposableArrows.mk₁ (coreCounit n)).obj b').map f.hom) := by
      intro b b' g i i' f
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases b <;> fin_cases b'
      · exact HEq.rfl
      · exact HEq.rfl
      · exact absurd hle (by decide)
      · exact HEq.rfl
    exact key _ _ _ _ _ _

instance mono_inertInclusion (X : PointedTuple (Over B)) : Mono X.inertInclusion := by
  refine ⟨fun {Z} f f' e => livePoints.hom_ext ?_ ?_ fun {d m} z i θ h h' => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    have hz := congrArg (fun φ : Z ⟶ X.points => (livePoints.toPoint (φ.app d z)).chain) e
    refine CategoryTheory.Functor.ext (fun k => ObjectProperty.FullSubcategory.ext
      (Functor.congr_obj hz k)) fun a b g => ?_
    refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hz g
  · exact congrArg (fun φ : Z ⟶ X.points => φ ≫ livePoints.baseMap _ _) e
  · refine ((livePoints.mapShape_point (ObjectProperty.ι _) (fun _ _ h => h) (f.app d z) i θ h h).symm.trans
      (LivePoint.point_congr (congrArg (fun φ : Z ⟶ X.points => φ.app d z) e) rfl h h')).trans ?_
    exact livePoints.mapShape_point (ObjectProperty.ι _) (fun _ _ h => h) (f'.app d z) i θ h' h'

/-- The inert points are left anodyne in all points. -/
theorem leftAnodyne_inertInclusion (X : PointedTuple (Over B)) :
    leftAnodyne X.inertInclusion := by
  let n := X.index.card
  let g : ∀ i' i : Fin n, some i' = some i → (X.obj i ⟶ X.obj i') := fun _ _ h =>
    eqToHom (congrArg X.obj (Option.some.inj h).symm)
  change leftAnodyne (livePoints.mapShape (live := inertLive.{w} (n := n))
    (live' := liveAt.{w} (n := n)) (P := X.obj) (ObjectProperty.ι _) fun _ _ h => h)
  have : Mono (livePoints.mapShape (live := inertLive.{w} (n := n))
      (live' := liveAt.{w} (n := n)) (P := X.obj) (ObjectProperty.ι _) fun _ _ h => h) :=
    mono_inertInclusion X
  refine leftAnodyne_of_deformation _ X.inertRetraction
    (livePoints.homotopy (live' := liveAt.{w} (n := n)) (coreCounit n) some g
      (fun i c h => ⟨i, rfl, (liveAt_core_iff c i).1 h⟩) fun i c h => ⟨i, rfl, h⟩)
    (livePoints.homotopy (live' := inertLive.{w} (n := n)) (coreCounitInert n) some g
      (fun i c h => ⟨i, rfl, (liveAt_core_iff c.obj i).1 h⟩) fun i c h => ⟨i, rfl, h⟩) ?_ ?_ ?_
  · refine (livePoints.ι₀_homotopy _ _ _ _ _).trans ?_
    exact (livePoints.mapShape_comp (core n) _ (ObjectProperty.ι _) fun _ _ h => h).symm
  · exact (livePoints.ι₁_homotopy _ _ _ _ _).trans livePoints.mapShape_id
  · refine livePoints.hom_ext ?_ rfl fun {d m} z i θ h h' => ?_
    · exact congrArg (fun φ => (livePoints.chainMap _ _ ▷ Δ[1]) ≫ φ)
        (nerveHomotopy_coreCounitInert n)
    · have hl : ∀ k, inertLive i ((livePoints.toPoint ((livePoints.homotopy
          (live' := inertLive.{w} (n := n)) (coreCounitInert n) some g (fun i c h => ⟨i, rfl, (liveAt_core_iff c.obj i).1 h⟩)
          fun i c h => ⟨i, rfl, h⟩).app d z)).chain.obj (θ.unop.toOrderHom k)) := h
      have hz : ∀ k, inertLive i ((livePoints.toPoint z.1).chain.obj (θ.unop.toOrderHom k)) :=
        fun k => by
        obtain ⟨j, hj, hlj⟩ := livePoints.exists_live_homotopy
          (live' := inertLive.{w} (n := n)) (coreCounitInert n) some
          (fun i c h => ⟨i, rfl, (liveAt_core_iff c.obj i).1 h⟩) (fun i c h => ⟨i, rfl, h⟩)
          z i _ (hl k)
        obtain rfl : i = j := Option.some.inj hj
        exact hlj
      refine (livePoints.mapShape_point (ObjectProperty.ι _) (fun _ _ h => h) _ i θ h hl).trans ?_
      refine (livePoints.homotopy_point (live' := inertLive.{w} (n := n)) (coreCounitInert n)
        (fun i c h => (liveAt_core_iff c.obj i).1 h) (fun _ _ h => h) z i θ hl hz).trans
        (Eq.symm ?_)
      refine (livePoints.homotopy_point (live := liveAt.{w} (n := n))
        (live' := liveAt.{w} (n := n)) (coreCounit n)
        (fun i c h => (liveAt_core_iff c i).1 h) (fun _ _ h => h) _ i θ h'
        (fun k => hz k)).trans ?_
      exact livePoints.mapShape_point (ObjectProperty.ι _) (fun _ _ h => h) z.1 i θ _ hz

variable {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

/-- **Sections on the inert points are those on all points.** -/
theorem descends_inertInclusion [Quasicategory (B ⊗ NFin.{w})] (hq : IsCoCartesianFibration q)
    (X : PointedTuple (Over B)) : MarkedPair.Descends q X.pointsBase X.inertInclusion :=
  MarkedPair.descends_of_leftAnodyne hq (leftAnodyne_inertInclusion X) _

end PointedTuple

end InfinityCat
