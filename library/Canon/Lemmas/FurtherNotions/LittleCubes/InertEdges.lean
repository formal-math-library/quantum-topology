/-
Edges of little cubes over inert maps.
-/
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeOperad
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeUnions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.JoinedEdges

/-!
# Edges of little cubes over inert maps

A morphism of little cubes over an inert map of pointed sets embeds at most one cube in each cube.
A path of such morphisms joins it to the one that keeps these cubes by the identity, so its edge is
coCartesian: in the ∞-operad of little cubes, the inert edges are all edges over inert maps.

## Main results

* `FurtherNotions.SingleCube.isInertEdgeOver_liftProj_iff`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open FoundationalLemmas.LittleCubes

noncomputable section

namespace FurtherNotions.SingleCube

variable {n : ℕ}

/-- A morphism of little cubes over an inert map is joined to the inert lift of that map. -/
theorem joined_inertHom {m l : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of l) (hα : FinPtd.IsInert α)
    (f : pointedSet n m ⟶ pointedSet n l) (hf : CubeFam.Hom.index f = α) :
    Joined (inertHom α hα) f := by
  have hp : ∀ i, ∃ p : Path ((inertHom (k := n) α hα).1 i) (f.1 i), ∀ t, (p t).index = α i := by
    intro i
    have hi : ((inertHom (k := n) α hα).1 i).index = α i :=
      congrFun (index_inertHom (k := n) α hα) i
    rcases h : α i with _ | j
    · have h₀ := slot_eq_inl (hi.trans h)
      have h₁ := slot_eq_inl ((congrFun hf i).trans h)
      rw [h₀, h₁]
      exact ⟨Path.refl _, fun _ => rfl⟩
    · have h₀ : (inertHom (k := n) α hα).1 i = Sum.inr ⟨j, RectEmb.id n⟩ := by
        change (α i).elim _ _ = _
        rw [h]
        rfl
      obtain ⟨c, h₁⟩ := exists_slot_eq_inr ((congrFun hf i).trans h)
      rw [h₀, h₁]
      obtain ⟨γ⟩ := joined_id c
      exact ⟨γ.map (f := fun c => (Sum.inr ⟨j, c⟩ : CubeFam.Slot n l))
        (continuous_inr.comp continuous_sigmaMk), fun _ => rfl⟩
  choose p hp using hp
  refine ⟨⟨⟨fun t => ⟨fun i => p i t, fun i i' j c c' hne h h' => ?_⟩,
    Continuous.subtype_mk (continuous_pi fun i => (p i).continuous) _⟩,
    Subtype.ext (funext fun i => (p i).source), Subtype.ext (funext fun i => (p i).target)⟩⟩
  have key : ∀ a b, p a t = Sum.inr ⟨j, b⟩ → α a = some j := fun a b hab =>
    (hp a t).symm.trans (congrArg CubeFam.Slot.index hab)
  exact (hne ((hα j).unique (key i c h) (key i' c' h'))).elim

/-- The cube is the disjoint union of itself alone. -/
theorem isDisjointUnion_id {ι : Type} [Unique ι] (a : SingleCube n) :
    IsDisjointUnion (points n) (fun _ : ι => a) a fun _ => 𝟙 a := by
  have hid : ∀ x, (points n).map (𝟙 a) x = x := fun x => Subtype.ext (RectEmb.toFun_id x.1)
  refine ⟨fun _ x y h => (hid x).symm.trans (h.trans (hid y)),
    fun i j h => (h (Subsingleton.elim i j)).elim,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨default, x, hid x⟩, fun Z => ?_,
    fun Z f _ _ => ⟨f default, fun i =>
      (Category.id_comp _).trans (congrArg f (Subsingleton.elim _ _))⟩⟩
  simp only [Category.id_comp]
  exact (Homeomorph.funUnique ι (a ⟶ Z)).symm.isEmbedding

/-- In the operadic nerve of the cube an edge over an inert map is coCartesian. -/
theorem isCoCartesianEdge_of_isInert {m l : ℕ} (f : pointedSet n m ⟶ pointedSet n l)
    (hf : FinPtd.IsInert ((CubeFam.indexFunctor n).map f)) :
    IsCoCartesianEdge (proj n) (OperadicNerve.edge (ofHom f)) := by
  let α := (CubeFam.indexFunctor n).map f
  have hα : CubeFam.Hom.index (inertHom (k := n) α hf) = α := index_inertHom α hf
  refine FieldTheoryResults.DefectTriple.isCoCartesianEdge_edge_of_joined (F₀ := ofHom (inertHom α hf))
    (fun j inc hinc => ?_)
    ((joined_inertHom α hf f rfl).map (homIso (copies n m) (copies n l)).inv.hom.continuous)
  obtain ⟨i, hi, hu⟩ := hf j
  let _ : Unique {i // OperadicNerve.Fam.Hom.index (ofHom (inertHom (k := n) α hf)) i = some j} :=
    ⟨⟨⟨i, (congrFun hα i).trans hi⟩⟩, fun i' =>
      Subtype.ext (hu _ ((congrFun hα i'.1).symm.trans i'.2))⟩
  obtain rfl : inc = fun _ => 𝟙 _ := funext fun i' => by
    have h := hinc i'
    change ((α i'.1).elim _ _ : CubeFam.Slot n l) = _ at h
    rw [(congrFun hα i'.1).symm.trans i'.2] at h
    exact (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2).symm
  exact isDisjointUnion_id _

/-- The ∞-operad of little cubes is the operadic nerve of the cube. -/
def liftIso (n : ℕ) :
    LittleCubesOperad.lift.{1} n ≅ OperadicNerve (points n) (continuous_comp (n := n)) where
  hom :=
    { app := fun _ => ↾fun S => EnrichedFunctor.comp SSet S.down (ofLittle n)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun S => ⟨EnrichedFunctor.comp SSet S (toLittle n)⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext d S
    refine congrArg ULift.up (EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
      (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (S.down.map i j ≫ ·) ((TopCat.toSSet.mapIso (homIso
      (copies n (S.down.obj i)) (copies n (S.down.obj j)))).inv_hom_id)).trans (Category.comp_id _)
  inv_hom_id := by
    ext d S
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
      (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (S.map i j ≫ ·)
      ((TopCat.toSSet.mapIso (homIso (S.obj i) (S.obj j))).hom_inv_id)).trans (Category.comp_id _)

/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem liftIso_hom_comp_proj (n : ℕ) :
    (liftIso n).hom ≫ proj n = LittleCubesOperad.liftProj.{1} n := by
  have h : nerveToUnions n ≫ OperadicNerve.proj _ _ = proj n :=
    ChainFactorization.operadicNerveMap_comp_proj keepsDisjoint_toUnions continuous_toUnions_map
  rw [← FurtherTheory.SingleCubes.nerveMap_comp_proj, ← h, ← Category.assoc]
  congr 1
  ext d S
  exact nerveToUnions_app_comp_ofLittle S

/-- In the ∞-operad of little cubes the inert edges are all edges over inert maps. -/
theorem isInertEdgeOver_liftProj_iff (e : (LittleCubesOperad.lift.{1} n) _⦋1⦌) :
    IsInertEdgeOver (LittleCubesOperad.liftProj.{1} n) e ↔
      NFin.IsInertEdge ((LittleCubesOperad.liftProj.{1} n).app _ e) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨m, l, f, rfl⟩ := LittleCubesOperad.exists_eq_edge e
  refine IsCoCartesianEdge.of_isPullback (p := proj n) (t := (liftIso n).hom) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, liftIso_hom_comp_proj]⟩) ?_
  refine (congrArg (IsCoCartesianEdge (proj n)) (comp_ofLittle_edge f)).mpr
    (isCoCartesianEdge_of_isInert f ?_)
  exact (congrArg (fun s : ComposableArrows FinPtd.{0} 1 =>
    FinPtd.IsInert s.hom) (proj_edge f)).mp h

end FurtherNotions.SingleCube
