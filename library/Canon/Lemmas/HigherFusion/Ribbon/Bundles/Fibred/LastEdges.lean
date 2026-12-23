import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Corners
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.MapLinks
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Spaces
import Canon.Lemmas.HigherFusion.Ribbon.NaturalSlides

/-!
# Constructible bundles are composed of their last face and their last edge

The constructible bundles over the `(m + 1)`-simplex with given fibres over the vertices form, up to
weak equivalence, the product of the space of those over the last face and of the space of those
over the last edge.  Both are compared with the space of the framed maps between the last two
fibres: the link maps of the last stratum slide to maps that factor through the one to the stratum
before, and this one slides to its value at the last vertex.

## Main definitions

* `HigherFusion.WalledFibre.maps V W`: the space of the framed maps from open parts of `V` to `W`.
* `HigherFusion.FibredBundle.toCorner D`: the last face of a bundle with the link map between its
  last two strata at the last vertex.

## Main results

* `HigherFusion.FibredBundle.isWeakEquivalence_toCorner`
* `HigherFusion.FibredBundle.isWeakEquivalence_lastEdge`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set Simplicial

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)
open HigherCat (HomotopyClass IsWeakEquivalence isWeakEquivalence_of_isIso
  isWeakEquivalence_of_homotopyInverse)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)
open FramedFamily (PartialMap)

variable {m : ℕ}

/-- Equal maps of the parameters give equal maps. -/
theorem WalledFibre.pull_congr {V W : WalledFibre} {P Q : ParameterSpace}
    (f : PartialMap (V.const Q) (W.const Q) univ) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') :
    (f.pull (V.isManifold_const _).subset g hg :
      PartialMap (V.const P) (W.const P) univ) = f.pull (V.isManifold_const _).subset g' hg' := by
  subst h
  rfl

/-- The simplicial set of the constructible framed maps from open parts of a framed manifold with
walls to another one. -/
def WalledFibre.maps (V W : WalledFibre) : SSet.{0} where
  obj L := {f : PartialMap (V.const (simplex L.unop.len)) (W.const (simplex L.unop.len)) univ //
    ∀ p, f.IsConstructibleOver {p}}
  map α := TypeCat.ofHom fun f => ⟨f.1.pull (V.isManifold_const _).subset
    (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _),
      fun p => (f.2 _).pull _ _ fun _ h => congrArg _ h⟩
  map_id L := by
    ext f : 3
    exact Subtype.ext (pull_congr f.1 (simplexMap_id _) (isSmooth_simplexMap _)
      (ParameterSpace.contDiff_vec_retract _))
  map_comp α β := by
    ext f : 3
    exact Subtype.ext (pull_congr f.1 (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom)
      (isSmooth_simplexMap _) ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _)))

namespace FibredBundle

variable (D : Fin (m + 1 + 1) → WalledFibre)

/-- The restriction to the last face. -/
def toInit : space D ⟶ space fun j : Fin (m + 1) => D j.castSucc where
  app _ := TypeCat.ofHom fun b => ⟨b.1.init, IsLinked.init b.2⟩
  naturality _ _ _ := rfl

/-- The link map between the last two strata at the last vertex. -/
def corner : space D ⟶ (D (Fin.last _)).maps (D (Fin.last m).castSucc) where
  app _ := TypeCat.ofHom fun b => ⟨cornerMap ((D _).isManifold_const _).subset
    ((D _).isManifold_const _).subset b.1.top.lastMap,
      (IsLinked.top b.2).lastMap.cornerMap _ _⟩
  naturality _ _ _ := rfl

/-- The extension of a bundle by a framed map to its last fibre. -/
def extendConst : (space fun j : Fin (m + 1) => D j.castSucc) ⊗
    (D (Fin.last _)).maps (D (Fin.last m).castSucc) ⟶ space D where
  app L := TypeCat.ofHom fun z => ⟨extend (D := fun j => (D j).const _) z.1.1 (.ofMap (constMap
    ((D _).isManifold_const _).subset ((D _).isManifold_const _).subset z.2.1)),
      IsLinked.extend z.1.2 (IsConstructibleMap.ofMap (fun _ => (D _).isManifold_const _)
        ((D _).isManifold_const _) z.1.2 (isConstructibleMap_constMap _ _ z.2.2))⟩
  naturality L L' α := by
    ext z : 3
    exact Subtype.ext (pull_extend (D := fun j => (D j).const _) z.1.1 (.ofMap (constMap
      ((D _).isManifold_const _).subset ((D _).isManifold_const _).subset z.2.1))
        (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)).symm

/-- The map that makes the link maps of the last stratum factor through the one before. -/
def factor : space D ⟶ space D where
  app L := TypeCat.ofHom fun b => ⟨extend (D := fun j => (D j).const _) b.1.init
    (.ofMap b.1.top.lastMap), (IsLinked.init b.2).extend (IsConstructibleMap.ofMap
      (fun _ => (D _).isManifold_const _) ((D _).isManifold_const _) (IsLinked.init b.2)
        (IsLinked.top b.2).lastMap)⟩
  naturality L L' α := by
    ext b : 3
    exact Subtype.ext (pull_extend (D := fun j => (D j).const _) b.1.init (.ofMap b.1.top.lastMap)
      (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)).symm

/-- The last direction slides. -/
theorem mk_factor : HomotopyClass.mk (𝟙 (space D)) = HomotopyClass.mk (factor D) := by
  refine mk_eq_of_slide (fun L κ b => ⟨extend (D := fun j => (D j).const _) b.1.init
    (b.1.top.slide κ.isSmooth κ.mem), (IsLinked.init b.2).extend
      ((IsLinked.top b.2).slide κ.isSmooth κ.mem)⟩) (fun α κ b => ?_) (fun L κ b h => ?_)
        fun L κ b h => ?_
  · exact Subtype.ext (pull_extend (D := fun j => (D j).const _) b.1.init
      (b.1.top.slide κ.isSmooth κ.mem) (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)).symm
  · exact Subtype.ext ((congrArg (extend (D := fun j => (D j).const _) b.1.init)
      (b.1.top.slide_zero κ.isSmooth κ.mem h)).trans b.1.extend_init_top)
  · exact Subtype.ext (congrArg (extend (D := fun j => (D j).const _) b.1.init)
      (b.1.top.slide_one κ.isSmooth κ.mem h))

/-- The last face and the link map between the last two strata at the last vertex. -/
def toCorner : space D ⟶
    (space fun j : Fin (m + 1) => D j.castSucc) ⊗ (D (Fin.last _)).maps (D (Fin.last m).castSucc) :=
  lift (toInit D) (corner D)

/-- The link map to the stratum before slides to its value at the last vertex. -/
theorem mk_toCorner_extendConst :
    HomotopyClass.mk (factor D) = HomotopyClass.mk (toCorner D ≫ extendConst D) := by
  refine mk_eq_of_slide (fun L κ b => ⟨extend (D := fun j => (D j).const _) b.1.init
    (.ofMap (slideMap ((D _).isManifold_const _).subset ((D _).isManifold_const _).subset
      b.1.top.lastMap κ)), (IsLinked.init b.2).extend (IsConstructibleMap.ofMap
        (fun _ => (D _).isManifold_const _) ((D _).isManifold_const _) (IsLinked.init b.2)
          ((IsLinked.top b.2).lastMap.slideMap _ _ κ))⟩) (fun α κ b => ?_) (fun L κ b h => ?_)
            fun L κ b h => ?_
  · exact Subtype.ext (pull_extend (D := fun j => (D j).const _) b.1.init
      (.ofMap (slideMap ((D _).isManifold_const _).subset ((D _).isManifold_const _).subset
        b.1.top.lastMap κ)) (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)).symm
  · exact Subtype.ext (congrArg (fun f => extend (D := fun j => (D j).const _) b.1.init (.ofMap f))
      (slideMap_zero _ _ b.1.top.lastMap κ h))
  · exact Subtype.ext (congrArg (fun f => extend (D := fun j => (D j).const _) b.1.init (.ofMap f))
      (slideMap_one _ _ b.1.top.lastMap κ h))

/-- The link map between the last two strata of an extension at the last vertex. -/
theorem extendConst_corner : extendConst D ≫ corner D = snd _ _ := by
  ext L z : 4
  exact Subtype.ext (cornerMap_extend (D := fun j => (D j).const _) _ _ z.1.1 z.2.1)

/-- The last face and the last map of an extension. -/
theorem extendConst_toCorner : extendConst D ≫ toCorner D = 𝟙 _ := by
  refine hom_ext _ _ ?_ (extendConst_corner D)
  ext L z : 4
  exact Subtype.ext (init_extend (D := fun j => (D j).const _) z.1.1 _)

/-- **A constructible bundle is given by its last face and the link map between its last two strata
at the last vertex**, up to homotopy. -/
theorem isWeakEquivalence_toCorner : IsWeakEquivalence (toCorner D) :=
  isWeakEquivalence_of_homotopyInverse _ (extendConst D)
    ((mk_factor D).trans (mk_toCorner_extendConst D)).symm
      (congrArg HomotopyClass.mk (extendConst_toCorner D))

/-- The restriction to the last face is the one along the operator. -/
theorem toInit_eq : spaces.map Fin.castSuccOrderEmb.toOrderHom D = toInit D := by
  ext L b : 4
  exact Subtype.ext b.1.reindex_castSucc

/-- The last edge has the same link map at the last vertex. -/
theorem lastEdge_corner :
    spaces.map (lastEdge m) D ≫ corner (m := 0) (D ∘ lastEdge m) = corner D := by
  ext L b : 4
  exact Subtype.ext (b.1.cornerMap_lastEdge ((D _).isManifold_const _).subset
    ((D _).isManifold_const _).subset)

/-- Edges are given by their link map at the last vertex. -/
theorem isWeakEquivalence_corner (D : Fin (0 + 1 + 1) → WalledFibre) :
    IsWeakEquivalence (corner D) := by
  have h : IsIso (snd (space fun j : Fin (0 + 1) => D j.castSucc)
      ((D (Fin.last _)).maps (D (Fin.last 0).castSucc))) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun L => (isIso_iff_bijective _).2 ?_
    obtain ⟨_⟩ := nonempty_unique_space (fun j : Fin (0 + 1) => D j.castSucc) L
    exact ⟨fun x y h => Prod.ext (Subsingleton.elim _ _) h, fun y => ⟨(default, y), rfl⟩⟩
  exact (isWeakEquivalence_toCorner D).comp (isWeakEquivalence_of_isIso
    (snd _ _))

/-- **A constructible bundle over the simplex is composed of its last face and its last edge**, up
to homotopy. -/
theorem isWeakEquivalence_lastEdge : IsWeakEquivalence (lift
    (spaces.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).toOrderHom D)
    (spaces.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).toOrderHom D)) := by
  have h₁ : (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).toOrderHom =
    Fin.castSuccOrderEmb.toOrderHom := rfl
  have h₂ : (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).toOrderHom = lastEdge m := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    match i with
    | 0 => exact Fin.ext (Nat.zero_add m)
    | 1 => exact Fin.ext (Nat.add_comm 1 m)
  rw [h₁, h₂, toInit_eq]
  refine ((isWeakEquivalence_corner (D ∘ lastEdge m)).tensor_left
    (space fun j : Fin (m + 1) => D j.castSucc)).of_comp_right ?_
  have e : lift (toInit D) (spaces.map (lastEdge m) D) ≫
      (space fun j : Fin (m + 1) => D j.castSucc) ◁ corner (D ∘ lastEdge m) = toCorner D :=
    (lift_whiskerLeft _ _ _).trans
      (congrArg (lift (toInit D)) (lastEdge_corner D))
  exact e ▸ isWeakEquivalence_toCorner D

end FibredBundle

end HigherFusion

end
