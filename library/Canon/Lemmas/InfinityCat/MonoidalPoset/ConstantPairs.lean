import Canon.Lemmas.InfinityCat.MonoidalPoset.Objects
import Canon.Lemmas.InfinityCat.PointPairs
import Canon.Lemmas.InfinityCat.TensorPairingExistence.PairingData

/-!
# Constant families of elements of a monoidal poset

An element `t` of a monoidal poset gives a constant family on the pairs of two copies of the point.
For `t ≤ t'` there are natural edges from `t` to `t'` that forget the first marked point of a pair
and others that merge the two; they are coCartesian for `t = t'`.

## Main definitions and results

* `InfinityCat.PointPairs.constant`
* `InfinityCat.PointPairs.one_le_of_homotopy`
* `InfinityCat.PointPairs.hasCoCartesianEdges_forget`,
  `InfinityCat.PointPairs.hasCoCartesianEdges_merge`
* `InfinityCat.PointPairs.exists_edges_forget`, `InfinityCat.PointPairs.exists_edges_merge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.OrderedMonoidModule (proj)

namespace InfinityCat.PointPairs

open MonoidalPoset

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- The map from the pairs of two copies of the point to a monoidal poset, as a module over the
point, that is constant at `t`. -/
noncomputable def constant (t : G) :
    PointPairs.{u} ⟶ pullback (selfModule.toAlgebra (proj G)) (unitMap G) :=
  set ≫ NMarked.relabel NMarked.keepBoth ≫ objectOver t

/-- The constant map lies over merging the marked points. -/
theorem constant_toBase (t : G) :
    constant t ≫ pullback.fst _ _ ≫ selfModule.toBase (proj G) =
      set ≫ NMarked.relabel NMarked.keepBoth := by
  have h : objectOver t ≫ pullback.fst _ _ ≫ selfModule.toBase (proj G) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (objectOver_fst t)).trans (object_toBase t))
  rw [constant, Category.assoc, Category.assoc, h, Category.comp_id]

/-- The points that act on the constant map are those of the pair. -/
theorem constant_toAlgebra (t : G) :
    constant t ≫ pullback.snd _ _ = bilinearDomain.toAlgebra _ _ _ _ := by
  rw [constant, Category.assoc, Category.assoc, objectOver_snd, relabel_collapse, toAlgebra_eq]

/-- The objects of the constant map. -/
theorem constant_fst (t : G) : constant t ≫ pullback.fst _ _ =
    set ≫ NMarked.relabel NMarked.keepBoth ≫ object t := by
  rw [constant, Category.assoc, Category.assoc, objectOver_fst]

/-- The value of the constant map at a pair without points that act. -/
theorem constant_value {c : NMarked.{u} (Fin 2) ⟶ PointPairs.{u}} (hc : c ≫ set = 𝟙 _)
    {F : PointPairs.{u} ⟶ pullback (selfModule.toAlgebra (proj G)) (unitMap G)} {t : G}
    (hF : F = constant t) :
    (pullback.fst _ _ ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0).app _
        (F.app _ (c.app _ (NMarked.pt 0))) =
      nerveEquiv.symm ((objectFunctor t ⋙ family G).obj (MarkedFin.of 0)) := by
  subst hF
  have h : c ≫ constant t ≫ pullback.fst _ _ ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0 =
      nerveMap (MarkedFin.relabel NMarked.keepBoth ⋙ objectFunctor t ⋙ family G) := by
    rw [reassoc_of% constant_fst t, reassoc_of% hc, object_family]
    rfl
  exact (congrArg (fun φ : NMarked.{u} (Fin 2) ⟶ _ => φ.app _ (NMarked.pt 0)) h).trans
    (nerveMap_pt _)

/-- A homotopy from the constant map at the unit to that at `t` gives `1 ≤ t`. -/
theorem one_le_of_homotopy {t : G}
    {H : PointPairs.{u} ⊗ Δ[1] ⟶ pullback (selfModule.toAlgebra (proj G)) (unitMap G)}
    (h₀ : ι₀ ≫ H = constant 1) (h₁ : ι₁ ≫ H = constant t) : 1 ≤ t := by
  obtain ⟨c, hc⟩ := exists_section.{u}
  let e := nerve.homEquiv (((homotopyEdge H (c.app _ (NMarked.pt 0))).map
    (pullback.fst _ _ ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0)).ofEq (constant_value hc h₀)
      (constant_value hc h₁))
  have he : (fun _ => (1 : G)) ≤ entry G t 0 := by
    refine le_trans (le_of_eq ?_) e.2
    refine (map_one G e.1).symm.trans (congrArg ((OrderedMonoidModule.monoidFunctor G).map e.1) ?_)
    exact (Pi.mulSingle_one (M := fun _ => G) (Fin.last 0)).symm
  exact (he (Fin.last 0)).trans_eq (Pi.mulSingle_eq_same (M := fun _ => G) (Fin.last 0) t)

/-- The edge of the second of two units. -/
theorem object_one_arrow :
    (set ≫ NMarked.relabel NMarked.keepSnd ≫ object (1 : G)) ≫ selfModule.arrow (proj G) =
      sndArrow (unitMap G) := by
  rw [sndArrow_eq]
  simp only [Category.assoc, MonoidalPoset.object_one_arrow]

/-- There are coCartesian edges from `t` to itself that forget the first marked point. -/
theorem hasCoCartesianEdges_forget (t : G) :
    HasCoCartesianEdges (selfModule.toBase (proj G)) (selfModule.toAlgebra (proj G))
      (set ≫ nerveMap MarkedFin.promote ≫ object t)
      (set ≫ NMarked.relabel NMarked.keepSnd ≫ object t)
      (set ≫ transformationArrow MarkedFin.forgetPromoted) (fstArrow (unitMap G)) :=
  (congrArg (HasCoCartesianEdges _ _ _ _ _) ((fstArrow_eq (unitMap G)).trans
    (congrArg (_ ≫ ·) (forget_collapse (unitMap G)).symm))).mpr
      ((hasCoCartesianEdges_object MarkedFin.forgetPromoted t).precomp set)

/-- There are coCartesian edges from `t` to itself that merge the two marked points. -/
theorem hasCoCartesianEdges_merge (t : G) :
    HasCoCartesianEdges (selfModule.toBase (proj G)) (selfModule.toAlgebra (proj G))
      (set ≫ nerveMap MarkedFin.promote ≫ object t) (constant t ≫ pullback.fst _ _)
      (set ≫ transformationArrow MarkedFin.mergePromoted) (fstArrow (unitMap G)) := by
  rw [constant_fst]
  exact (congrArg (HasCoCartesianEdges _ _ _ _ _) ((fstArrow_eq (unitMap G)).trans
    (congrArg (_ ≫ ·) (merge_collapse (unitMap G)).symm))).mpr
      ((hasCoCartesianEdges_object MarkedFin.mergePromoted t).precomp set)

variable {t t' : G} (h : t ≤ t')
include h

/-- For `t ≤ t'` there are edges from `t` to `t'` that forget the first marked point. -/
theorem exists_edges_forget :
    ∃ ε : PointPairs.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule (proj G)),
      ε ≫ arrowEnd _ 0 = set ≫ nerveMap MarkedFin.promote ≫ object t ∧
      ε ≫ arrowEnd _ 1 = set ≫ NMarked.relabel NMarked.keepSnd ≫ object t' ∧
      ε ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase (proj G)) =
        set ≫ transformationArrow MarkedFin.forgetPromoted ∧
      ε ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra (proj G)) = fstArrow (unitMap G) :=
  ⟨set ≫ edge MarkedFin.forgetPromoted h,
    (Category.assoc _ _ _).trans (congrArg (set ≫ ·) (edge_start _ h)),
    (Category.assoc _ _ _).trans (congrArg (set ≫ ·) (edge_end _ h)),
    (Category.assoc _ _ _).trans (congrArg (set ≫ ·) (edge_toBase _ h)),
    (Category.assoc _ _ _).trans (((congrArg (set ≫ ·) ((edge_toAlgebra _ h).trans
      (forget_collapse (unitMap G)))).trans (fstArrow_eq (unitMap G)).symm))⟩

/-- For `t ≤ t'` there are edges from `t` to `t'` that merge the two marked points. -/
theorem exists_edges_merge :
    ∃ ε : PointPairs.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule (proj G)),
      ε ≫ arrowEnd _ 0 = set ≫ nerveMap MarkedFin.promote ≫ object t ∧
      ε ≫ arrowEnd _ 1 = constant t' ≫ pullback.fst _ _ ∧
      ε ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase (proj G)) =
        set ≫ transformationArrow MarkedFin.mergePromoted ∧
      ε ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra (proj G)) = fstArrow (unitMap G) :=
  ⟨set ≫ edge MarkedFin.mergePromoted h,
    (Category.assoc _ _ _).trans (congrArg (set ≫ ·) (edge_start _ h)),
    (Category.assoc _ _ _).trans ((congrArg (set ≫ ·) (edge_end _ h)).trans (constant_fst t').symm),
    (Category.assoc _ _ _).trans (congrArg (set ≫ ·) (edge_toBase _ h)),
    (Category.assoc _ _ _).trans (((congrArg (set ≫ ·) ((edge_toAlgebra _ h).trans
      (merge_collapse (unitMap G)))).trans (fstArrow_eq (unitMap G)).symm))⟩

end InfinityCat.PointPairs
