import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentNerveInclusion
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian

/-!
# Families of functors

A functor from each member of a family of infinity-categories to the corresponding member of another
gives a morphism between the families.  Its edge lies in the fibre of the Cartesian operad over the
index set, which is the nerve of the category of tuples of infinity-categories, so in this fibre
composition and invertibility are those of the functors.

## Main definition and result

* `InfinityCat.CatFamily.homOfMembers f`
* `InfinityCat.CatInftyTimes.exists_homOfMembers_of_triangle`: triangles in the fibre whose last
  edge is invertible.
-/

universe u

open CategoryTheory SimplicialCategory Simplicial Opposite SSet

noncomputable section

namespace FurtherNotions.ObjectTuple

variable {m : ℕ} {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

/-- The functor to the member of index `i`. -/
def member (i : Fin m) : EnrichedFunctor SSet.{u} (ObjectTuple m C) C where
  obj X := X.mem i
  map X Y :=
    { app := fun d => ↾fun f => (show (homSpace X Y).obj d from f) i
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The vertex of the mapping object that belongs to a morphism of tuples is this morphism. -/
theorem homEquiv'_eq {X Y : ObjectTuple m C} (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv (homSpace X Y)).apply_symm_apply f

/-- The member of a morphism of tuples. -/
theorem underlying_member_map (i : Fin m) {X Y : ObjectTuple m C} (f : X ⟶ Y) :
    (CoherentNerve.underlying (member i)).map f = (homEquiv' (X.mem i) (Y.mem i)).symm (f i) :=
  (CoherentNerve.underlying_map (member i) f).trans (by rw [homEquiv'_eq]; rfl)

end FurtherNotions.ObjectTuple

namespace InfinityCat

open FurtherNotions FurtherNotions.CartesianTuples CoherentNerve

variable {m : ℕ} {X Y : Fin m → CatObj.{u}}

/-- The morphism of families given by a map of each member. -/
def CatFamily.homOfMembers (f : ∀ i, (X i).carrier ⟶ (Y i).carrier) :
    (show CatFamily.{u} from ⟨m, X⟩) ⟶ (show CatFamily.{u} from ⟨m, Y⟩) :=
  CatFamily.homMk ⟨m, X⟩ ⟨m, Y⟩ some fun j => toMember (X := ⟨X⟩) j ≫ f j

namespace CatInftyTimes

/-- The same as a morphism of tuples. -/
def tupleHom (f : ∀ i, X i ⟶ Y i) :
    (show ObjectTuple m CatObj.{u} from ⟨X⟩) ⟶ (show ObjectTuple m CatObj.{u} from ⟨Y⟩) :=
  fun i => homEquiv' (X i) (Y i) (f i)

/-- Every morphism of tuples is of this kind. -/
theorem exists_eq_tupleHom {X Y : ObjectTuple m CatObj.{u}} (g : X ⟶ Y) :
    ∃ f : ∀ i, X.mem i ⟶ Y.mem i, g = tupleHom f :=
  ⟨fun i => (homEquiv' _ _).symm (g i),
    funext fun i => ((homEquiv' _ _).apply_symm_apply (g i)).symm⟩

/-- The morphism of families of a morphism of tuples. -/
theorem underlying_fam_map (f : ∀ i, X i ⟶ Y i) :
    (CoherentNerve.underlying (fam m)).map (tupleHom f) = CatFamily.homOfMembers f := by
  refine (CoherentNerve.underlying_map (fam m) _).trans ?_
  rw [ObjectTuple.homEquiv'_eq]
  exact ((SSet.unitHomEquiv (CatFamily.mapObj _ _)).apply_symm_apply _).trans
    (CatFamily.mapObj_ext rfl fun j c g x => rfl)

/-- The edge of a morphism of families of a morphism of tuples. -/
theorem mapOfEnriched_nerveEdge_tupleHom (f : ∀ i, X i ⟶ Y i) :
    (mapOfEnriched (fam m)).app _ (nerveEdge (tupleHom f)).edge =
      (nerveEdge (CatFamily.homOfMembers f)).edge :=
  (nerveEdge_map (fam m) (tupleHom f)).trans (congrArg
    (fun f : (fam m).obj ⟨X⟩ ⟶ (fam m).obj ⟨Y⟩ => (nerveEdge f).edge) (underlying_fam_map f))

/-- The members of an invertible morphism of tuples are equivalences. -/
theorem isEquivalence_of_isInvertibleEdge (g : ∀ i, X i ⟶ Y i)
    {x y : (SimplicialNerve (ObjectTuple m CatObj.{u})) _⦋0⦌} {e : Edge x y}
    (he : e.edge = (nerveEdge (tupleHom g)).edge) (hi : IsInvertibleEdge e) (i : Fin m) :
    IsEquivalence (X := (X i).carrier) (Y := (Y i).carrier) (g i) := by
  have h : Straightening.arrowOfEdge (C := CatObj.{u})
      (e.map (mapOfEnriched (ObjectTuple.member i))).edge = Arrow.mk (g i) := by
    refine (congrArg (fun z => Straightening.arrowOfEdge
      ((mapOfEnriched (ObjectTuple.member (C := CatObj.{u}) i)).app _ z)) he).trans ?_
    refine (congrArg Straightening.arrowOfEdge (nerveEdge_map _ _)).trans
      ((arrowOfEdge_ofNerve _).trans (congrArg Arrow.mk ?_))
    exact (ObjectTuple.underlying_member_map i (tupleHom g)).trans
      ((homEquiv' (X i) (Y i)).symm_apply_apply (g i))
  exact (congrArg (fun a : Arrow CatObj.{u} => IsEquivalence (X := a.left.carrier)
    (Y := a.right.carrier) a.hom) ((CatTransfer.arrowOfEdge_edge _).symm.trans h)).mp
      (CatTransfer.isEquivalence_functor (hi.map (mapOfEnriched (ObjectTuple.member i))))

/-- **Triangles of families of functors.** In a triangle over the identity of the index set whose
first edge is given by functors `j i` and whose last edge is invertible, the third edge is given by
functors naturally equivalent to the `j i` followed by equivalences. -/
theorem exists_homOfMembers_of_triangle (j : ∀ i, (X i).carrier ⟶ (Y i).carrier)
    {t : CatInftyTimes.{u} _⦋2⦌} (ht : t ∈ (fibre proj.{u} (NFin.pt.{u + 1} m)).obj (op ⦋2⦌))
    (h₂ : CatInftyTimes.{u}.δ 2 t = (nerveEdge (CatFamily.homOfMembers j)).edge)
    {e : (fibre proj.{u} (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋1⦌}
    (he : e.1 = CatInftyTimes.{u}.δ 0 t) (hi : IsInvertibleEdge (Edge.mk' e)) :
    ∃ (Z : Fin m → CatObj.{u}) (k : ∀ i, (X i).carrier ⟶ (Z i).carrier)
      (g : ∀ i, (Y i).carrier ⟶ (Z i).carrier), (∀ i, IsEquivalence (g i)) ∧
        (∀ i, AreNaturallyEquivalent (j i ≫ g i) (k i)) ∧
        CatInftyTimes.{u}.δ 1 t = (nerveEdge (CatFamily.homOfMembers k)).edge := by
  let N := SimplicialNerve (ObjectTuple m CatObj.{u})
  let Φ : N ⟶ (fibre proj.{u} (NFin.pt.{u + 1} m) : SSet.{u + 1}) :=
    tupled.{u}.toFibre CatFamily.isConstantOnEdges_indexFunctor m
  have : IsIso Φ := tupled.{u}.isIso_toFibre _ m
  have hΦ : ∀ d, Function.Bijective (Φ.app d) := fun d =>
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (Φ.app d)))
  obtain ⟨T, hT⟩ := (hΦ _).2 ⟨t, ht⟩
  have hδ (i : Fin 3) : (mapOfEnriched (fam m)).app _ (N.δ i T) = CatInftyTimes.{u}.δ i t :=
    (SSet.δ_naturality_apply (mapOfEnriched (fam m)) i T).trans
      (congrArg (CatInftyTimes.{u}.δ i) (congrArg Subtype.val hT))
  have hj : N.δ 2 T = (nerveEdge (tupleHom j)).edge := (hΦ _).1 (Subtype.ext
    ((hδ 2).trans (h₂.trans (mapOfEnriched_nerveEdge_tupleHom j).symm)))
  obtain ⟨Z, hZ⟩ := CoherentNerve.exists_eq_vertexOf (N.δ 0 (N.δ 1 T))
  obtain ⟨k₀, hk₀⟩ := exists_nerveEdge_eq (X := (⟨X⟩ : ObjectTuple m CatObj.{u})) (Y := Z)
    (.mk (N.δ 1 T) ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T).symm.trans
      ((congrArg (N.δ 1) hj).trans (nerveEdge (tupleHom j)).src_eq)) hZ)
  obtain ⟨k, rfl⟩ := exists_eq_tupleHom k₀
  obtain ⟨g₀, ε, hg₀, hε₁, hε₀⟩ :=
    exists_edge_of_two_simplex_of_faces (tupleHom j) (tupleHom k) T hj hk₀.symm
  obtain ⟨g, rfl⟩ := exists_eq_tupleHom g₀
  refine ⟨Z.mem, k, g, fun i => isEquivalence_of_isInvertibleEdge g ?_ (hi.map (inv Φ)) i,
    fun i => ?_, ?_⟩
  · refine (hΦ _).1 ((congrArg (fun f => f.app (op ⦋1⦌) e) (IsIso.inv_hom_id Φ)).trans ?_)
    exact Subtype.ext (he.trans ((hδ 0).symm.trans (congrArg ((mapOfEnriched (fam m)).app _) hg₀)))
  · refine (CatTransfer.areNaturallyEquivalent_of_edge (X := X i) (Y := Z.mem i) (ε i)
      (congrFun (hε₁.trans (ObjectTuple.homEquiv'_eq _)) i)
      ((congrFun (hε₀.trans (ObjectTuple.homEquiv'_eq _)) i).trans ?_)).symm
    exact (homEquiv'_comp (C := CatObj.{u}) (X := X i) (Y := Y i) (Z := Z.mem i) (j i) (g i)).symm
  · exact (hδ 1).symm.trans ((congrArg ((mapOfEnriched (fam m)).app _) hk₀.symm).trans
      (mapOfEnriched_nerveEdge_tupleHom k))

end CatInftyTimes

end InfinityCat

end
