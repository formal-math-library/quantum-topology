import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily

/-!
# Classes of 1-morphisms of a symmetric monoidal 3-fold Segal space

* `edgeClass`: the class of the 1-morphism of a point along an edge of its level and a morphism to
  `⟨1⟩`.
* `HasEdgesIn`: All classes of 1-morphisms of a point of a level are in the set.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge

namespace FusionFieldTheory.Dualizable

/-- The index of the 1-morphisms. -/
abbrev edgeIndex : Fin 3 → SimplexCategory :=
  (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The classes of objects of the underlying space up to paths. -/
abbrev ObjClasses : Type :=
  SSet.π₀ ((A.obj (1 : ℕ)).obj (op (zeroIndex 3)))

/-- The classes of 1-morphisms of the underlying space up to paths. -/
abbrev EdgeClasses : Type :=
  SSet.π₀ ((A.obj (1 : ℕ)).obj (op edgeIndex))

variable {A}

/-- The class of an identity 1-morphism. -/
def idClass (c : ObjClasses A) : EdgeClasses A :=
  SSet.mapπ₀ ((A.obj (1 : ℕ)).map (toZero edgeIndex).op) c

/-- An end of the edge, as a vertex of its index. -/
abbrev endVertex (i : Fin 2) : zeroIndex 3 ⟶ edgeIndex := fun j => match j with
  | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- The class of an end of a 1-morphism. -/
def endClass (i : Fin 2) (c : EdgeClasses A) : ObjClasses A :=
  SSet.mapπ₀ ((A.obj (1 : ℕ)).map (endVertex i).op) c

/-- Both ends of an identity are its object. -/
theorem endClass_idClass (i : Fin 2) (c : ObjClasses A) : endClass i (idClass c) = c := by
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [idClass, endClass, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, hom_zeroIndex_ext (endVertex i ≫ toZero edgeIndex) (𝟙 _), op_id,
    (A.obj (1 : ℕ)).map_id]
  rfl

/-- The class of the 1-morphism of a point along an edge of its level and a morphism to `⟨1⟩`. -/
def edgeClass {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 3 → SimplexCategory}
    (v : edgeIndex ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) : EdgeClasses A :=
  SSet.π₀.mk (((A.map g).app (op edgeIndex)).app (op ⦋0⦌)
    (((A.obj m).map v.op).app (op ⦋0⦌) z))

/-- The classes of 1-morphisms of a point depend on its path component only. -/
theorem edgeClass_congr {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 3 → SimplexCategory}
    (v : edgeIndex ⟶ K) {z w : ((A.obj m).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk w) : edgeClass g v z = edgeClass g v w :=
  π₀_mk_app_eq ((A.map g).app _) (π₀_mk_app_eq ((A.obj m).map v.op) h)

/-- The classes of 1-morphisms of a restriction are classes of 1-morphisms of the point. -/
theorem edgeClass_map {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K K' : Fin 3 → SimplexCategory}
    (v : edgeIndex ⟶ K') (f : K' ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) :
    edgeClass g v (((A.obj m).map f.op).app (op ⦋0⦌) z) = edgeClass g (v ≫ f) z := by
  simp only [edgeClass, op_comp, Functor.map_comp, NatTrans.comp_app_apply]

/-- A class along an edge that factors through a vertex is that of an identity. -/
theorem edgeClass_toZero {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 3 → SimplexCategory}
    (u : zeroIndex 3 ⟶ K) (z : ((A.obj m).obj (op K)) _⦋0⦌) :
    edgeClass g (toZero edgeIndex ≫ u) z = idClass (SSet.π₀.mk
      (((A.map g).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (((A.obj m).map u.op).app (op ⦋0⦌) z))) := by
  rw [← edgeClass_map, idClass, SSet.mapπ₀_mk, edgeClass]
  exact congrArg SSet.π₀.mk
    (congrArg (fun t => t.app (op ⦋0⦌) (((A.obj m).map u.op).app (op ⦋0⦌) z))
      ((A.map g).naturality (toZero edgeIndex).op))

end FusionFieldTheory.Dualizable

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge

namespace FusionFieldTheory.Dualizable

/-- Morphisms of indices of length three agree when all entries do. -/
theorem hom_three_ext {K L : Fin 3 → SimplexCategory} {f g : K ⟶ L} (h₀ : f 0 = g 0)
    (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) : f = g :=
  funext fun j => match j with
    | ⟨0, _⟩ => h₀
    | ⟨1, _⟩ => h₁
    | ⟨2, _⟩ => h₂

/-- An edge factors through an operator when each entry does. -/
theorem exists_edge_factor {L K : Fin 3 → SimplexCategory} (f : L ⟶ K) (v : edgeIndex ⟶ K)
    (h : ∀ j, ∃ w : edgeIndex j ⟶ L j, w ≫ f j = v j) : ∃ v', v' ≫ f = v := by
  choose w hw using h
  exact ⟨w, funext hw⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)}

/-- All classes of 1-morphisms of a point of a level are in the set. -/
def HasEdgesIn (F : Set (EdgeClasses A)) (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (z : ((A.obj m).obj K) _⦋0⦌) : Prop :=
  ∀ (g : m ⟶ (1 : ℕ)) (v : edgeIndex ⟶ K.unop), edgeClass g v z ∈ F

/-- A point has its classes in the set when every edge lies in a restriction that has. -/
theorem hasEdgesIn_of_cover {m : SegalGamma} {K : Fin 3 → SimplexCategory}
    (z : ((A.obj m).obj (op K)) _⦋0⦌)
    (h : ∀ v : edgeIndex ⟶ K, ∃ (L : Fin 3 → SimplexCategory) (f : L ⟶ K),
      HasEdgesIn F m (op L) (((A.obj m).map f.op).app (op ⦋0⦌) z) ∧ ∃ v', v' ≫ f = v) :
    HasEdgesIn F m (op K) z := by
  intro g v
  obtain ⟨L, f, hf, v', rfl⟩ := h v
  rw [← edgeClass_map]
  exact hf g v'

end FusionFieldTheory.Dualizable

end FurtherTheory.FusionLoops
