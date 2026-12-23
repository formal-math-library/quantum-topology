import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.NerveNotDiscrete
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Mathlib.CategoryTheory.Limits.Final

/-!
# Cofinal maps are weak homotopy equivalences

For a Kan complex `W` the projection `T ⊗ W ⟶ T` is a right fibration, and the components of the
maps into it over `T` are the homotopy classes of maps into `W`. So a cofinal map is a weak
homotopy equivalence. In particular the map from the nerve of a nontrivial group to the point is
neither left nor right cofinal, although the functor under it is final: cofinality is stronger
than finality of functors.

## Main results

* `FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal`
* `FoundationalLemmas.Cofinal.final_and_not_isLeftCofinal_nerve_singleObj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Cofinal

variable {S T W : SSet.{u}}

/-- For a Kan complex `W` the projection `T ⊗ W ⟶ T` is a right fibration. -/
theorem isRightFibration_fst (T W : SSet.{u}) [SSet.KanComplex W] :
    InfinityCat.IsRightFibration (fst T W) := by
  intro n i _ σ₀ τ h
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (σ₀ ≫ snd T W)
  refine ⟨lift τ σ, ?_, lift_fst _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, h]
  · rw [Category.assoc, lift_snd, hσ]

/-- The point section of `S ⊗ Δ[0]`. -/
def atPoint (S : SSet.{u}) : S ⟶ S ⊗ Δ[0] :=
  lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The map `S ⟶ W` of a vertex of the maps over `T` into `T ⊗ W`. -/
def underlyingMap (p : S ⟶ T) (h : (mapOver p (fst T W)) _⦋0⦌) : S ⟶ W :=
  atPoint S ≫ h.1 ≫ snd T W

/-- A map out of `S ⊗ Δ[0]` is determined by its restriction to the point section. -/
theorem fst_atPoint (S : SSet.{u}) : fst S Δ[0] ≫ atPoint S = 𝟙 (S ⊗ Δ[0]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atPoint]
  · apply SSet.hom_ext
    intro m
    ext x
    exact SSet.stdSimplex.ext _ _ fun k => Subsingleton.elim (α := Fin 1) _ _

/-- The point section followed by the face `1` is the end `0` of the cylinder. -/
theorem atPoint_face_one (S : SSet.{u}) :
    atPoint S ≫ (S ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) = (ι₀ : S ⟶ S ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atPoint]
  · rw [Category.assoc, whiskerLeft_snd, atPoint, lift_snd_assoc, const_comp, ι₀_snd]
    congr 1

/-- The point section followed by the face `0` is the end `1` of the cylinder. -/
theorem atPoint_face_zero (S : SSet.{u}) :
    atPoint S ≫ (S ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) = (ι₁ : S ⟶ S ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atPoint]
  · rw [Category.assoc, whiskerLeft_snd, atPoint, lift_snd_assoc, const_comp, ι₁_snd]
    congr 1

/-- An edge of the maps over `T` into `T ⊗ W` gives a homotopy of the maps to `W`. -/
theorem nonempty_homotopy_of_edge (p : S ⟶ T) {x₀ x₁ : (mapOver p (fst T W)) _⦋0⦌}
    (e : SSet.Edge x₀ x₁) :
    Nonempty (SSet.Homotopy (underlyingMap p x₀) (underlyingMap p x₁)) := by
  refine ⟨homotopyMk (e.edge.1 ≫ snd T W) ?_ ?_⟩
  · refine Eq.trans ?_ (congrArg (underlyingMap p) e.src_eq)
    rw [← atPoint_face_one S]
    rfl
  · refine Eq.trans ?_ (congrArg (underlyingMap p) e.tgt_eq)
    rw [← atPoint_face_zero S]
    rfl

/-- The homotopy class of maps to `W` of a component of the maps over `T` into `T ⊗ W`. -/
def classOfComponent (p : S ⟶ T) :
    π₀ (mapOver p (fst T W)) → HigherCat.HomotopyClass S W :=
  π₀.lift (fun h => HigherCat.HomotopyClass.mk (underlyingMap p h))
    fun _ _ e => Quot.sound (nonempty_homotopy_of_edge p e)

/-- The vertex of the maps over `T` into `T ⊗ W` given by a map to `W`. -/
def vertexOfMap (p : S ⟶ T) (g : S ⟶ W) : (mapOver p (fst T W)) _⦋0⦌ :=
  ⟨fst S _ ≫ lift p g, by rw [Category.assoc, lift_fst]⟩

/-- The component of the maps over `T` into `T ⊗ W` of a homotopy class of maps to `W`. -/
def componentOfClass (p : S ⟶ T) :
    HigherCat.HomotopyClass S W → π₀ (mapOver p (fst T W)) :=
  Quot.lift (fun g => π₀.mk (vertexOfMap p g)) fun g g' ⟨H⟩ => π₀.sound
    (SSet.Edge.mk (X := mapOver p (fst T W))
      ⟨lift (fst _ _ ≫ p) H.h, lift_fst _ _⟩
      (Subtype.ext (CartesianMonoidalCategory.hom_ext _ _
        (by
          change ((S ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ lift (fst _ _ ≫ p) H.h) ≫
            fst T W = (fst S _ ≫ lift p g) ≫ fst T W
          simp)
        (by
          change ((S ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ lift (fst _ _ ≫ p) H.h) ≫
            snd T W = (fst S _ ≫ lift p g) ≫ snd T W
          simp only [Category.assoc, lift_snd, ← H.h₀]
          rw [← atPoint_face_one S, ← Category.assoc (fst S Δ[0]), ← Category.assoc,
            fst_atPoint, Category.id_comp])))
      (Subtype.ext (CartesianMonoidalCategory.hom_ext _ _
        (by
          change ((S ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ lift (fst _ _ ≫ p) H.h) ≫
            fst T W = (fst S _ ≫ lift p g') ≫ fst T W
          simp)
        (by
          change ((S ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ lift (fst _ _ ≫ p) H.h) ≫
            snd T W = (fst S _ ≫ lift p g') ≫ snd T W
          simp only [Category.assoc, lift_snd, ← H.h₁]
          rw [← atPoint_face_zero S, ← Category.assoc (fst S Δ[0]), ← Category.assoc,
            fst_atPoint, Category.id_comp]))))

/-- The components of the maps over `T` into `T ⊗ W` are the homotopy classes of maps to `W`. -/
theorem bijective_classOfComponent (p : S ⟶ T) :
    Function.Bijective (classOfComponent (W := W) p) := by
  refine Function.bijective_iff_has_inverse.2 ⟨componentOfClass p, fun c => ?_, fun c => ?_⟩
  · induction c using π₀.rec with
    | mk h =>
      refine congrArg π₀.mk (Subtype.ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
      · refine Eq.trans ?_ h.2.symm
        simp [vertexOfMap]
      · change (fst S Δ[0] ≫ lift p (atPoint S ≫ h.1 ≫ snd T W)) ≫ snd T W = h.1 ≫ snd T W
        rw [Category.assoc, lift_snd, ← Category.assoc, fst_atPoint, Category.id_comp]
  · obtain ⟨g, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    refine congrArg HigherCat.HomotopyClass.mk ?_
    change atPoint S ≫ (fst S _ ≫ lift p g) ≫ snd T W = g
    rw [Category.assoc, lift_snd, atPoint, lift_fst_assoc, Category.id_comp]

/-- A cofinal map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isCofinal {p : S ⟶ T} (hp : IsCofinal p) :
    HigherCat.IsWeakEquivalence p := by
  intro W _
  have hb := (bijective_classOfComponent (W := W) p).comp
    (hp _ _ (isRightFibration_fst T W)).bijective_mapπ₀
  refine (Function.Bijective.of_comp_iff _ (bijective_classOfComponent (W := W) (𝟙 T))).1 ?_
  convert hb using 1
  funext c
  induction c using π₀.rec with
  | mk h => rfl

/-- The map from the nerve of a nontrivial group to the point is not left cofinal, although the
functor under it is final. -/
theorem final_and_not_isLeftCofinal_nerve_singleObj (G : Type u) [Group G] [Nontrivial G]
    (p : nerve (SingleObj G) ⟶ Δ[0]) :
    ((Functor.const (SingleObj G)).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})).Final ∧
      ¬ IsLeftCofinal p := by
  refine ⟨⟨fun d => ?_⟩, fun h => ?_⟩
  · refine @zigzag_isConnected _ _ ⟨StructuredArrow.mk (Y := SingleObj.star G)
      (Discrete.eqToHom (Subsingleton.elim _ _))⟩ fun a b => Relation.ReflTransGen.single ?_
    exact .inl ⟨StructuredArrow.homMk (𝟙 (SingleObj.star G)) (Subsingleton.elim _ _)⟩
  · let e : (Δ[0] : SSet.{u}) ≅ HigherCat.discrete.obj PUnit.{u + 1} :=
      { hom := { app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
        inv := SSet.const (stdSimplex.obj₀Equiv.symm 0)
        hom_inv_id := SSet.hom_ext fun m => by
          ext x
          exact SSet.stdSimplex.ext _ _ fun k => Subsingleton.elim (α := Fin 1) _ _
        inv_hom_id := rfl }
    exact HigherCat.not_isWeakEquivalence_nerve_singleObj_to_discrete G (p ≫ e.hom)
      ((isWeakEquivalence_of_isCofinal h).comp
        (@HigherCat.isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom))

end FoundationalLemmas.Cofinal
