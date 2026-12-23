/-
The fat slice of the nerve of a category under an object.
-/
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.NerveSlice
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The fat slice of the nerve of a category under an object

The fat slice of the nerve of a category `D` under an object `x` is the nerve of `Under x`.

## Main definitions and results

* `InfinityCat.underToSlice x`: the map from the nerve of `Under x` to the slice.
* `InfinityCat.isIso_underToSlice`: it is an isomorphism.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {D : Type (max u v)} [Category.{v} D] (x : D)

/-- The structure morphisms of the objects under `x`. -/
def underTransformation : (Functor.const (Under x)).obj x ⟶ Under.forget x where
  app U := U.hom

/-- The map from the nerve of `Under x` to the fat slice of the nerve of `D` under `x` given by the
structure morphisms. -/
def underToSlice : nerve (Under x) ⟶
    altSlice (SSet.const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) :=
  altSlice.lift ((snd _ _ ▷ Δ[1]) ≫ nerveHomotopy (underTransformation x))
    (nerveMap (Under.forget x))
    (by
      rw [ι₀_comp_assoc, ι₀_nerveHomotopy, nerveMap_const]
      exact (comp_const _ _).trans (comp_const _ _).symm)
    (by rw [ι₁_comp_assoc, ι₁_nerveHomotopy])

/-- The map to the slice lies over the projection of `Under x`. -/
theorem underToSlice_comp_forget :
    underToSlice x ≫ altSlice.forget _ = nerveMap (Under.forget x) :=
  altSlice.lift_forget' _ _ _ _

/-- The leg of the image of an object under `x` is its structure morphism. -/
theorem legEdge_underToSlice (U : Under x) (k : (Δ[0] : SSet.{max u v}) _⦋0⦌) :
    altSlice.legEdge ((underToSlice x).app (op ⦋0⦌) (nerveEquiv.symm U)) k =
      ComposableArrows.mk₁ U.hom := by
  refine Eq.trans ?_ ((component_eq_app_σ _ _).symm.trans
    (component_nerveHomotopy (underTransformation x) U))
  refine congrArg (fun y => (nerveHomotopy (underTransformation x)).app (op ⦋1⦌)
    (y, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})))) ?_
  let z : (nerve (Under x)) _⦋0⦌ := nerveEquiv.symm U
  refine (σ_naturality_apply ((SSet.yonedaEquiv (n := ⦋0⦌)).symm z) 0 _).trans
    (congrArg ((nerve (Under x)).σ 0) ?_)
  exact SSet.yonedaEquiv.apply_symm_apply z

variable {x} {n : ℕ}

/-- The chain of objects under `x` given by a chain of objects and a morphism to the first one. -/
def underChain (τ : ComposableArrows D n) (u : x ⟶ τ.obj 0) : ComposableArrows (Under x) n where
  obj i := Under.mk (u ≫ τ.map (homOfLE (Fin.zero_le i)))
  map {i j} f := Under.homMk (τ.map f) (by
    change (u ≫ τ.map _) ≫ τ.map f = u ≫ τ.map _
    rw [Category.assoc, ← τ.map_comp]
    rfl)
  map_id i := Under.UnderMorphism.ext (τ.map_id i)
  map_comp f g := Under.UnderMorphism.ext (τ.map_comp f g)

/-- Every chain of objects under `x` is of this form. -/
theorem eq_underChain (s : ComposableArrows (Under x) n) :
    s = underChain (s ⋙ Under.forget x) (s.obj 0).hom := by
  have h (i) : s.obj i = Under.mk ((s.obj 0).hom ≫ (s.map (homOfLE (Fin.zero_le i))).right) :=
    (StructuredArrow.eq_mk (s.obj i)).trans (congrArg Under.mk (Under.w _).symm)
  have key : ∀ {A B A' B' : Under x} (hA : A = A') (hB : B = B') (g : A' ⟶ B'),
      (eqToHom hA ≫ g ≫ eqToHom hB.symm).right = eqToHom (congrArg (fun U => U.right) hA) ≫
        g.right ≫ eqToHom (congrArg (fun U => U.right) hB.symm) := by
    rintro _ _ _ _ rfl rfl g
    simp
  refine CategoryTheory.Functor.ext h fun i j f => Under.UnderMorphism.ext ?_
  refine Eq.trans ?_ (key (h i) (h j)
    ((underChain (s ⋙ Under.forget x) (s.obj 0).hom).map f)).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (x)

/-- **The fat slice of the nerve of a category under an object is the nerve of the category of
objects under it.** -/
theorem isIso_underToSlice : IsIso (underToSlice x) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with | _ n
  rw [isIso_iff_bijective]
  have hp (s : (nerve (Under x)) _⦋n⦌) :
      (altSlice.forget _).app (op ⦋n⦌) ((underToSlice x).app (op ⦋n⦌) s) =
        (nerveMap (Under.forget x)).app _ s :=
    congrArg (fun f => f.app (op ⦋n⦌) s) (underToSlice_comp_forget x)
  have hv (s : (nerve (Under x)) _⦋n⦌) (k) :
      altSlice.legEdge (vertexOf ((underToSlice x).app (op ⦋n⦌) s) 0) k =
        ComposableArrows.mk₁ (nerveEquiv (vertexOf s 0)).hom := by
    refine Eq.trans ?_ (legEdge_underToSlice x (nerveEquiv (vertexOf s 0)) k)
    exact congrArg (fun y => altSlice.legEdge y k) ((vertexOf_app (underToSlice x) s 0).trans
      (congrArg ((underToSlice x).app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _).symm))
  let k₀ : (Δ[0] : SSet.{max u v}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  refine ⟨fun s s' h => ?_, fun y => ?_⟩
  · have h₁ : s ⋙ Under.forget x = s' ⋙ Under.forget x :=
      (hp s).symm.trans ((congrArg _ h).trans (hp s'))
    have h₂ : ComposableArrows.mk₁ (nerveEquiv (vertexOf s 0)).hom =
        ComposableArrows.mk₁ (nerveEquiv (vertexOf s' 0)).hom :=
      (hv s k₀).symm.trans ((congrArg (fun z => altSlice.legEdge (vertexOf z 0) k₀) h).trans
        (hv s' k₀))
    have key : ∀ (τ τ' : ComposableArrows D n) (u : x ⟶ τ.obj 0) (u' : x ⟶ τ'.obj 0), τ = τ' →
        ComposableArrows.mk₁ u = ComposableArrows.mk₁ u' → underChain τ u = underChain τ' u' := by
      rintro τ _ u u' rfl hu
      rw [mk₁_injective hu]
    exact (eq_underChain s).trans ((key _ _ _ _ h₁ h₂).trans (eq_underChain s').symm)
  · let τ : ComposableArrows D n := (altSlice.forget _).app (op ⦋n⦌) y
    obtain ⟨u, hu⟩ : ∃ u : x ⟶ τ.obj 0,
        altSlice.legEdge (vertexOf y 0) k₀ = ComposableArrows.mk₁ u :=
      exists_eq_mk₁ _ ((altSlice.δ_one_legEdge _ _).trans (SSet.const_app_vertex _ _))
        ((altSlice.δ_zero_legEdge _ _).trans ((vertexOf_app (altSlice.forget _) y 0).symm.trans
          (ComposableArrows.ext₀ rfl)))
    refine ⟨underChain τ u, altSlice.eq_of_legEdge_vertexOf_zero_eq
      (SSet.yonedaEquiv.injective ((hp _).trans ?_)) fun k => ?_⟩
    · rfl
    · obtain rfl : k = k₀ := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      refine (hv _ _).trans (Eq.trans ?_ hu.symm)
      exact congrArg ComposableArrows.mk₁
        ((congrArg (u ≫ ·) (τ.map_id 0)).trans (Category.comp_id u))

end InfinityCat
