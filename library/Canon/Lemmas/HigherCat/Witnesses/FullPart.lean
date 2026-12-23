import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.HigherCat.UnderlyingSegalComponents
import Canon.Lemmas.HigherCat.ObjectSquares
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Parts

/-!
# Full parts of simplicial spaces

The simplices of a simplicial space whose vertices lie in some of the path components of objects
form a full part of it.

## Main definitions

* `HigherCat.fullPart X A`: the full part of `X` on the objects in the path components `A`.

## Main results

* `HigherCat.isFullyFaithfulAt_fullPartι`
-/

universe u

open CategoryTheory Simplicial Opposite
open CobordismSingularities.Pullback (isHomotopyPullback_flip_iff)
open FurtherProofs.FiniteSets (fibration_of_isComponentwiseMono isHomotopyPullback_of_fibration)

noncomputable section

namespace HigherCat

variable {X Y : SimplicialObject SSet.{u}} {A : Set (SSet.π₀ (X _⦋0⦌))}

/-- **Full parts.**  A map of simplicial spaces is fully faithful if the objects of its source are a
union of path components of those of its target, and if the simplices of its source are those of its
target with vertices in its source. -/
theorem isFullyFaithfulAt_of_isComponentwiseMono {φ : Y ⟶ X}
    (hφ : IsComponentwiseMono (φ.app (op ⦋0⦌))) {N : SimplexCategoryᵒᵖ}
    (hN : ∀ L, Function.Injective ((φ.app N).app L))
    (h : ∀ L (x : (X.obj N).obj L), (∀ v, (X.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app L x ∈
      Set.range ((φ.app (op ⦋0⦌)).app L)) → x ∈ Set.range ((φ.app N).app L)) :
    IsFullyFaithfulAt φ N := by
  have := fibration_of_isComponentwiseMono (hφ.vertexPower N)
  refine (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_of_fibration (.flip ?_))
  refine .of_forall_isPullback_app fun L => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (toVertexObjects_naturality _ N) L
  · exact fun x y h => hN L h.1
  · intro x r hr
    obtain ⟨y, rfl⟩ := h L x fun v => ⟨r v, (congrFun hr v).symm⟩
    refine ⟨y, rfl, funext fun v => hφ.1 L ((congrFun hr v).symm.trans ?_).symm⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) L) y).symm

/-- The simplices whose vertices are all objects in the path components `A`. -/
def fullSimplices (X : SimplicialObject SSet.{u}) (A : Set (SSet.π₀ (X _⦋0⦌)))
    (N : SimplexCategoryᵒᵖ) : (X.obj N).Subcomplex where
  obj L := {x | ∀ v, (X.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app L x ∈
    (componentsSubcomplex _ A).obj L}
  map α x hx v := by
    have h := (componentsSubcomplex _ A).map α (hx v)
    rwa [Set.mem_preimage, ← NatTrans.naturality_apply] at h

/-- The full part of a simplicial space on the objects in the path components `A`: the simplices
whose vertices all lie in `A`. -/
def fullPart (X : SimplicialObject SSet.{u}) (A : Set (SSet.π₀ (X _⦋0⦌))) :
    SimplicialObject SSet.{u} where
  obj N := fullSimplices X A N
  map {N N'} θ :=
    { app := fun L => TypeCat.ofHom fun x => ⟨(X.map θ).app L x.1, fun v => by
        have h := x.2 (θ.unop.toOrderHom v)
        rw [← SimplexCategory.const_comp, op_comp, X.map_comp] at h
        exact h⟩
      naturality := fun L L' α => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (NatTrans.naturality_apply (X.map θ) α (Subtype.val x)) }
  map_id N := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id N) L) (Subtype.val x))
  map_comp θ θ' := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp θ θ') L) (Subtype.val x))

/-- The inclusion of a full part. -/
def fullPartι (X : SimplicialObject SSet.{u}) (A : Set (SSet.π₀ (X _⦋0⦌))) : fullPart X A ⟶ X where
  app N := (fullSimplices X A N).ι
  naturality _ _ _ := rfl

/-- The objects of a full part are those in the given path components. -/
theorem mem_fullSimplices_zero {L : SimplexCategoryᵒᵖ} {x : (X _⦋0⦌).obj L} :
    x ∈ (fullSimplices X A (op ⦋0⦌)).obj L ↔ x ∈ (componentsSubcomplex _ A).obj L := by
  have h (v : Fin 1) : (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app L x = x := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ v) (𝟙 _), op_id, X.map_id]
    rfl
  exact ⟨fun hx => h 0 ▸ hx 0, fun hx v => (h v).symm ▸ hx⟩

/-- The objects of a full part are a union of path components. -/
theorem isComponentwiseMono_fullPartι :
    IsComponentwiseMono ((fullPartι X A).app (op ⦋0⦌)) := by
  refine ⟨fun L x y h => Subtype.ext h, fun L x v ⟨y, hy⟩ => ?_⟩
  obtain ⟨z, hz⟩ := (isComponentwiseMono_componentsSubcomplex A).2 L x v
    ⟨⟨y.1, mem_fullSimplices_zero.1 y.2⟩, hy⟩
  exact ⟨⟨x, mem_fullSimplices_zero.2 (hz ▸ z.2)⟩, rfl⟩

/-- **Full parts are full.** -/
theorem isFullyFaithfulAt_fullPartι (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (fullPartι X A) N :=
  isFullyFaithfulAt_of_isComponentwiseMono isComponentwiseMono_fullPartι
    (fun _ => Subtype.val_injective) fun L y hy => ⟨⟨y, fun v => by
      obtain ⟨x, hx⟩ := hy v
      exact hx ▸ mem_fullSimplices_zero.1 x.2⟩, rfl⟩

/-- A map that takes the objects to the path components `A`, as a map to the full part on `A`. -/
def fullPartLift (φ : Y ⟶ X) (h : ∀ y, SSet.mapπ₀ (φ.app (op ⦋0⦌)) y ∈ A) : Y ⟶ fullPart X A where
  app N := SSet.Subcomplex.lift (φ.app N) (by
    rintro L _ ⟨y, rfl⟩ v i
    let c := (SimplexCategory.const ⦋0⦌ N.unop v).op
    let d := (SimplexCategory.const ⦋0⦌ L.unop i).op
    have e : (φ.app (op ⦋0⦌)).app L ((Y.map c).app L y) = (X.map c).app L ((φ.app N).app L y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality c) L) y
    have e' := NatTrans.naturality_apply (φ.app (op ⦋0⦌)) d ((Y.map c).app L y)
    have h := h (SSet.π₀.mk ((Y _⦋0⦌).map d ((Y.map c).app L y)))
    rw [SSet.mapπ₀_mk, e', e] at h
    exact h)
  naturality N N' θ := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality θ) L) y)

/-- A fully faithful map is fully faithful as a map to a full part. -/
theorem isFullyFaithfulAt_fullPartLift {φ : Y ⟶ X}
    {h : ∀ y, SSet.mapπ₀ (φ.app (op ⦋0⦌)) y ∈ A} {N : SimplexCategoryᵒᵖ}
    (hφ : IsFullyFaithfulAt φ N) : IsFullyFaithfulAt (fullPartLift φ h) N :=
  (isFullyFaithfulAt_fullPartι N).comp_iff.1 hφ

/-- A map that meets the path components `A` meets all path components of the full part on `A`. -/
theorem surjective_fullPartLift {φ : Y ⟶ X} {h : ∀ y, SSet.mapπ₀ (φ.app (op ⦋0⦌)) y ∈ A}
    (hA : A ⊆ Set.range (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) :
    Function.Surjective (SSet.mapπ₀ ((fullPartLift φ h).app (op ⦋0⦌))) := fun c => by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨y, hy⟩ := hA (mem_componentsSubcomplex_zero.1 (mem_fullSimplices_zero.1 x.2))
  obtain ⟨r, hr, -⟩ := (isComponentwiseMono_fullPartι (X := X) (A := A)).exists_retraction x
  have hi : Function.LeftInverse (SSet.mapπ₀ r) (SSet.mapπ₀ ((fullPartι X A).app (op ⦋0⦌))) :=
    fun c => by rw [← SSet.mapπ₀_comp_apply, hr, SSet.mapπ₀_id_apply]
  refine ⟨y, hi.injective ?_⟩
  rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk]
  exact hy

end HigherCat
