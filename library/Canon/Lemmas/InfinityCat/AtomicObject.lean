import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Atomic objects

An object of an ∞-category is atomic if every arrow from it to the colimit of a small diagram
factors through one of the values of the diagram.  Retracts of atomic objects are atomic, and so is
the target of a universal arrow from an atomic object to a functor that keeps small colimits.  So
left adjoints of such functors keep atomic objects, and for a tensor product that keeps small
colimits and has an atomic unit the objects with duals are atomic.

## Main definitions

* `InfinityCat.IsAtomic`

## Main results

* `InfinityCat.IsAtomic.of_retract`
* `InfinityCat.IsAtomic.of_bijective`
* `InfinityCat.IsAtomic.of_adjunction`
* `InfinityCat.IsAtomic.of_exactPairing`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- An object is atomic if every arrow from it to the colimit of a small diagram factors through
one of the values of the diagram. -/
def IsAtomic {C : SSet.{u}} (x : C _⦋0⦌) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
    IsColimitCocone h y → ∀ f : Edge x y,
      ∃ (k : K _⦋0⦌) (g : Edge x ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y),
        ℓ.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
          Nonempty (Edge.CompStruct g ℓ f)

namespace IsAtomic

variable {C D : SSet.{u}} [Quasicategory C] {x : C _⦋0⦌}

/-- A retract of an atomic object is atomic. -/
theorem of_retract (hx : IsAtomic.{w} x) {y : C _⦋0⦌} (r : Retract (hoObj y) (hoObj x)) :
    IsAtomic.{w} y := by
  intro K hK h z hh f
  obtain ⟨f₁, hf₁⟩ := TwoCells.exists_homMk_eq (r.r ≫ HomotopyCategory.homMk f.toTruncated)
  obtain ⟨k, g₁, ℓ, hℓ, ⟨s⟩⟩ := hx K hK h z hh f₁
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (r.i ≫ HomotopyCategory.homMk g₁.toTruncated)
  refine ⟨k, g, ℓ, hℓ, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  refine (congrArg (· ≫ _) hg).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (r.i ≫ ·) ((HomotopyCategory.homMk_comp_homMk s.toTruncated).trans hf₁)).trans
    (r.retract_assoc _)

variable [Quasicategory D] {G : D ⟶ C}

/-- The target of an arrow from an atomic object to a functor that keeps small colimits is atomic,
if the arrow is universal in the homotopy categories. -/
theorem of_bijective (hx : IsAtomic.{w} x) (hG : PreservesSmallColimits.{w} G) {d : D _⦋0⦌}
    (e : hoObj x ⟶ hoObj (G.app _ d))
    (he : ∀ y : D _⦋0⦌, Function.Bijective fun g : hoObj d ⟶ hoObj y =>
      e ≫ (mapHomotopyCategory ((truncation 2).map G)).map g) : IsAtomic.{w} d := by
  intro K hK h y hh f
  obtain ⟨f₁, hf₁⟩ := TwoCells.exists_homMk_eq
    (e ≫ (mapHomotopyCategory ((truncation 2).map G)).map (HomotopyCategory.homMk f.toTruncated))
  obtain ⟨k, g₁, ℓ₁, hℓ₁, ⟨s⟩⟩ :=
    hx K hK _ _ ((preservesSmallColimits_iff G).1 hG K hK _ _ hh) f₁
  obtain ⟨m, hm⟩ := (he ((ι₀ ≫ h).app _ k)).2 (HomotopyCategory.homMk g₁.toTruncated)
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq m
  let ℓ : Edge ((ι₀ ≫ h).app _ k) y := (MapEdge.component h rfl hh.1 k).ofEq rfl
    (SSet.const_app_vertex _ _)
  have hℓ : (mapHomotopyCategory ((truncation 2).map G)).map
      (HomotopyCategory.homMk ℓ.toTruncated) = HomotopyCategory.homMk ℓ₁.toTruncated := by
    refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
    refine congrArg (fun e : Edge ((ι₀ ≫ h ≫ G).app _ k) (G.app _ y) =>
      HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_ : ℓ.map G = ℓ₁)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans hℓ₁.symm
  refine ⟨k, g, ℓ, rfl, (TwoCells.nonempty_compStruct_iff _ _ _).2 ((he y).1 ?_)⟩
  refine (congrArg (e ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) hm).trans (Eq.trans ?_ hf₁)
  exact (congrArg (_ ≫ ·) hℓ).trans (HomotopyCategory.homMk_comp_homMk s.toTruncated)

/-- A left adjoint of a functor that keeps small colimits keeps atomic objects. -/
theorem of_adjunction (hx : IsAtomic.{w} x) (hG : PreservesSmallColimits.{w} G)
    {L : ((truncation 2).obj C).HomotopyCategory ⥤ ((truncation 2).obj D).HomotopyCategory}
    (a : L ⊣ mapHomotopyCategory ((truncation 2).map G)) {d : D _⦋0⦌}
    (i : L.obj (hoObj x) ≅ hoObj d) : IsAtomic.{w} d := by
  refine hx.of_bijective hG (a.homEquiv _ _ i.hom) fun y => ?_
  exact (congrArg Function.Bijective (funext fun g => a.homEquiv_naturality_right i.hom g)).mp
    ((a.homEquiv (hoObj x) (hoObj y)).bijective.comp i.homFromEquiv.symm.bijective)

/-- Let a functor that keeps small colimits tensor with `y`, in a monoidal structure of the homotopy
category whose unit is atomic.  Then an object with the dual `y` is atomic. -/
theorem of_exactPairing [MonoidalCategory ((truncation 2).obj C).HomotopyCategory]
    (hx : IsAtomic.{w} x) (i : HomotopyCategory.mk (V := (truncation 2).obj C) x ≅ 𝟙_ _)
    {G : C ⟶ C} (hG : PreservesSmallColimits.{w} G) {y d : C _⦋0⦌}
    [ExactPairing (HomotopyCategory.mk (V := (truncation 2).obj C) d) (HomotopyCategory.mk y)]
    (t : tensorRight (HomotopyCategory.mk y) ≅ mapHomotopyCategory ((truncation 2).map G)) :
    IsAtomic.{w} d :=
  hx.of_adjunction hG ((tensorRightAdjunction (HomotopyCategory.mk d) _).ofNatIsoRight t)
    ((i ⊗ᵢ Iso.refl _) ≪≫ λ_ _)

end IsAtomic

end InfinityCat
