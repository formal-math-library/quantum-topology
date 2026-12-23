import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.InfinityCat.HoTransposition
import Canon.Lemmas.InfinityCat.Operators.TensorHomotopies

/-!
# Universal pairings given by edges

For an endofunctor exhibited as tensoring with `b`, an edge out of one of its values gives a
pairing.  A counit with bijective transpositions gives universal ones, symmetric monoidal
functors carry them to those of the images of the edges, and a universal one transposes along a
unit to an isomorphism.

## Main results

* `InfinityCat.Operators.TensorHomotopies.isTransposeUniversal_counit`
* `InfinityCat.Operators.TensorHomotopies.mapPairing_edge`
* `InfinityCat.Operators.TensorHomotopies.exists_edge_universal`
* `InfinityCat.HoCat.IsTransposing.isIso_transpose`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace HoCat

variable {A : SSet.QCat.{u}} {F G : A ⟶ A} {u c : A.obj ⊗ Δ[1] ⟶ A.obj}

/-- A morphism with bijective transposition along `F` has an invertible transpose. -/
theorem IsTransposing.isIso_transpose (h : IsTransposing F G u c) {z : A.obj _⦋0⦌}
    {W : ((truncation 2).obj A.obj).HomotopyCategory}
    (γ : (functor F).obj (Truncated.HomotopyCategory.mk z) ⟶ W)
    (hγ : ∀ Z, Function.Bijective fun m : Z ⟶ Truncated.HomotopyCategory.mk z =>
      (functor F).map m ≫ γ) :
    IsIso (component (f := 𝟙 A) (g := F ≫ G) u h.ι₀_unit h.ι₁_unit z ≫ (functor G).map γ) := by
  have := A.property
  let θ : Truncated.HomotopyCategory.mk z ⟶ (functor G).obj W :=
    component (f := 𝟙 A) (g := F ≫ G) u h.ι₀_unit h.ι₁_unit z ≫ (functor G).map γ
  have key : ∀ Z : ((truncation 2).obj A.obj).HomotopyCategory,
      Function.Bijective fun m : Z ⟶ Truncated.HomotopyCategory.mk z => m ≫ θ := by
    intro Z
    obtain ⟨z', rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    refine (congrArg Function.Bijective (funext fun m => ?_)).mp
      ((h.bijective_unit z' W).comp (hγ _))
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    refine ((congrArg (component (f := 𝟙 A) (g := F ≫ G) u h.ι₀_unit h.ι₁_unit z' ≫ ·)
      ((functor G).map_comp _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (functor G).map γ)
      (component_natural (f := 𝟙 A) (g := F ≫ G) u h.ι₀_unit h.ι₁_unit e).symm).trans ?_
    exact Category.assoc _ _ _
  obtain ⟨s, hs⟩ := (key _).2 (𝟙 _)
  exact ⟨s, (key _).1 ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) hs).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))), hs⟩

end HoCat

namespace Operators.TensorHomotopies

variable {C : SymmetricMonoidalInfinityCategory.{u}} {φ : C.underlyingQCat ⟶ C.underlyingQCat}
  {b : (underlying C.proj : SSet.{u}) _⦋0⦌} (th : TensorHomotopies C φ b)

/-- The pairing of an edge out of a value. -/
def edgePairing {r w : (underlying C.proj : SSet.{u}) _⦋0⦌} (γ : Edge (φ.hom.app _ r) w) :
    colourAt C r ⊗ colourAt C b ⟶ colourAt C w :=
  th.pairing (R := Truncated.HomotopyCategory.mk r) (W := Truncated.HomotopyCategory.mk w)
    (Truncated.HomotopyCategory.homMk γ.toTruncated)

/-- The edge of the component of a counit. -/
def counitEdge {g : C.underlyingQCat ⟶ C.underlyingQCat}
    {η ε : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})}
    (h : HoCat.IsTransposing φ g η ε) (w : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    Edge (φ.hom.app _ (g.hom.app _ w)) w :=
  TwoCells.componentEdge (f := g ≫ φ) (g := 𝟙 C.underlyingQCat) ε h.ι₀_counit h.ι₁_counit w

/-- **The counit gives universal pairings.** -/
theorem isTransposeUniversal_counit {g : C.underlyingQCat ⟶ C.underlyingQCat}
    {η ε : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})}
    (h : HoCat.IsTransposing φ g η ε) (w : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    IsTransposeUniversal (th.edgePairing (counitEdge h w)) :=
  (th.isTransposeUniversal_pairing_iff _).2 fun Z => h.bijective_counit w Z

/-- Transposition along the edge of a universal pairing is bijective. -/
theorem bijective_of_isTransposeUniversal {r w : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {γ : Edge (φ.hom.app _ r) w} (h : IsTransposeUniversal (th.edgePairing γ))
    (Z : UnderlyingHo C) :
    Function.Bijective fun m : Z ⟶ Truncated.HomotopyCategory.mk r =>
      (HoCat.functor φ).map m ≫ (Truncated.HomotopyCategory.homMk γ.toTruncated :
        (HoCat.functor φ).obj (Truncated.HomotopyCategory.mk r) ⟶ _) :=
  (th.isTransposeUniversal_pairing_iff _).1 h Z

/-- Classes of edges with one simplex. -/
theorem eqToHom_comp_homMk {Z : SSet.{u}} {a a' c : Z _⦋0⦌} (ha : a = a') (e : Edge a c)
    (e' : Edge a' c) (h : e.edge = e'.edge) :
    eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj Z)) ha) ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated := by
  subst ha
  rw [Edge.ext h, eqToHom_refl, Category.id_comp]

section Functor

variable {D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymmetricMonoidalFunctor C D F) {φ' : D.underlyingQCat ⟶ D.underlyingQCat}
  (th' : TensorHomotopies D φ' ((underlyingFunctor hF).hom.app _ b))
  (h₀ : (underlyingFunctor hF).hom ▷ Δ[1] ≫ th'.first = th.first ≫ F)
  (h₁ : (underlyingFunctor hF).hom ▷ Δ[1] ≫ th'.second = th.second ≫ F)
  (h₂ : (underlyingFunctor hF).hom ▷ Δ[1] ≫ th'.product = th.product ≫ F)

include h₀ h₁ h₂ in
/-- Symmetric monoidal functors carry pairings of edges to those of their images. -/
theorem mapPairing_edge {r w : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (γ : Edge (φ.hom.app _ r) w)
    (γ' : Edge (φ'.hom.app _ ((underlyingFunctor hF).hom.app _ r))
      ((underlyingFunctor hF).hom.app _ w))
    (hγ : γ'.edge = (underlyingFunctor hF).hom.app _ γ.edge) :
    mapPairing (colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hF)) (th.edgePairing γ) =
      th'.edgePairing γ' := by
  have hs : φ'.hom.app _ ((underlyingFunctor hF).hom.app _ r) =
      (underlyingFunctor hF).hom.app _ (φ.hom.app _ r) :=
    γ'.src_eq.symm.trans ((congrArg _ hγ).trans (γ.map (underlyingFunctor hF).hom).src_eq)
  refine (th.mapPairing_pairing hF th' h₀ h₁ h₂
    (R := Truncated.HomotopyCategory.mk r) (W := Truncated.HomotopyCategory.mk w)
    (Truncated.HomotopyCategory.homMk γ.toTruncated)
    (congrArg (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (underlying D.proj : SSet.{u}))) hs)).trans ?_
  exact congrArg th'.pairing (eqToHom_comp_homMk hs γ' (γ.map (underlyingFunctor hF).hom) hγ)

end Functor

/-- A dual of `b` gives a pairing of an edge into every object that is universal and stays
universal under symmetric monoidal functors. -/
theorem exists_edge_universal (hb : ∃ d, Nonempty (ExactPairing (colourAt C b) d))
    (w : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    ∃ (r : (underlying C.proj : SSet.{u}) _⦋0⦌) (γ : Edge (φ.hom.app _ r) w),
      ∀ {D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
        (hF : IsSymmetricMonoidalFunctor C D F),
        IsTransposeUniversal (mapPairing (colourFunctor (isOperatorCategory_homotopyIndex C)
          (isOperatorCategory_homotopyIndex D) (ofSymMon hF)) (th.edgePairing γ)) := by
  obtain ⟨d, ⟨p⟩⟩ := hb
  let : ExactPairing (colourAt C b) d := p
  let U := underlyingToColours C
  let i := U.objObjPreimageIso (colourAt C w ⊗ d)
  obtain ⟨r, hr⟩ := Truncated.HomotopyCategory.mk_surjective (U.objPreimage (colourAt C w ⊗ d))
  let j : colourAt C r ≅ colourAt C w ⊗ d := eqToIso (congrArg U.obj hr) ≪≫ i
  let u₀ := pairingAt (ε_ (colourAt C b) d) (colourAt C w)
  obtain ⟨e, he⟩ := th.exists_pairing_eq (R := Truncated.HomotopyCategory.mk r)
    (W := Truncated.HomotopyCategory.mk w) (j.hom ▷ colourAt C b ≫ u₀)
  obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq (E := (underlying C.proj : SSet.{u}))
    (x := φ.hom.app _ r) (y := w) e
  refine ⟨r, γ, fun {D F} hF => ?_⟩
  let G := colourFunctor (isOperatorCategory_homotopyIndex C)
    (isOperatorCategory_homotopyIndex D) (ofSymMon hF)
  let := Functor.Monoidal.mapExactPairing G (colourAt C b) d
  have hu : IsTransposeUniversal (mapPairing G u₀) := by
    refine (isTransposeUniversal_pairingAt (G.obj (colourAt C b)) (G.obj d)
      (G.obj (colourAt C w))).of_iso (Functor.OplaxMonoidal.δ G (colourAt C w) d) (𝟙 _) ?_
    rw [Category.comp_id]
    exact mapPairing_pairingAt G _ _
  refine hu.of_iso (G.map j.hom) (𝟙 _) ?_
  rw [show th.edgePairing γ = j.hom ▷ colourAt C b ≫ u₀ from he, Category.comp_id, mapPairing,
    Functor.map_comp, mapPairing, Functor.LaxMonoidal.μ_natural_left_assoc]

end Operators.TensorHomotopies

end InfinityCat
