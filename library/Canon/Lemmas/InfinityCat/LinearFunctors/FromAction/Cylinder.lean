import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.ActionSegal
import Canon.Lemmas.InfinityCat.LinearFunctors.GammaSquares
import Canon.Lemmas.InfinityCat.ModuleCategory.LeftTensoredCylinder

/-!
# Left actions as families over the category `Δᵒᵖ × [1]`

The cylinder over `N(Δᵒᵖ)` is the nerve of the category `Δᵒᵖ × [1]`.  A coCartesian fibration over
the cylinder with the Segal conditions of an infinity-category left tensored over a monoidal one is
a family over `Δᵒᵖ × [1]` with the Segal condition for the functor `γ`.

## Main definitions and results

* `InfinityCat.LeftModuleApproximation.cylinderIso`
* `InfinityCat.exists_isAssociatedFunctor_map_of_isPullback`: functors that are jointly an
  equivalence, along a base change.
* `InfinityCat.LeftModuleApproximation.hasSegalFibres_cylinder`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory.AssociativeCut (simplexIso toSimplexOp toSimplexOp_comp_ofSimplexOp)
open InfinityCat.KanExtension (isEquivalence_pi_lift_equiv)
open Supplements

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat

section

variable {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- Functors that are jointly an equivalence for a base change come from functors of this kind for
the family. -/
theorem exists_isAssociatedFunctor_map_of_isPullback (sq : IsPullback t p' p g)
    (hp : IsCoCartesianFibration p) {I : Type} [Fintype I] {s : S' _⦋0⦌} {c : I → S' _⦋0⦌}
    (f : ∀ i, Edge s (c i)) {F : ∀ i, (fibre p' s : SSet.{u}) ⟶ fibre p' (c i)}
    (hF : ∀ i, IsAssociatedFunctor p' (f i) (F i)) (h : IsEquivalence (Pi.lift F)) :
    ∃ G : ∀ i, (fibre p (g.app _ s) : SSet.{u}) ⟶ fibre p (g.app _ (c i)),
      (∀ i, IsAssociatedFunctor p ((f i).map g) (G i)) ∧ IsEquivalence (Pi.lift G) := by
  have hp' := hp.of_isPullback sq
  have := hp.1
  have := hp'.1
  choose G hG using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp ((f i).map g)
  refine ⟨G, hG, ?_⟩
  have e := h.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
    (hF i).areNaturallyEquivalent hp' rfl ((hG i).of_isPullback sq (f i)))
  rw [show (Pi.lift fun i => (fibreIsoOfIsPullback sq s).hom ≫ G i ≫
      (fibreIsoOfIsPullback sq (c i)).inv) = (fibreIsoOfIsPullback sq s).hom ≫ Pi.lift G ≫
        Pi.lift fun i => Pi.π _ i ≫ (fibreIsoOfIsPullback sq (c i)).inv from
    Pi.hom_ext _ _ fun i => by simp] at e
  exact (isEquivalence_pi_map _ fun _ => isEquivalence_of_isIso _).of_comp_right
    ((isEquivalence_of_isIso _).of_comp_left e)

end

namespace LeftModuleApproximation

open LinearFunctors

/-- The two forms of `N(Δᵒᵖ)`. -/
def deltaIso : NDelta.{u} 1 ≅ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) where
  hom := { app := fun _ => ↾fun x => x ⋙ toSimplexOp ⋙ AsSmall.up }
  inv := asSmallDown ≫ simplexIso.inv
  hom_inv_id := simplexIso.hom_inv_id

/-- The cylinder over `N(Δᵒᵖ)` as the nerve of a category. -/
def cylinderIso : NDelta.{u} 1 ⊗ Δ[1] ≅ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)) :=
  β_ _ _ ≪≫ whiskerLeftIso Δ[1] deltaIso ≪≫ asIso intervalTimesDeltaOp ≪≫ deltaOpArrowUp

/-- The edges of the cylinder as arrows of `Δᵒᵖ × [1]`. -/
theorem cylinderIso_app_edge {a b : SimplexCategory} (f : a ⟶ b) {i j : Fin 2} (h : i ≤ j)
    {e : Edge (NDelta.pt.{u} fun _ : Fin 1 => b) (NDelta.pt fun _ : Fin 1 => a)}
    (he : e.edge = (NDelta.edgeOf f).edge) :
    cylinderIso.{u}.hom.app _ (LeftActions.cylinderEdge e h).edge =
      ComposableArrows.mk₁ (show (ULift.up (op b, i) : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)) ⟶
        ULift.up (op a, j) from (f.op, homOfLE h)) := by
  obtain rfl : e = NDelta.edgeOf f := Edge.ext he
  exact ComposableArrows.ext₁ rfl rfl (Eq.trans (Prod.ext rfl (Subsingleton.elim _ _))
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The vertices of the cylinder. -/
theorem cylinderIso_inv_app (n : ℕ) (i : Fin 2) :
    cylinderIso.{u}.inv.app (op ⦋0⦌) (ComposableArrows.mk₀ (level n i)) =
      (NDelta.pt fun _ : Fin 1 => ⦋n⦌, stdSimplex.obj₀Equiv.symm i) := by
  rw [show ComposableArrows.mk₀ (level n i) = cylinderIso.hom.app (op ⦋0⦌)
    (NDelta.pt fun _ : Fin 1 => ⦋n⦌, stdSimplex.obj₀Equiv.symm i) from ComposableArrows.ext₀ rfl]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app cylinderIso.hom_inv_id _) _

/-- The arrow that forgets the module, as an edge of the cylinder. -/
theorem cylinderIso_toAlgebra (n : ℕ) :
    cylinderIso.{u}.inv.app _ (nerve.edgeMk (toAlgebra n)).edge =
      (LeftActions.cylinderEdge (Edge.id (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) zero_le_one).edge := by
  have h := cylinderIso_app_edge.{u} (𝟙 ⦋n⦌) zero_le_one (e := Edge.id _)
    (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).trans (Category.id_comp _)).symm)
  refine (congrArg (cylinderIso.inv.app _) h.symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app cylinderIso.hom_inv_id _) _

/-- The arrow to the last vertex, as an edge of the cylinder. -/
theorem cylinderIso_toLast (n : ℕ) :
    cylinderIso.{u}.inv.app _ (nerve.edgeMk (toLast n)).edge =
      (LeftActions.cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)).edge := by
  refine (congrArg (cylinderIso.inv.app _) (cylinderIso_app_edge _ (le_refl 0) rfl).symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app cylinderIso.hom_inv_id _) _

variable {E : SSet.{u}} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]}

/-- **The family of an infinity-category left tensored over a monoidal one** satisfies the Segal
condition. -/
theorem hasSegalFibres_cylinder (hP : IsCoCartesianFibration P)
    (hT : IsDeltaMonoidal 1 (lastPart.proj P))
    (hs : ∀ n : ℕ, ∃ G H, IsAssociatedFunctor P
        (LeftActions.cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one) G ∧
      IsAssociatedFunctor P
        (LeftActions.cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)) H ∧
      IsEquivalence (lift G H)) : HasSegalFibres (P ≫ cylinderIso.hom) := by
  have sq : IsPullback (𝟙 E) P (P ≫ cylinderIso.hom) cylinderIso.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have sq' : IsPullback (𝟙 E) (P ≫ cylinderIso.hom) P cylinderIso.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hP' := hP.of_isPullback sq'
  refine hasSegalFibres_of_action hP' (fun n => ?_) fun n => ?_
  · obtain ⟨F, hF, hE⟩ := hT.segal fun _ => ⦋n⦌
    obtain ⟨G, hG, hGE⟩ := exists_isAssociatedFunctor_map_of_isPullback
      ((isPullback_lastPart P).paste_horiz sq) hP' _ hF hE
    let ε : Fin n ≃ DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ := (Equiv.piUnique fun _ => Fin n).symm
    refine KanExtension.exists_isEquivalence_pi_lift_congr
      (φ := fun k => (NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) (ε k)).map _) ?_ (fun k => ?_)
      ⟨fun k => G (ε k), fun k => hG _, isEquivalence_pi_lift_equiv (F := G) ε hGE⟩
    · exact (congrArg (cylinderIso.hom.app _) (LeftActions.arrowEnd_app _ 1)).trans
        (ComposableArrows.ext₀ rfl)
    · exact (congrArg (cylinderIso.hom.app _) (LeftActions.map_arrowEnd_edge _ 1)).trans
        (cylinderIso_app_edge (SimplexCategory.mkOfSucc k) le_rfl rfl)
  · obtain ⟨G, H, hG, hH, hE⟩ := hs n
    obtain ⟨e, e₁, h, -, hG'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq'
      (nerve.edgeMk (toAlgebra n))
      (LeftActions.cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one)
      (cylinderIso_inv_app n 0) (cylinderIso_inv_app n 1)
      (cylinderIso_toAlgebra n) hG
    obtain ⟨e', e₂, h', -, hH'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq'
      (nerve.edgeMk (toLast n)) (LeftActions.cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0))
      (cylinderIso_inv_app n 0) (cylinderIso_inv_app 0 0)
      (cylinderIso_toLast n) hH
    obtain rfl : e = e' := Iso.ext ((cancel_mono (fibre P _).ι).1 (h.trans h'.symm))
    refine ⟨_, _, hG', hH', ?_⟩
    have := hE.2.1
    have := quasicategory_of_iso (e₁.symm ⊗ᵢ e₂.symm)
    rw [show lift (e.hom ≫ G ≫ e₁.inv) (e.hom ≫ H ≫ e₂.inv) =
      e.hom ≫ lift G H ≫ (e₁.symm ⊗ᵢ e₂.symm).hom by simp [comp_lift]]
    exact hE.iso_comp_iso _ _

end LeftModuleApproximation

end InfinityCat
