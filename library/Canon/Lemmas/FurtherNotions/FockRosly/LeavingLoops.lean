/-
Maps out of the graph algebra of a graph with one vertex whose edges leave first.
-/
import Canon.Lemmas.CoendAlgebra.OfUniversal
import Canon.Lemmas.FurtherTheory.FockRosly.HandleLift

/-!
# Loops that leave before they arrive

The counterpart of `FurtherTheory.FockRosly.exists_algHom_of_handles` for ciliated graphs with one
vertex whose edges leave it before they arrive: a family of linear maps on the entries of the edges
extends to a map of algebras out of the graph algebra when it is natural, sends the entries of the
trivial representation to the scalars, and has the products prescribed by the crossings of the ends
of the edges.

## Main results

* `FurtherNotions.FockRosly.turn_comp_coendBraid`: the braid of such a loop is that of the coend
  algebra after the two legs of each factor have crossed.
* `FurtherNotions.FockRosly.exists_algHom_of_leaving`
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory.FockRosly

noncomputable section

namespace FurtherNotions.FockRosly

section Braids

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The braid of the coend algebra, after the legs of both factors have crossed, is the braid of a
loop that leaves first, followed by the crossing of all four legs and a full twist of the last
two. -/
theorem braiding_comp_coendBraid (X X' Y Y' : C) :
    ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) ≫ coendBraid X' X Y' Y =
      loopCrossing X X' Y Y' ≫ (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫
        ((β_ Y' X').hom ≫ (β_ X' Y').hom) ▷ (X ⊗ Y) := by
  have h : innerCrossing X X' Y Y' ≫ (β_ (X ⊗ Y) (X' ⊗ Y')).hom =
      𝟙 _ ⊗≫ (X ⊗ X') ◁ (β_ Y Y').hom ⊗≫ (β_ X X').hom ▷ (Y' ⊗ Y) ⊗≫
        X' ◁ (β_ X Y').hom ▷ Y ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y X').inv ≫ (β_ Y X').hom) ▷ Y' ⊗≫ (X ⊗ X') ◁ (β_ Y Y').hom ⊗≫
          (β_ X X').hom ▷ (Y' ⊗ Y) ⊗≫ X' ◁ (β_ X Y').hom ▷ Y ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom,
          innerCrossing]
        monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  rw [loopCrossing_eq_comp, Category.assoc, braiding_naturality_right_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id_assoc, reassoc_of% h, coendBraid, braiding_tensor_left_hom, tensorHom_def']
  monoidal

/-- The same with a map of the first leg of each factor. -/
theorem turn_comp_coendBraid {X Y : C} (X' Y' : C) (f : X ⟶ X) (g : Y ⟶ Y) :
    (((β_ X X').hom ≫ X' ◁ f) ⊗ₘ ((β_ Y Y').hom ≫ Y' ◁ g)) ≫ coendBraid X' X Y' Y =
      loopCrossing X X' Y Y' ≫ (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫
        (((β_ Y' X').hom ≫ (β_ X' Y').hom) ⊗ₘ (f ⊗ₘ g)) := by
  have h := coendBraid_naturality (𝟙 X') f (𝟙 Y') g
  simp only [id_tensorHom, whiskerLeft_id] at h
  rw [← tensorHom_comp_tensorHom, Category.assoc, h, ← Category.assoc, braiding_comp_coendBraid,
    MonoidalCategory.tensorHom_def _ (f ⊗ₘ g), Category.assoc, Category.assoc]

end Braids

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A]
  {V H L : Type*} [Finite V] [Finite H] [LinearOrder L] {Γ : CiliatedGraph V H} {S : Set H}
  (m : ∀ (_ : S) (W : HadicWeightRep Λ B α), W.M ⊗[ℂ⟦X⟧] (dual W).M →ₗ[ℂ⟦X⟧] A)

/-- The products of the values at two edges, on the legs of the edges, the source leg first. -/
def legMul (e f : S) (W W' : HadicWeightRep Λ B α) :
    (W.M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W'.M ⊗[ℂ⟦X⟧] (dual W').M) →ₗ[ℂ⟦X⟧] A :=
  LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map (m e W) (m f W')

/-- The values on the entries. -/
def ofLegs (e : S) (W : HadicWeightRep Λ B α) : EntrySpace W →ₗ[ℂ⟦X⟧] A :=
  m e W ∘ₗ (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap

omit [Finite H] in
theorem valueMul_ofLegs (e f : S) {W W' : HadicWeightRep Λ B α}
    (z : (W.M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W'.M ⊗[ℂ⟦X⟧] (dual W').M)) :
    valueMul (ofLegs m) e f W W' (TensorProduct.map (edgePair false W) (edgePair false W') z) =
      legMul m e f W W' z :=
  LinearMap.congr_fun (f := valueMul (ofLegs m) e f W W' ∘ₗ
      TensorProduct.map (edgePair false W) (edgePair false W')) (g := legMul m e f W W')
    (TensorProduct.ext_fourfold' fun _ _ _ _ => rfl) z

variable [BraidedCategory (HadicWeightRep Λ B α)]

set_option maxRecDepth 800 in
/-- **Maps of algebras out of the graph algebra of a graph with one vertex** whose edges leave
before they arrive. -/
theorem exists_algHom_of_leaving (hS : Γ.IsOrientation S) {l : H → L} (hl : Function.Injective l)
    (hΓ : ∀ h h', Γ.Before h h' ↔ l h < l h') (hf : ∀ e : S, l e.1 < l (Γ.flip e.1))
    (h₁ : ∀ (e : S) (W W' : HadicWeightRep Λ B α) (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M)
      (v : W.M), m e W (v ⊗ₜ[ℂ⟦X⟧] LinearMap.dualMap g.hom φ) = m e W' (g.hom v ⊗ₜ[ℂ⟦X⟧] φ))
    (h₂ : ∀ (e : S) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧),
      m e (HadicWeightRep.trivial Λ B α) (r ⊗ₜ[ℂ⟦X⟧] φ) = algebraMap ℂ⟦X⟧ A (φ r))
    (h₃ : ∀ (e : S) (W W' : HadicWeightRep Λ B α), legMul m e e W W' = m e (W ⊗ W') ∘ₗ
      TensorProduct.map LinearMap.id (tensorForm W' W) ∘ₗ
        (loopCrossing W (dual W) W' (dual W')).hom)
    (h₄ : ∀ (e f : S) (W W' : HadicWeightRep Λ B α), e ≠ f → legMul m e f W W' =
      legMul m f e W' W ∘ₗ exchangeMap (l e.1, l (Γ.flip e.1)) (l f.1, l (Γ.flip f.1)) W (dual W)
        W' (dual W')) :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧] A,
      ∀ (e : S) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk Γ S (freeEntry S e W z)) = ofLegs m e W z := by
  have hfirst {h : H} (k : l h < l (Γ.flip h)) : firstSide Γ h = false := if_pos ((hΓ _ _).2 k)
  have hrel : ∀ ⦃x y⦄, GraphRel (Λ := Λ) (B := B) (α := α) Γ S x y →
      freeLift (ofLegs m) x = freeLift (ofLegs m) y := by
    rintro _ _ (⟨e, W, W', f, φ, v, rfl, rfl⟩ | ⟨e, φ, v, rfl, rfl⟩ |
      ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩ | ⟨e, f, hne, W, W', z, z', rfl, rfl⟩)
    · rw [freeLift_freeEntry, freeLift_freeEntry]
      exact h₁ e W W' f φ v
    · rw [freeLift_freeEntry, AlgHom.commutes]
      exact h₂ e φ v
    · let z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' := (φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)
      let u : (W.M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W'.M ⊗[ℂ⟦X⟧] (dual W').M) :=
        (v ⊗ₜ[ℂ⟦X⟧] φ) ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] ψ)
      have r : Γ.reorder e.1 e.1 W W' z = TensorProduct.map (edgePair false W) (edgePair false W')
          (onSecond (crossingOp (W' ⊗ dual W') (dual W)) u) :=
        LinearMap.congr_fun (reorder_leaving ((hΓ _ _).2 (hf e)) W W') u
      have r' : (loopCrossing W (dual W) W' (dual W')).hom
          (onSecond (crossingOp (W' ⊗ dual W') (dual W)) u) =
            (v ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] φ) :=
        loopCrossing_onSecond (X := W) (X' := dual W) (Y := W') (Y' := dual W') v φ w ψ
      rw [freeLift_freeProduct, freeLift_freeEntry]
      exact (congrArg (valueMul (ofLegs m) e e W W') r).trans ((valueMul_ofLegs m e e _).trans
        ((LinearMap.congr_fun (h₃ e W W') _).trans (congrArg (fun x => m e (W ⊗ W')
          (TensorProduct.map LinearMap.id (tensorForm W' W) x)) r')))
    · have key {e f : S} (hne : e ≠ f) {W W' : HadicWeightRep Λ B α} (u : W.M ⊗[ℂ⟦X⟧] (dual W).M)
          (u' : W'.M ⊗[ℂ⟦X⟧] (dual W').M) : valueMul (ofLegs m) e f W W' (Γ.reorder e.1 f.1 W W'
            (edgePair false W u ⊗ₜ[ℂ⟦X⟧] edgePair false W' u')) =
          legMul m e f W W' (levelSorting (l e.1, l (Γ.flip e.1)) (l f.1, l (Γ.flip f.1)) W (dual W)
            W' (dual W') (u ⊗ₜ[ℂ⟦X⟧] u')) :=
        (congrArg (valueMul (ofLegs m) e f W W') (LinearMap.congr_fun
          ((isLevel_of_injective hS hl hΓ hne).reorder (hfirst (hf e)) (hfirst (hf f)) W W')
            (u ⊗ₜ[ℂ⟦X⟧] u'))).trans (valueMul_ofLegs m e f _)
      obtain ⟨u, rfl⟩ := edgePair_surjective false W z
      obtain ⟨u', rfl⟩ := edgePair_surjective false W' z'
      have k : IsApart (l e.1, l (Γ.flip e.1)) (l f.1, l (Γ.flip f.1)) :=
        isApart_of_isLevel (isLevel_of_injective hS hl hΓ hne) false false
      have k' := exchangeMap_levelSorting (p := (l e.1, l (Γ.flip e.1)))
        (q := (l f.1, l (Γ.flip f.1))) (hf e) (hf f) k (X := W) (X' := dual W)
        (Y := W') (Y' := dual W') u u'
      have k₁ := LinearMap.congr_fun (h₄ e f W W' hne)
        (levelSorting (l e.1, l (Γ.flip e.1)) (l f.1, l (Γ.flip f.1)) W (dual W) W' (dual W')
          (u ⊗ₜ[ℂ⟦X⟧] u'))
      rw [LinearMap.comp_apply, k'] at k₁
      rw [freeLift_freeProduct, freeLift_freeProduct]
      exact ((key hne u u').trans k₁).trans (key hne.symm u' u).symm
  exact ⟨RingQuot.liftAlgHom ℂ⟦X⟧ ⟨freeLift (ofLegs m), hrel⟩, fun e W z =>
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ⟦X⟧ _ _ _).trans (freeLift_freeEntry (ofLegs m) e z)⟩

end FurtherNotions.FockRosly
