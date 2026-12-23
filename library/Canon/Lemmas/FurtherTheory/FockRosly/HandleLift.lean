/-
Maps out of the algebra of the relations of a graph with one vertex.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleExchange

/-!
# Maps of algebras out of the graph algebra of a graph with one vertex

For a ciliated graph with one vertex the algebra of the relations of the graph algebra is generated
by the matrix entries of its edges. A family of linear maps on these entries extends to a map of
algebras when it is natural, sends the entries of the trivial representation to the scalars, and has
the products prescribed by the crossings of the ends of the edges.

## Main definitions

* `FurtherTheory.FockRosly.mergeMap W W'`: the product of the entries of one edge, by the braid of
  the coend algebra for the inverse braiding.
* `FurtherTheory.FockRosly.valueMul m e f W W'`: the products of the values at two edges.

## Main results

* `FurtherTheory.FockRosly.exists_algHom_of_handles`
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A]

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem map_edgePair_true {W W' : HadicWeightRep Λ B α}
    (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    TensorProduct.map (edgePair true W) (edgePair true W') z = z :=
  LinearMap.congr_fun (f := TensorProduct.map LinearMap.id LinearMap.id) (g := LinearMap.id)
    TensorProduct.map_id z

/-- The braid of the product of the coend algebra for the inverse braiding, followed by the product
of forms, as a map from the entries in `W` and `W'` to those in the tensor product. -/
def mergeMap (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] EntrySpace (W ⊗ W') :=
  TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
    (inverseCoendBraid (dual W) W (dual W') W').hom

theorem mergeMap_front {W W' : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    mergeMap W W' (front W'.M (crossingOp (dual W') (dual W ⊗ W))
      ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
        TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w) :=
  congrArg (TensorProduct.map (tensorForm W' W) LinearMap.id)
    (inverseCoendBraid_front (X := dual W) (X' := W) (Y := dual W') (Y' := W') φ v ψ w)

variable {V H L : Type*} [Finite V] [Finite H] [LinearOrder L] {Γ : CiliatedGraph V H} {S : Set H}
  (m : ∀ (_ : S) (W : HadicWeightRep Λ B α), EntrySpace W →ₗ[ℂ⟦X⟧] A)

/-- The map of algebras on the tensor algebra on the entries with given values on the entries. -/
def freeLift : TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := Λ) (B := B) (α := α) S) →ₐ[ℂ⟦X⟧] A :=
  letI := Classical.decEq (S × HadicWeightRep Λ B α)
  TensorAlgebra.lift ℂ⟦X⟧ (DirectSum.toModule ℂ⟦X⟧ _ A fun p => m p.1 p.2)

omit [BraidedCategory (HadicWeightRep Λ B α)] [Finite H] in
theorem freeLift_freeEntry (e : S) {W : HadicWeightRep Λ B α} (z : EntrySpace W) :
    freeLift m (freeEntry S e W z) = m e W z := by
  classical
  rw [freeLift, freeEntry, LinearMap.comp_apply, TensorAlgebra.lift_ι_apply, DirectSum.toModule_lof]

/-- The products of the values at two edges. -/
def valueMul (e f : S) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] A :=
  LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map (m e W) (m f W')

omit [BraidedCategory (HadicWeightRep Λ B α)] [Finite H] in
theorem freeLift_freeProduct (e f : S) {W W' : HadicWeightRep Λ B α}
    (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    freeLift m (freeProduct S e f W W' z) = valueMul m e f W W' z :=
  LinearMap.congr_fun (f := (freeLift m).toLinearMap ∘ₗ freeProduct S e f W W')
    (g := valueMul m e f W W') (TensorProduct.ext' fun z z' =>
      (map_mul (freeLift m) _ _).trans (congrArg₂ (· * ·) (freeLift_freeEntry m e z)
        (freeLift_freeEntry m f z'))) z

theorem exchangeMap_levelSorting {p q : L × L} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h : IsApart p q) {X X' Y Y' : HadicWeightRep Λ B α} (x : X.M ⊗[ℂ⟦X⟧] X'.M)
    (y : Y.M ⊗[ℂ⟦X⟧] Y'.M) :
    exchangeMap p q X X' Y Y' (levelSorting p q X X' Y Y' (x ⊗ₜ[ℂ⟦X⟧] y)) =
      levelSorting q p Y Y' X X' (y ⊗ₜ[ℂ⟦X⟧] x) := by
  have k := LinearMap.congr_fun (exchangeMap_comp_levelSorting (X := X) (X' := X') (Y := Y)
    (Y' := Y') hp hq h) (x ⊗ₜ[ℂ⟦X⟧] y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at k
  exact k

section Arriving

variable (hS : Γ.IsOrientation S) {l : H → L} (hl : Function.Injective l)
  (hΓ : ∀ h h', Γ.Before h h' ↔ l h < l h')
include hS hl hΓ

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem isLevel_of_injective {e f : S} (hne : e ≠ f) :
    IsLevel Γ e.1 f.1 (fun x => l (Γ.edgeEnd e.1 x)) fun y => l (Γ.edgeEnd f.1 y) :=
  fun _ _ => (lt_or_gt_of_ne fun k => hne (edgeEnd_injective Γ hS (hl k)).1).imp
    (fun k => ⟨(hΓ _ _).2 k, k⟩) fun k => ⟨(hΓ _ _).2 k, k⟩

set_option maxRecDepth 800 in
/-- The crossings of two edges that arrive first. -/
theorem reorder_arriving_ne {e f : S} (hne : e ≠ f) (he : l (Γ.flip e.1) < l e.1)
    (hf : l (Γ.flip f.1) < l f.1) {W W' : HadicWeightRep Λ B α}
    (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') : Γ.reorder e.1 f.1 W W' z =
      levelSorting (l (Γ.flip e.1), l e.1) (l (Γ.flip f.1), l f.1) (dual W) W (dual W') W' z :=
  have a {h : H} (k : l (Γ.flip h) < l h) : firstSide Γ h = true :=
    if_neg (before_asymm Γ ((hΓ _ _).2 k))
  (congrArg (Γ.reorder e.1 f.1 W W') (map_edgePair_true z).symm).trans
    ((LinearMap.congr_fun ((isLevel_of_injective hS hl hΓ hne).reorder (a he) (a hf) W W') z).trans
      (map_edgePair_true (levelSorting (l (Γ.flip e.1), l e.1) (l (Γ.flip f.1), l f.1) (dual W) W
        (dual W') W' z)))

end Arriving

set_option maxRecDepth 800 in
/-- **Maps of algebras out of the graph algebra of a graph with one vertex**: they are the families
of linear maps on the entries of the edges that are natural, have the value `φ v` at an entry in the
trivial representation, and multiply by the braid of the coend algebra for one edge and by the
crossings of pairs of strands for two edges. -/
theorem exists_algHom_of_handles (hS : Γ.IsOrientation S) {l : H → L} (hl : Function.Injective l)
    (hΓ : ∀ h h', Γ.Before h h' ↔ l h < l h') (hf : ∀ e : S, l (Γ.flip e.1) < l e.1)
    (h₁ : ∀ (e : S) (W W' : HadicWeightRep Λ B α) (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M)
      (v : W.M), m e W (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) = m e W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v))
    (h₂ : ∀ (e : S) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧),
      m e (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] r) = algebraMap ℂ⟦X⟧ A (φ r))
    (h₃ : ∀ (e : S) (W W' : HadicWeightRep Λ B α), valueMul m e e W W' =
      m e (W ⊗ W') ∘ₗ mergeMap W W')
    (h₄ : ∀ (e f : S) (W W' : HadicWeightRep Λ B α), e ≠ f → valueMul m e f W W' =
      valueMul m f e W' W ∘ₗ exchangeMap (l (Γ.flip e.1), l e.1) (l (Γ.flip f.1), l f.1) (dual W) W
        (dual W') W') :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧] A,
      ∀ (e : S) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk Γ S (freeEntry S e W z)) = m e W z := by
  have hrel : ∀ ⦃x y⦄, GraphRel (Λ := Λ) (B := B) (α := α) Γ S x y →
      freeLift m x = freeLift m y := by
    rintro _ _ (⟨e, W, W', f, φ, v, rfl, rfl⟩ | ⟨e, φ, v, rfl, rfl⟩ |
      ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩ | ⟨e, f, hne, W, W', z, z', rfl, rfl⟩)
    · rw [freeLift_freeEntry, freeLift_freeEntry, h₁]
    · rw [freeLift_freeEntry, AlgHom.commutes]
      exact h₂ e φ v
    · let z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' := (φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)
      have r : Γ.reorder e.1 e.1 W W' z = front W'.M (crossingOp (dual W') (dual W ⊗ W)) z :=
        (congrArg (Γ.reorder e.1 e.1 W W') (map_edgePair_true z).symm).trans
          ((LinearMap.congr_fun (reorder_arriving ((hΓ _ _).2 (hf e)) W W') z).trans
            (map_edgePair_true _))
      rw [freeLift_freeProduct, freeLift_freeEntry, h₃]
      exact congrArg (m e (W ⊗ W')) ((congrArg (mergeMap W W') r).trans
        (mergeMap_front (W := W) (W' := W') φ v ψ w))
    · rw [freeLift_freeProduct, freeLift_freeProduct, h₄ e f W W' hne,
        reorder_arriving_ne hS hl hΓ hne (hf e) (hf f),
        reorder_arriving_ne hS hl hΓ hne.symm (hf f) (hf e), LinearMap.comp_apply]
      have k : IsApart (l (Γ.flip e.1), l e.1) (l (Γ.flip f.1), l f.1) :=
        isApart_of_isLevel (isLevel_of_injective hS hl hΓ hne) true true
      have k' := exchangeMap_levelSorting (p := (l (Γ.flip e.1), l e.1))
        (q := (l (Γ.flip f.1), l f.1)) (hf e) (hf f) k (X := dual W) (X' := W)
        (Y := dual W') (Y' := W') z z'
      exact congrArg (valueMul m f e W' W) k'
  exact ⟨RingQuot.liftAlgHom ℂ⟦X⟧ ⟨freeLift m, hrel⟩, fun e W z =>
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ⟦X⟧ _ _ _).trans (freeLift_freeEntry m e z)⟩

end FurtherTheory.FockRosly
