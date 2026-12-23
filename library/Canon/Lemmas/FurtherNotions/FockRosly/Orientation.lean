/-
The graph algebra does not depend on the orientation of the edges.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleLift
import Canon.Lemmas.FockRosly.GraphEntries
import Canon.Lemmas.FurtherNotions.FockRosly.Reversal

/-!
# The graph algebra and the orientation

The entries of a reversed edge satisfy the relations of the graph algebra. So the graph algebras of
a ciliated graph for two orientations are isomorphic, and the quantum group of the gauge group acts
on them in the same way.

## Main definitions

* `FurtherNotions.turnEntry hf b W`: the entries of an edge as those of the edge with source at its end
  `b`.
* `FurtherNotions.IsTurn hf Φ`: the map `Φ` between the algebras for two orientations does this to the
  entries of every edge.

## Main results

* `FurtherNotions.exists_graphAlgebra_algEquiv`: the graph algebra does not depend on the orientation.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct Combinatorics
  Combinatorics.CiliatedGraph QuantumGroup QuantumGroup.HadicWeightRep FurtherTheory
  FurtherTheory.FockRosly FockRoslyModel

open DefectTQFT.FockRosly (slot11 slot11_id crossInv crossingOp_crossInv dualTensorHom
  dualTrivialHom before_asymm edgeEnd_injective)

noncomputable section

namespace FurtherNotions

/-- A linear map that respects the operators of the generators for each factor does so for those of
the power. -/
theorem map_powerOp {V 𝔥 ι A A' : Type*} [Finite V] [AddCommMonoid A] [Module ℂ⟦X⟧ A]
    [AddCommMonoid A'] [Module ℂ⟦X⟧ A'] {op : V → 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A}
    {op' : V → 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A'} {F : A →ₗ[ℂ⟦X⟧] A'}
    (h : ∀ v g a, F (op v g a) = op' v g (F a)) (g : (V → 𝔥) ⊕ V × ι ⊕ V × ι) (a : A) :
    F (powerOp op g a) = powerOp op' g (F a) := by
  have := Fintype.ofFinite V
  obtain x | p | p := g
  · rw [powerOp, powerOp, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun v _ => h v _ a
  · exact h _ _ a
  · exact h _ _ a

variable {V H : Type*} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S S' : Set H}
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {W W' : HadicWeightRep Λ B α}

/-- If the sources of two entries of one edge cross in place of the targets, the product is that of
the two entries in the other order. -/
theorem gaMul_sources (e : S) {C : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W')}
    (hC : Γ.reorder e.1 e.1 W W' = C * legCrossing W W' true true) :
    gaMul Γ S e e W W' ∘ₗ (C * legCrossing W W' false false) =
      gaEntry Γ S e (W' ⊗ W) ∘ₗ pairEntries W' W ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ (EntrySpace W) (EntrySpace W')).toLinearMap := by
  have h₁ : legCrossing W W' true true * slot11 (crossInv (dual W') (dual W)) = 1 := by
    have h : crossingOp (dual W') (dual W) ∘ₗ crossInv (dual W') (dual W) = LinearMap.id :=
      LinearMap.ext (crossingOp_crossInv _ _)
    refine Eq.trans ?_ slot11_id
    rw [← h]
    refine LinearMap.ext fun z => ?_
    simp only [slot11, legCrossing, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.rTensor_comp]
    rfl
  have h₂ : C * legCrossing W W' false false = Γ.reorder e.1 e.1 W W' *
      (slot11 (crossInv (dual W') (dual W)) * legCrossing W W' false false) := by
    rw [hC, mul_assoc, ← mul_assoc _ (slot11 _), h₁, one_mul]
  have h₀ : gaMul Γ S e e W W' ∘ₗ Γ.reorder e.1 e.1 W W' =
      gaEntry Γ S e (W ⊗ W') ∘ₗ pairEntries W W' :=
    TensorProduct.ext_fourfold' (gaMul_self Γ S e W W')
  rw [h₂, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h₀]
  refine TensorProduct.ext_fourfold' fun ξ a η b => ?_
  have h₃ : pairEntries W W' (slot11 (crossInv (dual W') (dual W)) (legCrossing W W' false false
      ((ξ ⊗ₜ[ℂ⟦X⟧] a) ⊗ₜ[ℂ⟦X⟧] (η ⊗ₜ[ℂ⟦X⟧] b)))) =
        TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (crossInv (dual W') (dual W) (ξ ⊗ₜ[ℂ⟦X⟧] η))
          ⊗ₜ[ℂ⟦X⟧] crossingOp W' W (a ⊗ₜ[ℂ⟦X⟧] b) := by
    let s := TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M (dual W').M W'.M
    let d : (dual W).M ⊗[ℂ⟦X⟧] (dual W').M →ₗ[ℂ⟦X⟧] (dual (W ⊗ W')).M :=
      TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
    exact (congrArg (d.rTensor _) (s.apply_symm_apply _)).trans
      (congrArg (fun t => d.rTensor _ ((crossInv (dual W') (dual W)).rTensor _ t))
        (s.apply_symm_apply _))
  refine (congrArg (gaEntry Γ S e (W ⊗ W')) (h₃.trans (congrArg (· ⊗ₜ[ℂ⟦X⟧] _)
    (dualMap_braiding_tensorForm W W' (ξ ⊗ₜ[ℂ⟦X⟧] η)).symm))).trans
      ((gaEntry_natural Γ S e (β_ W' W).inv _ _).trans ?_)
  exact congrArg (fun v => gaEntry Γ S e (W' ⊗ W) (tensorForm W W' (ξ ⊗ₜ[ℂ⟦X⟧] η) ⊗ₜ[ℂ⟦X⟧] v))
    (LinearMap.congr_fun (congrArg Hom.hom (β_ W' W).hom_inv_id) (b ⊗ₜ[ℂ⟦X⟧] a))

variable {f : Module.Dual ℂ (Module.Dual ℂ 𝔥)} (hf : ∀ i, f (α i) = B (α i) (α i))

/-- The entries of a reversed edge are natural in the representation. -/
theorem gaEntry_reverse_natural (e : S) (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    gaEntry Γ S e (dual W) (reverseEntry hf W (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v)) =
      gaEntry Γ S e (dual W') (reverseEntry hf W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v)) :=
  (gaEntry_natural Γ S e (dualHom g) ((pivot hf W).hom v) φ).symm.trans
    (congrArg (fun u => gaEntry Γ S e (dual W') (u ⊗ₜ[ℂ⟦X⟧] φ))
      (LinearMap.ext fun (ψ : Module.Dual ℂ⟦X⟧ W'.M) => congrArg ψ (hom_weightTwist f g v)))

/-- The entries of a reversed edge in the trivial representation are the values of the forms. -/
theorem gaEntry_reverse_trivial (e : S) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧) :
    gaEntry Γ S e (dual (trivial Λ B α)) (reverseEntry hf (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] r)) =
      algebraMap ℂ⟦X⟧ _ (φ r) := by
  have hφ : φ = LinearMap.lsmul ℂ⟦X⟧ ℂ⟦X⟧ (φ 1) := LinearMap.ext_ring (by simp)
  have h : φ 1 * r = φ r := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine Eq.trans ?_ ((gaEntry_natural Γ S e dualTrivialHom ((pivot hf (trivial Λ B α)).hom r)
    (φ 1)).symm.trans ((gaEntry_trivial Γ S e _ _).trans (congrArg (algebraMap ℂ⟦X⟧ _)
      ((congrArg (fun s : ℂ⟦X⟧ => φ 1 * s) (weightTwist_trivial f r)).trans h))))
  exact congrArg (fun u => gaEntry Γ S e (dual (trivial Λ B α))
    ((pivot hf (trivial Λ B α)).hom r ⊗ₜ[ℂ⟦X⟧] u)) hφ

/-- An edge that is reversed twice has the same entries. -/
theorem gaEntry_reverse_reverse (e : S) (z : EntrySpace W) :
    gaEntry Γ S e (dual (dual W)) (reverseEntry hf (dual W) (reverseEntry hf W z)) =
      gaEntry Γ S e W z := by
  refine LinearMap.congr_fun (f := gaEntry Γ S e (dual (dual W)) ∘ₗ reverseEntry hf (dual W) ∘ₗ
    reverseEntry hf W) (TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) v => ?_) z
  refine (gaEntry_natural Γ S e (pivot hf W) ((pivot hf (dual W)).hom φ) v).symm.trans ?_
  exact congrArg (fun u => gaEntry Γ S e W (u ⊗ₜ[ℂ⟦X⟧] v))
    (LinearMap.ext fun v => contractLeft_weightTwist f φ v)

/-- The product of two entries of a reversed edge. -/
theorem gaMul_reverse_self {e : H} {e' : S} (he : e'.1 = Γ.flip e) :
    gaMul Γ S e' e' (dual W) (dual W') ∘ₗ
        TensorProduct.map (reverseEntry hf W) (reverseEntry hf W') ∘ₗ Γ.reorder e e W W' =
      gaEntry Γ S e' (dual (W ⊗ W')) ∘ₗ reverseEntry hf (W ⊗ W') ∘ₗ pairEntries W W' := by
  obtain ⟨C, h₁, h₂⟩ := exists_reorder_reverse_self hf W W' Γ e
  rw [← he] at h₁
  rw [← h₂, ← LinearMap.comp_assoc, gaMul_sources e' h₁]
  refine TensorProduct.ext_fourfold' fun (φ : Module.Dual ℂ⟦X⟧ W.M) v
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) w => ?_
  refine Eq.trans ?_ (gaEntry_natural Γ S e' (dualTensorHom W W')
    ((pivot hf (W ⊗ W')).hom (v ⊗ₜ[ℂ⟦X⟧] w)) (ψ ⊗ₜ[ℂ⟦X⟧] φ))
  refine congrArg (fun u => gaEntry Γ S e' (dual W' ⊗ dual W) (u ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] φ))) ?_
  refine TensorProduct.ext' fun (ψ' : Module.Dual ℂ⟦X⟧ W'.M) (φ' : Module.Dual ℂ⟦X⟧ W.M) => ?_
  refine (mul_comm (ψ' (weightTwist f W' w)) (φ' (weightTwist f W v))).trans ?_
  exact congrArg (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ' ⊗ₜ[ℂ⟦X⟧] ψ'))
    (weightTwist_tmul f v w).symm

/-- The representation whose entries are those of an edge in `W`, after the edge is reversed for
`true`. -/
def turnRep : Bool → HadicWeightRep Λ B α → HadicWeightRep Λ B α
  | false, W => W
  | true, W => dual W

/-- The entries of an edge as entries of the edge with source at its end `b`. -/
def turnEntry : ∀ (b : Bool) (W : HadicWeightRep Λ B α),
    EntrySpace W →ₗ[ℂ⟦X⟧] EntrySpace (turnRep b W)
  | false, _ => LinearMap.id
  | true, W => reverseEntry hf W

/-- The sorting braid of two edges, each reversed or not. -/
theorem reorder_turn {c d : H} (hne : ∀ a b, Γ.edgeEnd d b ≠ Γ.edgeEnd c a) (a b : Bool)
    (W W' : HadicWeightRep Λ B α) :
    Γ.reorder (Γ.edgeEnd c a) (Γ.edgeEnd d b) (turnRep a W) (turnRep b W') ∘ₗ
        TensorProduct.map (turnEntry hf a W) (turnEntry hf b W') =
      TensorProduct.map (turnEntry hf a W) (turnEntry hf b W') ∘ₗ Γ.reorder c d W W' := by
  have h₁ : Γ.reorder c (Γ.edgeEnd d b) W (turnRep b W') ∘ₗ
        TensorProduct.map LinearMap.id (turnEntry hf b W') =
      TensorProduct.map LinearMap.id (turnEntry hf b W') ∘ₗ Γ.reorder c d W W' := by
    cases b
    · exact (congrArg (Γ.reorder c d W W' ∘ₗ ·) TensorProduct.map_id).trans
        (congrArg (· ∘ₗ Γ.reorder c d W W') TensorProduct.map_id).symm
    · exact reorder_reverse_right hf W W' Γ hne
  have h₂ (d : H) (W' : HadicWeightRep Λ B α) : Γ.reorder (Γ.edgeEnd c a) d (turnRep a W) W' ∘ₗ
        TensorProduct.map (turnEntry hf a W) LinearMap.id =
      TensorProduct.map (turnEntry hf a W) LinearMap.id ∘ₗ Γ.reorder c d W W' := by
    cases a
    · exact (congrArg (Γ.reorder c d W W' ∘ₗ ·) TensorProduct.map_id).trans
        (congrArg (· ∘ₗ Γ.reorder c d W W') TensorProduct.map_id).symm
    · exact reorder_reverse_left hf W W' Γ c d
  have e : TensorProduct.map (turnEntry hf a W) (turnEntry hf b W') =
      TensorProduct.map (turnEntry hf a W) LinearMap.id ∘ₗ
        TensorProduct.map LinearMap.id (turnEntry hf b W') := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [e, ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc, h₁, LinearMap.comp_assoc]

/-- The map `Φ` sends the entries of each edge to those of the same edge with its source in `S'`. -/
def IsTurn (Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧]
    RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S') : Prop :=
  ∀ (e : S) (b : Bool) (e' : S'), e'.1 = Γ.edgeEnd e.1 b → ∀ (W : HadicWeightRep Λ B α)
    (z : EntrySpace W), Φ (gaEntry Γ S e W z) = gaEntry Γ S' e' (turnRep b W) (turnEntry hf b W z)

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- Every edge has its source for an orientation at one of its ends. -/
theorem exists_source (hS' : Γ.IsOrientation S') (e : H) :
    ∃ (b : Bool) (e' : S'), e'.1 = Γ.edgeEnd e b := by
  by_cases he : e ∈ S'
  · exact ⟨false, ⟨e, he⟩, rfl⟩
  · exact ⟨true, ⟨Γ.flip e, not_not.1 (mt (hS' e).2 he)⟩, rfl⟩

/-- There is a map between the algebras for two orientations that turns the edges. -/
theorem exists_isTurn (hS : Γ.IsOrientation S) (hS' : Γ.IsOrientation S') :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S', IsTurn hf Φ := by
  choose b t ht using fun e : S => exists_source hS' e.1
  let m (e : S) (W : HadicWeightRep Λ B α) := gaEntry Γ S' (t e) (turnRep (b e) W) ∘ₗ
    turnEntry hf (b e) W
  have hm (e e' : S) (W W' : HadicWeightRep Λ B α) : valueMul m e e' W W' =
      gaMul Γ S' (t e) (t e') (turnRep (b e) W) (turnRep (b e') W') ∘ₗ
        TensorProduct.map (turnEntry hf (b e) W) (turnEntry hf (b e') W') :=
    TensorProduct.ext' fun z z' => (gaMul_tmul Γ S' (t e) (t e') _ _ _ _).symm
  have hrel : ∀ ⦃x y⦄, GraphRel (Λ := Λ) (B := B) (α := α) Γ S x y →
      freeLift m x = freeLift m y := by
    rintro _ _ (⟨e, W, W', g, φ, v, rfl, rfl⟩ | ⟨e, φ, v, rfl, rfl⟩ |
      ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩ | ⟨e, e', hne, W, W', z, z', rfl, rfl⟩)
    · rw [freeLift_freeEntry, freeLift_freeEntry]
      simp only [m]
      generalize b e = a
      cases a
      · exact gaEntry_natural Γ S' (t e) g φ v
      · exact gaEntry_reverse_natural hf (t e) g φ v
    · rw [freeLift_freeEntry, AlgHom.commutes]
      simp only [m]
      generalize b e = a
      cases a
      · exact gaEntry_trivial Γ S' (t e) φ v
      · exact gaEntry_reverse_trivial hf (t e) φ v
    · rw [freeLift_freeProduct, freeLift_freeEntry, hm]
      simp only [m]
      have ht := ht e
      generalize b e = a at ht
      cases a
      · have h := gaMul_self Γ S' (t e) W W' φ v ψ w
        rw [ht] at h
        exact (congrArg (gaMul Γ S' (t e) (t e) W W')
          (LinearMap.congr_fun TensorProduct.map_id _)).trans h
      · exact LinearMap.congr_fun (gaMul_reverse_self hf ht)
          ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
    · have ha (c d : S) (hcd : c ≠ d) (x y : Bool) : Γ.edgeEnd d.1 y ≠ Γ.edgeEnd c.1 x :=
        fun h => hcd (edgeEnd_injective Γ hS h).1.symm
      have h₁ := LinearMap.congr_fun (reorder_turn hf (ha e e' hne) (b e) (b e') W W')
        (z ⊗ₜ[ℂ⟦X⟧] z')
      have h₂ := LinearMap.congr_fun (reorder_turn hf (ha e' e hne.symm) (b e') (b e) W' W)
        (z' ⊗ₜ[ℂ⟦X⟧] z)
      have h₃ : t e ≠ t e' := fun h => ha e e' hne (b e) (b e') (by rw [← ht, ← ht, h])
      rw [← ht, ← ht] at h₁ h₂
      rw [freeLift_freeProduct, freeLift_freeProduct, hm, hm]
      exact (congrArg _ h₁).symm.trans ((gaMul_exchange Γ S' h₃ _ _ _ _).trans (congrArg _ h₂))
  refine ⟨RingQuot.liftAlgHom ℂ⟦X⟧ ⟨freeLift m, hrel⟩, fun e a e' he W z => ?_⟩
  refine (RingQuot.liftAlgHom_mkAlgHom_apply ℂ⟦X⟧ _ _ _).trans
    ((freeLift_freeEntry m e z).trans ?_)
  obtain rfl : b e = a := by
    by_contra h
    have h' : Γ.edgeEnd (t e).1 true = Γ.edgeEnd e'.1 false := by
      rw [ht, Bool.eq_not_of_ne h, he]
      cases a
      exacts [Γ.flip_flip e, rfl]
    exact Bool.noConfusion (edgeEnd_injective Γ hS' h').2
  obtain rfl : e' = t e := Subtype.ext (he.trans (ht e).symm)
  rfl

/-- An edge that is turned twice has the same entries. -/
theorem gaEntry_turn_turn (e : S) (b : Bool) (z : EntrySpace W) :
    gaEntry Γ S e (turnRep b (turnRep b W)) (turnEntry hf b (turnRep b W) (turnEntry hf b W z)) =
      gaEntry Γ S e W z := by
  cases b
  exacts [rfl, gaEntry_reverse_reverse hf e z]

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The ends of a reversed edge at a vertex. -/
theorem endsAt_flip (u : V) (e : H) : endsAt Γ u (Γ.flip e) = (endsAt Γ u e).map not := by
  classical
  unfold endsAt endOrder
  simp only [edgeEnd_flip, Bool.not_true, Bool.not_false]
  by_cases h₁ : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true)
  · rw [if_neg (before_asymm Γ h₁), if_pos h₁]
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all
  by_cases h₂ : Γ.Before (Γ.edgeEnd e true) (Γ.edgeEnd e false)
  · rw [if_neg h₁, if_pos h₂]
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all
  · have h := vert_ne_of_not_before (a := true) h₂ h₁
    rw [if_neg h₁, if_neg h₂]
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The generators act in the same way on the entries of a reversed edge. -/
theorem intertwines_turnEntry (u : V) (e : H) (b : Bool) (W : HadicWeightRep Λ B α)
    (g : 𝔥 ⊕ ι ⊕ ι) : Intertwines (turnEntry hf b W) (entryMatrix Γ u e W g)
      (entryMatrix Γ u (Γ.edgeEnd e b) (turnRep b W) g) := by
  cases b
  · exact Intertwines.id _
  have h (a : Bool) : Intertwines (reverseEntry hf W) (legMatrix (dual W) W g a)
      (legMatrix (dual (dual W)) (dual W) g !a) :=
    (intertwines_map_legMatrix (intertwines_hom (pivot hf W) g) (Intertwines.id _) !a).comp
      (intertwines_comm_legMatrix (dual W) W g a)
  have h' := Intertwines.prod h (endsAt Γ u e)
  unfold entryMatrix
  rw [show Γ.edgeEnd e true = Γ.flip e from rfl, endsAt_flip, List.map_map]
  exact h'

/-- The maps between the graph algebras of two orientations are inverse to each other. -/
theorem IsTurn.comp_eq_id {Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S'}
    {Ψ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S' →ₐ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S} (hS' : Γ.IsOrientation S')
    (hΦ : IsTurn hf Φ) (hΨ : IsTurn hf Ψ) : Ψ.comp Φ = AlgHom.id ℂ⟦X⟧ _ := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_entries ?_
  rintro _ ⟨e, W, z, rfl⟩
  obtain ⟨b, e', he⟩ := exists_source hS' e.1
  have he' : e.1 = Γ.edgeEnd e'.1 b := by
    rw [he]
    cases b
    exacts [rfl, (Γ.flip_flip _).symm]
  exact (congrArg Ψ (hΦ e b e' he W z)).trans
    ((hΨ e' b e he' _ _).trans (gaEntry_turn_turn hf e b z))

/-- The map between the graph algebras of two orientations respects the matrices of the
generators. -/
theorem IsTurn.map_gaugeMatrix {Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S'} (hS : Γ.IsOrientation S)
    (hS' : Γ.IsOrientation S') (hΦ : IsTurn hf Φ) (u : V) (g : 𝔥 ⊕ ι ⊕ ι) :
    Φ.mapMatrix.comp (gaugeMatrix hS u g) = (gaugeMatrix hS' u g).comp Φ := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_entries ?_
  rintro _ ⟨e, W, z, rfl⟩
  obtain ⟨b, e', he⟩ := exists_source hS' e.1
  have h := intertwines_turnEntry hf (Γ := Γ) u e.1 b W g
  rw [← he] at h
  have h₁ : Φ.toLinearMap ∘ₗ gaEntry Γ S e W =
      gaEntry Γ S' e' (turnRep b W) ∘ₗ turnEntry hf b W := LinearMap.ext (hΦ e b e' he W)
  refine (congrArg Φ.mapMatrix (gaugeMatrix_entry hS u g e z)).trans
    (Eq.trans (b := matrixMap (Φ.toLinearMap ∘ₗ gaEntry Γ S e W) (entryMatrix Γ u e W g) z)
      (Matrix.ext fun _ _ => rfl) ?_)
  rw [h₁]
  exact ((congrArg (gaugeMatrix hS' u g) (hΦ e b e' he W z)).trans
    ((gaugeMatrix_entry hS' u g e' _).trans (matrixMap_comp h _ z))).symm

open Classical in
variable (Λ B α) in
/-- The algebras of the relations for two orientations are isomorphic, compatibly with the quantum
group of the gauge group. -/
theorem exists_gaugeAlgebra_algEquiv (hS : Γ.IsOrientation S) (hS' : Γ.IsOrientation S') :
    ∃ Φ : Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS ≃ₐ[ℂ⟦X⟧]
        Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS',
      ∀ g a, Φ ((Γ.gaugeAlgebra hS).op g a) = (Γ.gaugeAlgebra hS').op g (Φ a) := by
  obtain ⟨f, hf⟩ := exists_rootNorm B α
  obtain ⟨Φ, hΦ⟩ := exists_isTurn (Λ := Λ) hf hS hS'
  obtain ⟨Ψ, hΨ⟩ := exists_isTurn (Λ := Λ) hf hS' hS
  have h (v : V) (g : 𝔥 ⊕ ι ⊕ ι) (a : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
      Φ.toLinearMap (corner (gaugeMatrix hS v g) a) = corner (gaugeMatrix hS' v g) (Φ a) :=
    congrArg (fun M => M 0 1) (DFunLike.congr_fun (hΦ.map_gaugeMatrix hf hS hS' v g) a)
  exact ⟨AlgEquiv.ofAlgHom Φ Ψ (hΨ.comp_eq_id hf hS hΦ) (hΦ.comp_eq_id hf hS' hΨ), map_powerOp h⟩

omit [BraidedCategory (HadicWeightRep Λ B α)] in
open Classical in
variable (Λ B α) in
/-- **The graph algebra does not depend on the orientation of the edges**: those of two orientations
are isomorphic, compatibly with the quantum group of the gauge group. -/
theorem exists_graphAlgebra_algEquiv (hS : Γ.IsOrientation S) (hS' : Γ.IsOrientation S') :
    ∃ Φ : graphAlgebra Γ hS Λ B α ≃ₐ[ℂ⟦X⟧] graphAlgebra Γ hS' Λ B α,
      ∀ g a, Φ ((graphAlgebra Γ hS Λ B α).op g a) = (graphAlgebra Γ hS' Λ B α).op g (Φ a) :=
  letI := rMatrixBraided Λ B α
  exists_gaugeAlgebra_algEquiv Λ B α hS hS'

end FurtherNotions
