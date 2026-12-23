/-
The matrix of the holonomy of a path of two edges.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.HolonomyLift
import Canon.Lemmas.FurtherTheory.FockRosly.CompositeCrossing
import Canon.Lemmas.FurtherTheory.HadicRep.Dual
import Canon.Lemmas.FockRosly.Crossing

/-!
# Products of matrices of entries

Let `p` and `q` be the entries of two matrices in every representation, with values in an algebra,
and let both multiply like the entries of an edge between two vertices. If the two are exchanged
like the holonomies of an edge and of one that leaves from its target, then the entries of the
product of the two matrices also multiply like those of an edge: the coevaluation `1 ⟶ W ⊗ W*` is
a morphism, so the pair of legs between the two matrices crosses every other leg trivially.

## Main definitions

* `FurtherTheory.FockRosly.coevaluation W`: the coevaluation.
* `FurtherTheory.FockRosly.pathEntry p q W`: the entries of the product of the two matrices.

## Main results

* `FurtherTheory.FockRosly.hasSegmentProduct_pathEntry`: they multiply like the entries of an edge.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph DefectTQFT.FockRosly FockRoslyModel

noncomputable section

namespace FurtherTheory.FockRosly

section Modules

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {C D E : Type*}
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- A factor that is exchanged with the next one up to the crossing `k`, and merged with the last
one up to the crossing `k'`, passes and merges freely where the two crossings cancel. -/
theorem mul'_of_crossings {m : C ⊗[R] D →ₗ[R] A} {n n' : C ⊗[R] E →ₗ[R] A} {c : C →ₗ[R] A}
    {d : D →ₗ[R] A} {e : E →ₗ[R] A} {k : Module.End R (C ⊗[R] D)} {k' : Module.End R (C ⊗[R] E)}
    (hm : ∀ x y, m (k (x ⊗ₜ y)) = d y * c x) (hn : ∀ x z, n (x ⊗ₜ z) = c x * e z)
    (hn' : ∀ x z, n (k' (x ⊗ₜ z)) = n' (x ⊗ₜ z)) {z : C ⊗[R] (D ⊗[R] E)}
    (hz : front E k (past D k' z) = z) :
    LinearMap.mul' R A (TensorProduct.map m e ((TensorProduct.assoc R C D E).symm z)) =
      LinearMap.mul' R A (TensorProduct.map d n' (TensorProduct.leftComm R C D E z)) := by
  have h₁ : LinearMap.mul' R A ∘ₗ TensorProduct.map m e ∘ₗ
      (TensorProduct.assoc R C D E).symm.toLinearMap ∘ₗ front E k =
        LinearMap.mul' R A ∘ₗ TensorProduct.map d n ∘ₗ
          (TensorProduct.leftComm R C D E).toLinearMap :=
    TensorProduct.ext_threefold' fun x y z => by simp [front_tmul, hm, hn, mul_assoc]
  have h₂ : LinearMap.mul' R A ∘ₗ TensorProduct.map d n ∘ₗ
      (TensorProduct.leftComm R C D E).toLinearMap ∘ₗ past D k' =
        LinearMap.mul' R A ∘ₗ TensorProduct.map d n' ∘ₗ
          (TensorProduct.leftComm R C D E).toLinearMap :=
    TensorProduct.ext_threefold' fun x y z => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, past_tmul, leftComm_tmul, map_tmul,
        LinearMap.mul'_apply, ← hn']
      induction k' (x ⊗ₜ[R] z) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb, mul_add]
      | tmul x z => simp
  have h₃ := LinearMap.congr_fun h₁ (past D k' z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hz] at h₃
  exact h₃.trans (LinearMap.congr_fun h₂ z)

end Modules

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Coevaluation

variable (W : HadicWeightRep Λ B α)

/-- The coevaluation of a representation, a morphism from the trivial representation. -/
def coevaluation : 𝟙_ (HadicWeightRep Λ B α) ⟶ W ⊗ dual W where
  hom := LinearMap.toSpanSingleton ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] (dual W).M) (HadicRep.coev W)
  comm_H x := LinearMap.ext_ring <| (zero_smul ℂ⟦X⟧ _).trans <|
    (HadicRep.generatorOp_coev W (.inl x)).symm.trans
      (congrArg (generatorOp (W.tensorObj (dual W)) (.inl x)) (one_smul ℂ⟦X⟧ _).symm)
  comm_E i := LinearMap.ext_ring <| (zero_smul ℂ⟦X⟧ _).trans <|
    (HadicRep.generatorOp_coev W (.inr (.inl i))).symm.trans
      (congrArg (generatorOp (W.tensorObj (dual W)) (.inr (.inl i))) (one_smul ℂ⟦X⟧ _).symm)
  comm_F i := LinearMap.ext_ring <| (zero_smul ℂ⟦X⟧ _).trans <|
    (HadicRep.generatorOp_coev W (.inr (.inr i))).symm.trans
      (congrArg (generatorOp (W.tensorObj (dual W)) (.inr (.inr i))) (one_smul ℂ⟦X⟧ _).symm)

variable {W} in
theorem coev_eq_sum {n : Type*} [Fintype n] (b : Module.Basis n ℂ⟦X⟧ W.M) :
    HadicRep.coev W = ∑ k, b k ⊗ₜ[ℂ⟦X⟧] (show (dual W).M from b.coord k) := by
  refine (LinearEquiv.symm_apply_eq _).2 (LinearMap.ext fun x => ?_)
  rw [map_sum, LinearMap.sum_apply]
  exact (b.sum_repr x).symm

/-- The coevaluation crosses every factor trivially. -/
theorem crossingOp_coev [BraidedCategory (HadicWeightRep Λ B α)] (Y : HadicWeightRep Λ B α)
    (y : Y.M) :
    crossingOp (W ⊗ dual W) Y (y ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W) = y ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W := by
  have h : crossInv (𝟙_ (HadicWeightRep Λ B α)) Y (y ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)) =
      y ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) := by
    have h₁ := crossInv_crossingOp (𝟙_ (HadicWeightRep Λ B α)) Y (y ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧))
    rwa [crossingOp_unit_left] at h₁
  have h₁ : TensorProduct.map (𝟙 Y : Y ⟶ Y).hom (coevaluation W).hom (y ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)) =
      y ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W :=
    congrArg (y ⊗ₜ[ℂ⟦X⟧] ·) (one_smul ℂ⟦X⟧ (HadicRep.coev W))
  have h₂ := (congrArg (crossInv (W ⊗ dual W) Y) h₁).symm.trans
    ((crossInv_natural (coevaluation W) (𝟙 Y) (y ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧))).trans
      ((congrArg (TensorProduct.map (𝟙 Y : Y ⟶ Y).hom (coevaluation W).hom) h).trans h₁))
  exact (congrArg (crossingOp (W ⊗ dual W) Y) h₂).symm.trans (crossingOp_crossInv _ _ _)

end Coevaluation

variable {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A]
  {p q : ∀ W : HadicWeightRep Λ B α, EntrySpace W →ₗ[ℂ⟦X⟧] A} {W W' : HadicWeightRep Λ B α}

variable (p) in
/-- The values `p` at the entries with a given vector. -/
def vectorValue (v : W.M) : (dual W).M →ₗ[ℂ⟦X⟧] A :=
  p W ∘ₗ (TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M).flip v

variable (p) in
/-- The values `p` at the entries with a given form. -/
def formValue (φ : (dual W).M) : W.M →ₗ[ℂ⟦X⟧] A :=
  p W ∘ₗ TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M φ

variable (p q) in
/-- The entries of the product of the matrix with the entries `q` and that with the entries `p`. -/
def pathEntry (W : HadicWeightRep Λ B α) : EntrySpace W →ₗ[ℂ⟦X⟧] A :=
  LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map (q W) (p W) ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (EntrySpace W) (EntrySpace W)).toLinearMap ∘ₗ splitEntry ℂ⟦X⟧ W.M

theorem pathEntry_tmul {n : Type*} [Fintype n] (b : Module.Basis n ℂ⟦X⟧ W.M)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    pathEntry p q W (φ ⊗ₜ v) = ∑ k, q W (φ ⊗ₜ b k) * p W (b.coord k ⊗ₜ v) :=
  (congrArg (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map (q W) (p W) ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (EntrySpace W) (EntrySpace W)).toLinearMap)
      (splitEntry_tmul b φ v)).trans (map_sum _ _ _)

theorem mul'_map_eq {g : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] A}
    (hg : ∀ x y, g (x ⊗ₜ y) = p W x * q W' y) (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    LinearMap.mul' ℂ⟦X⟧ A (TensorProduct.map (p W) (q W') z) = g z :=
  LinearMap.congr_fun (f := LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map (p W) (q W'))
    (TensorProduct.ext' fun x y => (hg x y).symm) z

theorem isEntryNatural_pathEntry (hp : IsEntryNatural p) (hq : IsEntryNatural q) :
    IsEntryNatural (pathEntry p q) := by
  intro W W' g φ v
  let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let c := Module.Free.chooseBasis ℂ⟦X⟧ W'.M
  refine (pathEntry_tmul b _ v).trans (Eq.trans ?_ (pathEntry_tmul c φ (g.hom v)).symm)
  let L : Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] W'.M →ₗ[ℂ⟦X⟧] A :=
    ((LinearMap.mul ℂ⟦X⟧ A).compl₁₂ (formValue q (W := W') φ) (vectorValue p v)).flip
  exact (Finset.sum_congr rfl fun k _ => congrArg (· * _) (hq W W' g φ (b k))).trans
    ((sum_coord_apply b c g.hom L).trans
      (Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (hp W W' g (c.coord l) v)))

theorem pathEntry_trivial
    (hp : ∀ (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧),
      p (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ r) = algebraMap ℂ⟦X⟧ A (φ r))
    (hq : ∀ (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧),
      q (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ r) = algebraMap ℂ⟦X⟧ A (φ r))
    (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧) :
    pathEntry p q (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ r) = algebraMap ℂ⟦X⟧ A (φ r) := by
  let b := Module.Basis.singleton Unit ℂ⟦X⟧
  have h : φ (b default) * b.coord default r = φ r := by
    rw [Module.Basis.singleton_apply, Module.Basis.coord_apply, Module.Basis.singleton_repr,
      mul_comm, ← smul_eq_mul r, ← map_smul, smul_eq_mul, mul_one]
  refine (pathEntry_tmul (W := HadicWeightRep.trivial Λ B α) b φ r).trans ?_
  rw [Fintype.sum_unique]
  exact (congrArg₂ (· * ·) (hq φ _) (hp _ r)).trans ((map_mul _ _ _).symm.trans (congrArg _ h))

section Product

variable [BraidedCategory (HadicWeightRep Λ B α)]

variable (p) in
/-- The values `p` multiply like the entries of an edge between two vertices, whose target legs
cross. -/
def HasSegmentProduct : Prop :=
  ∀ (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M),
    LinearMap.mul' ℂ⟦X⟧ A (TensorProduct.map (p W) (p W')
        (legCrossing W W' true true ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)))) =
      p (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ) ⊗ₜ (v ⊗ₜ w))

variable (p q) in
/-- The values `p` and `q` are exchanged like the entries of an edge and those of an edge that
leaves from its target, before it: the source leg of the second crosses the target leg of the
first. -/
def HasPathExchange : Prop :=
  ∀ (W W' : HadicWeightRep Λ B α) (z : EntrySpace W) (z' : EntrySpace W'),
    LinearMap.mul' ℂ⟦X⟧ A (TensorProduct.map (p W) (q W')
      (legCrossing W W' true false (z ⊗ₜ z'))) = q W' z' * p W z

theorem map_legCrossing_true_false (v : W.M) (ψ : (dual W').M) (φ : (dual W).M) (w : W'.M) :
    TensorProduct.map (p W) (q W') (legCrossing W W' true false ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))) =
      TensorProduct.map (vectorValue p v) (formValue q ψ) (crossingOp W' (dual W) (φ ⊗ₜ w)) :=
  LinearMap.congr_fun
    (f := TensorProduct.map (p W) (q W') ∘ₗ (TensorProduct.congr
        (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W)) (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M W'.M
            (dual W').M).symm.toLinearMap ∘ₗ (TensorProduct.mk ℂ⟦X⟧ _ _).flip (v ⊗ₜ ψ))
    (g := TensorProduct.map (vectorValue p v) (formValue q ψ))
    (TensorProduct.ext' fun _ _ => rfl) (crossingOp W' (dual W) (φ ⊗ₜ w))

theorem map_legCrossing_true_true (v : W.M) (w : W'.M) (φ : (dual W).M) (ψ : (dual W').M) :
    TensorProduct.map (p W) (q W') (legCrossing W W' true true ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))) =
      TensorProduct.map (vectorValue p v) (vectorValue q w)
        (crossingOp (dual W') (dual W) (φ ⊗ₜ ψ)) :=
  LinearMap.congr_fun
    (f := TensorProduct.map (p W) (q W') ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧
        (dual W).M W.M (dual W').M W'.M).symm.toLinearMap ∘ₗ
          (TensorProduct.mk ℂ⟦X⟧ _ _).flip (v ⊗ₜ w))
    (g := TensorProduct.map (vectorValue p v) (vectorValue q w))
    (TensorProduct.ext' fun _ _ => rfl) (crossingOp (dual W') (dual W) (φ ⊗ₜ ψ))

/-- A value `p` passes the factor `q` of a product of two matrices, and merges with the factor `p`:
the crossings cancel. -/
theorem sum_mul_entry (h : HasPathExchange p q) (hp : HasSegmentProduct p) {n : Type*} [Fintype n]
    (c : Module.Basis n ℂ⟦X⟧ W'.M) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    ∑ l, p W (φ ⊗ₜ v) * q W' (ψ ⊗ₜ c l) * p W' (c.coord l ⊗ₜ w) =
      ∑ l, q W' (ψ ⊗ₜ c l) * p (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ c.coord l) ⊗ₜ (v ⊗ₜ w)) := by
  have hz : front (dual W').M (crossingOp W' (dual W)) (past W'.M (crossingOp (dual W') (dual W))
      ((show (dual W).M from φ) ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W')) =
        (show (dual W).M from φ) ⊗ₜ[ℂ⟦X⟧] HadicRep.coev W' :=
    (LinearMap.congr_fun (crossingOp_tensor_left W' (dual W') (dual W)) _).symm.trans
      (crossingOp_coev W' (dual W) φ)
  let L₁ : W'.M ⊗[ℂ⟦X⟧] (dual W').M →ₗ[ℂ⟦X⟧] A := LinearMap.mul' ℂ⟦X⟧ A ∘ₗ
    TensorProduct.map (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ
      TensorProduct.map (vectorValue p v) (formValue q ψ)) (vectorValue p w) ∘ₗ
    (TensorProduct.assoc ℂ⟦X⟧ (dual W).M W'.M (dual W').M).symm.toLinearMap ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ _ _ φ
  let L₂ : W'.M ⊗[ℂ⟦X⟧] (dual W').M →ₗ[ℂ⟦X⟧] A := LinearMap.mul' ℂ⟦X⟧ A ∘ₗ
    TensorProduct.map (formValue q ψ)
      (vectorValue p (W := W ⊗ W') (v ⊗ₜ w) ∘ₗ TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M) ∘ₗ
    (TensorProduct.leftComm ℂ⟦X⟧ (dual W).M W'.M (dual W').M).toLinearMap ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ _ _ φ
  have k : L₁ (HadicRep.coev W') = L₂ (HadicRep.coev W') :=
    mul'_of_crossings (n := LinearMap.mul' ℂ⟦X⟧ A ∘ₗ
        TensorProduct.map (vectorValue p v) (vectorValue p w))
      (fun φ y => (congrArg (LinearMap.mul' ℂ⟦X⟧ A)
        (map_legCrossing_true_false v ψ φ y)).symm.trans (h W W' _ _))
      (fun _ _ => rfl)
      (fun φ χ => (congrArg (LinearMap.mul' ℂ⟦X⟧ A)
        (map_legCrossing_true_true v w φ χ)).symm.trans (hp W W' φ v χ w)) hz
  rw [coev_eq_sum c, map_sum, map_sum] at k
  exact k

/-- **The product of two matrices** multiplies like the entries of an edge between two vertices. -/
theorem hasSegmentProduct_pathEntry (h : HasPathExchange p q) (hp : HasSegmentProduct p)
    (hq : HasSegmentProduct q) : HasSegmentProduct (pathEntry p q) := by
  intro W W' φ v ψ w
  let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let c := Module.Free.chooseBasis ℂ⟦X⟧ W'.M
  let E (k : Module.Free.ChooseBasisIndex ℂ⟦X⟧ W.M)
      (l : Module.Free.ChooseBasisIndex ℂ⟦X⟧ W'.M) : A :=
    p (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (b.coord k ⊗ₜ c.coord l) ⊗ₜ (v ⊗ₜ w))
  have hP : LinearMap.mul' ℂ⟦X⟧ A ∘ₗ
      TensorProduct.map (vectorValue (pathEntry p q) v) (vectorValue (pathEntry p q) w) =
        ∑ k, ∑ l, LinearMap.mulRight ℂ⟦X⟧ (E k l) ∘ₗ LinearMap.mul' ℂ⟦X⟧ A ∘ₗ
          TensorProduct.map (vectorValue q (b k)) (vectorValue q (c l)) := by
    refine TensorProduct.ext' fun φ ψ => ?_
    calc pathEntry p q W (φ ⊗ₜ v) * pathEntry p q W' (ψ ⊗ₜ w) =
        (∑ k, q W (φ ⊗ₜ b k) * p W (b.coord k ⊗ₜ v)) *
          ∑ l, q W' (ψ ⊗ₜ c l) * p W' (c.coord l ⊗ₜ w) :=
          congrArg₂ (· * ·) (pathEntry_tmul b φ v) (pathEntry_tmul c ψ w)
      _ = ∑ k, q W (φ ⊗ₜ b k) *
          ∑ l, p W (b.coord k ⊗ₜ v) * q W' (ψ ⊗ₜ c l) * p W' (c.coord l ⊗ₜ w) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ k, q W (φ ⊗ₜ b k) * ∑ l, q W' (ψ ⊗ₜ c l) * E k l :=
          Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (sum_mul_entry h hp c (b.coord k) v ψ w)
      _ = ∑ k, ∑ l, q W (φ ⊗ₜ b k) * q W' (ψ ⊗ₜ c l) * E k l := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = _ := by
          simp only [LinearMap.sum_apply]
          rfl
  refine (congrArg (LinearMap.mul' ℂ⟦X⟧ A) (map_legCrossing_true_true v w φ ψ)).trans
    ((LinearMap.congr_fun hP _).trans ?_)
  refine Eq.trans ?_ (pathEntry_tmul (W := W ⊗ W') (b.tensorProduct c) _ _).symm
  simp only [LinearMap.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact congrArg₂ (· * ·) ((congrArg (LinearMap.mul' ℂ⟦X⟧ A)
    (map_legCrossing_true_true (b k) (c l) φ ψ)).symm.trans ((hq W W' φ (b k) ψ (c l)).trans
      (congrArg (fun u => q (W ⊗ W') (_ ⊗ₜ[ℂ⟦X⟧] u))
        (Module.Basis.tensorProduct_apply b c k l).symm)))
    (congrArg (fun χ : (dual (W ⊗ W')).M => p (W ⊗ W') (χ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)))
      (intPlain_basisInner b c k l false))

end Product

end FurtherTheory.FockRosly
