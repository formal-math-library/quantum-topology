/-
The completed group algebra through coherent sequences.
-/
import Canon.GroupTheory.GroupAlgebraCompletion
import Canon.Lemmas.KZ.LoopPrimitive

/-!
# The completed group algebra through coherent sequences

An element of the completed group algebra is the same as a sequence of elements of the group
algebra whose successive differences lie in the powers of the augmentation ideal, up to those
powers.  The completed comultiplication is read through the identification of the group algebra
of the square of the group with the tensor square of the group algebra.

## Main results

* `Group.GroupAlgebraCompletion.mem_augIdeal_pow_iff`.
* `Group.GroupAlgebraCompletion.exists_sequence`, `Group.GroupAlgebraCompletion.exists_of_sequence`.
* `Group.GroupAlgebraCompletion.mem_malcevLie_iff_sequence`.
-/

open MonoidAlgebra GroupAlgebra TensorProduct
open scoped TensorProduct

noncomputable section

namespace Group.GroupAlgebraCompletion

section Sequences

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- The powers of the augmentation ideal as an ideal and as a submodule agree. -/
theorem mem_augIdeal_pow_iff {m : ℕ} {a : MonoidAlgebra k G} :
    a ∈ augIdeal k G ^ m ↔ a ∈ augPow k G m := by
  induction m generalizing a with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, augPow_zero]
  | succ m ih =>
    constructor
    · intro ha
      rw [Submodule.pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => add_mem hx hy)
      refine mul_mem_augPow_add (ih.1 hx) ?_
      rw [augPow_one]
      exact hy
    · intro ha
      rw [augPow_succ] at ha
      refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => add_mem hx hy)
      rw [add_comm, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hx (ih.2 hy)

/-- The class of an element modulo a power of the augmentation ideal vanishes exactly on that
power. -/
theorem mk_eq_mk_iff {m : ℕ} {a b : MonoidAlgebra k G} :
    Ideal.Quotient.mk (augIdeal k G ^ m) a = Ideal.Quotient.mk (augIdeal k G ^ m) b ↔
      a - b ∈ augPow k G m := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_augIdeal_pow_iff]

/-- Every element of the completion is given by a coherent sequence. -/
theorem exists_sequence (x : GroupAlgebraCompletion k G) :
    ∃ a : ℕ → MonoidAlgebra k G, (∀ m, proj k G m x = Ideal.Quotient.mk _ (a m)) ∧
      ∀ m, a (m + 1) - a m ∈ augPow k G m := by
  choose a ha using fun m => Ideal.Quotient.mk_surjective (proj k G m x)
  refine ⟨a, fun m => (ha m).symm, fun m => ?_⟩
  rw [← mk_eq_mk_iff, ha m]
  refine Eq.trans ?_ (x.2 m)
  rw [show x.1 (m + 1) = Ideal.Quotient.mk _ (a (m + 1)) from (ha (m + 1)).symm]
  rfl

/-- Every coherent sequence gives an element of the completion. -/
theorem exists_of_sequence {a : ℕ → MonoidAlgebra k G}
    (ha : ∀ m, a (m + 1) - a m ∈ augPow k G m) :
    ∃ x : GroupAlgebraCompletion k G, ∀ m, proj k G m x = Ideal.Quotient.mk _ (a m) :=
  ⟨⟨fun m => Ideal.Quotient.mk _ (a m), fun m => mk_eq_mk_iff.2 (ha m)⟩, fun _ => rfl⟩

/-- A representative modulo a power represents modulo every smaller power. -/
theorem proj_eq_of_le {x : GroupAlgebraCompletion k G} {a : MonoidAlgebra k G} {m m' : ℕ}
    (h : m ≤ m') (ha : proj k G m' x = Ideal.Quotient.mk _ a) :
    proj k G m x = Ideal.Quotient.mk _ a := by
  induction h with
  | refl => exact ha
  | @step j _ ih =>
    refine ih ?_
    rw [show proj k G j x = transition k G j (proj k G (j + 1) x) from (x.2 j).symm, ha]
    rfl

/-- The filtration in terms of a sequence of representatives. -/
theorem mem_filtration_iff_sequence {x : GroupAlgebraCompletion k G} {m : ℕ}
    {a : MonoidAlgebra k G} (ha : proj k G m x = Ideal.Quotient.mk _ a) :
    x ∈ filtration k G m ↔ a ∈ augPow k G m := by
  rw [← mem_augIdeal_pow_iff, ← Ideal.Quotient.eq_zero_iff_mem, ← ha]
  rfl

/-- The class of the image under an induced map is the class of the image of a representative. -/
theorem proj_map {H : Type*} [Group H] (f : G →* H) {x : GroupAlgebraCompletion k G} {m : ℕ}
    {a : MonoidAlgebra k G} (ha : proj k G m x = Ideal.Quotient.mk _ a) :
    proj k H m (map k f x) = Ideal.Quotient.mk _ (mapDomainAlgHom k k f a) := by
  change levelMap k f m (proj k G m x) = _
  rw [ha]
  rfl

end Sequences

section Square

variable (k : Type*) [Field k] (G : Type*) [Group G]

/-- The tensor square of the group algebra inside the group algebra of the square. -/
def toSquare : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₐ[k] MonoidAlgebra k (G × G) :=
  Algebra.TensorProduct.lift (mapDomainAlgHom k k (MonoidHom.inl G G))
    (mapDomainAlgHom k k (MonoidHom.inr G G)) fun a b => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [map_add]
        exact hy.add_left hz
      | single g r =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y z hy hz =>
          rw [map_add]
          exact hy.add_right hz
        | single g' r' =>
          simp [commute_iff_eq, mapDomainAlgHom_apply, single_mul_single, mul_comm r r']

/-- The group algebra of the square read in the tensor square of the group algebra. -/
def ofSquare : MonoidAlgebra k (G × G) →ₐ[k] MonoidAlgebra k G ⊗[k] MonoidAlgebra k G :=
  MonoidAlgebra.lift k _ (G × G)
    { toFun := fun p => MonoidAlgebra.of k G p.1 ⊗ₜ[k] MonoidAlgebra.of k G p.2
      map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
      map_mul' := fun p q => by simp [Algebra.TensorProduct.tmul_mul_tmul] }

variable {k G}

/-- The group algebra of the square is the tensor square of the group algebra. -/
theorem toSquare_ofSquare (z : MonoidAlgebra k (G × G)) : toSquare k G (ofSquare k G z) = z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | single p r => simp [toSquare, ofSquare, mapDomainAlgHom_apply, single_mul_single]

/-- The tensor square of the group algebra is the group algebra of the square. -/
theorem ofSquare_toSquare (z : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) :
    ofSquare k G (toSquare k G z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | tmul a b =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [add_tmul, map_add, map_add, hy, hz]
    | single g r =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => rw [tmul_add, map_add, map_add, hy, hz]
      | single g' r' =>
        have e : toSquare k G (single g r ⊗ₜ[k] single g' r') = single (g, g') (r * r') := by
          simp [toSquare, mapDomainAlgHom_apply, single_mul_single]
        rw [e, ofSquare, MonoidAlgebra.lift_single]
        change (r * r') • (single g (1 : k) ⊗ₜ[k] single g' (1 : k)) = _
        rw [← smul_smul, ← tmul_smul, smul_tmul', smul_single', smul_single', mul_one, mul_one]

/-- The diagonal gives the comultiplication. -/
theorem toSquare_comul (a : MonoidAlgebra k G) :
    toSquare k G (Coalgebra.comul a) =
      mapDomainAlgHom k k ((MonoidHom.id G).prod (MonoidHom.id G)) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g r => simp [toSquare, mapDomainAlgHom_apply, single_mul_single]

/-- The filtration of the tensor square is multiplicative. -/
theorem mul_mem_augTensor {c d : ℕ} {y z : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G}
    (hy : y ∈ Braid.augTensor k G c) (hz : z ∈ Braid.augTensor k G d) :
    y * z ∈ Braid.augTensor k G (c + d) := by
  suffices h : Braid.augTensor k G c * Braid.augTensor k G d ≤ Braid.augTensor k G (c + d) from
    h (Submodule.mul_mem_mul hy hz)
  simp only [Braid.augTensor, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun q hq => iSup₂_le fun p hp => Submodule.mul_le.2 fun u hu v hv => ?_
  suffices h : Submodule.map₂ (TensorProduct.mk k (MonoidAlgebra k G) (MonoidAlgebra k G))
      (augPow k G p.1) (augPow k G p.2) ≤
        (Braid.augTensor k G (c + d)).comap (LinearMap.mulRight k v) from h hu
  refine Submodule.map₂_le.mpr fun a ha b hb => ?_
  rw [Submodule.mem_comap, LinearMap.mulRight_apply, TensorProduct.mk_apply]
  suffices h : Submodule.map₂ (TensorProduct.mk k (MonoidAlgebra k G) (MonoidAlgebra k G))
      (augPow k G q.1) (augPow k G q.2) ≤
        (Braid.augTensor k G (c + d)).comap (LinearMap.mulLeft k (a ⊗ₜ[k] b)) from h hv
  refine Submodule.map₂_le.mpr fun a' ha' b' hb' => ?_
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, TensorProduct.mk_apply,
    Algebra.TensorProduct.tmul_mul_tmul]
  refine Braid.tmul_mem_augTensor ?_ (mul_mem_augPow_add ha ha') (mul_mem_augPow_add hb hb')
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  omega

/-- A group element less one has augmentation zero. -/
theorem single_sub_one_mem_augSub (g : G) : single g (1 : k) - 1 ∈ augSub k G := by
  simp [augSub, GroupAlgebra.aug]

/-- An element of the group algebra of the square of augmentation zero is of positive total
exponent in the tensor square. -/
theorem ofSquare_sub_aug_mem (z : MonoidAlgebra k (G × G)) :
    ofSquare k G z - aug k (G × G) z • 1 ∈ Braid.augTensor k G 1 := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz =>
    convert add_mem hy hz using 1
    rw [map_add, map_add, add_smul]
    abel
  | single p r =>
    have e : ofSquare k G (single p r) - aug k (G × G) (single p r) • 1 =
        r • ((single p.1 (1 : k) - 1) ⊗ₜ[k] single p.2 (1 : k)) +
          r • ((1 : MonoidAlgebra k G) ⊗ₜ[k] (single p.2 (1 : k) - 1)) := by
      simp [ofSquare, GroupAlgebra.aug, Algebra.TensorProduct.one_def, sub_tmul, tmul_sub,
        smul_sub, TensorProduct.smul_tmul']
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ (Braid.tmul_mem_augTensor (i := 1) (j := 0) le_rfl ?_ ?_))
      (Submodule.smul_mem _ _ (Braid.tmul_mem_augTensor (i := 0) (j := 1) le_rfl ?_ ?_))
    all_goals first
      | (rw [augPow_one]; exact single_sub_one_mem_augSub _)
      | (rw [augPow_zero]; exact Submodule.mem_top)

/-- The powers of the augmentation ideal of the square are the filtration of the tensor square. -/
theorem ofSquare_mem_augTensor_iff {m : ℕ} {z : MonoidAlgebra k (G × G)} :
    ofSquare k G z ∈ Braid.augTensor k G m ↔ z ∈ augPow k (G × G) m := by
  constructor
  · intro h
    rw [← toSquare_ofSquare z]
    suffices H : Braid.augTensor k G m ≤
        (augPow k (G × G) m).comap (toSquare k G).toLinearMap from H h
    refine iSup₂_le fun q hq => Submodule.map₂_le.mpr fun a ha b hb => ?_
    rw [Submodule.mem_comap, TensorProduct.mk_apply, AlgHom.toLinearMap_apply, toSquare,
      Algebra.TensorProduct.lift_tmul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hq]
    exact mul_mem_augPow_add (mapDomain_mem_augPow _ ha) (mapDomain_mem_augPow _ hb)
  · induction m generalizing z with
    | zero =>
      intro _
      induction ofSquare k G z using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add u v hu hv => exact add_mem hu hv
      | tmul a b =>
        exact Braid.tmul_mem_augTensor (i := 0) (j := 0) le_rfl
          (by simp [augPow_zero]) (by simp [augPow_zero])
    | succ m ih =>
      intro h
      rw [augPow_succ] at h
      refine Submodule.mul_induction_on h (fun x hx y hy => ?_)
        (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      rw [map_mul, add_comm m 1]
      refine mul_mem_augTensor ?_ (ih hy)
      have h' := ofSquare_sub_aug_mem x
      rwa [show aug k (G × G) x = 0 from hx, zero_smul, sub_zero] at h'

/-- The Malcev Lie algebra in terms of coherent sequences: the sequences primitive modulo the
filtration of the tensor square. -/
theorem mem_malcevLie_iff_sequence {x : GroupAlgebraCompletion k G} {a : ℕ → MonoidAlgebra k G}
    (ha : ∀ m, proj k G m x = Ideal.Quotient.mk _ (a m)) :
    x ∈ malcevLie k G ↔
      ∀ m, Coalgebra.comul (a m) - (a m ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a m) ∈ Braid.augTensor k G m := by
  change comul k G x = includeLeft k G x + includeRight k G x ↔ _
  have key : ∀ m, proj k (G × G) m (comul k G x) =
      proj k (G × G) m (includeLeft k G x + includeRight k G x) ↔
      Coalgebra.comul (a m) - (a m ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a m) ∈ Braid.augTensor k G m := fun m => by
    simp only [map_add, comul, includeLeft, includeRight, proj_map _ (ha m)]
    rw [← map_add, mk_eq_mk_iff, ← toSquare_comul, ← ofSquare_mem_augTensor_iff]
    rw [map_sub, map_add, ofSquare_toSquare]
    have el : mapDomainAlgHom k k (MonoidHom.inl G G) (a m) = toSquare k G (a m ⊗ₜ[k] 1) := by
      simp [toSquare]
    have er : mapDomainAlgHom k k (MonoidHom.inr G G) (a m) = toSquare k G (1 ⊗ₜ[k] a m) := by
      simp [toSquare]
    rw [el, er, ofSquare_toSquare, ofSquare_toSquare]
  exact ⟨fun h m => (key m).1 (by rw [h]), fun h => ext k _ fun m => (key m).2 (h m)⟩

end Square

end Group.GroupAlgebraCompletion

end
