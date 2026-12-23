import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.PiTensorProduct.LiftCommute
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# Merging tensor factors of tensor powers of the universal enveloping algebra

This file proves the rules of calculation for the cabling maps `UniversalEnvelopingAlgebra.pull`
and the merging map `UniversalEnvelopingAlgebra.merge` of the tensor powers of `U(g)` indexed by
finite types: merging commutes with cabling, putting every factor on one of two layers and
merging gives back the element, and both operations commute with the maps induced by
homomorphisms of Lie algebras and with the diagonal adjoint action of `g`.  It also
shows that every element needs finitely many layers: the part of its cabling along `m` layers
in which every layer is used vanishes for large `m`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

open StrandChord.Diagram (pairMap)

open StrandChord.ChordAlgebra (layerMap copyMap)

section PureTensors

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
/-- The homomorphism from `U(g)` given by `x ↦ x⁽ᶜ⁾` is the inclusion of the factor `c`. -/
theorem lift_legSumOn_singleton (c : ι) :
    lift k (legSumOn k g ι {c}) = PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g) c := by
  refine hom_ext (R := k) (L := g) ?_
  ext x
  change lift k (legSumOn k g ι {c}) (UniversalEnvelopingAlgebra.ι k x) =
    PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g) c (UniversalEnvelopingAlgebra.ι k x)
  rw [lift_ι_apply, legSumOn_apply, Finset.sum_singleton, legAt_apply]

/-- The family over the target indices obtained from a family over the source indices along a
partial map: the entry at `c` is the entry at `f c`, and `1` when `f c` is not defined. -/
def pullFun {M : Type*} [One M] (f : κ → Option ι) (a : ι → M) (c : κ) : M :=
  (f c).elim 1 a

/-- Cabling along a partial map that is a partial inverse of an injection `e` sends a pure
tensor to the pure tensor with the same entries at the places `e j` and `1` elsewhere. -/
theorem pull_tprod_of_injective (f : κ → Option ι) (e : ι → κ)
    (he : ∀ c j, f c = some j ↔ c = e j) (a : ι → UniversalEnvelopingAlgebra k g) :
    pull k g f (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k (pullFun f a) := by
  let T : (ι → UniversalEnvelopingAlgebra k g) →* (κ → UniversalEnvelopingAlgebra k g) :=
    { toFun := pullFun f
      map_one' := by
        funext c
        unfold pullFun
        rcases f c with _ | j <;> rfl
      map_mul' := fun a b => by
        funext c
        change pullFun f (a * b) c = pullFun f a c * pullFun f b c
        unfold pullFun
        rcases f c with _ | j
        · exact (one_mul (1 : UniversalEnvelopingAlgebra k g)).symm
        · rfl }
  have key : ((pull k g f : _ →* _).comp (PiTensorProduct.tprodMonoidHom k)) =
      (PiTensorProduct.tprodMonoidHom k).comp T := by
    refine MonoidHom.pi_ext fun j u => ?_
    change pull k g f (PiTensorProduct.tprod k (Pi.mulSingle j u)) =
      PiTensorProduct.tprod k (pullFun f (Pi.mulSingle j u))
    have h1 : pullFun f (Pi.mulSingle j u) = Pi.mulSingle (e j) u := by
      funext c
      unfold pullFun
      by_cases hc : c = e j
      · subst hc
        rw [(he (e j) j).mpr rfl, Pi.mulSingle_eq_same]
        simp
      · rw [Pi.mulSingle_eq_of_ne hc]
        rcases hfc : f c with _ | j'
        · rfl
        · have hj : j' ≠ j := fun h => hc ((he c j).mp (h ▸ hfc))
          simp [Pi.mulSingle_eq_of_ne hj]
    have h2 : Finset.univ.filter (f · = some j) = {e j} := by
      ext c
      simp [he]
    rw [h1]
    change pull k g f (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g) j u) =
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : κ => UniversalEnvelopingAlgebra k g) (e j) u
    rw [pull_single, h2, lift_legSumOn_singleton]
  exact DFunLike.congr_fun key a

end PureTensors

section Merge

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- On a pure tensor, the splitting into the two layers is the tensor product of the pure
tensors of the two layers. -/
theorem splitLayers_tprod (m : ι × Fin 2 → UniversalEnvelopingAlgebra k g) :
    splitLayers k g ι (PiTensorProduct.tprod k m) =
      (PiTensorProduct.tprod k fun i => m (i, 0)) ⊗ₜ[k]
        (PiTensorProduct.tprod k fun i => m (i, 1)) := by
  let T : (ι × Fin 2 → UniversalEnvelopingAlgebra k g) →*
      (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) ⊗[k]
        (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
    { toFun := fun m => (PiTensorProduct.tprod k fun i => m (i, 0)) ⊗ₜ[k]
        (PiTensorProduct.tprod k fun i => m (i, 1))
      map_one' := by
        change (PiTensorProduct.tprod k fun _ : ι => (1 : UniversalEnvelopingAlgebra k g)) ⊗ₜ[k]
          (PiTensorProduct.tprod k fun _ : ι => (1 : UniversalEnvelopingAlgebra k g)) = 1
        rw [Algebra.TensorProduct.one_def, PiTensorProduct.one_def]
        rfl
      map_mul' := fun a b => by
        change (PiTensorProduct.tprod k fun i => a (i, 0) * b (i, 0)) ⊗ₜ[k]
          (PiTensorProduct.tprod k fun i => a (i, 1) * b (i, 1)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, PiTensorProduct.tprod_mul_tprod,
          PiTensorProduct.tprod_mul_tprod]
        rfl }
  have key : ((splitLayers k g ι : _ →* _).comp (PiTensorProduct.tprodMonoidHom k)) = T := by
    refine MonoidHom.pi_ext fun p u => ?_
    obtain ⟨i, e⟩ := p
    change splitLayers k g ι (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι × Fin 2 => UniversalEnvelopingAlgebra k g) (i, e) u) =
        (PiTensorProduct.tprod k fun i' => Pi.mulSingle (M := fun _ : ι × Fin 2 =>
          UniversalEnvelopingAlgebra k g) (i, e) u (i', 0)) ⊗ₜ[k]
        (PiTensorProduct.tprod k fun i' => Pi.mulSingle (M := fun _ : ι × Fin 2 =>
          UniversalEnvelopingAlgebra k g) (i, e) u (i', 1))
    rw [splitLayers_single]
    rcases Fin.exists_fin_two.mp ⟨e, rfl⟩ with rfl | rfl
    · rw [layerHom_zero, PiTensorProduct.singleAlgHom_apply]
      have h0 : (fun i' : ι => Pi.mulSingle (M := fun _ : ι × Fin 2 =>
          UniversalEnvelopingAlgebra k g) (i, (0 : Fin 2)) u (i', 0)) =
          Pi.mulSingle (M := fun _ : ι => UniversalEnvelopingAlgebra k g) i u := by
        funext i'
        by_cases hi : i' = i
        · subst hi
          rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne (fun h => hi (Prod.ext_iff.mp h).1)]
      have h1 : (fun i' : ι => Pi.mulSingle (M := fun _ : ι × Fin 2 =>
          UniversalEnvelopingAlgebra k g) (i, (0 : Fin 2)) u (i', 1)) = 1 := by
        funext i'
        rw [Pi.mulSingle_eq_of_ne (fun h => by simpa using (Prod.ext_iff.mp h).2)]
        rfl
      rw [h0, h1, PiTensorProduct.one_def]
      rfl
    · rw [layerHom_one, PiTensorProduct.singleAlgHom_apply]
      have h0 : (fun i' : ι => Pi.mulSingle (M := fun _ : ι × Fin 2 =>
          UniversalEnvelopingAlgebra k g) (i, (1 : Fin 2)) u (i', 1)) =
          Pi.mulSingle (M := fun _ : ι => UniversalEnvelopingAlgebra k g) i u := by
        funext i'
        by_cases hi : i' = i
        · subst hi
          rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne (fun h => hi (Prod.ext_iff.mp h).1)]
      have h1 : (fun i' : ι => Pi.mulSingle (M := fun _ : ι × Fin 2 =>
          UniversalEnvelopingAlgebra k g) (i, (1 : Fin 2)) u (i', 0)) = 1 := by
        funext i'
        rw [Pi.mulSingle_eq_of_ne (fun h => by simpa using (Prod.ext_iff.mp h).2)]
        rfl
      rw [h0, h1, PiTensorProduct.one_def]
      rfl
  exact DFunLike.congr_fun key m

/-- Merging a pure tensor multiplies the two entries over each index. -/
theorem merge_tprod (m : ι × Fin 2 → UniversalEnvelopingAlgebra k g) :
    merge k g ι (PiTensorProduct.tprod k m) =
      PiTensorProduct.tprod k fun i => m (i, 0) * m (i, 1) := by
  rw [merge_apply, splitLayers_tprod, LinearMap.mul'_apply, PiTensorProduct.tprod_mul_tprod]
  rfl

/-- Putting a pure tensor on the layers chosen by `c`. -/
theorem pull_layerMap_tprod (c : ι → Fin 2) (a : ι → UniversalEnvelopingAlgebra k g) :
    pull k g (layerMap c) (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k fun z : ι × Fin 2 => if z.2 = c z.1 then a z.1 else 1 := by
  rw [pull_tprod_of_injective k g (layerMap c) (fun i => (i, c i))]
  · congr 1
    funext z
    unfold pullFun layerMap
    split_ifs <;> rfl
  · intro z j
    unfold layerMap
    constructor
    · intro h
      split_ifs at h with hz
      exact Prod.ext (Option.some.inj h) (by rw [hz, Option.some.inj h])
    · rintro rfl
      simp

/-- Putting each factor on one of its two layers and merging gives back the element. -/
theorem merge_pull_layerMap (c : ι → Fin 2)
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    merge k g ι (pull k g (layerMap c) x) = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, map_smul, pull_layerMap_tprod, merge_tprod]
    congr 2
    funext i
    rcases Fin.exists_fin_two.mp ⟨c i, rfl⟩ with h | h
    · rw [if_pos h.symm, if_neg (by rw [h]; simp), mul_one]
    · rw [if_neg (by rw [h]; simp), if_pos h.symm, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Merging the product of an element on the first layer and an element on the second layer
gives the product of the two elements. -/
theorem merge_pull_mul_pull (x y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    merge k g ι (pull k g (layerMap fun _ => 0) x * pull k g (layerMap fun _ => 1) y) =
      x * y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r' b =>
      rw [map_smul, map_smul, pull_layerMap_tprod, pull_layerMap_tprod, smul_mul_smul_comm,
        PiTensorProduct.tprod_mul_tprod, map_smul, merge_tprod, smul_mul_smul_comm,
        PiTensorProduct.tprod_mul_tprod]
      congr 2
      funext i
      simp
    | add y y' hy hy' => rw [map_add, mul_add, map_add, hy, hy', mul_add]
  | add x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', add_mul]

/-- Every pure tensor over `ι × Fin 2` is the product of a pure tensor on the first layer and a
pure tensor on the second layer. -/
theorem tprod_eq_pull_mul_pull (b : ι × Fin 2 → UniversalEnvelopingAlgebra k g) :
    PiTensorProduct.tprod k b =
      pull k g (layerMap fun _ => 0) (PiTensorProduct.tprod k fun i => b (i, 0)) *
        pull k g (layerMap fun _ => 1) (PiTensorProduct.tprod k fun i => b (i, 1)) := by
  rw [pull_layerMap_tprod, pull_layerMap_tprod, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext z
  obtain ⟨i, e⟩ := z
  rcases Fin.exists_fin_two.mp ⟨e, rfl⟩ with rfl | rfl
  · simp
  · simp

/-- Merging commutes with cabling: cabling the merged element along `f` is merging the element
cabled along `f` on each of the two layers. -/
theorem pull_merge (f : κ → Option ι)
    (x : ⨂[k] (_ : ι × Fin 2), UniversalEnvelopingAlgebra k g) :
    pull k g f (merge k g ι x) = merge k g κ (pull k g (pairMap f) x) := by
  have hf : ∀ e : Fin 2, (fun z : κ × Fin 2 => (pairMap f z).bind (layerMap fun _ => e)) =
      fun z : κ × Fin 2 => ((layerMap fun _ => e) z).bind f := by
    intro e
    funext z
    unfold pairMap layerMap
    rcases hz : f z.1 with _ | j
    · split_ifs <;> simp [hz]
    · split_ifs with h <;> simp [hz, h]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    rw [map_smul, map_smul, map_smul, map_smul, tprod_eq_pull_mul_pull, merge_pull_mul_pull,
      map_mul, map_mul, pull_pull, pull_pull, hf 0, hf 1, ← pull_pull, ← pull_pull,
      merge_pull_mul_pull]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Merge

section Adams

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The doubling operation of a tensor power of `U(g)`: the coproduct applied in every factor,
followed by the multiplication of the two copies of each factor. -/
noncomputable def adams :
    (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  merge k g ι ∘ₗ (pull k g (fun x : ι × Fin 2 => some x.1)).toLinearMap

/-- The doubling operation applied to an element. -/
theorem adams_apply (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    adams k g x = merge k g ι (pull k g (fun x : ι × Fin 2 => some x.1) x) :=
  rfl

/-- The doubling operation commutes with the cabling maps. -/
theorem pull_adams (f : κ → Option ι) (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g f (adams k g x) = adams k g (pull k g f x) := by
  have h : (fun c : κ × Fin 2 => (pairMap f c).bind (fun x : ι × Fin 2 => some x.1)) =
      (fun c : κ × Fin 2 => (some c.1).bind f) := by
    funext c
    simp only [pairMap, Option.bind_some]
    cases f c.1 <;> rfl
  rw [adams_apply, adams_apply, pull_merge, pull_pull, pull_pull, h]

end Adams

section Weight

open StrandChord (altSum)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of the cabling of `x` along the layers `K` in which every layer is used: the
alternating sum, over the sets `W` of layers, of the cablings of `x` along `W`. -/
noncomputable def fullPart (K : Type*) [DecidableEq K] [Fintype K]
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    ⨂[k] (_ : ι × K), UniversalEnvelopingAlgebra k g :=
  ∑ W : Finset K, ((-1 : ℤ) ^ (Fintype.card K + W.card)) • pull k g (copyMap W) x

/-- `x` needs at most `r` layers: the part of its cabling along more than `r` layers in which
every layer is used vanishes. -/
def WeightLE (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) (r : ℕ) : Prop :=
  ∀ m, r < m → fullPart k g (Fin m) x = 0

/-- A form of `WeightLE` for all sets of layers inside all finite types of layers. -/
def StrongWeightLE (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) (r : ℕ) : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (A : Finset K), r < A.card →
    altSum (fun W => pull k g (copyMap W) x) A = 0

variable {k g}

/-- The strong form implies that the element needs at most `r` layers. -/
theorem StrongWeightLE.weightLE {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {r : ℕ}
    (h : StrongWeightLE k g x r) : WeightLE k g x r := by
  intro m hm
  have h1 := h (Fin m) Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hm)
  unfold altSum at h1
  rw [Finset.powerset_univ, Finset.card_univ] at h1
  exact h1

variable (k g)

/-- Cabling an element of `g` in the factor `i` along the layers `W` gives the sum of its copies
on the layers of `W`. -/
theorem pull_copyMap_legAt {K : Type*} [Fintype K] [DecidableEq K] (W : Finset K) (i : ι)
    (u : g) :
    pull k g (copyMap W) (legAt k g ι i u) = ∑ c ∈ W, legAt k g (ι × K) (i, c) u := by
  rw [pull_legAt]
  have h : Finset.univ.filter (fun z : ι × K => copyMap W z = some i) =
      W.map ⟨fun c => (i, c), fun c c' h => (Prod.ext_iff.mp h).2⟩ := by
    ext z
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hz⟩
      unfold copyMap at hz
      split_ifs at hz with hc
      exact ⟨z.2, hc, Prod.ext (Option.some.inj hz).symm rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Finset.mem_univ _, if_pos hc⟩
  rw [h, Finset.sum_map]
  rfl

/-- The unit needs no layer. -/
theorem strongWeightLE_one :
    StrongWeightLE k g (1 : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) 0 := by
  intro K _ _ A hA
  unfold altSum
  simp only [map_one]
  rw [← Finset.sum_smul]
  have h : ∑ U ∈ A.powerset, (-1 : ℤ) ^ (A.card + U.card) = 0 := by
    simp_rw [pow_add]
    rw [← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card, if_neg, mul_zero]
    exact fun h => by rw [h] at hA; simp at hA
  rw [h, zero_smul]

variable {k g}

/-- The strong form is inherited by sums, with the larger of the two bounds. -/
theorem StrongWeightLE.add {x y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {r s : ℕ}
    (hx : StrongWeightLE k g x r) (hy : StrongWeightLE k g y s) :
    StrongWeightLE k g (x + y) (max r s) := by
  intro K _ _ A hA
  have h1 := hx K A (lt_of_le_of_lt (le_max_left r s) hA)
  have h2 := hy K A (lt_of_le_of_lt (le_max_right r s) hA)
  unfold altSum at h1 h2 ⊢
  beta_reduce at h1 h2 ⊢
  rw [← add_zero (0 : ⨂[k] (_ : ι × K), UniversalEnvelopingAlgebra k g)]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun U _ => by rw [map_add, zsmul_add]

/-- The strong form is inherited by multiples. -/
theorem StrongWeightLE.smul {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {r : ℕ}
    (a : k) (hx : StrongWeightLE k g x r) : StrongWeightLE k g (a • x) r := by
  intro K _ _ A hA
  have h1 := hx K A hA
  unfold altSum at h1 ⊢
  simp only [map_smul]
  simp_rw [smul_comm _ a]
  rw [← Finset.smul_sum, h1, smul_zero]

/-- Multiplying on the left by an element of `g` in one factor raises the number of layers
needed by at most one. -/
theorem StrongWeightLE.legAt_mul {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {r : ℕ}
    (hx : StrongWeightLE k g x r) (i : ι) (u : g) :
    StrongWeightLE k g (legAt k g ι i u * x) (r + 1) := by
  intro K _ _ A hA
  have key : ∀ c ∈ A, ∑ W ∈ A.powerset, (if c ∈ W then
      ((-1 : ℤ) ^ (A.card + W.card)) • pull k g (copyMap W) x else 0) = 0 := by
    intro c hc
    have h1 := hx K A (by omega)
    have h2 := hx K (A.erase c) (by rw [Finset.card_erase_of_mem hc]; omega)
    unfold altSum at h1 h2
    have hA' : A = insert c (A.erase c) := (Finset.insert_erase hc).symm
    have hins : ∀ W ∈ (A.erase c).powerset, c ∉ W := fun W hW h =>
      Finset.notMem_erase c A (Finset.mem_powerset.mp hW h)
    rw [hA', Finset.sum_powerset_insert (Finset.notMem_erase c _)] at h1 ⊢
    rw [Finset.sum_congr rfl (fun W hW => if_neg (hins W hW)), Finset.sum_const_zero, zero_add,
      Finset.sum_congr rfl (fun W hW => if_pos (Finset.mem_insert_self c W))]
    have h3 : ∑ W ∈ (A.erase c).powerset, ((-1 : ℤ) ^ ((insert c (A.erase c)).card + W.card)) •
        pull k g (copyMap W) x = 0 := by
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h2]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [Finset.card_insert_of_notMem (Finset.notMem_erase c _), ← neg_smul]
      congr 1
      ring
    rw [h3, zero_add] at h1
    exact h1
  unfold altSum
  have step : ∀ W ∈ A.powerset, ((-1 : ℤ) ^ (A.card + W.card)) •
      pull k g (copyMap W) (legAt k g ι i u * x) =
      ∑ c ∈ A, legAt k g (ι × K) (i, c) u * (if c ∈ W then
        ((-1 : ℤ) ^ (A.card + W.card)) • pull k g (copyMap W) x else 0) := by
    intro W hW
    rw [map_mul, pull_copyMap_legAt, ← mul_smul_comm, Finset.sum_mul,
      ← Finset.sum_subset (Finset.mem_powerset.mp hW)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [if_pos hc]
    · intro c _ hc
      rw [if_neg hc, mul_zero]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [← Finset.mul_sum, key c hc, mul_zero]

variable (k g)

/-- Every element of a tensor power of `U(g)` needs finitely many layers. -/
theorem exists_weightLE (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    ∃ r, WeightLE k g x r := by
  let S : Submodule k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
    { carrier := {x | ∃ r, StrongWeightLE k g x r}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨r, hr⟩ := ha
        obtain ⟨s, hs⟩ := hb
        exact ⟨max r s, hr.add hs⟩
      zero_mem' := ⟨0, by
        have h := (strongWeightLE_one k g (ι := ι)).smul (0 : k)
        rwa [zero_smul] at h⟩
      smul_mem' := fun c {a} ha => by
        obtain ⟨r, hr⟩ := ha
        exact ⟨r, hr.smul c⟩ }
  let C : Subalgebra k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
    { carrier := {y | ∀ x ∈ S, y * x ∈ S}
      mul_mem' := fun {a b} ha hb x hx => by
        rw [mul_assoc]
        exact ha _ (hb x hx)
      one_mem' := fun x hx => by rwa [one_mul]
      add_mem' := fun {a b} ha hb x hx => by
        rw [add_mul]
        exact S.add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => by
        rw [zero_mul]
        exact S.zero_mem
      algebraMap_mem' := fun c x hx => by
        rw [← Algebra.smul_def]
        exact S.smul_mem c hx }
  have hC : x ∈ C :=
    mem_of_forall_legAt k g C (fun i u y hy => by
      obtain ⟨r, hr⟩ := hy
      exact ⟨r + 1, hr.legAt_mul i u⟩) x
  have h1 : x * 1 ∈ S := hC 1 ⟨0, strongWeightLE_one k g⟩
  rw [mul_one] at h1
  obtain ⟨r, hr⟩ := h1
  exact ⟨r, hr.weightLE⟩

end Weight

section Natural

variable {g} {g' : Type v} [LieRing g'] [LieAlgebra k g'] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The map induced by a homomorphism of Lie algebras on a pure tensor. -/
theorem mapOn_tprod (f : g →ₗ⁅k⁆ g') (a : ι → UniversalEnvelopingAlgebra k g) :
    mapOn k ι f (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k fun i => lift k ((UniversalEnvelopingAlgebra.ι k).comp f) (a i) := by
  let T : (ι → UniversalEnvelopingAlgebra k g) →* (ι → UniversalEnvelopingAlgebra k g') :=
    { toFun := fun a i => lift k ((UniversalEnvelopingAlgebra.ι k).comp f) (a i)
      map_one' := funext fun i => map_one _
      map_mul' := fun a b => funext fun i => map_mul _ _ _ }
  have key : ((mapOn k ι f : _ →* _).comp (PiTensorProduct.tprodMonoidHom k)) =
      (PiTensorProduct.tprodMonoidHom k).comp T := by
    refine MonoidHom.pi_ext fun j u => ?_
    change mapOn k ι f (PiTensorProduct.tprod k (Pi.mulSingle j u)) =
      PiTensorProduct.tprod k fun i =>
        lift k ((UniversalEnvelopingAlgebra.ι k).comp f)
          (Pi.mulSingle (M := fun _ : ι => UniversalEnvelopingAlgebra k g) j u i)
    have h1 : (fun i => lift k ((UniversalEnvelopingAlgebra.ι k).comp f)
        (Pi.mulSingle (M := fun _ : ι => UniversalEnvelopingAlgebra k g) j u i)) =
        Pi.mulSingle j (lift k ((UniversalEnvelopingAlgebra.ι k).comp f) u) := by
      funext i
      by_cases hi : i = j
      · subst hi
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, map_one]
    rw [h1]
    exact mapOn_single k ι f j u
  exact DFunLike.congr_fun key a

/-- The maps induced by a homomorphism of Lie algebras commute with merging. -/
theorem mapOn_merge (f : g →ₗ⁅k⁆ g')
    (x : ⨂[k] (_ : ι × Fin 2), UniversalEnvelopingAlgebra k g) :
    mapOn k ι f (merge k g ι x) = merge k g' ι (mapOn k (ι × Fin 2) f x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, map_smul, map_smul, map_smul, merge_tprod, mapOn_tprod, mapOn_tprod,
      merge_tprod]
    congr 2
    funext i
    exact map_mul _ _ _
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The maps induced by a homomorphism of Lie algebras commute with the doubling operation. -/
theorem mapOn_adams (f : g →ₗ⁅k⁆ g') (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    mapOn k ι f (adams k g x) = adams k g' (mapOn k ι f x) := by
  rw [adams_apply, adams_apply, mapOn_merge, mapOn_pull]

end Natural

section Invariant

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The commutator with the sum of the copies of an element `x` of `g` in all factors. -/
noncomputable def adDiag (x : g) :
    (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  LinearMap.mulRight k (legSumOn k g ι Finset.univ x) -
    LinearMap.mulLeft k (legSumOn k g ι Finset.univ x)

/-- The commutator with the diagonal element, applied to an element. -/
theorem adDiag_apply (x : g) (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    adDiag k g x y =
      y * legSumOn k g ι Finset.univ x - legSumOn k g ι Finset.univ x * y :=
  rfl

/-- An element is invariant exactly when its commutators with the diagonal elements vanish. -/
theorem mem_invariantsOn_iff (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    y ∈ invariantsOn k g ι ↔ ∀ x : g, adDiag k g x y = 0 := by
  unfold invariantsOn
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h x
    rw [adDiag_apply, h _ ⟨x, rfl⟩, sub_self]
  · rintro h _ ⟨x, rfl⟩
    have h1 := h x
    rw [adDiag_apply, sub_eq_zero] at h1
    exact h1.symm

/-- The cabling maps commute with the commutators with the diagonal elements. -/
theorem pull_adDiag (f : κ → Option ι) (x : g)
    (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g f (adDiag k g x y) = adDiag k g x (pull k g f y) := by
  have hN : Commute (pull k g f y)
      (∑ c ∈ Finset.univ.filter (fun c => f c = none), legAt k g κ c x) :=
    Commute.sum_right _ _ _ fun c hc =>
      (commute_legAt_pull_of_eq_none k g f (Finset.mem_filter.mp hc).2 x y).symm
  rw [adDiag_apply, adDiag_apply, map_sub, map_mul, map_mul, legSumOn_univ_eq_add k g f x,
    mul_add, add_mul, hN.eq]
  abel

/-- Merging commutes with the commutators with the diagonal elements. -/
theorem merge_adDiag (x : g) (z : ⨂[k] (_ : ι × Fin 2), UniversalEnvelopingAlgebra k g) :
    merge k g ι (adDiag k g x z) = adDiag k g x (merge k g ι z) := by
  have hD : splitLayers k g ι (legSumOn k g (ι × Fin 2) Finset.univ x) =
      legSumOn k g ι Finset.univ x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] legSumOn k g ι Finset.univ x := by
    rw [legSumOn_apply, legSumOn_apply, map_sum, Fintype.sum_prod_type, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two, legAt_apply, legAt_apply, splitLayers_single, splitLayers_single,
      layerHom_zero, layerHom_one, legAt_apply]
  have key : ∀ w : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) ⊗[k]
      (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g),
      LinearMap.mul' k _ (w * (legSumOn k g ι Finset.univ x ⊗ₜ[k] 1 +
          1 ⊗ₜ[k] legSumOn k g ι Finset.univ x) -
        (legSumOn k g ι Finset.univ x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] legSumOn k g ι Finset.univ x) * w) =
      LinearMap.mul' k _ w * legSumOn k g ι Finset.univ x -
        legSumOn k g ι Finset.univ x * LinearMap.mul' k _ w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_sub, map_add, map_add, LinearMap.mul'_apply,
        LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply]
      simp only [mul_one, one_mul, mul_assoc]
      abel
    | add w w' hw hw' =>
      generalize (legSumOn k g ι Finset.univ x ⊗ₜ[k]
        (1 : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) +
        (1 : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) ⊗ₜ[k]
          legSumOn k g ι Finset.univ x) = E at hw hw' ⊢
      have e : (w + w') * E - E * (w + w') = (w * E - E * w) + (w' * E - E * w') := by
        rw [add_mul, mul_add]
        abel
      rw [e, map_add, hw, hw', map_add, add_mul, mul_add]
      abel
  rw [adDiag_apply, adDiag_apply, merge_apply, merge_apply, map_sub, map_mul, map_mul, hD, key]

/-- The doubling operation commutes with the commutators with the diagonal elements. -/
theorem adams_adDiag (x : g) (y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    adams k g (adDiag k g x y) = adDiag k g x (adams k g y) := by
  rw [adams_apply, adams_apply, pull_adDiag, merge_adDiag]

end Invariant

end UniversalEnvelopingAlgebra
