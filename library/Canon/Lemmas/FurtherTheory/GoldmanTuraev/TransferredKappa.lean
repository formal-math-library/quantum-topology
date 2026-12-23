/-
The double bracket and the self-intersection map transferred to series.
-/
import Canon.GoldmanTuraev.CyclicSeries
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.AugmentationFiltration
import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# The transferred double bracket and self-intersection map

An expansion `θ` of a planar surface, with `θ(γᵢ) = 1 + xᵢ` up to longer words, carries the double
bracket `κ` of loops to one bilinear operation of degree `-1` on series, and the self-intersection
map `μ` to one linear map of degree `-1`.

## Main results

* `FurtherTheory.existsUnique_transferredKappa`, `FurtherTheory.existsUnique_transferredMu`
-/

open KV GradedCompletion

noncomputable section

namespace FurtherTheory

section Rules

variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- The bilinear extension of a map of pairs of group elements to the group algebra. -/
def bilinearExtension (k : G → G → MonoidAlgebra K (G × G)) :
    MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G →ₗ[K] MonoidAlgebra K (G × G) :=
  (MonoidAlgebra.basis G K).constr K fun x => (MonoidAlgebra.basis G K).constr K (k x)

theorem bilinearExtension_of (k : G → G → MonoidAlgebra K (G × G)) (x y : G) :
    bilinearExtension k (MonoidAlgebra.of K G x) (MonoidAlgebra.of K G y) = k x y := by
  rw [bilinearExtension, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis]

/-- Multiplying all pairs of a combination from both sides. -/
theorem ofCoeff_mapDomain_mul {f : G × G → G × G} {z z' : G × G}
    (hf : ∀ q, f q = z * q * z') (m : G × G →₀ K) :
    MonoidAlgebra.ofCoeff (Finsupp.mapDomain f m) = MonoidAlgebra.of K (G × G) z *
      MonoidAlgebra.ofCoeff m * MonoidAlgebra.of K (G × G) z' := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, MonoidAlgebra.ofCoeff_add, ha, hb, MonoidAlgebra.ofCoeff_add,
      mul_add, add_mul]
  | single q r =>
    rw [Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single, MonoidAlgebra.ofCoeff_single, hf,
      ← MonoidAlgebra.smul_of, ← MonoidAlgebra.smul_of, mul_smul_comm, smul_mul_assoc, map_mul,
      map_mul]

variable {k : G → G → MonoidAlgebra K (G × G)}

/-- The first product rule, with an element of the group algebra as second factor. -/
theorem bilinearExtension_of_mul_left
    (hl : ∀ x y z, k (x * y) z = k x z * MonoidAlgebra.of K (G × G) (y, 1) +
      MonoidAlgebra.of K (G × G) (1, x) * k y z) (g : G) (b c : MonoidAlgebra K G) :
    bilinearExtension k (MonoidAlgebra.of K G g * b) c =
      bilinearExtension k (MonoidAlgebra.of K G g) c * MonoidAlgebra.lift K
        (MonoidAlgebra K (G × G)) G ((MonoidAlgebra.of K (G × G)).comp (MonoidHom.inl G G)) b +
      MonoidAlgebra.of K (G × G) (1, g) * bilinearExtension k b c := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' hb hb' =>
    rw [mul_add, map_add, LinearMap.add_apply, hb, hb', map_add, map_add, LinearMap.add_apply,
      mul_add, mul_add]
    abel
  | single h r =>
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add c c' hc hc' =>
      rw [map_add, map_add, map_add, hc, hc', add_mul, mul_add]
      abel
    | single z s =>
      rw [← MonoidAlgebra.smul_of, ← MonoidAlgebra.smul_of, mul_smul_comm, ← map_mul]
      simp only [map_smul, LinearMap.smul_apply, bilinearExtension_of, hl, MonoidAlgebra.lift_of,
        smul_mul_assoc, mul_smul_comm, smul_add]
      rw [smul_comm r s]
      rfl

/-- The second product rule, with an element of the group algebra as second factor. -/
theorem bilinearExtension_of_mul_right
    (hr : ∀ x y z, k x (y * z) = k x y * MonoidAlgebra.of K (G × G) (1, z) +
      MonoidAlgebra.of K (G × G) (y, 1) * k x z) (g h : G) (c : MonoidAlgebra K G) :
    bilinearExtension k (MonoidAlgebra.of K G g) (MonoidAlgebra.of K G h * c) =
      k g h * MonoidAlgebra.lift K
        (MonoidAlgebra K (G × G)) G ((MonoidAlgebra.of K (G × G)).comp (MonoidHom.inr G G)) c +
      MonoidAlgebra.of K (G × G) (h, 1) * bilinearExtension k (MonoidAlgebra.of K G g) c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [mul_add, map_add, hc, hc', map_add, map_add, mul_add, mul_add]
    abel
  | single z s =>
    rw [← MonoidAlgebra.smul_of, mul_smul_comm, ← map_mul]
    simp only [map_smul, bilinearExtension_of, hr, MonoidAlgebra.lift_of, mul_smul_comm, smul_add]
    rfl

variable (hl : ∀ x y z, k (x * y) z = k x z * MonoidAlgebra.of K (G × G) (y, 1) +
    MonoidAlgebra.of K (G × G) (1, x) * k y z)
  (hr : ∀ x y z, k x (y * z) = k x y * MonoidAlgebra.of K (G × G) (1, z) +
    MonoidAlgebra.of K (G × G) (y, 1) * k x z)

include hl hr

/-- If the values at generators lie in the augmentation ideal, all values do. -/
theorem mem_augmentationPower_one_of_rules {X : Type*} {γ : X → G}
    (hγ : Function.Surjective (FreeGroup.lift γ))
    (h : ∀ i j, k (γ i) (γ j) ∈ augmentationPower K (G × G) 1) (x y : G) :
    k x y ∈ augmentationPower K (G × G) 1 := by
  have hmulr : ∀ {a b : MonoidAlgebra K (G × G)}, a ∈ augmentationPower K (G × G) 1 →
      a * b ∈ augmentationPower K (G × G) 1 := fun {a b} ha =>
    mul_mem_augmentationPower (q := 0) ha trivial
  have hmull : ∀ {a b : MonoidAlgebra K (G × G)}, b ∈ augmentationPower K (G × G) 1 →
      a * b ∈ augmentationPower K (G × G) 1 := fun {a b} hb => mul_mem_augmentationPower_right a hb
  have one_left : ∀ z, k 1 z = 0 := fun z => by
    have e := hl 1 1 z
    rwa [mul_one, show ((1 : G), (1 : G)) = 1 from rfl, map_one, mul_one, one_mul,
      left_eq_add] at e
  have one_right : ∀ z, k z 1 = 0 := fun z => by
    have e := hr z 1 1
    rwa [mul_one, show ((1 : G), (1 : G)) = 1 from rfl, map_one, mul_one, one_mul,
      left_eq_add] at e
  have cancel : ∀ {a : MonoidAlgebra K (G × G)} {z : G × G},
      a * MonoidAlgebra.of K (G × G) z ∈ augmentationPower K (G × G) 1 →
        a ∈ augmentationPower K (G × G) 1 := fun {a z} h => by
    have e := hmulr (b := MonoidAlgebra.of K (G × G) z⁻¹) h
    rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at e
  have inv_left : ∀ {x z}, k x z ∈ augmentationPower K (G × G) 1 →
      k x⁻¹ z ∈ augmentationPower K (G × G) 1 := fun {x z} h => by
    have e := hl x⁻¹ x z
    rw [inv_mul_cancel, one_left] at e
    exact cancel (eq_neg_of_add_eq_zero_left e.symm ▸ neg_mem (hmull h))
  have inv_right : ∀ {x z}, k z x ∈ augmentationPower K (G × G) 1 →
      k z x⁻¹ ∈ augmentationPower K (G × G) 1 := fun {x z} h => by
    have e := hr z x⁻¹ x
    rw [inv_mul_cancel, one_right] at e
    exact cancel (eq_neg_of_add_eq_zero_left e.symm ▸ neg_mem (hmull h))
  obtain ⟨x, rfl⟩ := hγ x
  obtain ⟨y, rfl⟩ := hγ y
  induction x using FreeGroup.induction_on with
  | C1 => rw [map_one, one_left]; exact zero_mem _
  | mul a b ha hb => rw [map_mul, hl]; exact add_mem (hmulr ha) (hmull hb)
  | inv_of i ih => rw [map_inv]; exact inv_left ih
  | of i =>
    rw [FreeGroup.lift_apply_of]
    induction y using FreeGroup.induction_on with
    | C1 => rw [map_one, one_right]; exact zero_mem _
    | mul a b ha hb => rw [map_mul, hr]; exact add_mem (hmulr ha) (hmull hb)
    | inv_of j ih => rw [map_inv]; exact inv_right ih
    | of j => rw [FreeGroup.lift_apply_of]; exact h i j

omit hl in
/-- With a group element as first argument the double bracket keeps the index. -/
theorem bilinearExtension_of_mem (h : ∀ x y, k x y ∈ augmentationPower K (G × G) 1) (g : G) {q : ℕ}
    {b : MonoidAlgebra K G} (hb : b ∈ augmentationPower K G q) :
    bilinearExtension k (MonoidAlgebra.of K G g) b ∈ augmentationPower K (G × G) q := by
  induction q generalizing b with
  | zero => trivial
  | succ q ih =>
    induction hb using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a a' _ _ iha iha' => rw [map_add]; exact add_mem iha iha'
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨h', a, ha, rfl⟩ := ha
      have e := of_sub_one_mul_mem (h', (1 : G)) (ih ha)
      rw [sub_mul, one_mul] at e
      rw [sub_mul, one_mul, map_sub, bilinearExtension_of_mul_right hr, add_sub_assoc]
      exact add_mem (add_comm 1 q ▸ mul_mem_augmentationPower (h g h')
        (lift_of_mem_augmentationPower _ ha)) e

/-- **The degree of the double bracket**: it lowers the total index in the augmentation filtration
by at most one. -/
theorem bilinearExtension_mem (h : ∀ x y, k x y ∈ augmentationPower K (G × G) 1) {p q : ℕ}
    {a b : MonoidAlgebra K G} (ha : a ∈ augmentationPower K G p)
    (hb : b ∈ augmentationPower K G q) :
    bilinearExtension k a b ∈ augmentationPower K (G × G) (p + q - 1) := by
  induction p generalizing a with
  | zero =>
    refine augmentationPower_antitone (by omega : 0 + q - 1 ≤ q) ?_
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add a a' ih ih' => rw [map_add]; exact add_mem (ih trivial) (ih' trivial)
    | single g r =>
      rw [← MonoidAlgebra.smul_of, map_smul]
      exact Submodule.smul_mem _ r (bilinearExtension_of_mem hr h g hb)
  | succ p ih =>
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a a' _ _ iha iha' => rw [map_add]; exact add_mem iha iha'
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨g, a, ha, rfl⟩ := ha
      have e := of_sub_one_mul_mem ((1 : G), g) (ih ha)
      rw [sub_mul, one_mul] at e
      rw [sub_mul, one_mul, map_sub, LinearMap.sub_apply, bilinearExtension_of_mul_left hl,
        add_sub_assoc]
      exact add_mem (augmentationPower_antitone (by omega : p + 1 + q - 1 ≤ q + p)
        (mul_mem_augmentationPower (bilinearExtension_of_mem hr h g hb)
          (lift_of_mem_augmentationPower _ ha))) (augmentationPower_antitone (by omega) e)

end Rules

section Evaluation

variable {K : Type*} [Field K] {X : Type*} {G : Type*} [Group G] {θ : G →* Ass K X}

/-- The coefficient at a pair of words of the values of an expansion on both factors. -/
def pairValue (θ : G →* Ass K X) (u v : List X) : MonoidAlgebra K (G × G) →ₗ[K] K :=
  (MonoidAlgebra.basis (G × G) K).constr K fun z => Ass.coeff u (θ z.1) * Ass.coeff v (θ z.2)

theorem pairValue_of (u v : List X) (z : G × G) :
    pairValue θ u v (MonoidAlgebra.of K (G × G) z) =
      Ass.coeff u (θ z.1) * Ass.coeff v (θ z.2) := by
  rw [pairValue, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]

theorem pairValue_of_mul (u v : List X) (z : G × G) (w : MonoidAlgebra K (G × G)) :
    pairValue θ u v (MonoidAlgebra.of K (G × G) z * w) =
      ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
        Ass.coeff (u.take i) (θ z.1) * Ass.coeff (v.take j) (θ z.2) *
          pairValue θ (u.drop i) (v.drop j) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w w' hw hw' => simp only [mul_add, map_add, hw, hw', Finset.sum_add_distrib]
  | single y r =>
    rw [← MonoidAlgebra.smul_of, mul_smul_comm, ← map_mul, map_smul, pairValue_of, Prod.fst_mul,
      Prod.snd_mul, θ.map_mul, θ.map_mul, Ass.coeff_mul, Ass.coeff_mul, Finset.sum_mul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, pairValue_of, smul_eq_mul, smul_eq_mul]
    ring

/-- The step `m` of the augmentation filtration has no coefficient at pairs of words of total
length below `m`. -/
theorem pairValue_eq_zero (h1 : ∀ g, Ass.coeff [] (θ g) = 1) {m : ℕ}
    {w : MonoidAlgebra K (G × G)} (hw : w ∈ augmentationPower K (G × G) m) {u v : List X}
    (h : u.length + v.length < m) : pairValue θ u v w = 0 := by
  induction m generalizing w u v with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    induction hw using Submodule.span_induction with
    | zero => rw [map_zero]
    | add a a' _ _ iha iha' => rw [map_add, iha, iha', add_zero]
    | smul r a _ iha => rw [map_smul, iha, smul_zero]
    | mem a ha =>
      obtain ⟨z, a, ha, rfl⟩ := ha
      have hz : ∀ i j, i ≤ u.length → j ≤ v.length → 0 < i + j →
          pairValue θ (u.drop i) (v.drop j) a = 0 := fun i j hi hj hij =>
        ih ha (by rw [List.length_drop, List.length_drop]; omega)
      rw [sub_mul, one_mul, map_sub, pairValue_of_mul, Finset.sum_eq_single 0,
        Finset.sum_eq_single 0, List.take_zero, List.take_zero, h1, h1, List.drop_zero,
        List.drop_zero, one_mul, one_mul, sub_self]
      · intro j hj hne
        rw [hz 0 j (Nat.zero_le _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h
      · intro i hi hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hz i j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

end Evaluation

section Loops

variable {K : Type*} [Field K] {X : Type*} [DecidableEq X] {G : Type*} [Group G]
  {θ : G →* Ass K X} {C : Type*} {cl : G → C} {f : C → CyclicSeries K X}

/-- The coefficient at a cyclic word and a word of a combination of pairs of a class and a group
element. -/
def loopValue (θ : G →* Ass K X) (f : C → CyclicSeries K X) (c : Cycle X) (v : List X) :
    (C × G →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun q => f q.1 c * Ass.coeff v (θ q.2)

omit [DecidableEq X] in
theorem loopValue_mapDomain_mul_right (c : Cycle X) (v : List X) (g : G) (m : C × G →₀ K) :
    loopValue θ f c v (Finsupp.mapDomain (fun q => (q.1, q.2 * g)) m) =
      ∑ j ∈ Finset.range (v.length + 1),
        loopValue θ f c (v.take j) m * Ass.coeff (v.drop j) (θ g) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    simp only [map_add, add_mul]
  | single q r =>
    rw [Finsupp.mapDomain_single, loopValue, Finsupp.linearCombination_single, θ.map_mul,
      Ass.coeff_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [loopValue, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]
    ring

omit [DecidableEq X] in
theorem loopValue_mapDomain_mul_left (c : Cycle X) (v : List X) (g : G) (m : C × G →₀ K) :
    loopValue θ f c v (Finsupp.mapDomain (fun q => (q.1, g * q.2)) m) =
      ∑ j ∈ Finset.range (v.length + 1),
        Ass.coeff (v.take j) (θ g) * loopValue θ f c (v.drop j) m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    simp only [map_add, mul_add]
  | single q r =>
    rw [Finsupp.mapDomain_single, loopValue, Finsupp.linearCombination_single, θ.map_mul,
      Ass.coeff_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [loopValue, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]
    ring

theorem loopValue_mapDomain_class (hf : ∀ g, f (cl g) = Ass.cyclicClass (θ g)) (c : Cycle X)
    (v : List X) (m : G × G →₀ K) :
    loopValue θ f c v (Finsupp.mapDomain (fun q => (cl q.1, q.2)) m) =
      ∑ w ∈ c.lists.toFinset, pairValue θ w v (MonoidAlgebra.ofCoeff m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    simp only [MonoidAlgebra.ofCoeff_add, map_add]
  | single q r =>
    rw [Finsupp.mapDomain_single, loopValue, Finsupp.linearCombination_single, hf,
      Ass.cyclicClass_apply, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [MonoidAlgebra.ofCoeff_single, ← MonoidAlgebra.smul_of, map_smul, pairValue_of]

variable {κ : G → G → (G × G →₀ K)} {μ : G → (C × G →₀ K)}

/-- The linear extension of `μ` to the group algebra lowers the index in the augmentation filtration
by at most one. -/
theorem loopExtension_eq_zero (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (hf : ∀ g, f (cl g) = Ass.cyclicClass (θ g))
    (hκ : ∀ g {q : ℕ} {b : MonoidAlgebra K G}, b ∈ augmentationPower K G q →
      bilinearExtension (fun x y => MonoidAlgebra.ofCoeff (κ x y)) (MonoidAlgebra.of K G g) b ∈
        augmentationPower K (G × G) q)
    (hμ : ∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
        Finsupp.mapDomain (fun q => (cl q.1, q.2)) (κ x y)) {p : ℕ} {a : MonoidAlgebra K G}
    (ha : a ∈ augmentationPower K G p) {c : Cycle X} {v : List X}
    (h : c.length + v.length + 1 < p) :
    (MonoidAlgebra.basis G K).constr K (fun x => loopValue θ f c v (μ x)) a = 0 := by
  set M := fun (c : Cycle X) (v : List X) =>
    (MonoidAlgebra.basis G K).constr K (fun x => loopValue θ f c v (μ x)) with hM
  have hof : ∀ c v g, M c v (MonoidAlgebra.of K G g) = loopValue θ f c v (μ g) := fun c v g => by
    rw [hM, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply]
    exact Module.Basis.constr_basis ..
  have hrule : ∀ (v : List X) (g : G) (b : MonoidAlgebra K G), M c v (MonoidAlgebra.of K G g * b) =
      ∑ j ∈ Finset.range (v.length + 1), loopValue θ f c (v.take j) (μ g) *
        Ass.coeff (v.drop j) (MonoidAlgebra.lift K (Ass K X) G θ b) +
      ∑ j ∈ Finset.range (v.length + 1), Ass.coeff (v.take j) (θ g) * M c (v.drop j) b +
      ∑ w ∈ c.lists.toFinset, pairValue θ w v
        (bilinearExtension (fun x y => MonoidAlgebra.ofCoeff (κ x y))
          (MonoidAlgebra.of K G g) b) := fun v g b => by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      rw [mul_add, map_add, hb, hb']
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      abel
    | single y r =>
      rw [← MonoidAlgebra.smul_of, mul_smul_comm, ← map_mul, map_smul, hof, hμ, map_add, map_add,
        loopValue_mapDomain_mul_right, loopValue_mapDomain_mul_left, loopValue_mapDomain_class hf,
        smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      simp only [map_smul, MonoidAlgebra.lift_of, bilinearExtension_of, hof, smul_eq_mul,
        mul_left_comm]
  show M c v a = 0
  induction p generalizing a v with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ p ih =>
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero]
    | add a a' _ _ iha iha' => rw [map_add, iha, iha', add_zero]
    | smul r a _ iha => rw [map_smul, iha, smul_zero]
    | mem a ha =>
      obtain ⟨g, a, ha, rfl⟩ := ha
      have e1 : ∀ j, Ass.coeff (v.drop j) (MonoidAlgebra.lift K (Ass K X) G θ a) = 0 := fun j =>
        Ass.mem_degreeGE_iff_coeff.1 (lift_mem_degreeGE h1 ha) _ (by
          rw [List.length_drop]; omega)
      have e2 : ∀ j ∈ Finset.range (v.length + 1), j ≠ 0 →
          Ass.coeff (v.take j) (θ g) * M c (v.drop j) a = 0 := fun j hj hj0 => by
        have hj' := Finset.mem_range.1 hj
        rw [ih ha (by rw [List.length_drop]; omega), mul_zero]
      have e3 : ∀ w ∈ c.lists.toFinset, pairValue θ w v
          (bilinearExtension (fun x y => MonoidAlgebra.ofCoeff (κ x y))
            (MonoidAlgebra.of K G g) a) = 0 := fun w hw => by
        have hw' : w.length = c.length := by
          rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
        exact pairValue_eq_zero h1 (hκ g ha) (by omega)
      rw [sub_mul, one_mul, map_sub, hrule, Finset.sum_eq_zero e3, Finset.sum_eq_single 0 e2
        fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h, List.take_zero, List.drop_zero, h1]
      simp [e1]

end Loops

section Surface

open GoldmanTuraev (PlanarSurface)

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)}

/-- The values of a group-like expansion have constant term `1`. -/
theorem coeff_nil_of_exp (hexp : ∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u) (α : P.Pi) :
    Ass.coeff [] (θ α) = 1 := by
  obtain ⟨u, -, e⟩ := hexp α
  simp [e, Ass.coeff_exp, Ass.coeff_one]

/-- The loop `γᵢ` goes to `1 + xᵢ` up to longer words. -/
theorem sub_one_sub_gen_mem (hexp : ∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u)
    (hlin : ∀ i j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0) (i : Fin n) :
    θ (γ i) - 1 - Ass.gen i ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2 := by
  refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
  rcases w with - | ⟨y, - | ⟨z, w⟩⟩
  · simp [coeff_nil_of_exp hexp, Ass.coeff_one, Ass.coeff_gen]
  · simp [hlin, Ass.coeff_one, Ass.coeff_gen, eq_comm]
  · simp at hw

variable (hγ : P.IsStandardSystem γ) (h1 : ∀ α, Ass.coeff [] (θ α) = 1)
  (h2 : ∀ i, θ (γ i) - 1 - Ass.gen i ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2)
  {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
  (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
    Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
  (hof : ∀ i j, κ (γ i) (γ j) =
    if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
    else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
      Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
    else 0)

omit [CharZero K] in
include hγ hl hr hof in
/-- The double bracket of loops as a map to the group algebra of the square: its product rules, and
its values lie in the augmentation ideal. -/
theorem kappa_rules :
    (∀ x y z, MonoidAlgebra.ofCoeff (κ (x * y) z) =
      MonoidAlgebra.ofCoeff (κ x z) * MonoidAlgebra.of K (P.Pi × P.Pi) (y, 1) +
        MonoidAlgebra.of K (P.Pi × P.Pi) (1, x) * MonoidAlgebra.ofCoeff (κ y z)) ∧
    (∀ x y z, MonoidAlgebra.ofCoeff (κ x (y * z)) =
      MonoidAlgebra.ofCoeff (κ x y) * MonoidAlgebra.of K (P.Pi × P.Pi) (1, z) +
        MonoidAlgebra.of K (P.Pi × P.Pi) (y, 1) * MonoidAlgebra.ofCoeff (κ x z)) ∧
    ∀ x y, MonoidAlgebra.ofCoeff (κ x y) ∈ augmentationPower K (P.Pi × P.Pi) 1 := by
  have hl' : ∀ x y z, MonoidAlgebra.ofCoeff (κ (x * y) z) =
      MonoidAlgebra.ofCoeff (κ x z) * MonoidAlgebra.of K (P.Pi × P.Pi) (y, 1) +
        MonoidAlgebra.of K (P.Pi × P.Pi) (1, x) * MonoidAlgebra.ofCoeff (κ y z) := fun x y z => by
    rw [hl, MonoidAlgebra.ofCoeff_add, ofCoeff_mapDomain_mul (z := 1) (z' := (y, 1)),
      ofCoeff_mapDomain_mul (z := (1, x)) (z' := 1), map_one, one_mul, mul_one]
    · exact fun q => by simp [Prod.ext_iff]
    · exact fun q => by simp [Prod.ext_iff]
  have hr' : ∀ x y z, MonoidAlgebra.ofCoeff (κ x (y * z)) =
      MonoidAlgebra.ofCoeff (κ x y) * MonoidAlgebra.of K (P.Pi × P.Pi) (1, z) +
        MonoidAlgebra.of K (P.Pi × P.Pi) (y, 1) * MonoidAlgebra.ofCoeff (κ x z) := fun x y z => by
    rw [hr, MonoidAlgebra.ofCoeff_add, ofCoeff_mapDomain_mul (z := 1) (z' := (1, z)),
      ofCoeff_mapDomain_mul (z := (y, 1)) (z' := 1), map_one, one_mul, mul_one]
    · exact fun q => by simp [Prod.ext_iff]
    · exact fun q => by simp [Prod.ext_iff]
  refine ⟨hl', hr', mem_augmentationPower_one_of_rules hl' hr' hγ.1.2 fun i j => ?_⟩
  have hone : ∀ z : P.Pi × P.Pi, MonoidAlgebra.single z (1 : K) - 1 ∈
      augmentationPower K (P.Pi × P.Pi) 1 := fun z => of_sub_one_mem z
  rw [hof]
  split_ifs
  · rw [MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_single, MonoidAlgebra.ofCoeff_single,
      ← sub_sub_sub_cancel_right _ _ 1]
    exact sub_mem (hone _) (hone _)
  · have e : ∀ a b c d : MonoidAlgebra K (P.Pi × P.Pi),
        a + b - c - d = (a - 1) + (b - 1) - (c - 1) - (d - 1) := fun a b c d => by abel
    rw [MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_add, e]
    exact sub_mem (sub_mem (add_mem (hone _) (hone _)) (hone _)) (hone _)
  · exact zero_mem _

omit [CharZero K] in
include hγ h1 h2 hl hr hof in
/-- **The transferred double bracket**: exactly one bilinear operation on series corresponds to `κ`
under the expansion `θ` and has degree `-1`. -/
theorem existsUnique_transferredKappa :
    ∃! T : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K),
      (∀ x y u v, T (θ x) (θ y) (u, v) =
        (κ x y).sum fun gh c => c * (Ass.coeff u (θ gh.1) * Ass.coeff v (θ gh.2))) ∧
      ∀ p q a b, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
        (∀ w : List (Fin n), w.length < q → Ass.coeff w b = 0) →
          ∀ u v, u.length + v.length + 1 < p + q → T a b (u, v) = 0 := by
  obtain ⟨hl', hr', hκ⟩ := kappa_rules hγ hl hr hof
  choose Φ hΦ hΦ' using fun uv : List (Fin n) × List (Fin n) =>
    exists_bilinear_extension (N := uv.1.length + uv.2.length + 1)
      (β := (bilinearExtension fun x y => MonoidAlgebra.ofCoeff (κ x y)).compr₂
        (pairValue θ uv.1 uv.2)) hγ.1.2 h1 h2 fun p q hpq a ha b hb =>
          pairValue_eq_zero h1 (bilinearExtension_mem hl' hr' hκ ha hb) (by omega)
  have hval : ∀ uv x y, Φ uv (θ x) (θ y) = (κ x y).sum fun gh c =>
      c * (Ass.coeff uv.1 (θ gh.1) * Ass.coeff uv.2 (θ gh.2)) := fun uv x y => by
    have e := hΦ uv (MonoidAlgebra.of K P.Pi x) (MonoidAlgebra.of K P.Pi y)
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, LinearMap.compr₂_apply,
      bilinearExtension_of] at e
    rw [e, pairValue, Module.Basis.constr_apply]
    rfl
  refine existsUnique_of_exists_of_unique ⟨LinearMap.mk₂ K (fun a b uv => Φ uv a b)
    (fun a a' b => funext fun uv => by
      rw [map_add, LinearMap.add_apply]; rfl) (fun r a b => funext fun uv => by
      rw [map_smul, LinearMap.smul_apply]; rfl) (fun a b b' => funext fun uv => by
      rw [map_add]; rfl) (fun r a b => funext fun uv => by rw [map_smul]; rfl),
    fun x y u v => hval (u, v) x y, fun p q a b ha hb u v h => hΦ' (u, v) p q h a
      (Ass.mem_degreeGE_iff_coeff.2 ha) b (Ass.mem_degreeGE_iff_coeff.2 hb)⟩
    fun T T' hT hT' => LinearMap.ext₂ fun a b => funext fun uv => ?_
  have key : T.compr₂ (LinearMap.proj uv) = T'.compr₂ (LinearMap.proj uv) := by
    refine eq_of_forall_apply_eq (m := uv.1.length + uv.2.length + 2) h1 h2 (fun x =>
      eq_of_forall_apply_eq (m := uv.1.length + uv.2.length + 2) h1 h2 (fun y => ?_)
        fun b hb => ?_) fun a ha => LinearMap.ext fun b => ?_
    · exact (hT.1 x y uv.1 uv.2).trans (hT'.1 x y uv.1 uv.2).symm
    · have hb' := Ass.mem_degreeGE_iff_coeff.1 hb
      exact (hT.2 0 _ (θ x) b (fun w hw => absurd hw (Nat.not_lt_zero _)) hb' uv.1 uv.2
        (by omega)).trans (hT'.2 0 _ (θ x) b (fun w hw => absurd hw (Nat.not_lt_zero _)) hb' uv.1
          uv.2 (by omega)).symm
    · have ha' := Ass.mem_degreeGE_iff_coeff.1 ha
      exact (hT.2 _ 0 a b ha' (fun w hw => absurd hw (Nat.not_lt_zero _)) uv.1 uv.2
        (by omega)).trans (hT'.2 _ 0 a b ha' (fun w hw => absurd hw (Nat.not_lt_zero _)) uv.1 uv.2
          (by omega)).symm
  exact LinearMap.congr_fun₂ key a b

omit [CharZero K] in
include hγ h1 h2 hl hr hof in
/-- **The transferred self-intersection map**: exactly one linear map on series corresponds to `μ`
under the expansion `θ` and the map `f` of free classes that it induces, and has degree `-1`. -/
theorem existsUnique_transferredMu {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (hf : ∀ α, f (P.classOf α) = Ass.cyclicClass (θ α))
    {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}
    (hμ : ∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
        Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) :
    ∃! T : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K),
      (∀ x c v, T (θ x) (c, v) = (μ x).sum fun q r => r * (f q.1 c * Ass.coeff v (θ q.2))) ∧
      ∀ p a, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
        ∀ (c : Cycle (Fin n)) (v : List (Fin n)), c.length + v.length + 1 < p → T a (c, v) = 0 := by
  obtain ⟨-, hr', hκ⟩ := kappa_rules hγ hl hr hof
  choose Φ hΦ hΦ' using fun cv : Cycle (Fin n) × List (Fin n) =>
    exists_extension (m := cv.1.length + cv.2.length + 2)
      (φ := (MonoidAlgebra.basis P.Pi K).constr K fun x => loopValue θ f cv.1 cv.2 (μ x))
      hγ.1.2 h1 h2 fun a ha => loopExtension_eq_zero h1 hf
        (fun g _ _ hb => bilinearExtension_of_mem hr' hκ g hb) hμ ha (by omega)
  have hval : ∀ cv x, Φ cv (θ x) =
      (μ x).sum fun q r => r * (f q.1 cv.1 * Ass.coeff cv.2 (θ q.2)) := fun cv x => by
    have e := hΦ cv (MonoidAlgebra.of K P.Pi x)
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.constr_basis, loopValue, Finsupp.linearCombination_apply] at e
    exact e
  refine existsUnique_of_exists_of_unique ⟨LinearMap.pi Φ, fun x c v => hval (c, v) x,
    fun p a ha c v h => hΦ' (c, v) a (Ass.mem_degreeGE_iff_coeff.2 fun w hw => ha w (by
      simp only at hw; omega))⟩ fun T T' hT hT' => LinearMap.ext fun a => funext fun cv => ?_
  have key : LinearMap.proj cv ∘ₗ T = LinearMap.proj cv ∘ₗ T' :=
    eq_of_forall_apply_eq (m := cv.1.length + cv.2.length + 2) h1 h2
      (fun x => (hT.1 x cv.1 cv.2).trans (hT'.1 x cv.1 cv.2).symm) fun b hb => by
        have hb' := Ass.mem_degreeGE_iff_coeff.1 hb
        exact (hT.2 _ b hb' cv.1 cv.2 (by omega)).trans (hT'.2 _ b hb' cv.1 cv.2 (by omega)).symm
  exact LinearMap.congr_fun key a

end Surface

end FurtherTheory

end
