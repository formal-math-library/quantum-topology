/-
Invariance and multiplicativity of the homotopy weight and the homotopy cardinality.
-/
import Canon.Topology.Homotopy.HomotopyCardinality
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.HomotopyGroup.Contractible
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Topology.Homotopy.Equiv

/-!
# The homotopy weight: invariance and products

The weight of a space at a point depends only on the path component of the point.  The weight,
π-finiteness and the weighted sums over path components are invariant under maps that are
bijective on all homotopy groups, so under homotopy equivalences and homeomorphisms, and they are
multiplicative in products.

## Main results

* `HomotopyFinite.weightSum`: the sum of a function on path components against the weights.
* `HomotopyFinite.isPiBijective_of_homotopyEquiv`, `HomotopyFinite.weightSum_comp_pi0Map`:
  invariance.
* `HomotopyFinite.weightSum_prod`: products.
-/

open DeltaGeneratedQuillen Topology
open scoped unitInterval Topology.Homotopy ContinuousMap

noncomputable section

namespace HomotopyFinite

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The weight does not change along a path. -/
theorem homotopyWeight_eq_of_joined {x x' : X} (h : Joined x x') :
    homotopyWeight X x = homotopyWeight X x' :=
  finprod_congr fun i => by rw [Nat.card_congr (transportMulEquiv h.somePath i).toEquiv]

/-- The weight at the chosen point of the component of `x` is the weight at `x`. -/
theorem homotopyWeight_out (x : X) :
    homotopyWeight X (ZerothHomotopy.mk x).out = homotopyWeight X x :=
  homotopyWeight_eq_of_joined (Quotient.mk_out (s := pathSetoid X) x)

/-- A finite groupoid is one of every higher degree. -/
theorem isFiniteGroupoid_mono {m n : ℕ} (h : IsFiniteGroupoid m X) (hmn : m ≤ n) :
    IsFiniteGroupoid n X :=
  ⟨fun k x hk => h.subsingleton_homotopyGroup k x (hmn.trans_lt hk), h.finite_zerothHomotopy,
    h.finite_homotopyGroup⟩

/-- Above the degree of a finite groupoid the groups have one element. -/
theorem card_homotopyGroup_eq_one {n i : ℕ} (h : IsFiniteGroupoid n X) (x : X) (hi : n ≤ i) :
    Nat.card (π_ (i + 1) X x) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨h.subsingleton_homotopyGroup (i + 1) x (Nat.lt_succ_of_le hi), ⟨1⟩⟩

/-- The order of a group of positive degree of a finite groupoid is non-zero. -/
theorem card_homotopyGroup_ne_zero {n : ℕ} (h : IsFiniteGroupoid n X) (x : X) (i : ℕ) :
    Nat.card (π_ (i + 1) X x) ≠ 0 := by
  have := h.finite_homotopyGroup (i + 1) x i.succ_pos
  exact Nat.card_pos.ne'

/-- On a π-finite space only finitely many groups at a point are non-trivial. -/
theorem finite_setOf_card_ne_one (h : HasFiniteTotalHomotopy X) (x : X) :
    {i : ℕ | Nat.card (π_ (i + 1) X x) ≠ 1}.Finite := by
  obtain ⟨n, hn⟩ := h
  exact (Set.finite_lt_nat n).subset fun i hi =>
    Nat.lt_of_not_le fun hle => hi (card_homotopyGroup_eq_one hn x hle)

/-- The weight as a finite product. -/
theorem homotopyWeight_eq_prod {n N : ℕ} (h : IsFiniteGroupoid n X) (hN : n ≤ N) (x : X) :
    homotopyWeight X x =
      ∏ i ∈ Finset.range N, (Nat.card (π_ (i + 1) X x) : ℚ) ^ ((-1 : ℤ) ^ (i + 1)) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  refine Nat.lt_of_not_le fun hle => hi ?_
  simp only [card_homotopyGroup_eq_one h x (hN.trans hle), Nat.cast_one, one_zpow]

/-- The weight of a π-finite space is positive. -/
theorem homotopyWeight_pos (h : HasFiniteTotalHomotopy X) (x : X) : 0 < homotopyWeight X x := by
  obtain ⟨n, hn⟩ := h
  rw [homotopyWeight_eq_prod hn le_rfl]
  exact Finset.prod_pos fun i _ =>
    zpow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (card_homotopyGroup_ne_zero hn x i))) _

/-! ### Weighted sums -/

variable {K : Type*} [Field K]

/-- The sum of a function on the path components against the homotopy weights. -/
def weightSum (X : Type*) [TopologicalSpace X] (φ : ZerothHomotopy X → K) : K :=
  ∑ᶠ C : ZerothHomotopy X, (homotopyWeight X C.out : K) * φ C

/-- The weighted sum over a finite set of components. -/
theorem weightSum_eq_sum [Fintype (ZerothHomotopy X)] (φ : ZerothHomotopy X → K) :
    weightSum X φ = ∑ C : ZerothHomotopy X, (homotopyWeight X C.out : K) * φ C :=
  finsum_eq_sum_of_fintype _

/-- The homotopy cardinality is the weighted sum of the constant function `1`. -/
theorem weightSum_one [CharZero K] [Finite (ZerothHomotopy X)] :
    weightSum X (fun _ => (1 : K)) = (homotopyCardinality X : K) := by
  have := Fintype.ofFinite (ZerothHomotopy X)
  rw [weightSum_eq_sum, homotopyCardinality, finsum_eq_sum_of_fintype, Rat.cast_sum]
  simp

/-- The homotopy cardinality is the weighted sum of the constant function `1`, in `ℚ`. -/
theorem homotopyCardinality_eq_weightSum :
    homotopyCardinality X = weightSum X (fun _ => (1 : ℚ)) :=
  finsum_congr fun C => by simp

/-- On a path connected space the weighted sum has one term. -/
theorem weightSum_of_pathConnected [PathConnectedSpace X] (x : X) (φ : ZerothHomotopy X → K) :
    weightSum X φ = (homotopyWeight X x : K) * φ (ZerothHomotopy.mk x) := by
  rw [weightSum, finsum_eq_single _ (ZerothHomotopy.mk x), homotopyWeight_out]
  exact fun C hC => absurd (Subsingleton.elim C _) hC

/-! ### Invariance -/

section Invariance

variable {f : C(X, Y)} (hf : IsPiBijective f)
include hf

/-- A map bijective on all homotopy groups keeps the weights. -/
theorem homotopyWeight_map (x : X) : homotopyWeight Y (f x) = homotopyWeight X x :=
  finprod_congr fun i => by rw [← Nat.card_eq_of_bijective _ (hf.2 (i + 1) x)]

/-- A map bijective on all homotopy groups carries finite groupoids to finite groupoids. -/
theorem isFiniteGroupoid_map {n : ℕ} (h : IsFiniteGroupoid n X) : IsFiniteGroupoid n Y := by
  have key : ∀ (i : ℕ) (y : Y), ∃ x : X, Nonempty (π_ (i + 1) X x ≃ π_ (i + 1) Y y) := fun i y => by
    obtain ⟨C, hC⟩ := hf.1.2 (ZerothHomotopy.mk y)
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective C
    have hj : Joined (f x) y := Quotient.exact hC
    exact ⟨x, ⟨(Equiv.ofBijective _ (hf.2 (i + 1) x)).trans
      (transportMulEquiv hj.somePath.symm i).toEquiv⟩⟩
  have := h.finite_zerothHomotopy
  refine ⟨fun k y hk => ?_, Finite.of_surjective _ hf.1.2, fun k y hk => ?_⟩ <;>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) <;>
    obtain ⟨x, ⟨e⟩⟩ := key i y
  · have := h.subsingleton_homotopyGroup (i + 1) x hk
    exact e.symm.subsingleton
  · have := h.finite_homotopyGroup (i + 1) x hk
    exact Finite.of_equiv _ e

/-- A map bijective on all homotopy groups carries π-finite spaces to π-finite spaces. -/
theorem hasFiniteTotalHomotopy_map (h : HasFiniteTotalHomotopy X) : HasFiniteTotalHomotopy Y :=
  h.imp fun _ hn => isFiniteGroupoid_map hf hn

/-- **Invariance of weighted sums.** -/
theorem weightSum_comp_pi0Map (φ : ZerothHomotopy Y → K) :
    weightSum X (fun C => φ (pi0Map f C)) = weightSum Y φ := by
  refine finsum_eq_of_bijective _ hf.1 fun C => ?_
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective C
  simp only [pi0Map_mk, homotopyWeight_out, homotopyWeight_map hf]

end Invariance

/-- A map homotopic to the identity is bijective on all homotopy groups. -/
theorem isPiBijective_of_homotopic_id {f : C(X, X)} (h : f.Homotopic (ContinuousMap.id X)) :
    IsPiBijective f := by
  obtain ⟨H⟩ := h
  refine ⟨by rw [pi0Map_eq_of_homotopy H, pi0Map_id]; exact Function.bijective_id, fun n x => ?_⟩
  have e : piMap f (x := x) rfl n = transport (H.evalAt x) n := by
    funext a
    induction a using Quotient.inductionOn with
    | h q =>
      refine (transport_eq_of_alongPath ⟨⟨fun z => H (z.1, q z.2),
        H.continuous.comp (continuous_fst.prodMk ((map_continuous q).comp continuous_snd))⟩,
        fun c => H.apply_zero _, fun c => H.apply_one _, fun t c hc => ?_⟩).symm
      exact congrArg (fun z => H (t, z)) (q.2 c hc)
  rw [e]
  exact (transportEquiv (H.evalAt x) n).bijective

/-- A homotopy equivalence is bijective on all homotopy groups. -/
theorem isPiBijective_of_homotopyEquiv (e : X ≃ₕ Y) : IsPiBijective e.toFun := by
  have hgf := isPiBijective_of_homotopic_id e.left_inv
  have hfg := isPiBijective_of_homotopic_id e.right_inv
  refine ⟨⟨Function.Injective.of_comp (f := pi0Map e.invFun)
      (by rw [pi0Map_comp]; exact hgf.1.1),
    Function.Surjective.of_comp (g := pi0Map e.invFun)
      (by rw [pi0Map_comp]; exact hfg.1.2)⟩, fun n x => ?_⟩
  have h₁ := hgf.2 n x
  rw [piMap_comp_rfl] at h₁
  have h₂ := hfg.2 n (e.toFun x)
  rw [piMap_comp_rfl] at h₂
  have hg : Function.Bijective (piMap e.invFun (x := e.toFun x) rfl n) :=
    ⟨h₂.1.of_comp, h₁.2.of_comp⟩
  exact (hg.of_comp_iff' _).1 h₁

/-- A homeomorphism is bijective on all homotopy groups. -/
theorem isPiBijective_homeomorph (e : X ≃ₜ Y) : IsPiBijective (e : C(X, Y)) :=
  isPiBijective_of_homotopyEquiv e.toHomotopyEquiv

/-- The weight of a contractible space is `1`. -/
theorem homotopyWeight_of_contractibleSpace [ContractibleSpace X] (x : X) :
    homotopyWeight X x = 1 :=
  finprod_eq_one_of_forall_eq_one fun i => by
    rw [Nat.card_eq_one_iff_unique.2
      ⟨HomotopyGroup.subsingleton_of_contractibleSpace x, ⟨1⟩⟩, Nat.cast_one, one_zpow]

/-! ### Products -/

/-- The two projections from a group of a product. -/
def piProd (x : X) (y : Y) (n : ℕ) (a : π_ n (X × Y) (x, y)) : π_ n X x × π_ n Y y :=
  (piMap ContinuousMap.fst (y := x) rfl n a, piMap ContinuousMap.snd (y := y) rfl n a)

/-- The homotopy groups of a product are the products of the groups. -/
theorem bijective_piProd (x : X) (y : Y) (n : ℕ) : Function.Bijective (piProd x y n) := by
  refine ⟨fun a a' h => ?_, fun q => ?_⟩
  · induction a using Quotient.inductionOn with
    | h g =>
      induction a' using Quotient.inductionOn with
      | h g' =>
        obtain ⟨H₁⟩ : (ContinuousMap.fst.comp g.1).HomotopicRel (ContinuousMap.fst.comp g'.1)
            (Cube.boundary (Fin n)) := Quotient.exact (congrArg Prod.fst h)
        obtain ⟨H₂⟩ : (ContinuousMap.snd.comp g.1).HomotopicRel (ContinuousMap.snd.comp g'.1)
            (Cube.boundary (Fin n)) := Quotient.exact (congrArg Prod.snd h)
        exact Quotient.sound ⟨{
          toFun := fun z => (H₁ z, H₂ z)
          continuous_toFun := H₁.continuous.prodMk H₂.continuous
          map_zero_left := fun c => Prod.ext (H₁.apply_zero c) (H₂.apply_zero c)
          map_one_left := fun c => Prod.ext (H₁.apply_one c) (H₂.apply_one c)
          prop' := fun t c hc => Prod.ext (H₁.eq_fst t hc) (H₂.eq_fst t hc) }⟩
  · obtain ⟨a, a'⟩ := q
    induction a using Quotient.inductionOn with
    | h g =>
      induction a' using Quotient.inductionOn with
      | h g' =>
        exact ⟨Quotient.mk' ⟨g.1.prodMk g'.1, fun c hc => Prod.ext (g.2 c hc) (g'.2 c hc)⟩, rfl⟩

/-- The components of a product are the pairs of components. -/
theorem bijective_pi0Map_prod : Function.Bijective fun C : ZerothHomotopy (X × Y) =>
    (pi0Map ContinuousMap.fst C, pi0Map ContinuousMap.snd C) := by
  refine ⟨fun C C' h => ?_, fun ⟨C, C'⟩ => ?_⟩
  · obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective C
    obtain ⟨z', rfl⟩ := ZerothHomotopy.mk_surjective C'
    obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    obtain ⟨γ⟩ := (Quotient.exact h₁ : Joined z.1 z'.1)
    obtain ⟨δ⟩ := (Quotient.exact h₂ : Joined z.2 z'.2)
    exact ZerothHomotopy.sound (γ.prod δ)
  · obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective C
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective C'
    exact ⟨ZerothHomotopy.mk (x, y), rfl⟩

/-- The product of two finite groupoids is a finite groupoid. -/
theorem isFiniteGroupoid_prod {n : ℕ} (hX : IsFiniteGroupoid n X) (hY : IsFiniteGroupoid n Y) :
    IsFiniteGroupoid n (X × Y) := by
  have := hX.finite_zerothHomotopy
  have := hY.finite_zerothHomotopy
  refine ⟨fun k z hk => ?_, Finite.of_injective _ bijective_pi0Map_prod.1, fun k z hk => ?_⟩
  · have := hX.subsingleton_homotopyGroup k z.1 hk
    have := hY.subsingleton_homotopyGroup k z.2 hk
    exact (Equiv.ofBijective _ (bijective_piProd z.1 z.2 k)).subsingleton
  · have := hX.finite_homotopyGroup k z.1 hk
    have := hY.finite_homotopyGroup k z.2 hk
    exact Finite.of_injective _ (bijective_piProd z.1 z.2 k).1

/-- The weight of a product is the product of the weights. -/
theorem homotopyWeight_prod (hX : HasFiniteTotalHomotopy X) (hY : HasFiniteTotalHomotopy Y)
    (x : X) (y : Y) :
    homotopyWeight (X × Y) (x, y) = homotopyWeight X x * homotopyWeight Y y := by
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  have hm' := isFiniteGroupoid_mono hm (le_max_left m n)
  have hn' := isFiniteGroupoid_mono hn (le_max_right m n)
  rw [homotopyWeight_eq_prod (isFiniteGroupoid_prod hm' hn') le_rfl,
    homotopyWeight_eq_prod hm' le_rfl, homotopyWeight_eq_prod hn' le_rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_zpow, ← Nat.cast_mul, ← Nat.card_prod,
    Nat.card_eq_of_bijective _ (bijective_piProd x y (i + 1))]

/-- **Weighted sums on a product.** -/
theorem weightSum_prod [CharZero K] (hX : HasFiniteTotalHomotopy X)
    (hY : HasFiniteTotalHomotopy Y) (φ : ZerothHomotopy X × ZerothHomotopy Y → K) :
    weightSum (X × Y)
        (fun C => φ (pi0Map ContinuousMap.fst C, pi0Map ContinuousMap.snd C)) =
      weightSum X fun C => weightSum Y fun D => φ (C, D) := by
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  have := hm.finite_zerothHomotopy
  have := hn.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy X)
  have := Fintype.ofFinite (ZerothHomotopy Y)
  have : Finite (ZerothHomotopy (X × Y)) := Finite.of_injective _ bijective_pi0Map_prod.1
  have := Fintype.ofFinite (ZerothHomotopy (X × Y))
  rw [weightSum_eq_sum, Fintype.sum_bijective _ bijective_pi0Map_prod _
    (fun q => (homotopyWeight X q.1.out : K) * ((homotopyWeight Y q.2.out : K) * φ q))
    fun C => ?_]
  · simp only [weightSum_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
  · obtain ⟨⟨x, y⟩, rfl⟩ := ZerothHomotopy.mk_surjective C
    simp only [pi0Map_mk, ContinuousMap.fst_apply, ContinuousMap.snd_apply, homotopyWeight_out]
    rw [homotopyWeight_prod ⟨m, hm⟩ ⟨n, hn⟩, Rat.cast_mul, mul_assoc]

end HomotopyFinite
