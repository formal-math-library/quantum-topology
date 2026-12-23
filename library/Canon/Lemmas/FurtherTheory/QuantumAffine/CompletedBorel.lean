/-
The completion of the opposite Borel algebra by the exponentials of weights.
-/
import Canon.Lemmas.FurtherTheory.QuantumAffine.OppositeBorel

/-!
# The completed opposite Borel algebra

For `C` indecomposable of finite type and `q` no root of unity the completion of `U_q(𝔟⁻)` is what
its name says: it arises from `U_q(𝔟⁻)` by adding an element `e^{hω}` for every point of the torus
`Hom(P, ℂˣ)`, with no other relations than `k_i = e^{h α_i}`, the product of the torus and the
commutation with the elements of a given weight.

## Main definition

* `FurtherTheory.IsCartanExtension`: algebras with these elements and relations.

## Main result

* `FurtherTheory.exists_embedding_completedBorel`: the completion is the universal one of them.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Loop GarsideBaxter.Loop

namespace FurtherTheory

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']

/-- An algebra with the relations of the completion of `U_q(𝔟⁻)`: a homomorphism `f` from
`U_q(𝔟⁻)` and elements `e t` for the points `t` of the torus `(ℂˣ)^I`, with `e (s t) = e s e t`.
The `k_i` are among them, and an element of weight `ν` is multiplied by `∏ t_i^{ν_i}` when `e t` is
moved past it. -/
structure IsCartanExtension (f : oppositeBorel C q →ₐ[ℂ] A) (e : (I → ℂˣ) →* A) : Prop where
  /-- The element `k_i` is the point `q_i` of the `i`-th coordinate. -/
  map_k (i : I) (X : oppositeBorel C q) (hX : (X : QuantumLoop C q) = toLoop C q (k C q 1 i)) :
    f X = e (Pi.mulSingle i (qPow C q i))
  /-- The commutation with the elements of weight `ν`. -/
  mul_map (t : I → ℂˣ) (ν : I → ℤ) (X : oppositeBorel C q)
    (hX : ∀ i, toLoop C q (k C q 1 i) * (X : QuantumLoop C q) =
      ((qPow C q i ^ ν i : ℂˣ) : ℂ) • ((X : QuantumLoop C q) * toLoop C q (k C q 1 i))) :
    e t * f X = ((∏ i, t i ^ ν i : ℂˣ) : ℂ) • (f X * e t)

/-- The sum `∑ f(X_t) e(t)`. -/
noncomputable def torusSum (f : oppositeBorel C q →ₐ[ℂ] A) (e : (I → ℂˣ) →* A) :
    ((I → ℂˣ) →₀ oppositeBorel C q) →ₗ[ℂ] A :=
  Finsupp.lsum ℂ fun t => (LinearMap.mulRight ℂ (e t)).comp f.toLinearMap

/-- The sum with one term. -/
@[simp] theorem torusSum_single (f : oppositeBorel C q →ₐ[ℂ] A) (e : (I → ℂˣ) →* A) (t : I → ℂˣ)
    (X : oppositeBorel C q) : torusSum f e (Finsupp.single t X) = f X * e t := by
  simp [torusSum]

/-- The monomials in the `k_i` lie in `U_q(𝔟⁻)`. -/
theorem kmono_mem_oppositeBorel (μ : I → ℤ) :
    (kmono C q μ : QuantumLoop C q) ∈ oppositeBorel C q :=
  kMonomial_mem (fun s i => Algebra.subset_adjoin (.inl ⟨s, some i, rfl⟩)) _

omit [Fintype I] [DecidableEq I] in
/-- Representatives of the torus modulo the monomials in the `k_i`. -/
theorem exists_torus_representatives (C : CartanDatum I) (q : ℂˣ) :
    ∃ (ρ : (I → ℂˣ) → I → ℂˣ) (m : (I → ℂˣ) → I → ℤ),
      (∀ t i, t i = qPow C q i ^ m t i * ρ t i) ∧
      ∀ s t (μ : I → ℤ), (∀ i, ρ s i = qPow C q i ^ μ i * ρ t i) → ρ s = ρ t := by
  let κ : Multiplicative (I → ℤ) →* (I → ℂˣ) :=
    { toFun μ := fun i => qPow C q i ^ μ.toAdd i
      map_one' := funext fun i => zpow_zero _
      map_mul' μ ν := funext fun i => zpow_add .. }
  have h (t : I → ℂˣ) : ∃ μ : I → ℤ, ∀ i, t i = qPow C q i ^ μ i * (t : _ ⧸ κ.range).out i := by
    obtain ⟨⟨_, μ, rfl⟩, hμ⟩ := QuotientGroup.mk_out_eq_mul κ.range t
    refine ⟨-μ.toAdd, fun i => ?_⟩
    rw [hμ]
    simp [κ, mul_left_comm]
  choose m hm using h
  refine ⟨fun t => (t : _ ⧸ κ.range).out, m, hm, fun s t μ hμ => congrArg Quotient.out ?_⟩
  rw [← QuotientGroup.out_eq' (s : _ ⧸ κ.range), ← QuotientGroup.out_eq' (t : _ ⧸ κ.range)]
  refine QuotientGroup.eq.2 ⟨.ofAdd (-μ), funext fun i => ?_⟩
  simp [κ, show (s : _ ⧸ κ.range).out i = _ from hμ i]

namespace IsCartanExtension

variable {f : oppositeBorel C q →ₐ[ℂ] A} {e : (I → ℂˣ) →* A} (h : IsCartanExtension f e)
include h

/-- The monomials in the `k_i` are points of the torus. -/
theorem map_kmono (μ : I → ℤ) :
    f ⟨_, kmono_mem_oppositeBorel μ⟩ = e fun i => qPow C q i ^ μ i := by
  have h0 : f ⟨_, kmono_mem_oppositeBorel 0⟩ = 1 :=
    (congrArg f (Subtype.ext (congrArg Units.val kmono_zero))).trans (map_one f)
  have hadd (μ ν : I → ℤ) : f ⟨_, kmono_mem_oppositeBorel (μ + ν)⟩ =
      f ⟨_, kmono_mem_oppositeBorel μ⟩ * f ⟨_, kmono_mem_oppositeBorel ν⟩ := by
    rw [← map_mul]
    exact congrArg f (Subtype.ext (congrArg Units.val (kmono_add μ ν)))
  have he (μ ν : I → ℤ) : (e fun i => qPow C q i ^ (μ + ν) i) =
      (e fun i => qPow C q i ^ μ i) * e fun i => qPow C q i ^ ν i := by
    rw [← map_mul]
    exact congrArg e (funext fun i => zpow_add ..)
  have he0 : (e fun i => qPow C q i ^ (0 : I → ℤ) i) = 1 :=
    (congrArg e (funext fun i => zpow_zero _)).trans (map_one e)
  let G : AddSubgroup (I → ℤ) :=
    { carrier := {μ | f ⟨_, kmono_mem_oppositeBorel μ⟩ = e fun i => qPow C q i ^ μ i}
      add_mem' := fun {μ ν} hμ hν => (hadd μ ν).trans ((congrArg₂ _ hμ hν).trans (he μ ν).symm)
      zero_mem' := h0.trans he0.symm
      neg_mem' := fun {μ} hμ => by
        refine left_inv_eq_right_inv (a := f ⟨_, kmono_mem_oppositeBorel μ⟩) ?_ ?_
        · rw [← hadd, ← h0]; simp only [neg_add_cancel]
        · rw [show f ⟨_, kmono_mem_oppositeBorel μ⟩ = _ from hμ, ← he, ← he0, add_neg_cancel] }
  have hG : μ ∈ G := by
    rw [← Finset.univ_sum_single μ]
    refine sum_mem fun i _ => ?_
    rw [show (Pi.single i (μ i) : I → ℤ) = μ i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]]
    refine zsmul_mem ((h.map_k i _ ?_).trans (congrArg e (funext fun j => ?_))) _
    · exact congrArg Units.val ((kmono_single i 1).trans (zpow_one _))
    · obtain rfl | hij := eq_or_ne j i
      · simp
      · simp [hij]
  exact hG

/-- The sum, ordered by the cosets of the monomials in the `k_i`: the representative of `t` is
`ρ t`. -/
theorem torusSum_eq {ρ : (I → ℂˣ) → I → ℂˣ} {m : (I → ℂˣ) → I → ℤ}
    (hρ : ∀ t i, t i = qPow C q i ^ m t i * ρ t i) (x : (I → ℂˣ) →₀ oppositeBorel C q) :
    torusSum f e x = ∑ c ∈ x.support.image ρ,
      f (∑ t ∈ x.support with ρ t = c, x t * ⟨_, kmono_mem_oppositeBorel (m t)⟩) * e c := by
  rw [torusSum, Finsupp.lsum_apply, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to fun t => Finset.mem_image_of_mem ρ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_mul, h.map_kmono, mul_assoc, ← map_mul, ← (Finset.mem_filter.1 ht).2]
  exact congrArg (f (x t) * e ·) (funext (hρ t))

variable {f' : oppositeBorel C q →ₐ[ℂ] A'} {e' : (I → ℂˣ) →* A'} (h' : IsCartanExtension f' e')
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include h' hC hind hq

/-- A point of the torus can be moved past every element of `U_q(𝔟⁻)`, in the same way in any two
algebras. -/
theorem exists_mul_map (t : I → ℂˣ) (X : oppositeBorel C q) :
    ∃ Y, e t * f X = f Y * e t ∧ e' t * f' X = f' Y * e' t := by
  obtain ⟨e₀, f₀, hp⟩ := exists_isNodeZeroPair (C := C) hC hind hq
  let S : Subalgebra ℂ (oppositeBorel C q) :=
    { carrier := {X | ∃ Y, e t * f X = f Y * e t ∧ e' t * f' X = f' Y * e' t}
      mul_mem' := by
        rintro X X' ⟨Y, h1, h2⟩ ⟨Y', h1', h2'⟩
        refine ⟨Y * Y', ?_, ?_⟩
        · rw [map_mul, map_mul, ← mul_assoc, h1, mul_assoc, h1', mul_assoc]
        · rw [map_mul, map_mul, ← mul_assoc, h2, mul_assoc, h2', mul_assoc]
      add_mem' := by
        rintro X X' ⟨Y, h1, h2⟩ ⟨Y', h1', h2'⟩
        refine ⟨Y + Y', ?_, ?_⟩
        · rw [map_add, map_add, mul_add, h1, h1', add_mul]
        · rw [map_add, map_add, mul_add, h2, h2', add_mul]
      algebraMap_mem' := fun r => ⟨algebraMap ℂ _ r, by simp [(Algebra.commutes r _).symm]⟩ }
  have hS (ν : I → ℤ) (X : oppositeBorel C q)
      (hX : ∀ i, toLoop C q (k C q 1 i) * (X : QuantumLoop C q) =
        ((qPow C q i ^ ν i : ℂˣ) : ℂ) • ((X : QuantumLoop C q) * toLoop C q (k C q 1 i))) :
      (X : QuantumLoop C q) ∈ S.map (oppositeBorel C q).val :=
    ⟨X, ⟨_, (h.mul_map t ν X hX).trans (by rw [map_smul, smul_mul_assoc]),
      (h'.mul_map t ν X hX).trans (by rw [map_smul, smul_mul_assoc])⟩, rfl⟩
  suffices hle : oppositeBorel C q ≤ S.map (oppositeBorel C q).val by
    obtain ⟨Y, hY, hYX⟩ := hle X.2
    exact Subtype.ext hYX ▸ hY
  have hmem := oppositeBorel_eq_adjoin hC hind hq hp
  refine hmem.le.trans (Algebra.adjoin_le ?_)
  rintro _ (⟨o, rfl⟩ | ⟨⟨s, i⟩, rfl⟩)
  · suffices hν : ∃ ν : I → ℤ, ∀ i, toLoop C q (k C q 1 i) * nodeF C q f₀ o =
        ((qPow C q i ^ ν i : ℂˣ) : ℂ) • (nodeF C q f₀ o * toLoop C q (k C q 1 i)) from
      hS hν.choose ⟨_, hmem.ge (Algebra.subset_adjoin (.inl ⟨o, rfl⟩))⟩ hν.choose_spec
    cases o with
    | none =>
      obtain ⟨l, j, -, -, ⟨c, rfl⟩, -⟩ := hp
      refine ⟨C.toWeight (pathSum l j), fun i => ?_⟩
      rw [nodeF, mul_smul_comm, ← map_mul, k_mul_fZero, map_smul, map_mul, smul_mul_assoc,
        smul_comm]
    | some j => exact ⟨fun i => ((-1 : ℤˣ) : ℤ) * C.cartan i j, fun i => kgen_mul_xgen (-1) i j 0⟩
  · refine hS 0 ⟨_, hmem.ge (Algebra.subset_adjoin (.inr ⟨(s, i), rfl⟩))⟩ fun j => ?_
    rw [Pi.zero_apply, zpow_zero, Units.val_one, one_smul, ← map_mul, ← map_mul,
      (commute_k_of_commute (k_mul_k_comm i j) s).eq]

/-- A product of two sums is a sum, in the same way in any two algebras. -/
theorem exists_torusSum_mul (x y : (I → ℂˣ) →₀ oppositeBorel C q) :
    ∃ z, torusSum f e z = torusSum f e x * torusSum f e y ∧
      torusSum f' e' z = torusSum f' e' x * torusSum f' e' y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x x' hx hx' =>
    obtain ⟨⟨z, h1, h2⟩, z', h1', h2'⟩ := And.intro hx hx'
    exact ⟨z + z', by simp [h1, h1', add_mul], by simp [h2, h2', add_mul]⟩
  | single s X =>
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add y y' hy hy' =>
      obtain ⟨⟨z, h1, h2⟩, z', h1', h2'⟩ := And.intro hy hy'
      exact ⟨z + z', by simp [h1, h1', mul_add], by simp [h2, h2', mul_add]⟩
    | single t Y =>
      obtain ⟨Y', h1, h2⟩ := h.exists_mul_map h' hC hind hq s Y
      refine ⟨Finsupp.single (s * t) (X * Y'), ?_, ?_⟩
      · simp only [torusSum_single, map_mul, mul_assoc]
        rw [← mul_assoc (e s), h1, mul_assoc]
      · simp only [torusSum_single, map_mul, mul_assoc]
        rw [← mul_assoc (e' s), h2, mul_assoc]

end IsCartanExtension

omit [Fintype I] [DecidableEq I] in
/-- Families of operators on the type 1 modules that agree on the weight vectors are equal. -/
theorem typeOneOperators_ext {S T : ∀ W : TypeOneModule C q, End ℂ W}
    (h : ∀ (W : TypeOneModule C q) (ν : I → ℤ), ∀ w ∈ QuantumAffine.weightSpace C q W ν,
      S W w = T W w) : S = T := by
  refine funext fun W => LinearMap.ext fun w => ?_
  induction (W.typeOne.2.symm ▸ Submodule.mem_top : w ∈ ⨆ z, QuantumAffine.weightSpace C q W z)
    using Submodule.iSup_induction' with
  | mem ν w hw => exact h W ν w hw
  | zero => simp only [map_zero]
  | add v v' _ _ hv hv' => simp only [map_add, hv, hv']

/-- **The completion of `U_q(𝔟⁻)`** contains `U_q(𝔟⁻)` and a copy `E` of the torus, whose point `t`
is the element `e^{hω}` that acts on the vectors of weight `ν` as `∏ t_i^{ν_i}`.  It arises from
`U_q(𝔟⁻)` by adding these elements so that `k_i = e^{h α_i}`: every algebra with a homomorphism from
`U_q(𝔟⁻)` and such elements receives exactly one homomorphism from the completion. -/
theorem exists_embedding_completedBorel (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) :
    ∃ (φ : oppositeBorel C q →ₐ[ℂ] completedBorel C q) (E : (I → ℂˣ) →* completedBorel C q),
      (∀ X (W : TypeOneModule C q), (φ X).1 W = W.loopEnd X) ∧
      (∀ t (W : TypeOneModule C q) ν, ∀ w ∈ QuantumAffine.weightSpace C q W ν,
        (E t).1 W w = ((∏ i, t i ^ ν i : ℂˣ) : ℂ) • w) ∧
      Function.Injective φ ∧ Function.Injective E ∧ IsCartanExtension φ E ∧
      ∀ (A : Type*) [Ring A] [Algebra ℂ A] (f : oppositeBorel C q →ₐ[ℂ] A) (e : (I → ℂˣ) →* A),
        IsCartanExtension f e → ∃! F : completedBorel C q →ₐ[ℂ] A, F.comp φ = f ∧
          ∀ t, F (E t) = e t := by
  choose T hT hTw using exists_mem_completedBorel_torus hC hq
  let φ : oppositeBorel C q →ₐ[ℂ] completedBorel C q :=
    ((AlgHom.pi fun W : TypeOneModule C q => W.loopEnd).comp (oppositeBorel C q).val).codRestrict
      _ fun X => (le_sup_left : _ ≤ completedBorel C q) ⟨X, X.2, rfl⟩
  have hφ : ∀ X (W : TypeOneModule C q), (φ X).1 W = W.loopEnd X := fun X W => rfl
  let E : (I → ℂˣ) →* completedBorel C q :=
    { toFun := fun t => ⟨T t, hT t⟩
      map_one' := Subtype.ext (typeOneOperators_ext fun W ν w hw => by simp [hTw 1 W ν w hw])
      map_mul' := fun s t => Subtype.ext (typeOneOperators_ext fun W ν w hw => by
        show T (s * t) W w = T s W (T t W w)
        rw [hTw _ W ν w hw, hTw t W ν w hw, map_smul, hTw s W ν w hw, smul_smul, ← Units.val_mul,
          mul_comm, ← Finset.prod_mul_distrib]
        simp only [Pi.mul_apply, mul_zpow]) }
  have hE : IsCartanExtension φ E :=
    { map_k := fun i X hX => Subtype.ext (typeOneOperators_ext fun W ν w hw => by
        refine Eq.trans ?_ (hTw _ W ν w hw).symm
        rw [hφ, hX, GarsideBaxter.Baxter.loopEnd_toLoop_apply, hw i,
          Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.mulSingle_eq_same])
      mul_map := fun t ν X hX => Subtype.ext (typeOneOperators_ext fun W μ w hw => by
        have hXw : W.loopEnd X w ∈ QuantumAffine.weightSpace C q W (ν + μ) := fun i => by
          rw [← GarsideBaxter.Baxter.loopEnd_toLoop_apply, ← End.mul_apply, ← map_mul, hX,
            map_smul, map_mul, LinearMap.smul_apply, End.mul_apply,
            GarsideBaxter.Baxter.loopEnd_toLoop_apply, hw i, map_smul, smul_smul, ← Units.val_mul,
            ← zpow_add, Pi.add_apply]
        show T t W (W.loopEnd X w) = ((∏ i, t i ^ ν i : ℂˣ) : ℂ) • W.loopEnd X (T t W w)
        rw [hTw _ W _ _ hXw, hTw _ W _ _ hw, map_smul, smul_smul, ← Units.val_mul,
          ← Finset.prod_mul_distrib]
        simp only [Pi.add_apply, zpow_add]) }
  refine ⟨φ, E, hφ, hTw, fun X Y h => Subtype.ext (eq_of_mem_oppositeBorel hC hind hq X.2 Y.2
    fun W => ?_), ?_, hE, fun A _ _ f e h => ?_⟩
  · rw [← hφ, ← hφ, h]
  · have hqn : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
      hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)
    refine fun s t hst => funext fun i => ?_
    obtain ⟨W, w, hw0, -, hwk⟩ := exists_typeOne_highest (C := C) (q := q) hC hqn
      (x := Pi.single i 1) (Pi.single_nonneg.2 zero_le_one : (0 : I → ℤ) ≤ Pi.single i 1)
    have h := congrArg (fun Y : completedBorel C q => Y.1 W w) hst
    simp only [E, MonoidHom.coe_mk, OneHom.coe_mk, hTw _ W _ w hwk] at h
    exact Units.ext (by simpa [Pi.single_apply] using smul_left_injective ℂ hw0 h)
  have hwd (x y : (I → ℂˣ) →₀ oppositeBorel C q) (hxy : torusSum φ E x = torusSum φ E y) :
      torusSum f e x = torusSum f e y := by
    obtain ⟨ρ, m, hρ, hρ'⟩ := exists_torus_representatives C q
    obtain ⟨e₀, f₀, hp⟩ := exists_isNodeZeroPair (C := C) hC hind hq
    rw [← sub_eq_zero, ← map_sub, hE.torusSum_eq hρ] at hxy
    rw [← sub_eq_zero, ← map_sub, h.torusSum_eq hρ]
    refine Finset.sum_eq_zero fun c hc => ?_
    let Y : (I → ℂˣ) → oppositeBorel C q := fun c =>
      ∑ t ∈ (x - y).support with ρ t = c, (x - y) t * ⟨_, kmono_mem_oppositeBorel (m t)⟩
    show f (Y c) * e c = 0
    rw [show Y c = 0 from Subtype.ext (eq_zero_of_sum_torus_smul_adjoin_nodeF hC hind hq hp
      (S := (x - y).support.image ρ) (t := id) ?_ (X := fun c => (Y c : QuantumLoop C q))
      (fun c => (oppositeBorel_eq_adjoin hC hind hq hp).le (Y c).2) (fun W ν w hw => ?_) hc),
      map_zero, zero_mul]
    · simp only [Finset.mem_image]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ μ hμ
      exact hρ' a b μ hμ
    · have h := congrArg (fun Z : completedBorel C q => Z.1 W w) hxy
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply] at h
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
      show _ = (φ (Y b)).1 W (T b W w)
      rw [hTw _ W ν w hw, map_smul, hφ]
      rfl
  have hsurj : Function.Surjective (torusSum φ E) := by
    let S := (LinearMap.range (torusSum φ E)).toSubalgebra ⟨Finsupp.single 1 1, by simp⟩ <| by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      obtain ⟨z, hz, -⟩ := hE.exists_torusSum_mul hE hC hind hq x y
      exact ⟨z, hz⟩
    have hS (t : I → ℂˣ) : E t ∈ S := ⟨Finsupp.single t 1, by simp⟩
    suffices hle : completedBorel C q ≤ S.map (completedBorel C q).val by
      intro y
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hle y.2
      exact ⟨x, Subtype.ext hx⟩
    refine sup_le (Subalgebra.map_le.2 fun X hX => ⟨φ ⟨X, hX⟩, ⟨Finsupp.single 1 ⟨X, hX⟩, by simp⟩,
      rfl⟩) (Algebra.adjoin_le ?_)
    rintro x ⟨c, y, hx⟩
    refine ⟨E fun i => Units.mk0 _ (Complex.exp_ne_zero
      (c * (weightPairing C y (Pi.single i 1) : ℂ))), hS _,
      typeOneOperators_ext fun W ν w hw => (hTw _ W ν w hw).trans ?_⟩
    have hν : weightPairing C y ν = ∑ i, ν i * weightPairing C y (Pi.single i 1) := by
      simp [GarsideBaxter.Transfer.weightPairing_def, Pi.single_apply, mul_comm]
    rw [hx W ν w hw, hν]
    simp [Complex.exp_sum, Finset.mul_sum, mul_left_comm c, Complex.exp_int_mul]
  choose s hs using hsurj
  have hsum (y) (x) (hxy : torusSum φ E x = y) : torusSum f e (s y) = torusSum f e x :=
    hwd _ _ ((hs y).trans hxy.symm)
  let F : completedBorel C q →ₐ[ℂ] A :=
    { toFun y := torusSum f e (s y)
      map_one' := (hsum 1 (Finsupp.single 1 1) (by simp)).trans (by simp)
      map_mul' y z := by
        obtain ⟨x, h1, h2⟩ := hE.exists_torusSum_mul h hC hind hq (s y) (s z)
        rw [hsum _ x (by rw [h1, hs, hs]), h2]
      map_zero' := (hsum 0 0 (map_zero _)).trans (map_zero _)
      map_add' y z := (hsum _ (s y + s z) (by rw [map_add, hs, hs])).trans (map_add _ _ _)
      commutes' r := (hsum _ (Finsupp.single 1 (algebraMap ℂ _ r)) (by simp)).trans (by simp) }
  refine ⟨F, ⟨AlgHom.ext fun X => (hsum _ (Finsupp.single 1 X) (by simp)).trans (by simp),
    fun t => (hsum _ (Finsupp.single t 1) (by simp)).trans (by simp)⟩,
    fun F' hF' => AlgHom.ext fun y => ?_⟩
  show F' y = torusSum f e (s y)
  conv_lhs => rw [← hs y]
  induction s y using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add]
  | single t X => rw [torusSum_single, map_mul, hF'.2, ← hF'.1, torusSum_single]; rfl

end FurtherTheory
