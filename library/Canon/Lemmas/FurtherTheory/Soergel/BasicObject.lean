import Canon.Lemmas.Soergel.RestrictVariables
import Canon.Lemmas.Soergel.YifiedOperators

/-!
# A basic object with two strands and one handle, and its y-ification

The twisted module `k[x, ξ, η₁, η₂]` over two variables, both acting by `x`, with `d = 0`, the
trivial permutation, `ξ` and `-ξ` as the dot-sliding homotopies and `u l = l (l - 1) x^(l-2) η₁ η₂`,
is the basic object of two strands in one group of genus one of Gorsky, Hogancamp and Mellit.
Its y-ified differential is `(y 0 - y 1) ξ`; the kernel modulo the image is `k[x, y, η₁, η₂]` with
the exterior generators of Hochschild cohomology, and the tautological operators become
`l x^(l-1) ∂/∂y + l (l - 1) x^(l-2) η₁ η₂`.

## Main definitions

* `FurtherTheory.basicPair`, `FurtherTheory.basicPairAction`: the complex and its twisted action.
* `FurtherTheory.basicPairCollapse`: the map that computes the homology.
-/

open scoped TensorProduct
open Soergel BimoduleComplex TwistedAction

noncomputable section

namespace FurtherTheory

variable (k : Type) [CommRing k]

/-- The ring `k[x]`, with `x` acting as each of three variables: their exterior generators are
used as `ξ`, `η₁`, `η₂`. -/
abbrev basicPairLine : BimoduleComplex k 3 :=
  (Soergel.regular k 1).restrictVariables fun _ => 0

/-- The exterior algebra on `ξ`, `η₁`, `η₂` over `k[x]`, as a module. -/
abbrev BasicPairModule : Type :=
  (basicPairLine k).KoszulCochains Finset.univ

/-- The exterior algebra on `ξ`, `η₁`, `η₂` over `k[x]`, both variables acting by `x` from both
sides, each generator in bidegree `(2, -1)`, and the differential zero. -/
def basicPair : BimoduleComplex k 2 where
  carrier := BasicPairModule k
  xl _ := (basicPairLine k).componentwise Finset.univ ((basicPairLine k).xl 0)
  xr _ := (basicPairLine k).componentwise Finset.univ ((basicPairLine k).xl 0)
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := rfl
  piece a b := (basicPairLine k).koszulPiece Finset.univ (a + 4 * b) (-b) 0
  isInternal := by
    classical
    have h := (basicPairLine k).isInternal_koszulPiece Finset.univ
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (h.submodule_iSupIndep.comp (f := fun p : ℤ × ℤ => (p.1 + 4 * p.2, -p.2, (0 : ℤ)))
        fun p q hpq => ?_) (eq_top_iff.mpr ?_)
    · simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (by omega) (by omega)
    · rw [← h.submodule_iSup_eq_top]
      refine iSup_le fun d φ hφ => ?_
      by_cases hd : d.2.2 = 0
      · refine Submodule.mem_iSup_of_mem (d.1 + 4 * d.2.1, -d.2.1) ?_
        change φ ∈ (basicPairLine k).koszulPiece Finset.univ
          (d.1 + 4 * d.2.1 + 4 * -d.2.1) (- -d.2.1) 0
        rw [neg_neg, show d.1 + 4 * d.2.1 + 4 * -d.2.1 = d.1 by ring, ← hd]
        exact hφ
      · rw [show φ = 0 from funext fun I => (Submodule.mem_bot k).mp
          ((if_neg hd : (if d.2.2 = 0 then polyPiece k 1 (d.1 + 2 * d.2.1) else ⊥) = ⊥) ▸
            ((mem_koszulPiece _ _).mp hφ I).1)]
        exact zero_mem _
  xl_mem _ a b m hm := by
    have h := (basicPairLine k).componentwise_mem_koszulPiece Finset.univ (p := 2) (q := 0)
      (f := (basicPairLine k).xl 0) (hasBidegree_xl 0) hm
    rwa [add_zero, show a + 4 * b + 2 = a + 2 + 4 * b by ring] at h
  xr_mem _ a b m hm := by
    have h := (basicPairLine k).componentwise_mem_koszulPiece Finset.univ (p := 2) (q := 0)
      (f := (basicPairLine k).xl 0) (hasBidegree_xl 0) hm
    rwa [add_zero, show a + 4 * b + 2 = a + 2 + 4 * b by ring] at h
  d := 0
  d_xl _ := by simp
  d_xr _ := by simp
  d_mem _ _ _ _ := zero_mem _
  d_comp_d := by simp

/-- Multiplication by the exterior generator `i` of the carrier: `ξ`, `η₁` or `η₂`. -/
def basicPairGen (i : Fin 3) : Module.End k (BasicPairModule k) :=
  (basicPairLine k).exteriorMul Finset.univ i

/-- The higher homotopy `l (l - 1) x^(l-2) η₁ η₂`, of the carrier or of its reduction by `ξ`. -/
def basicPairHigher (S : Finset (Fin 3)) (l : ℕ) :
    Module.End k ((basicPairLine k).KoszulCochains S) :=
  (l * (l - 1)) • ((basicPairLine k).componentwise S ((basicPairLine k).xl 0) ^ (l - 2) *
    ((basicPairLine k).exteriorMul S 1 * (basicPairLine k).exteriorMul S 2))

/-- Two of `g` and `-g` multiply to zero when `g` squares to zero. -/
theorem mul_eq_zero_pair {A : Type*} [Ring A] {g : A} (h : g * g = 0) (i j : Fin 2) :
    ![g, -g] i * ![g, -g] j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [h]

/-- The products of a pair of opposite elements with one coefficient cancel. -/
theorem sum_pair_eq_zero {A : Type*} [Ring A] (c g : A) :
    ∑ i : Fin 2, c * ![g, -g] i = 0 := by
  simp [Fin.sum_univ_two]

theorem commute_componentwise_gen (S : Finset (Fin 3)) (i : Fin 3) :
    Commute ((basicPairLine k).componentwise S ((basicPairLine k).xl 0))
      ((basicPairLine k).exteriorMul S i) :=
  (basicPairLine k).commute_componentwise_wedge S _ i

/-- Two generators commute with the product of `η₁ η₂`. -/
theorem commute_gen_pair (S : Finset (Fin 3)) (i : Fin 3) :
    Commute ((basicPairLine k).exteriorMul S i)
      ((basicPairLine k).exteriorMul S 1 * (basicPairLine k).exteriorMul S 2) := by
  refine LinearMap.ext fun v => ?_
  have h1 := LinearMap.congr_fun (wedge_mul_wedge (basicPairLine k) S i 1)
    ((basicPairLine k).exteriorMul S 2 v)
  have h2 := LinearMap.congr_fun (wedge_mul_wedge (basicPairLine k) S i 2) v
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at h1 h2 ⊢
  rw [h1, h2, map_neg, neg_neg]

theorem commute_higher_x (S : Finset (Fin 3)) (l : ℕ) :
    Commute (basicPairHigher k S l) ((basicPairLine k).componentwise S ((basicPairLine k).xl 0)) :=
  (((Commute.refl _).pow_left _).mul_left
    ((commute_componentwise_gen k S 1).symm.mul_left
      (commute_componentwise_gen k S 2).symm)).smul_left _

theorem commute_higher_gen (S : Finset (Fin 3)) (l : ℕ) (i : Fin 3) :
    Commute (basicPairHigher k S l) ((basicPairLine k).exteriorMul S i) :=
  (((commute_componentwise_gen k S i).pow_left _).mul_left
    (commute_gen_pair k S i).symm).smul_left _

theorem commute_higher_higher (S : Finset (Fin 3)) (l m : ℕ) :
    Commute (basicPairHigher k S l) (basicPairHigher k S m) :=
  (((commute_higher_x k S l).pow_right _).mul_right
    ((commute_higher_gen k S l 1).mul_right (commute_higher_gen k S l 2))).smul_right _

theorem hasBidegree_basicPairGen (i : Fin 3) :
    (basicPair k).HasBidegree (basicPairGen k i) 2 (-1) :=
  fun a b m hm => by
    have h := (basicPairLine k).exteriorMul_mem_koszulPiece Finset.univ i hm
    rw [show a + 4 * b - 2 = a + 2 + 4 * (b + -1) by ring,
      show -b + 1 = -(b + -1) by ring] at h
    exact h

/-- The twisted action of the trivial permutation: the two strands have `ξ` and `-ξ`. -/
def basicPairAction : TwistedAction (basicPair k) 1 where
  ξ := ![basicPairGen k 0, -basicPairGen k 0]
  u l := basicPairHigher k Finset.univ l
  isTwistedAction :=
    { map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
      x_x := fun _ _ => Commute.refl _
      y_y := fun _ _ => Commute.refl _
      x_y := fun _ _ => Commute.refl _
      x_d := fun _ => Commute.zero_right _
      y_d := fun _ => Commute.zero_right _
      x_ξ := fun _ j => by
        fin_cases j
        exacts [commute_componentwise_gen k _ 0, (commute_componentwise_gen k _ 0).neg_right]
      y_ξ := fun _ j => by
        fin_cases j
        exacts [commute_componentwise_gen k _ 0, (commute_componentwise_gen k _ 0).neg_right]
      x_u := fun _ l => (commute_higher_x k _ l).symm
      y_u := fun _ l => (commute_higher_x k _ l).symm
      u_u := fun l m => commute_higher_higher k _ l m
      u_ξ := fun l i => by
        fin_cases i
        exacts [commute_higher_gen k _ l 0, (commute_higher_gen k _ l 0).neg_right]
      d_d := zero_mul _
      ξ_sq := fun i => mul_eq_zero_pair (wedge_mul_self _ _ _) i i
      ξ_ξ := fun i j => (mul_eq_zero_pair (wedge_mul_self _ _ _) i j).trans
        ((congrArg Neg.neg (mul_eq_zero_pair (wedge_mul_self _ _ _) j i)).trans neg_zero).symm
      d_ξ := fun i => LinearMap.ext fun v : BasicPairModule k => by
        change (0 : BasicPairModule k) + ![basicPairGen k 0, -basicPairGen k 0] i 0 = _
        rw [map_zero, add_zero]
        exact (sub_self _).symm
      u_zero := zero_nsmul _
      u_eq_zero := fun _ hl => absurd hl not_top_lt
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l _ => (LinearMap.ext fun v : BasicPairModule k => by
        change (0 : BasicPairModule k) - basicPairHigher k Finset.univ l 0 = 0
        rw [map_zero, sub_zero] :
          (0 : Module.End k (basicPair k).carrier) * _ - _ * 0 = 0).trans
        (sum_pair_eq_zero (A := Module.End k (BasicPairModule k)) _ _).symm }
  hasBidegree_ξ i := by
    fin_cases i
    · exact hasBidegree_basicPairGen k 0
    · exact fun a b m hm => neg_mem (hasBidegree_basicPairGen k 0 a b m hm)
  hasBidegree_u l a b m hm := by
    rcases Nat.lt_or_ge l 2 with hl | hl
    · rw [show basicPairHigher k Finset.univ l = 0 by
        interval_cases l <;> simp [basicPairHigher]]
      exact zero_mem _
    · refine nsmul_mem ?_ _
      have h := (((hasBidegree_xl (M := basicPair k) 0).pow (l - 2)).mul
        ((hasBidegree_basicPairGen k 1).mul (hasBidegree_basicPairGen k 2))) a b m hm
      rw [show a + (((l - 2 : ℕ) : ℤ) * 2 + (2 + 2)) = a + 2 * (l : ℤ) by
          rw [Nat.cast_sub hl]; push_cast; ring,
        show b + (((l - 2 : ℕ) : ℤ) * 0 + (-1 + -1)) = b + -2 by ring] at h
      exact h

/-- The values on the monomials containing `ξ`, as a module over `η₁`, `η₂`. -/
def xiPart : BasicPairModule k →ₗ[k]
    (basicPairLine k).KoszulCochains (Finset.univ.erase 0) :=
  LinearMap.pi fun I => LinearMap.proj
    (⟨insert 0 I.1, Finset.subset_univ _⟩ : {I : Finset (Fin 3) // I ⊆ Finset.univ})

theorem xiPart_apply (v : BasicPairModule k) (I) :
    xiPart k v I = v
      ⟨insert 0 I.1, Finset.subset_univ _⟩ :=
  rfl

theorem zero_notMem (I : {I : Finset (Fin 3) // I ⊆ Finset.univ.erase 0}) : (0 : Fin 3) ∉ I.1 :=
  fun h => Finset.notMem_erase _ _ (I.2 h)

/-- A family on the monomials in `η₁`, `η₂` extended by zero to the carrier. -/
def noXi : (basicPairLine k).KoszulCochains (Finset.univ.erase 0) →ₗ[k] BasicPairModule k :=
  LinearMap.pi fun J : {I : Finset (Fin 3) // I ⊆ Finset.univ} =>
    if h : 0 ∉ J.1 then
      LinearMap.proj ⟨J.1, Finset.subset_erase.mpr ⟨J.2, h⟩⟩
    else 0

theorem noXi_apply (w : (basicPairLine k).KoszulCochains (Finset.univ.erase 0))
    (J : {I : Finset (Fin 3) // I ⊆ Finset.univ}) :
    noXi k w J =
      if h : 0 ∉ J.1 then w ⟨J.1, Finset.subset_erase.mpr ⟨J.2, h⟩⟩ else 0 := by
  change LinearMap.pi _ w J = _
  rw [LinearMap.pi_apply]
  split <;> rfl

theorem koszulSign_insert_zero (J : Finset (Fin 3)) : koszulSign (insert 0 J) 0 = 1 := by
  simp [koszulSign]

/-- Every element is `ξ` times its `ξ`-part plus the `ξ`-part of `ξ` times it. -/
theorem gen_noXi_xiPart (v : BasicPairModule k) :
    basicPairGen k 0 (noXi k (xiPart k v)) + noXi k (xiPart k (basicPairGen k 0 v)) = v := by
  have hc : ∀ w : BasicPairModule k,
      noXi k (xiPart k w) = (basicPairLine k).contractVar Finset.univ 0 w := fun w => by
    refine funext fun (J : {I : Finset (Fin 3) // I ⊆ Finset.univ}) => ?_
    refine (noXi_apply k _ J).trans (Eq.trans ?_ ((basicPairLine k).contractVar_apply _ _ _ J).symm)
    by_cases h : 0 ∈ J.1
    · simp [h]
    · simp [h, koszulSign_insert_zero, xiPart_apply]
  rw [hc, hc]
  refine (LinearMap.congr_fun ((basicPairLine k).wedge_contract_add Finset.univ
    (Finset.mem_univ 0) 0) v).trans ?_
  rw [if_pos rfl]
  rfl

/-- The `ξ`-part of `ξ` times a family without `ξ` is that family. -/
theorem xiPart_gen_noXi (w : (basicPairLine k).KoszulCochains (Finset.univ.erase 0)) :
    xiPart k (basicPairGen k 0 (noXi k w)) = w := by
  funext I
  refine ((xiPart_apply k _ I).trans ((basicPairLine k).exteriorMul_apply _ 0 _ _)).trans ?_
  rw [if_pos (Finset.mem_insert_self _ _), koszulSign_insert_zero, one_smul]
  refine (noXi_apply k w _).trans ?_
  simp only [Finset.erase_insert (zero_notMem I), dif_pos (zero_notMem I)]

/-- `η₁` and `η₂` anticommute with taking the `ξ`-part. -/
theorem xiPart_gen (i : Fin 3) (hi : i ≠ 0) (v : BasicPairModule k) :
    xiPart k (basicPairGen k i v) =
      -(basicPairLine k).exteriorMul (Finset.univ.erase 0) i (xiPart k v) := by
  funext I
  refine ((xiPart_apply k _ I).trans ((basicPairLine k).exteriorMul_apply _ i _ _)).trans ?_
  rw [Pi.neg_apply, exteriorMul_apply]
  by_cases h : i ∈ I.1
  · have hs := koszulSign_erase_of_lt (Finset.mem_insert_self 0 I.1) (Fin.pos_iff_ne_zero.mpr hi)
    rw [Finset.erase_insert (zero_notMem I)] at hs
    rw [if_pos (Finset.mem_insert_of_mem h), if_pos h, hs, neg_smul, neg_neg, xiPart_apply]
    simp only [Finset.erase_insert_of_ne hi.symm]
  · rw [if_neg (by simp [hi, h]), if_neg h, neg_zero]

theorem xiPart_higher (l : ℕ) (v : BasicPairModule k) :
    xiPart k (basicPairHigher k Finset.univ l v) =
      basicPairHigher k (Finset.univ.erase 0) l (xiPart k v) := by
  have hx : ∀ (m : ℕ) (w : BasicPairModule k),
      xiPart k (((basicPairLine k).componentwise Finset.univ ((basicPairLine k).xl 0) ^ m) w) =
        ((basicPairLine k).componentwise _ ((basicPairLine k).xl 0) ^ m) (xiPart k w) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro w
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      exact congrArg _ rfl
  simp only [basicPairHigher, LinearMap.smul_apply, Module.End.mul_apply]
  refine (map_nsmul (xiPart k) _ _).trans (congrArg _ ((hx _ _).trans (congrArg _ ?_)))
  refine (xiPart_gen k 1 (by decide) _).trans ?_
  exact (congrArg (fun z => -(basicPairLine k).exteriorMul _ 1 z)
    (xiPart_gen k 2 (by decide) v)).trans (by rw [map_neg, neg_neg])

section Hochschild

theorem koszulOn_basicPair : (basicPair k).koszulOn Finset.univ = 0 := by
  rw [koszulOn]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show (basicPair k).theta i = 0 from sub_self _, map_zero, zero_mul]

/-- Every cochain is a class. -/
def basicPairClass : (basicPair k).HochschildTotal Finset.univ ≃ₗ[k]
    (basicPair k).KoszulCochains Finset.univ :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (LinearMap.ker ((basicPair k).koszulOn Finset.univ)).subtype
      fun _ hv => hv.choose_spec.symm.trans
        (LinearMap.congr_fun (koszulOn_basicPair k) hv.choose))
    ((Submodule.mkQ _).comp (LinearMap.codRestrict _ LinearMap.id fun _ =>
      LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_basicPair k) _)))
    (LinearMap.ext fun _ => rfl)
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- The classes of the reduction by `ξ`: one family for each monomial in the two exterior
generators of Hochschild cohomology. -/
abbrev BasicPairValue : Type :=
  {J : Finset (Fin 2) // J ⊆ Finset.univ} →
    (basicPairLine k).KoszulCochains (Finset.univ.erase 0)

/-- The `ξ`-part of a class. -/
def xiClass : (basicPair k).HochschildTotal Finset.univ →ₗ[k] BasicPairValue k :=
  (xiPart k).compLeft _ ∘ₗ (basicPairClass k).toLinearMap

/-- A value read as a class without `ξ`. -/
def noXiClass : BasicPairValue k →ₗ[k] (basicPair k).HochschildTotal Finset.univ :=
  (basicPairClass k).symm.toLinearMap ∘ₗ (noXi k).compLeft _

theorem basicPairClass_hochschildEnd (f : (basicPair k).biCentralizer) (z) (J) :
    basicPairClass k ((basicPair k).hochschildEnd Finset.univ f z) J =
      f.1 (basicPairClass k z J) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  rfl

theorem hochschildXi_basicPair_one :
    (basicPairAction k).hochschildXi Finset.univ 1 =
      -(basicPairAction k).hochschildXi Finset.univ 0 := by
  rw [hochschildXi, hochschildXi, ← map_neg]
  exact congrArg _ (Subtype.ext rfl)

theorem hochschildDifferential_basicPair :
    (basicPair k).hochschildDifferential Finset.univ = 0 := by
  rw [hochschildDifferential]
  exact (congrArg _ (Subtype.ext rfl)).trans (map_zero _)

theorem xiClass_apply (z : (basicPair k).HochschildTotal Finset.univ) (J) :
    xiClass k z J = xiPart k (basicPairClass k z J) :=
  rfl

theorem basicPairClass_noXiClass (w : BasicPairValue k) (J) :
    basicPairClass k (noXiClass k w) J = noXi k (w J) :=
  congrFun ((basicPairClass k).apply_symm_apply _) J

theorem basicPairClass_xi_zero (z : (basicPair k).HochschildTotal Finset.univ) (J) :
    basicPairClass k ((basicPairAction k).hochschildXi Finset.univ 0 z) J =
      basicPairGen k 0 (basicPairClass k z J) :=
  basicPairClass_hochschildEnd k _ z J

/-- `ξ` splits the classes into two halves. -/
theorem xi_noXi_xiClass (z : (basicPair k).HochschildTotal Finset.univ) :
    (basicPairAction k).hochschildXi Finset.univ 0 (noXiClass k (xiClass k z)) +
      noXiClass k (xiClass k ((basicPairAction k).hochschildXi Finset.univ 0 z)) = z := by
  refine (basicPairClass k).injective (funext fun J => ?_)
  rw [map_add, Pi.add_apply, basicPairClass_xi_zero, basicPairClass_noXiClass,
    basicPairClass_noXiClass, xiClass_apply, xiClass_apply, basicPairClass_xi_zero]
  exact gen_noXi_xiPart k _

theorem xiClass_xi_noXi (w : BasicPairValue k) :
    xiClass k ((basicPairAction k).hochschildXi Finset.univ 0 (noXiClass k w)) = w := by
  funext J
  rw [xiClass_apply, basicPairClass_xi_zero, basicPairClass_noXiClass]
  exact xiPart_gen_noXi k _

/-- The variable `x` on the values. -/
def valueX : Module.End k (BasicPairValue k) :=
  ((basicPairLine k).componentwise (Finset.univ.erase 0) ((basicPairLine k).xl 0)).compLeft _

/-- The higher homotopy on the values. -/
def valueHigher (l : ℕ) : Module.End k (BasicPairValue k) :=
  (basicPairHigher k (Finset.univ.erase 0) l).compLeft _

theorem xiClass_hochschildX (i : Fin 2) (z : (basicPair k).HochschildTotal Finset.univ) :
    xiClass k (hochschildX (basicPair k) Finset.univ i z) = valueX k (xiClass k z) := by
  funext J
  rw [xiClass_apply, hochschildX, basicPairClass_hochschildEnd]
  rfl

theorem xiClass_hochschildU (l : ℕ) (z : (basicPair k).HochschildTotal Finset.univ) :
    xiClass k ((basicPairAction k).hochschildU Finset.univ l z) =
      valueHigher k l (xiClass k z) := by
  funext J
  rw [xiClass_apply, hochschildU, basicPairClass_hochschildEnd]
  exact xiPart_higher k l _

end Hochschild

/-- The two cycles of the trivial permutation. -/
abbrev pairCycle (i : Fin 2) : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 2))) :=
  Quotient.mk _ i

theorem pairCycle_zero_ne_one : pairCycle 0 ≠ pairCycle 1 := fun h =>
  absurd (Equiv.Perm.sameCycle_one.mp (Quotient.exact h)) (by decide)

theorem pairCycle_cases
    (c : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 2)))) :
    c = pairCycle 0 ∨ c = pairCycle 1 := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  fin_cases i
  exacts [Or.inl rfl, Or.inr rfl]

/-- The polynomials in the variables of the two cycles. -/
abbrev PairPolynomial : Type :=
  MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 2)))) k

section Collapse

variable (V : Type) [AddCommGroup V] [Module k V]

/-- The two variables `y` identified. -/
def pairCollapse : PairPolynomial k →ₐ[k] MvPolynomial (Fin 1) k :=
  MvPolynomial.rename fun _ => 0

/-- The variable `y` read as the variable of the first cycle. -/
def pairSection : MvPolynomial (Fin 1) k →ₐ[k] PairPolynomial k :=
  MvPolynomial.rename fun _ => pairCycle 0

/-- The multiplication by `y 0 - y 1`. -/
def pairGap : Module.End k (PairPolynomial k ⊗[k] V) :=
  coeffMulX V (pairCycle 0) - coeffMulX V (pairCycle 1)

theorem pairGap_tmul (p : PairPolynomial k) (v : V) :
    pairGap k V (p ⊗ₜ[k] v) =
      ((MvPolynomial.X (pairCycle 0) - MvPolynomial.X (pairCycle 1)) * p) ⊗ₜ[k] v := by
  simp [pairGap, coeffMulX, coeffEnd_tmul, sub_mul, TensorProduct.sub_tmul]

/-- An element differs from the section of its collapse by a multiple of `y 0 - y 1`. -/
theorem sub_section_collapse_mem (t : PairPolynomial k ⊗[k] V) :
    t - (pairSection k).toLinearMap.rTensor V ((pairCollapse k).toLinearMap.rTensor V t) ∈
      LinearMap.range (pairGap k V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem ha hb
  | tmul p v =>
    suffices h : ∃ q, p - pairSection k (pairCollapse k p) =
        (MvPolynomial.X (pairCycle 0) - MvPolynomial.X (pairCycle 1)) * q by
      obtain ⟨q, hq⟩ := h
      exact ⟨q ⊗ₜ[k] v, by
        rw [pairGap_tmul, ← hq, TensorProduct.sub_tmul]
        simp⟩
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp [pairSection, pairCollapse]⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, mul_add, ← ha, ← hb]; ring⟩
    | mul_X p c hp =>
      obtain ⟨a, ha⟩ := hp
      have hX : pairSection k (pairCollapse k (MvPolynomial.X c)) =
          MvPolynomial.X (pairCycle 0) := by
        simp [pairSection, pairCollapse]
      rcases pairCycle_cases c with rfl | rfl
      · exact ⟨a * MvPolynomial.X (pairCycle 0), by
          rw [map_mul, map_mul, hX, ← mul_assoc, ← ha]; ring⟩
      · refine ⟨a * MvPolynomial.X (pairCycle 1) - pairSection k (pairCollapse k p), ?_⟩
        rw [map_mul, map_mul, hX, mul_sub, ← mul_assoc, ← ha]
        ring

theorem collapse_pairGap (t : PairPolynomial k ⊗[k] V) :
    (pairCollapse k).toLinearMap.rTensor V (pairGap k V t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | tmul p v =>
    rw [pairGap_tmul]
    simp [pairCollapse]

/-- The kernel of the identification of the two variables is the multiples of `y 0 - y 1`. -/
theorem exists_pairGap_of_collapse_eq_zero {t : PairPolynomial k ⊗[k] V}
    (h : (pairCollapse k).toLinearMap.rTensor V t = 0) : ∃ s, pairGap k V s = t := by
  have h' := sub_section_collapse_mem k V t
  rw [h, map_zero, sub_zero] at h'
  exact h'

/-- `y 0 - y 1` is not a zero divisor on `k[y 0, y 1] ⊗ V`. -/
theorem pairGap_injective : Function.Injective (pairGap k V) := by
  classical
  let φ : PairPolynomial k →ₐ[k] PairPolynomial k :=
    MvPolynomial.aeval fun c => if c = pairCycle 0 then
      MvPolynomial.X (pairCycle 0) + MvPolynomial.X (pairCycle 1) else MvPolynomial.X c
  let ψ : PairPolynomial k →ₐ[k] PairPolynomial k :=
    MvPolynomial.aeval fun c => if c = pairCycle 0 then
      MvPolynomial.X (pairCycle 0) - MvPolynomial.X (pairCycle 1) else MvPolynomial.X c
  have hψφ : ψ.comp φ = AlgHom.id k _ := MvPolynomial.algHom_ext fun c => by
    rcases pairCycle_cases c with rfl | rfl <;>
      simp [φ, ψ, pairCycle_zero_ne_one.symm]
  let r : PairPolynomial k →ₗ[k] PairPolynomial k :=
    (MvPolynomial.basisMonomials _ k).constr k fun m =>
      MvPolynomial.monomial (m - Finsupp.single (pairCycle 0) 1) (1 : k)
  have hr : ∀ p, r (MvPolynomial.X (pairCycle 0) * p) = p := fun p => by
    refine LinearMap.congr_fun (f := r ∘ₗ LinearMap.mulLeft k (MvPolynomial.X (pairCycle 0)))
      (g := LinearMap.id) ((MvPolynomial.basisMonomials _ k).ext fun m => ?_) p
    rw [MvPolynomial.coe_basisMonomials]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [show MvPolynomial.X (pairCycle 0) * MvPolynomial.monomial m (1 : k) =
        (MvPolynomial.basisMonomials _ k) (Finsupp.single (pairCycle 0) 1 + m) by
      simp [MvPolynomial.coe_basisMonomials, MvPolynomial.X, MvPolynomial.monomial_mul]]
    rw [Module.Basis.constr_basis, add_tsub_cancel_left]
  refine Function.LeftInverse.injective
    (g := (ψ.toLinearMap ∘ₗ r ∘ₗ φ.toLinearMap).rTensor V) fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul p v =>
    have hφ : φ (MvPolynomial.X (pairCycle 0) - MvPolynomial.X (pairCycle 1)) =
        MvPolynomial.X (pairCycle 0) := by
      simp [φ, pairCycle_zero_ne_one.symm]
    rw [pairGap_tmul, LinearMap.rTensor_tmul]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hφ, hr]
    rw [← AlgHom.comp_apply, hψφ, AlgHom.id_apply]

end Collapse

/-- The y-ified differential of the pair is `(y 0 - y 1) ξ`. -/
theorem yifiedD_basicPair (t : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ) :
    (basicPairAction k).yifiedD t =
      pairGap k _ (scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0) t) := by
  refine LinearMap.congr_fun (g := pairGap k _ ∘ₗ
    scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0))
    (TensorProduct.ext' fun p z => ?_) t
  simp only [yifiedD, extensionDifferential, LinearMap.add_apply, hochschildDifferential_basicPair,
    map_zero, zero_add, Fin.sum_univ_two,
    Module.End.mul_apply, LinearMap.comp_apply, scalarEnd_tmul, hochschildXi_basicPair_one,
    LinearMap.neg_apply, pairGap, LinearMap.sub_apply, map_neg,
    ← sub_eq_add_neg]

/-- The variables `y` identified and `ξ` read off: the map that computes the homology. -/
def basicPairCollapse :
    PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ →ₗ[k]
      MvPolynomial (Fin 1) k ⊗[k] BasicPairValue k :=
  TensorProduct.map (pairCollapse k).toLinearMap (xiClass k)

theorem yifiedD_eq_zero_iff
    (t : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ) :
    (basicPairAction k).yifiedD t = 0 ↔
      scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0) t = 0 := by
  rw [yifiedD_basicPair]
  exact ⟨fun h => pairGap_injective k _ (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

/-- Every value is taken at a cycle. -/
theorem exists_cycle_basicPairCollapse (w : MvPolynomial (Fin 1) k ⊗[k] BasicPairValue k) :
    ∃ t, (basicPairAction k).yifiedD t = 0 ∧ basicPairCollapse k t = w := by
  refine ⟨scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0)
    (TensorProduct.map (pairSection k).toLinearMap (noXiClass k) w), ?_, ?_⟩
  · rw [yifiedD_eq_zero_iff, ← Module.End.mul_apply, ← map_mul]
    have h : (basicPairAction k).hochschildXi Finset.univ 0 *
        (basicPairAction k).hochschildXi Finset.univ 0 = 0 :=
      ((basicPairAction k).isTwistedAction_hochschild Finset.univ
        (Finset.erase_subset (0 : Fin 2) _)).ξ_sq 0
    rw [h, map_zero, LinearMap.zero_apply]
  · induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul p z =>
      simp only [TensorProduct.map_tmul, scalarEnd_tmul, basicPairCollapse,
        AlgHom.toLinearMap_apply, xiClass_xi_noXi]
      congr 1
      simp only [pairCollapse, pairSection, MvPolynomial.rename_rename]
      rw [show ((fun _ => (0 : Fin 1)) ∘ fun _ : Fin 1 => pairCycle 0) = id from
        funext fun i => Subsingleton.elim _ _, MvPolynomial.rename_id_apply]

/-- On cycles the collapse is zero exactly on the boundaries. -/
theorem basicPairCollapse_eq_zero_iff
    {t : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ}
    (ht : (basicPairAction k).yifiedD t = 0) :
    basicPairCollapse k t = 0 ↔ t ∈ LinearMap.range (basicPairAction k).yifiedD := by
  have hmap : ∀ u, basicPairCollapse k u = (pairCollapse k).toLinearMap.rTensor _
      ((xiClass k).lTensor _ u) := fun u =>
    LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ (pairCollapse k).toLinearMap
      (xiClass k)).symm u
  refine ⟨fun h => ?_, ?_⟩
  · rw [yifiedD_eq_zero_iff] at ht
    obtain ⟨s, hs⟩ := exists_pairGap_of_collapse_eq_zero k _ ((hmap t).symm.trans h)
    have key : ∀ u : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ,
        scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0)
            ((noXiClass k).lTensor _ ((xiClass k).lTensor _ u)) +
          (noXiClass k).lTensor _ ((xiClass k).lTensor _
            (scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0) u)) = u := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        conv_rhs => rw [← ha, ← hb]
        simp only [map_add]
        abel
      | tmul p z =>
        simp only [scalarEnd_tmul, LinearMap.lTensor_tmul, ← TensorProduct.tmul_add,
          xi_noXi_xiClass]
    have hgap : ∀ u, (noXiClass k).lTensor (PairPolynomial k) (pairGap k _ u) =
        pairGap k _ ((noXiClass k).lTensor _ u) := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul p z => simp [pairGap_tmul]
    refine ⟨(noXiClass k).lTensor _ s, ?_⟩
    rw [yifiedD_basicPair]
    conv_rhs => rw [← key t, ht, map_zero, map_zero, add_zero, ← hs, hgap]
    rw [pairGap]
    simp only [LinearMap.sub_apply, map_sub]
    exact congrArg₂ (· - ·)
      (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ _).eq _)
      (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ _).eq _)
  · rintro ⟨s, rfl⟩
    rw [yifiedD_basicPair, hmap]
    generalize scalarEnd _ ((basicPairAction k).hochschildXi Finset.univ 0) s = u
    rw [show (xiClass k).lTensor (PairPolynomial k) (pairGap k _ u) =
        pairGap k _ ((xiClass k).lTensor _ u) by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul p z => simp [pairGap_tmul], collapse_pairGap]

theorem basicPairCollapse_scalarEnd (f : Module.End k ((basicPair k).HochschildTotal Finset.univ))
    (g : Module.End k (BasicPairValue k)) (h : ∀ z, xiClass k (f z) = g (xiClass k z))
    (t : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ) :
    basicPairCollapse k (scalarEnd _ f t) = scalarEnd _ g (basicPairCollapse k t) :=
  LinearMap.congr_fun (f := basicPairCollapse k ∘ₗ scalarEnd _ f)
    (g := scalarEnd _ g ∘ₗ basicPairCollapse k) (TensorProduct.ext' fun p z => by
      simp [basicPairCollapse, scalarEnd_tmul, h]) t

theorem basicPairCollapse_coeffMulX
    (c : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 2))))
    (t : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ) :
    basicPairCollapse k (coeffMulX _ c t) = coeffMulX _ 0 (basicPairCollapse k t) :=
  LinearMap.congr_fun (f := basicPairCollapse k ∘ₗ coeffMulX _ c)
    (g := coeffMulX _ 0 ∘ₗ basicPairCollapse k) (TensorProduct.ext' fun p z => by
      simp [basicPairCollapse, coeffMulX, coeffEnd_tmul, pairCollapse]) t

/-- The derivative by `y` is the sum of those by the variables of the two cycles. -/
theorem pderiv_pairCollapse (p : PairPolynomial k) :
    MvPolynomial.pderiv 0 (pairCollapse k p) =
      pairCollapse k (MvPolynomial.pderiv (pairCycle 0) p) +
        pairCollapse k (MvPolynomial.pderiv (pairCycle 1) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pairCollapse]
  | add p q hp hq => simp only [map_add, hp, hq]; abel
  | mul_X p c hp =>
    rcases pairCycle_cases c with rfl | rfl
    · simp only [map_mul, MvPolynomial.pderiv_mul, map_add,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne pairCycle_zero_ne_one,
        pairCollapse, MvPolynomial.rename_X, mul_one, mul_zero, add_zero]
      rw [show MvPolynomial.pderiv 0 (MvPolynomial.rename (fun _ => (0 : Fin 1)) p) = _ from hp]
      simp only [pairCollapse]
      ring
    · simp only [map_mul, MvPolynomial.pderiv_mul, map_add,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne pairCycle_zero_ne_one.symm,
        pairCollapse, MvPolynomial.rename_X, mul_one, mul_zero, add_zero]
      rw [show MvPolynomial.pderiv 0 (MvPolynomial.rename (fun _ => (0 : Fin 1)) p) = _ from hp]
      simp only [pairCollapse]
      ring

/-- The tautological operator reads `l x^(l-1) ∂/∂y + l (l - 1) x^(l-2) η₁ η₂`. -/
theorem basicPairCollapse_linkClass
    (R : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 2))) → Fin 2)
    (hR : ∀ c, Quotient.mk _ (R c) = c) (l : ℕ)
    (t : PairPolynomial k ⊗[k] (basicPair k).HochschildTotal Finset.univ) :
    basicPairCollapse k ((basicPairAction k).linkClass R hR l t) =
      (coeffDeriv _ (0 : Fin 1) * scalarEnd (Fin 1) ((l : Module.End k (BasicPairValue k)) *
          valueX k ^ (l - 1)) + scalarEnd (Fin 1) (valueHigher k l) :
        Module.End k (MvPolynomial (Fin 1) k ⊗[k] BasicPairValue k))
        (basicPairCollapse k t) := by
  classical
  have hc : linkCorrection 1 (hochschildX (basicPair k) Finset.univ)
      ((basicPairAction k).hochschildXi Finset.univ) R hR l = 0 := by
    rw [linkCorrection]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : Subsingleton {i : Fin 2 //
        Quotient.mk (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 2))) i = c} :=
      ⟨fun i j => Subtype.ext
        (Equiv.Perm.sameCycle_one.mp (Quotient.exact (i.2.trans j.2.symm)))⟩
    rw [cycleCorrection, Nat.sub_eq_zero_of_le (Fintype.card_le_one_iff_subsingleton.mpr this),
      Finset.range_zero, Finset.sum_empty]
  have hpow : ∀ (i : Fin 2) (m : ℕ) z, xiClass k ((hochschildX (basicPair k) Finset.univ i ^ m) z)
      = (valueX k ^ m) (xiClass k z) := by
    intro i m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro z
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih,
        xiClass_hochschildX]
  have hnat : ∀ (i : Fin 2) z, xiClass k (((l : Module.End k ((basicPair k).HochschildTotal
      Finset.univ)) * hochschildX (basicPair k) Finset.univ i ^ (l - 1)) z) =
      ((l : Module.End k (BasicPairValue k)) * valueX k ^ (l - 1)) (xiClass k z) := fun i z => by
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
      Module.End.natCast_apply, map_nsmul, hpow]
  have huniv : (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid
      (1 : Equiv.Perm (Fin 2))))) = {pairCycle 0, pairCycle 1} :=
    (Finset.eq_univ_iff_forall.mpr fun c => by
      rcases pairCycle_cases c with rfl | rfl <;> simp).symm
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p z =>
    simp only [linkClass, hc, add_zero, huniv, Finset.sum_pair pairCycle_zero_ne_one,
      LinearMap.add_apply, Module.End.mul_apply, scalarEnd_tmul, coeffDeriv,
      coeffEnd_tmul, Derivation.coeFn_coe, basicPairCollapse, TensorProduct.map_tmul, map_add,
      AlgHom.toLinearMap_apply]
    simp only [← Module.End.mul_apply, hnat, xiClass_hochschildU, ← TensorProduct.add_tmul,
      pderiv_pairCollapse]

end FurtherTheory
