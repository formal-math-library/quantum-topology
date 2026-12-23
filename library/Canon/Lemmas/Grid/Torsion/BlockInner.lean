/-
The block states of a diagram with the block at the left edge.
-/
import Canon.Lemmas.Grid.Torsion.BlockAcyclic
import Canon.Lemmas.Grid.Concordance.TopClass
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The complex of the block

For a knot diagram of size `k + 1` in the normal form of the right summand, the states through
the lower left corner form a complex on the permutations of the other `k` lines.  It has a cycle
on which a functional that kills boundaries takes the value one: the functional at the state of
the upper left corners of the `X`s, pulled back by the count with the top right `X`.

## Main definitions

* `Grid.Diagram.shiftIndex`: the diagram with its lines numbered by `Fin (0 + 1 + k)`.
* `Grid.Diagram.innerOp`: the complex.
* `Grid.Diagram.innerInclusion`: its embedding in the complex of the whole diagram.

## Main results

* `Grid.Diagram.IsInsertion.exists_inner_generator`: the cycle and the functional.
-/

open Fin Polynomial

namespace Grid

open Diagram

variable {o k : ℕ}

/-- A pair of permutations as a permutation of both parts determines them. -/
theorem blockPerm_inj {x x' : Equiv.Perm (Fin (o + 1))} {y y' : Equiv.Perm (Fin k)} :
    blockPerm x y = blockPerm x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨Equiv.ext fun i => ?_, Equiv.ext fun j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using congrArg (fun p : Equiv.Perm _ => p (castAdd k i)) h
  · simpa using congrArg (fun p : Equiv.Perm _ => p (natAdd (o + 1) j)) h

theorem isBlockState_blockPerm (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    IsBlockState (blockPerm x y) := by
  intro i hi
  induction i using Fin.addCases with
  | left i => exact absurd hi (by have := i.isLt; simp only [val_castAdd]; omega)
  | right j => rw [blockPerm_natAdd, val_natAdd]; omega

/-- Every block state is made of permutations of the two parts. -/
theorem exists_eq_blockPerm {s : Equiv.Perm (Fin (o + 1 + k))} (hs : IsBlockState s) :
    ∃ x y, s = blockPerm x y := by
  have h : Set.MapsTo (finSumFinEquiv.symm.permCongr s) (Set.range (Sum.inl : Fin (o + 1) → _))
      (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    rw [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left]
    have := hs.le_of_le (i := castAdd k i) (by simp only [val_castAdd]; omega)
    refine ⟨⟨s (castAdd k i), by omega⟩, ?_⟩
    rw [← finSumFinEquiv_symm_apply_castAdd]
    rfl
  obtain ⟨⟨x, y⟩, hxy⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h
  refine ⟨x, y, ?_⟩
  rw [blockPerm, show Equiv.sumCongr x y = Equiv.Perm.sumCongrHom _ _ (x, y) from rfl, hxy]
  ext i
  simp [Equiv.permCongr_apply]

theorem blockPerm_mul_swap_castAdd (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k))
    (a b : Fin (o + 1)) :
    blockPerm x y * Equiv.swap (castAdd k a) (castAdd k b) =
      blockPerm (x * Equiv.swap a b) y := by
  ext1 i
  induction i using Fin.addCases with
  | left i =>
    rw [Equiv.Perm.mul_apply, ← Function.Injective.map_swap (castAdd_injective _ _),
      blockPerm_castAdd, blockPerm_castAdd, Equiv.Perm.mul_apply]
  | right j =>
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne'
      (castAdd_lt_natAdd _ _).ne', blockPerm_natAdd, blockPerm_natAdd]

theorem blockPerm_mul_swap_natAdd (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k))
    (a b : Fin k) :
    blockPerm x y * Equiv.swap (natAdd (o + 1) a) (natAdd (o + 1) b) =
      blockPerm x (y * Equiv.swap a b) := by
  ext1 i
  induction i using Fin.addCases with
  | left i =>
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne
      (castAdd_lt_natAdd _ _).ne, blockPerm_castAdd, blockPerm_castAdd]
  | right j =>
    rw [Equiv.Perm.mul_apply, ← Function.Injective.map_swap (natAdd_injective _ _),
      blockPerm_natAdd, blockPerm_natAdd, Equiv.Perm.mul_apply]

namespace Diagram

/-- The diagram with its lines numbered by `Fin (0 + 1 + k)`. -/
def shiftIndex (G : Diagram (k + 1)) : Diagram (0 + 1 + k) :=
  ⟨(finCongr (by omega)).permCongr G.O, (finCongr (by omega)).permCongr G.X,
    fun i => by simpa [Equiv.permCongr_apply] using G.O_ne_X _⟩

theorem val_shiftIndex_O (G : Diagram (k + 1)) (i : Fin (0 + 1 + k)) :
    ((shiftIndex G).O i : ℕ) = G.O ⟨i, by omega⟩ := by
  simp [shiftIndex, Equiv.permCongr_apply]
  rfl

theorem val_shiftIndex_X (G : Diagram (k + 1)) (i : Fin (0 + 1 + k)) :
    ((shiftIndex G).X i : ℕ) = G.X ⟨i, by omega⟩ := by
  simp [shiftIndex, Equiv.permCongr_apply]
  rfl

theorem IsBlockRight.isInsertion_shiftIndex {G : Diagram (k + 1)} (h : G.IsBlockRight) :
    (shiftIndex G).IsInsertion where
  k_ne_zero := h.k_ne_zero
  X_corner := by
    ext
    rw [val_shiftIndex_X]
    exact congrArg Fin.val h.1
  X_top := by
    ext
    rw [val_shiftIndex_X, show (⟨(blockTop 0 k : ℕ), _⟩ : Fin (k + 1)) = last k from
      Fin.ext (by simp), h.2.1]
    simp
  O_le c hc := absurd hc (Nat.not_lt_zero _)
  X_le c hc := absurd hc (Nat.not_lt_zero _)
  O_top := by
    rw [val_shiftIndex_O, show (⟨(blockTop 0 k : ℕ), _⟩ : Fin (k + 1)) = last k from
      Fin.ext (by simp), h.2.2]
    simp

theorem sameCycle_next_shiftIndex {G : Diagram (k + 1)} (hG : ∀ i j, G.next.SameCycle i j)
    (i j : Fin (0 + 1 + k)) : (shiftIndex G).next.SameCycle i j := by
  have hnext : (shiftIndex G).next =
      (finCongr (by omega : k + 1 = 0 + 1 + k)).permCongr G.next := by
    ext i
    simp [shiftIndex, next, Equiv.permCongr_def, Equiv.Perm.inv_def]
  obtain ⟨e, he⟩ := hG (Fin.cast (by omega) i) (Fin.cast (by omega) j)
  refine ⟨e, ?_⟩
  rw [hnext, ← Equiv.permCongrHom_coe, ← map_zpow]
  simp [Equiv.permCongr_apply, he]

/-- The complex of a block at the left edge, on the permutations of its inner lines. -/
noncomputable def innerOp (H : Diagram (0 + 1 + k)) :
    States k →ₗ[(ZMod 2)[X]] States k :=
  Finsupp.linearCombination (ZMod 2)[X] fun y => ∑ a, ∑ b,
    if natAdd (0 + 1) a ≠ natAdd (0 + 1) b ∧
        (∀ i, InOpenArc (natAdd (0 + 1) a) (natAdd (0 + 1) b) i →
          ¬ InOpenArc (blockPerm 1 y (natAdd (0 + 1) a)) (blockPerm 1 y (natAdd (0 + 1) b))
            (blockPerm 1 y i)) ∧
        rectVec H.X (blockPerm 1 y) (natAdd (0 + 1) a) (natAdd (0 + 1) b) = 0 then
      Finsupp.single (y * Equiv.swap a b)
        (Polynomial.X ^ H.rectNumO (blockPerm 1 y) (natAdd (0 + 1) a) (natAdd (0 + 1) b))
    else 0

/-- The states of the inner lines among those of the whole diagram. -/
noncomputable def innerInclusion (k : ℕ) : States k →ₗ[(ZMod 2)[X]] States (0 + 1 + k) :=
  Finsupp.lmapDomain (ZMod 2)[X] (ZMod 2)[X] fun y => blockPerm 1 y

/-- **The inner complex is the subcomplex of the block states.** -/
theorem IsInsertion.totalOp_innerInclusion {H : Diagram (0 + 1 + k)} (hH : H.IsInsertion)
    (z : States k) :
    H.totalOp 0 (innerInclusion k z) = innerInclusion k (innerOp H z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y p =>
    rw [innerInclusion, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, totalOp_single,
      innerOp, Finsupp.linearCombination_single, map_smul, map_sum, Fin.sum_univ_add]
    congr 1
    refine Eq.trans ?_ (zero_add _)
    refine congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
    · rw [Fin.sum_univ_add, Finset.sum_eq_zero fun b _ => ?_,
        Finset.sum_eq_zero fun b _ => ?_, add_zero]
      · refine if_neg fun h => ?_
        have := (hH.le_iff_le (isBlockState_blockPerm 1 y) h.2.2).1 (by simp)
        simp at this
      · exact if_neg fun h => h.1 (congrArg _ (Subsingleton.elim (α := Fin 1) a b))
    · rw [map_sum, Fin.sum_univ_add]
      refine Eq.trans ?_ (zero_add _)
      refine congrArg₂ (· + ·) (Finset.sum_eq_zero fun b _ => ?_)
        (Finset.sum_congr rfl fun b _ => ?_)
      · refine if_neg fun h => ?_
        have := (hH.le_iff_le (isBlockState_blockPerm 1 y) h.2.2).2 (by simp)
        simp at this
      · rw [apply_ite (Finsupp.lmapDomain (ZMod 2)[X] (ZMod 2)[X] _), map_zero,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, blockPerm_mul_swap_natAdd]

/-- A free module over a principal ideal domain with an endomorphism of square zero has a cycle
on which some functional that kills boundaries is one, as soon as some such functional does not
vanish on all cycles. -/
private theorem exists_apply_eq_one {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Finite ι] (d : (ι →₀ R) →ₗ[R] ι →₀ R) (hdd : ∀ y, d (d y) = 0)
    (c : (ι →₀ R) →ₗ[R] R) (hc : ∀ y, c (d y) = 0) {u : ι →₀ R} (hu : d u = 0) (hcu : c u ≠ 0) :
    ∃ (z : ι →₀ R) (φ : (ι →₀ R) →ₗ[R] R), d z = 0 ∧ (∀ y, φ (d y) = 0) ∧ φ z = 1 := by
  obtain ⟨_, b⟩ := Submodule.basisOfPid Finsupp.basisSingleOne (LinearMap.range d)
  have : Module.Free R (LinearMap.range d) := Module.Free.of_basis b
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  have hds : ∀ w, d (s w) = w := fun w => congrArg Subtype.val (LinearMap.congr_fun hs w)
  -- the projection on the cycles
  let p : (ι →₀ R) →ₗ[R] ι →₀ R := LinearMap.id - s ∘ₗ d.rangeRestrict
  have hdp : ∀ y, d (p y) = 0 := fun y => by simp [p, hds]
  have hp : ∀ y, d y = 0 → p y = y := fun y hy => by
    have : d.rangeRestrict y = 0 := Subtype.ext hy
    simp [p, this]
  set g := Submodule.IsPrincipal.generator (LinearMap.range (c ∘ₗ p))
  have hg : ∀ y, ∃ q, c (p y) = q * g := fun y => by
    obtain ⟨q, hq⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator _).1
      (LinearMap.mem_range_self (c ∘ₗ p) y)
    exact ⟨q, hq⟩
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.generator_mem (LinearMap.range (c ∘ₗ p))
  have hg0 : g ≠ 0 := fun h => hcu (by
    obtain ⟨q, hq⟩ := hg u
    rw [← hp u hu, hq, h, mul_zero])
  choose q hq using fun i => hg (Finsupp.single i 1)
  set φ := Finsupp.linearCombination R q
  have hφ : ∀ y, c (p y) = φ y * g := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_mul]
    | single i r =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, hq,
        Finsupp.linearCombination_single, one_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  refine ⟨p z, φ, hdp z, fun y => ?_, ?_⟩
  · refine mul_right_cancel₀ hg0 ?_
    rw [← hφ, hp _ (hdd y), hc, zero_mul]
  · refine mul_right_cancel₀ hg0 ?_
    rw [← hφ, hp _ (hdp z), one_mul]
    exact hz

/-- The state of the upper left corners of the squares with an `X` is the end of no rectangle
without `X`. -/
private theorem totalOp_zero_apply_trans_finRotate {m : ℕ} (G : Diagram m) (z : States m) :
    G.totalOp 0 z (G.X.trans (finRotate m)) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, add_zero]
  | single x p =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    convert mul_zero p
    by_contra h
    obtain ⟨a, b, hab, -, hv, ht⟩ := exists_of_totalOp_ne_zero h
    refine not_inArc_of_rectVec_eq_zero hv a ?_
    have hta := congrArg (fun q : Equiv.Perm _ => q a) ht
    have : NeZero m := a.neZero
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.trans_apply, finRotate_apply,
      Fin.ext_iff, Fin.val_add, Fin.val_one'] at hta
    have hne : (x a : ℕ) ≠ x b := fun h => hab (x.injective (Fin.ext h))
    have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    have := (G.X a).isLt
    have := (x b).isLt
    simp only [InArc, Fin.lt_def, Fin.le_def]
    rw [Nat.mod_eq_of_lt (show 1 < m by omega)] at hta
    rcases Nat.lt_or_ge ((G.X a : ℕ) + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h] at hta
      omega
    · rw [show (G.X a : ℕ) + 1 = m by omega, Nat.mod_self] at hta
      omega

/-- Some cycle of the complex has a coefficient at the state of the upper left corners of the
`X`s: with all variables one it is that of the unknot, and its cycles lift by the weights that
count markings. -/
private theorem exists_cycle_apply_ne_zero {m : ℕ} (G : Diagram m) (hm : 2 ≤ m) :
    ∃ w : States m, G.totalOp 0 w = 0 ∧ w (G.X.trans (finRotate m)) ≠ 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  let G' : Diagram (m + 2) := ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩
  obtain ⟨c, -, hdc, hc⟩ := G'.exists_cycle_topCoeff_eq_one
  let w : Fin (m + 2) → Fin (m + 2) → ℤ := fun c r =>
    (if r = G.O c then 1 else 0) - if r = G.X c then 1 else 0
  set g := weightPotential w
  set L := ∑ x, |g x|
  have hL : ∀ x, 0 ≤ L - g x := fun x => sub_nonneg.2 ((le_abs_self _).trans
    (Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (Finset.mem_univ x)))
  let e : Equiv.Perm (Fin (m + 2)) → ℕ := fun x => (L - g x).toNat
  let lift : (Equiv.Perm (Fin (m + 2)) →₀ ZMod 2) →ₗ[ZMod 2] States (m + 2) :=
    Finsupp.linearCombination (ZMod 2) fun x => Finsupp.single x (Polynomial.X ^ e x)
  have hrow : ∀ r, ∑ c, w c r = 0 := fun r => by
    rw [Finset.sum_sub_distrib,
      Fintype.sum_eq_single (G.O.symm r) fun i hi => if_neg fun h => hi (by rw [h]; simp),
      Fintype.sum_eq_single (G.X.symm r) fun i hi => if_neg fun h => hi (by rw [h]; simp)]
    simp
  have hcol : ∀ c, ∑ r, w c r = 0 := fun c => by simp [w, Finset.sum_sub_distrib]
  have he : ∀ x a b, a ≠ b → rectVec G.X x a b = 0 →
      e x + G.rectNumO x a b = e (x * Equiv.swap a b) := by
    intro x a b hab hv
    have h := weightPotential_sub_swap w hrow hcol x hab
    have hsum : (∑ c, ∑ r, if InArc a b c ∧ InArc (x a) (x b) r then w c r else 0) =
        G.rectNumO x a b := by
      rw [rectNumO, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hX := not_inArc_of_rectVec_eq_zero hv c
      by_cases hc : InArc a b c
      · simp only [hc, true_and] at hX ⊢
        rw [Finset.sum_congr rfl fun r _ => show (if InArc (x a) (x b) r then w c r else 0) =
          if r = G.O c then (if InArc (x a) (x b) (G.O c) then 1 else 0) else 0 by
            by_cases h1 : r = G.O c
            · subst h1; simp [w, G.O_ne_X c]
            · by_cases h2 : r = G.X c
              · subst h2; simp [hX, h1]
              · simp [w, h1, h2]]
        simp
      · simp [hc]
    rw [hsum] at h
    change g x - g _ = _ at h
    have h1 := hL x
    have h2 := hL (x * Equiv.swap a b)
    simp only [e]
    omega
  have hlift : ∀ z, G.totalOp 0 (lift z) = lift (G'.rectCount ∅ z) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x r =>
      rw [← Finsupp.smul_single_one, map_smul lift, map_smul (G'.rectCount ∅), map_smul lift,
        LinearMap.map_smul_of_tower]
      congr 1
      rw [rectCount_single, map_sum]
      simp only [apply_ite lift, map_zero]
      rw [← Finset.sum_filter, Finset.filter_filter, show lift (Finsupp.single x 1) = _ from
        Finsupp.linearCombination_single _ _ _, one_smul, totalOp_single,
        EmptyRectB.sum_filter_src x (fun r => G'.rectContent r.rect = ∅) _
          (fun a b => rectVec G.X x a b = 0)
          (fun a b => lift (Finsupp.single (x * Equiv.swap a b) 1))]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_ite, smul_zero]
        refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
        rw [show lift (Finsupp.single (x * Equiv.swap a b) 1) = _ from
          Finsupp.linearCombination_single _ _ _, one_smul, Finsupp.smul_single, smul_eq_mul,
          ← pow_add, he x a b h.1 h.2.2]
      · intro a b hab h
        simp only [rectContent, EmptyRectB.chain_ofCols, funext_iff]
        simp [G', rectVec]
      · intro a b hab h
        rfl
  set c₁ := coeffMap (m + 2) 0 c
  refine ⟨lift c₁, ?_, ?_⟩
  · rw [hlift, ← coeffMap_zero_differential, hdc, map_zero, map_zero]
  · have hval : ∀ (z : Equiv.Perm (Fin (m + 2)) →₀ ZMod 2) y,
        lift z y = z y • Polynomial.X ^ e y := by
      intro z y
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, add_smul]
      | single x r =>
        rw [show lift (Finsupp.single x r) = _ from Finsupp.linearCombination_single _ _ _]
        by_cases hxy : x = y <;> simp [hxy]
    rw [hval, show c₁ (G.X.trans (finRotate (m + 2))) = 1 by
      rw [← hc, topCoeff_apply, MvPolynomial.constantCoeff_eq]; rfl, one_smul]
    exact pow_ne_zero _ Polynomial.X_ne_zero

theorem innerInclusion_injective (k : ℕ) : Function.Injective (innerInclusion k) :=
  Finsupp.mapDomain_injective fun _ _ h => (blockPerm_inj.1 h).2

theorem exists_innerInclusion_eq (z : States (0 + 1 + k)) :
    ∃ u, innerInclusion k u = blockProj 0 k z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨u', hu'⟩ := hb
    exact ⟨u + u', by rw [map_add, hu, hu', map_add]⟩
  | single x p =>
    rw [blockProj_single]
    split_ifs with hx
    · obtain ⟨a, y, rfl⟩ := exists_eq_blockPerm hx
      exact ⟨Finsupp.single y p, by
        rw [innerInclusion, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          show a = 1 from Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _]⟩
    · exact ⟨0, map_zero _⟩

/-- **A cycle of the inner complex and a functional.**  For a knot there is an inner cycle on
which a functional that kills the boundaries takes the value one. -/
theorem IsInsertion.exists_inner_generator {H : Diagram (0 + 1 + k)} (hH : H.IsInsertion)
    (hknot : ∀ i j, H.next.SameCycle i j) :
    ∃ (z : States k) (φ : States k →ₗ[(ZMod 2)[X]] (ZMod 2)[X]),
      innerOp H z = 0 ∧ (∀ y, φ (innerOp H y) = 0) ∧ φ z = 1 := by
  have hk := hH.k_ne_zero
  have : NeZero (0 + 1 + k) := ⟨by omega⟩
  obtain ⟨w, hdw, hwt⟩ := exists_cycle_apply_ne_zero H (by omega)
  set t := H.X.trans (finRotate (0 + 1 + k))
  set d := H.totalOp 0
  set f := H.totalOp (Pi.single (blockTop 0 k) 1)
  have hdd := H.totalOp_zero_comp_self
  have hanti := H.totalOp_homotopy (blockTop 0 k)
  have hsub := hH.blockProj_totalOp
  have ht : ¬ IsBlockState t := fun h => by
    have h1 := h (blockTop 0 k) (by simp only [val_blockTop]; omega)
    simp only [t, Equiv.trans_apply, hH.X_top, finRotate_apply, Fin.val_add, Fin.val_one',
      val_blockTop] at h1
    rw [Nat.mod_eq_of_lt (show 1 < 0 + 1 + k by omega), show 0 + k + 1 = 0 + 1 + k by omega,
      Nat.mod_self] at h1
    exact Nat.lt_irrefl 0 h1
  have hπt : ∀ x, blockProj 0 k x t = 0 := fun x => by rw [blockProj_apply, if_neg ht]
  have hn : LinearMap.blockCone d f (blockProj 0 k) (w - blockProj 0 k w) = 0 := by
    simp only [LinearMap.blockCone_apply, map_sub, blockProj_blockProj, sub_self, map_zero, d,
      hsub, hdw]
  obtain ⟨u, hu⟩ := hH.mem_range_blockCone hknot _ hn
  have hdu : d (blockProj 0 k u) = 0 := by
    have h := congrArg (blockProj 0 k) hu
    simpa only [LinearMap.blockCone_apply, map_add, map_sub, blockProj_blockProj, sub_self,
      add_zero, d, hsub] using h
  have hfu : f (blockProj 0 k u) t = w t := by
    have h := congrArg (fun s : States (0 + 1 + k) => s t) hu
    have hd0 : ∀ z, H.totalOp 0 z t = 0 := fun z => totalOp_zero_apply_trans_finRotate H z
    simpa only [LinearMap.blockCone_apply, Finsupp.add_apply, Finsupp.sub_apply, hπt, sub_zero,
      hd0, zero_add, add_zero] using h
  obtain ⟨u', hu'⟩ := exists_innerInclusion_eq (k := k) u
  have hι := hH.totalOp_innerInclusion
  refine exists_apply_eq_one (innerOp H) (fun y => innerInclusion_injective k ?_)
    (Finsupp.lapply t ∘ₗ f ∘ₗ innerInclusion k) (fun y => ?_)
    (u := u') (innerInclusion_injective k ?_) ?_
  · rw [← hι, ← hι, hdd, map_zero]
  · simp only [LinearMap.comp_apply, Finsupp.lapply_apply, ← hι]
    rw [show f (d (innerInclusion k y)) = -d (f (innerInclusion k y)) from
      eq_neg_of_add_eq_zero_right (hanti _), Finsupp.neg_apply,
      totalOp_zero_apply_trans_finRotate, neg_zero]
  · rw [← hι, hu', map_zero, hdu]
  · simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, hu', hfu] using hwt

end Diagram

end Grid
