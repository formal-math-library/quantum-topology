/-
The homomorphism of surface groups of a cyclic covering: it is injective, and its image.
-/
import Canon.Published2.SurfaceGroup.CyclicCover
import Canon.Published2.SurfaceGroup.Homology
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The group of a cyclic covering of a surface

The group of the surface of genus `g + 1` acts on the sheets of its cyclic covering of degree `m`,
labelled by the elements of the group of the covering surface. This action undoes the homomorphism
of the covering, so that this is injective, and every element is a power of the generator `a 0`
times an element of its image.

## Main results

* `Published2.SurfaceGroup.cyclicCover_injective`: the homomorphism is injective.
* `Published2.SurfaceGroup.mem_range_cyclicCover`: its image consists of the elements in which the
  generator `a 0` occurs with a sum of exponents divisible by `m`.
* `Published2.SurfaceGroup.index_range_cyclicCover`: the image has index `m`.
-/

open scoped commutatorElement

namespace Published2.SurfaceGroup

variable {m g : ℕ}

/-- The value at `a 0`. -/
@[simp]
theorem cyclicCover_inl_zero : cyclicCover m g (gen (.inl 0)) = gen (.inl 0) ^ m := by
  rw [cyclicCover, PresentedGroup.toGroup.of]
  rfl

/-- The value at `b 0`. -/
@[simp]
theorem cyclicCover_inr_zero : cyclicCover m g (gen (.inr 0)) = gen (.inr 0) := by
  rw [cyclicCover, PresentedGroup.toGroup.of]
  rfl

/-- The values at the other generators `a i`. -/
@[simp]
theorem cyclicCover_inl_succ (i : Fin (m * g)) : cyclicCover m g (gen (.inl i.succ)) =
    MulAut.conj (gen (.inl 0) ^ (i.divNat : ℕ)) (gen (.inl i.modNat.succ)) := by
  rw [cyclicCover, PresentedGroup.toGroup.of]
  rfl

/-- The values at the other generators `b i`. -/
@[simp]
theorem cyclicCover_inr_succ (i : Fin (m * g)) : cyclicCover m g (gen (.inr i.succ)) =
    MulAut.conj (gen (.inl 0) ^ (i.divNat : ℕ)) (gen (.inr i.modNat.succ)) := by
  rw [cyclicCover, PresentedGroup.toGroup.of]
  rfl

/-- Left multiplications of the copies of a group on the sheets. -/
def sheetwise (m : ℕ) (K : Type*) [Group K] : (Fin m → K) →* Equiv.Perm (Fin m × K) where
  toFun f := Equiv.prodShear (Equiv.refl _) fun k => Equiv.mulLeft (f k)
  map_one' := by ext x <;> simp
  map_mul' f f' := by ext x <;> simp

/-- The product of the commutators of the handles of one sheet. -/
def sheetProd (m g : ℕ) (k : Fin m) : SurfaceGroup (m * g + 1) :=
  (List.ofFn fun j : Fin g => ⁅gen (.inl (finProdFinEquiv (k, j)).succ),
    gen (.inr (finProdFinEquiv (k, j)).succ)⁆).prod

/-- The product of the commutators of the handles of the first sheets. -/
def firstSheets (m g k : ℕ) : SurfaceGroup (m * g + 1) :=
  (List.ofFn fun i : Fin k => if h : (i : ℕ) < m then sheetProd m g ⟨i, h⟩ else 1).prod

/-- One more sheet. -/
theorem firstSheets_succ (k : Fin m) :
    firstSheets m g (k + 1) = firstSheets m g k * sheetProd m g k := by
  rw [firstSheets, List.ofFn_succ', List.prod_concat]
  simp [firstSheets]

/-- The relation of the covering surface, sheet by sheet. -/
theorem commutator_mul_firstSheets :
    ⁅gen (n := m * g + 1) (.inl 0), gen (.inr 0)⁆ * firstSheets m g m = 1 := by
  rw [← relation_succ, List.ofFn_mul, List.prod_flatten, List.map_ofFn, firstSheets]
  congr 3
  funext k
  rw [dif_pos k.2, Function.comp_apply, sheetProd]
  congr 2
  funext j
  have h : finProdFinEquiv (k, j) = ⟨k * g + j, by
      simpa [add_comm, mul_comm] using (finProdFinEquiv (k, j)).2⟩ :=
    Fin.ext (by simp [add_comm, mul_comm])
  rw [h]

/-- The number of the next sheet. -/
theorem val_finRotate (k : Fin m) :
    (finRotate m k : ℕ) = if (k : ℕ) + 1 = m then 0 else (k : ℕ) + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.pos.ne'
  rw [coe_finRotate]
  exact if_congr (by simp [Fin.ext_iff]) rfl rfl

/-- The step to the next sheet. -/
def turn (m g : ℕ) : Equiv.Perm (Fin m × SurfaceGroup (m * g + 1)) :=
  Equiv.prodShear (finRotate m) fun k =>
    Equiv.mulLeft (if (k : ℕ) + 1 = m then (gen (.inl 0))⁻¹ else 1)

/-- The steps of the standard generators of the covered surface. -/
def step (m g : ℕ) : Fin (g + 1) ⊕ Fin (g + 1) → Equiv.Perm (Fin m × SurfaceGroup (m * g + 1)) :=
  Sum.elim
    (Fin.cons (turn m g)⁻¹ fun j => sheetwise m _ fun k => gen (.inl (finProdFinEquiv (k, j)).succ))
    (Fin.cons (sheetwise m _ fun k => (firstSheets m g k)⁻¹ * gen (.inr 0)) fun j =>
      sheetwise m _ fun k => gen (.inr (finProdFinEquiv (k, j)).succ))

/-- The steps satisfy the relation of the covered surface. -/
theorem lift_step : ∀ r ∈ ({SurfaceGroup.relator (g + 1)} : Set (FreeGroup _)),
    FreeGroup.lift (step m g) r = 1 := by
  rintro _ rfl
  have h : (List.ofFn fun j : Fin g => ⁅step m g (.inl j.succ), step m g (.inr j.succ)⁆).prod =
      sheetwise m _ (sheetProd m g) := by
    have h' : sheetProd m g = (List.ofFn fun j : Fin g =>
        ⁅fun k : Fin m => gen (n := m * g + 1) (.inl (finProdFinEquiv (k, j)).succ),
          fun k : Fin m => gen (.inr (finProdFinEquiv (k, j)).succ)⁆).prod := by
      funext k
      refine Eq.trans ?_ (map_list_prod (Pi.evalMonoidHom (fun _ => SurfaceGroup (m * g + 1)) k) _).symm
      rw [List.map_ofFn]
      rfl
    rw [h', map_list_prod, List.map_ofFn]
    congr 2
    funext j
    exact (map_commutatorElement _ _ _).symm
  have hkey : step m g (.inr 0) * turn m g =
      turn m g * ((sheetwise m _ (sheetProd m g))⁻¹ * step m g (.inr 0)) := by
    rw [← map_inv]
    refine Equiv.ext fun ⟨k, y⟩ => Prod.ext rfl ?_
    have := k.neZero
    show (firstSheets m g (finRotate m k))⁻¹ * gen (.inr 0) *
        ((if (k : ℕ) + 1 = m then (gen (.inl 0))⁻¹ else 1) * y) =
      (if (k : ℕ) + 1 = m then (gen (.inl 0))⁻¹ else 1) *
        ((sheetProd m g k)⁻¹ * ((firstSheets m g k)⁻¹ * gen (.inr 0) * y))
    have hk := firstSheets_succ (g := g) k
    rw [val_finRotate]
    split_ifs with h'
    · have hm := commutator_mul_firstSheets (m := m) (g := g)
      rw [h'] at hk
      rw [hk, commutatorElement_def] at hm
      rw [show sheetProd m g k = (firstSheets m g k)⁻¹ * (gen (.inr 0) * gen (.inl 0) *
        (gen (.inr 0))⁻¹ * (gen (.inl 0))⁻¹) by rw [eq_inv_mul_iff_mul_eq, eq_inv_of_mul_eq_one_right hm]; group]
      simp only [firstSheets, List.ofFn_zero, List.prod_nil]
      group
    · rw [hk]
      group
  rw [lift_relator_succ, h, commutatorElement_def, show step m g (.inl 0) = (turn m g)⁻¹ from rfl,
    inv_inv, mul_assoc _ _ (turn m g), hkey]
  group

/-- The action of the group of the covered surface on the sheets. -/
def sheetAction (m g : ℕ) :
    SurfaceGroup (g + 1) →* Equiv.Perm (Fin m × SurfaceGroup (m * g + 1)) :=
  PresentedGroup.toGroup lift_step

/-- The action of a standard generator. -/
@[simp]
theorem sheetAction_gen (x : Fin (g + 1) ⊕ Fin (g + 1)) :
    sheetAction m g (gen x) = step m g x := by
  rw [sheetAction, PresentedGroup.toGroup.of]

/-- A turn, sheet by sheet. -/
theorem turn_apply (k : Fin m) (y : SurfaceGroup (m * g + 1)) : turn m g (k, y) =
    (finRotate m k, (if (k : ℕ) + 1 = m then (gen (.inl 0))⁻¹ else 1) * y) := rfl

/-- The first turns lead from the first sheet to the others. -/
theorem turn_pow_apply (k : Fin m) (y : SurfaceGroup (m * g + 1)) :
    (turn m g ^ (k : ℕ)) (⟨0, k.pos⟩, y) = (k, y) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (k.lt_succ_self.trans hk)
    simp only at ih' ⊢
    rw [pow_succ', Equiv.Perm.mul_apply, ih', turn_apply]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [val_finRotate, if_neg hk.ne]
    · rw [if_neg hk.ne, one_mul]

/-- All turns lead back to the first sheet. -/
theorem turn_pow_self (hm : 0 < m) (y : SurfaceGroup (m * g + 1)) :
    (turn m g ^ m) (⟨0, hm⟩, y) = (⟨0, hm⟩, (gen (.inl 0))⁻¹ * y) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ', Equiv.Perm.mul_apply]
  refine (congrArg (turn (n + 1) g) (turn_pow_apply (Fin.last n) y)).trans ?_
  rw [turn_apply]
  refine Prod.ext (Fin.ext ?_) ?_
  · rw [val_finRotate, if_pos (by simp)]
  · exact congrArg (· * y) (if_pos (by simp))

/-- The action undoes the homomorphism of the covering. -/
theorem sheetAction_cyclicCover (hm : 0 < m) (x y : SurfaceGroup (m * g + 1)) :
    sheetAction m g (cyclicCover m g x) (⟨0, hm⟩, y) = (⟨0, hm⟩, x * y) := by
  let H : Subgroup (SurfaceGroup (m * g + 1)) :=
    { carrier := {x | ∀ y, sheetAction m g (cyclicCover m g x) (⟨0, hm⟩, y) = (⟨0, hm⟩, x * y)}
      one_mem' := fun y => by simp
      mul_mem' := fun {u v} hu hv y => by
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, hv, hu, mul_assoc]
      inv_mem' := fun {u} hu y => by
        rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hu, mul_inv_cancel_left] }
  have hconj : ∀ (i : Fin (m * g)) (s : Fin (g + 1) ⊕ Fin (g + 1)) (z : SurfaceGroup (m * g + 1)),
      (∀ y, step m g s (i.divNat, y) = (i.divNat, z * y)) → ∀ y,
        sheetAction m g (MulAut.conj (gen (.inl 0) ^ (i.divNat : ℕ)) (gen s)) (⟨0, hm⟩, y) =
          (⟨0, hm⟩, z * y) := by
    intro i s z hs y
    have h0 : sheetAction m g (gen (.inl 0)) = (turn m g)⁻¹ := sheetAction_gen _
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_pow, h0, sheetAction_gen, inv_pow, inv_inv,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, turn_pow_apply i.divNat, hs,
      Equiv.Perm.inv_eq_iff_eq, turn_pow_apply i.divNat]
  have hi : ∀ i : Fin (m * g), finProdFinEquiv (i.divNat, i.modNat) = i :=
    finProdFinEquiv.apply_symm_apply
  refine PresentedGroup.generated_by _ H (fun s => ?_) x y
  show ∀ y, sheetAction m g (cyclicCover m g (gen s)) (⟨0, hm⟩, y) = (⟨0, hm⟩, gen s * y)
  rcases s with i | i <;> induction i using Fin.cases with
  | zero => ?_
  | succ i => ?_
  · intro y
    have h0 : sheetAction m g (gen (.inl 0)) = (turn m g)⁻¹ := sheetAction_gen _
    rw [cyclicCover_inl_zero, map_pow, h0, inv_pow, Equiv.Perm.inv_eq_iff_eq, turn_pow_self,
      inv_mul_cancel_left]
  · rw [cyclicCover_inl_succ]
    exact hconj i _ _ fun y => Prod.ext rfl (congrArg (fun i => gen (.inl i.succ) * y) (hi i))
  · intro y
    rw [cyclicCover_inr_zero, sheetAction_gen]
    exact Prod.ext rfl (by simp [step, sheetwise, firstSheets])
  · rw [cyclicCover_inr_succ]
    exact hconj i _ _ fun y => Prod.ext rfl (congrArg (fun i => gen (.inr i.succ) * y) (hi i))

/-- The homomorphism of a covering of positive degree is injective. -/
theorem cyclicCover_injective (hm : 0 < m) : Function.Injective (cyclicCover m g) := fun x y h => by
  have hx := sheetAction_cyclicCover hm x 1
  rw [h, sheetAction_cyclicCover hm y 1, mul_one, mul_one] at hx
  exact (congrArg Prod.snd hx).symm

/-- The homomorphism takes the handles of the first sheets to conjugates of the handles of the
covered surface after the first one. -/
theorem cyclicCover_firstSheets {k : ℕ} (hk : k ≤ m) :
    cyclicCover m g (firstSheets m g k) = (List.ofFn fun i : Fin k =>
      MulAut.conj (gen (.inl 0) ^ (i : ℕ)) (List.ofFn fun j : Fin g =>
        ⁅gen (n := g + 1) (.inl j.succ), gen (.inr j.succ)⁆).prod).prod := by
  rw [firstSheets, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  have hi : (i : ℕ) < m := i.2.trans_le hk
  have h : ∀ j : Fin g, (finProdFinEquiv ((⟨i, hi⟩ : Fin m), j)).divNat = ⟨i, hi⟩ ∧
      (finProdFinEquiv ((⟨i, hi⟩ : Fin m), j)).modNat = j := fun j =>
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply ((⟨i, hi⟩ : Fin m), j))
  rw [Function.comp_apply, dif_pos hi, sheetProd, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  congr 2
  funext j
  rw [Function.comp_apply, map_commutatorElement, cyclicCover_inl_succ, cyclicCover_inr_succ, (h j).1,
    (h j).2, Function.comp_apply, map_commutatorElement]

/-- The element of the covered group at a sheet and an element of the covering group. -/
def sheetElement (p : Fin m × SurfaceGroup (m * g + 1)) : SurfaceGroup (g + 1) :=
  (gen (.inl 0) ^ (p.1 : ℕ))⁻¹ * cyclicCover m g p.2

/-- The action on the sheets is left multiplication. -/
theorem sheetElement_sheetAction (x : SurfaceGroup (g + 1))
    (p : Fin m × SurfaceGroup (m * g + 1)) :
    sheetElement (sheetAction m g x p) = x * sheetElement p := by
  let H : Subgroup (SurfaceGroup (g + 1)) :=
    { carrier := {x | ∀ p, sheetElement (sheetAction m g x p) = x * sheetElement p}
      one_mem' := fun y => by simp
      mul_mem' := fun {u v} hu hv p => by
        rw [map_mul, Equiv.Perm.mul_apply, hu, hv, mul_assoc]
      inv_mem' := fun {u} hu p => by
        rw [eq_inv_mul_iff_mul_eq, ← hu, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
  refine PresentedGroup.generated_by _ H (fun s => ?_) x p
  show ∀ p, sheetElement (sheetAction m g (gen s) p) = gen s * sheetElement p
  rcases s with i | i <;> induction i using Fin.cases with
  | zero => ?_
  | succ i => ?_
  · intro p
    obtain ⟨q, rfl⟩ := (turn m g).surjective p
    rw [sheetAction_gen, show step m g (.inl 0) = (turn m g).symm from rfl, Equiv.symm_apply_apply]
    obtain ⟨k, y⟩ := q
    rw [turn_apply, sheetElement, sheetElement]
    simp only [val_finRotate]
    split_ifs with h
    · have hm : gen (n := g + 1) (.inl 0) ^ m = gen (.inl 0) ^ ((k : ℕ) + 1) := by rw [h]
      rw [map_mul, map_inv, cyclicCover_inl_zero, hm]
      group
    · group
  · rintro ⟨k, y⟩
    rw [sheetAction_gen]
    show (gen (.inl 0) ^ (k : ℕ))⁻¹ * cyclicCover m g (gen (.inl (finProdFinEquiv (k, i)).succ) * y) = _
    have h := Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (k, i))
    simp only [finProdFinEquiv_symm_apply] at h
    rw [map_mul, cyclicCover_inl_succ, h.1, h.2, sheetElement, MulAut.conj_apply]
    group
  · rintro ⟨k, y⟩
    rw [sheetAction_gen]
    show (gen (.inl 0) ^ (k : ℕ))⁻¹ *
      cyclicCover m g ((firstSheets m g k)⁻¹ * gen (.inr 0) * y) = _
    rw [map_mul, map_mul, map_inv, cyclicCover_firstSheets k.2.le, cyclicCover_inr_zero,
      ← conj_pow_eq (relation_succ g), sheetElement, MulAut.conj_apply]
    group
  · rintro ⟨k, y⟩
    rw [sheetAction_gen]
    show (gen (.inl 0) ^ (k : ℕ))⁻¹ * cyclicCover m g (gen (.inr (finProdFinEquiv (k, i)).succ) * y) = _
    have h := Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (k, i))
    simp only [finProdFinEquiv_symm_apply] at h
    rw [map_mul, cyclicCover_inr_succ, h.1, h.2, sheetElement, MulAut.conj_apply]
    group

/-- Every element of the covered group is a power of the first generator times an element of the
image of the covering group. -/
theorem exists_eq_pow_mul (hm : 0 < m) (x : SurfaceGroup (g + 1)) :
    ∃ (k : Fin m) (y : SurfaceGroup (m * g + 1)),
      x = (gen (.inl 0) ^ (k : ℕ))⁻¹ * cyclicCover m g y := by
  have h := sheetElement_sheetAction x ((⟨0, hm⟩, 1) : Fin m × SurfaceGroup (m * g + 1))
  refine ⟨(sheetAction m g x (⟨0, hm⟩, 1)).1, (sheetAction m g x (⟨0, hm⟩, 1)).2, ?_⟩
  simpa [sheetElement] using h.symm

/-- The sum of the exponents of the first generator in an element, modulo a number. -/
def exponentSum (m g : ℕ) : SurfaceGroup (g + 1) →* Multiplicative (ZMod m) :=
  (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom _ (Sum.inl 0))).comp
    (homologyClass (ZMod m) (g + 1))

/-- The sum of the exponents in a standard generator. -/
theorem exponentSum_gen (x : Fin (g + 1) ⊕ Fin (g + 1)) :
    exponentSum m g (gen x) = Multiplicative.ofAdd (if x = .inl 0 then 1 else 0) := by
  have h : homologyClass (ZMod m) (g + 1) (gen x) = Multiplicative.ofAdd (Pi.single x 1) := by
    rw [homologyClass, PresentedGroup.toGroup.of]
  show Multiplicative.ofAdd ((homologyClass (ZMod m) (g + 1) (gen x)).toAdd (.inl 0)) = _
  rw [h, toAdd_ofAdd, Pi.single_apply]
  exact congrArg _ (if_congr eq_comm rfl rfl)

/-- The image is the kernel of the sum of exponents. -/
theorem range_cyclicCover (hm : 0 < m) : (cyclicCover m g).range = (exponentSum m g).ker := by
  have h : (exponentSum m g).comp (cyclicCover m g) = 1 := PresentedGroup.ext fun x => by
    show exponentSum m g (cyclicCover m g (gen x)) = 1
    rcases x with i | i <;> induction i using Fin.cases with
    | zero => ?_
    | succ i => ?_
    · rw [cyclicCover_inl_zero, map_pow, exponentSum_gen, if_pos rfl, ← ofAdd_nsmul, nsmul_one,
        ZMod.natCast_self, ofAdd_zero]
    · rw [cyclicCover_inl_succ, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm,
        exponentSum_gen, if_neg (by simp), ofAdd_zero]
    · rw [cyclicCover_inr_zero, exponentSum_gen, if_neg (by simp), ofAdd_zero]
    · rw [cyclicCover_inr_succ, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm,
        exponentSum_gen, if_neg (by simp), ofAdd_zero]
  refine le_antisymm ((MonoidHom.range_le_ker_iff _ _).2 h) fun x hx => ?_
  obtain ⟨k, y, rfl⟩ := exists_eq_pow_mul hm x
  have hy : exponentSum m g (cyclicCover m g y) = 1 := DFunLike.congr_fun h y
  rw [MonoidHom.mem_ker, map_mul, hy, mul_one, map_inv, inv_eq_one, map_pow, exponentSum_gen,
    if_pos rfl, ← ofAdd_nsmul, nsmul_one, ofAdd_eq_one, ZMod.natCast_eq_zero_iff] at hx
  rw [Nat.eq_zero_of_dvd_of_lt hx k.2, pow_zero, inv_one, one_mul]
  exact ⟨y, rfl⟩

/-- **The image.** It consists of the elements in which the exponents of the first generator add up
to a multiple of the degree. -/
theorem mem_range_cyclicCover (hm : 0 < m) {x : SurfaceGroup (g + 1)} :
    x ∈ (cyclicCover m g).range ↔ (homologyClass (ZMod m) (g + 1) x).toAdd (.inl 0) = 0 := by
  rw [range_cyclicCover hm]
  rfl

/-- The image has the degree as its index. -/
theorem index_range_cyclicCover (hm : 0 < m) : (cyclicCover m g).range.index = m := by
  have h : Function.Surjective (exponentSum m g) := fun z => by
    have := NeZero.of_pos hm
    refine ⟨gen (.inl 0) ^ z.toAdd.val, ?_⟩
    rw [map_pow, exponentSum_gen, if_pos rfl, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  rw [range_cyclicCover hm, Subgroup.index_ker, MonoidHom.range_eq_top.2 h, Subgroup.card_top]
  exact Nat.card_zmod m

end Published2.SurfaceGroup
