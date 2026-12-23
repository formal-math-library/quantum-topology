/-
The exchange of the two halves of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# Exchanging the two halves of the loop algebra

The loop algebra has an involution with `x^s_{i,r} ↦ x^{-s}_{i,-r}`, `h_{i,r} ↦ -h_{i,-r}` and
`k_i ↦ k_i⁻¹`; it exchanges the series `φ^+` and `φ^-`, and Beck's elements of the node `0` up to
a scalar.

## Main definitions

* `GarsideBaxter.Loop.swap`: the involution.

## Main statements

* `GarsideBaxter.Loop.swap_x`, `swap_k`, `swap_h`, `swap_swap`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine

namespace Loop

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The values on the generators of the exchange of the halves. -/
noncomputable def swapGen : Gen I → QuantumLoop C q
  | .inl ⟨s, i, r⟩ => toLoop C q (x C q (-s) i (-r))
  | .inr (.inl ⟨i, r⟩) => -toLoop C q (h C q i ⟨-r, neg_ne_zero.2 r.2⟩)
  | .inr (.inr (.inl ⟨s, i⟩)) => toLoop C q (QuantumAffine.k C q (-s) i)
  | .inr (.inr (.inr _)) => 1

variable {C q}

/-- The value at a free current. -/
@[simp]
theorem lift_swapGen_freeX (s : ℤˣ) (i : I) (r : ℤ) :
    FreeAlgebra.lift ℂ (swapGen C q) (freeX s i r) = toLoop C q (x C q (-s) i (-r)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value at a free Cartan mode. -/
@[simp]
theorem lift_swapGen_freeH (i : I) (r : {r : ℤ // r ≠ 0}) :
    FreeAlgebra.lift ℂ (swapGen C q) (freeH i r) =
      -toLoop C q (h C q i ⟨-r, neg_ne_zero.2 r.2⟩) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value at a free `k_i^s`. -/
@[simp]
theorem lift_swapGen_freeK (s : ℤˣ) (i : I) :
    FreeAlgebra.lift ℂ (swapGen C q) (freeK s i) = toLoop C q (QuantumAffine.k C q (-s) i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The central generators go to `1`. -/
@[simp]
theorem lift_swapGen_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (swapGen C q) (freeCPow (I := I) n) = 1 := by
  unfold freeCPow
  split <;> rw [map_pow, freeC, FreeAlgebra.lift_ι_apply] <;> exact one_pow _

/-- The image of `φ^s_{i,n}` is `φ^{-s}_{i,-n}`. -/
theorem lift_swapGen_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (swapGen C q) (freePhi C q s i n) = toLoop C q (phi C q (-s) i (-n)) := by
  have hsn : ((-s : ℤˣ) : ℤ) * -n = (s : ℤ) * n := by simp
  unfold phi freePhi
  rw [hsn]
  split_ifs with hn
  · rw [map_mul, map_mul, map_mul, map_expCoeff, map_expCoeff, map_expCoeff, lift_swapGen_freeK]
    congr 2
    funext m
    split_ifs with hm
    · simp
    · simp only [map_smul, map_neg, lift_swapGen_freeH, Units.val_neg, Int.cast_neg, neg_mul,
        neg_smul, smul_neg, h]
  · simp

/-- The relation `x^+ x^-` in the loop algebra. -/
theorem toLoop_x_commutator (i : I) (r l : ℤ) :
    toLoop C q (x C q 1 i r) * toLoop C q (x C q (-1) i l) -
        toLoop C q (x C q (-1) i l) * toLoop C q (x C q 1 i r) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (toLoop C q (phi C q 1 i (r + l)) - toLoop C q (phi C q (-1) i (r + l))) :=
  map_x_commutator (RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩ |>.trans (map_one _)) i r l

/-- The values on the generators respect the Drinfeld–Serre relations. -/
theorem lift_swapGen_freeSerre (s : ℤˣ) {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ)
    (l : ℤ) : FreeAlgebra.lift ℂ (swapGen C q) (freeSerre C q s i j r l) = 0 := by
  have e := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q (-s) i j (fun p => -r p) (-l)) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨-s, i, j, fun p => -r p, -l, hij, rfl, rfl⟩))
  rw [map_zero, map_zero] at e
  rw [← e]
  simp only [freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
    List.map_ofFn, Function.comp_def, lift_swapGen_freeX]
  rfl

/-- The values on the generators respect the relations. -/
theorem lift_swapGen_rel {u v : FreeAlgebra ℂ (Gen I)} (hrel : Rel C q u v) :
    FreeAlgebra.lift ℂ (swapGen C q) u = FreeAlgebra.lift ℂ (swapGen C q) v := by
  have hπ : toLoop C q (cHalf C q 1) = 1 :=
    (RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩).trans (map_one _)
  rcases hrel with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, swapGen]
  · simp [freeC, swapGen]
  · rw [map_mul, map_one, lift_swapGen_freeK, lift_swapGen_freeK, ← map_mul, k_mul_k_neg, map_one]
  · have e : Commute (kUnit C q i) (kUnit C q j) := Units.ext (k_mul_k_comm i j)
    simp only [map_mul, lift_swapGen_freeK]
    rw [← map_mul, ← map_mul]
    exact congrArg (toLoop C q) (congrArg Units.val (e.inv_inv).eq)
  · simp only [map_mul, lift_swapGen_freeK, lift_swapGen_freeH, mul_neg, neg_mul]
    rw [← map_mul, ← map_mul]
    rw [(commute_k_of_commute (k_mul_h_comm i j ⟨-r, neg_ne_zero.2 r.2⟩) (-1)).eq]
  · simp only [map_smul, map_mul, lift_swapGen_freeK, lift_swapGen_freeX]
    rw [← map_mul, ← map_mul, ← map_smul]
    refine congrArg (toLoop C q) ?_
    have e := units_zpow_mul (u := kUnit C q i) (k_mul_x (-s) i j (-r)) (-1)
    rw [← zpow_mul, show ((-s : ℤˣ) : ℤ) * C.cartan i j * (-1) = (s : ℤ) * C.cartan i j by simp,
      zpow_neg_one] at e
    exact e
  · have hc : toLoop C q (h C q i ⟨-r, neg_ne_zero.2 r.2⟩) *
        toLoop C q (h C q j ⟨-t, neg_ne_zero.2 t.2⟩) =
        toLoop C q (h C q j ⟨-t, neg_ne_zero.2 t.2⟩) *
          toLoop C q (h C q i ⟨-r, neg_ne_zero.2 r.2⟩) := by
      refine sub_eq_zero.1 ?_
      have e := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
        (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
          ⟨i, j, ⟨-r, neg_ne_zero.2 r.2⟩, ⟨-t, neg_ne_zero.2 t.2⟩, rfl, rfl⟩))
      simp only [map_sub, map_mul] at e
      rw [h, h, e]
      split_ifs
      · rw [map_smul, map_smul, map_sub, map_sub]
        change _ • (toLoop C q (cHalfPow C q _) - toLoop C q (cHalfPow C q _)) = 0
        rw [map_cHalfPow hπ, map_cHalfPow hπ, sub_self, smul_zero]
      · rw [map_zero, map_zero]
    simp only [map_sub, map_mul, lift_swapGen_freeH, neg_mul_neg, hc, sub_self]
    split_ifs <;> simp
  · simp only [map_sub, map_smul, map_mul, lift_swapGen_freeX, lift_swapGen_freeH,
      lift_swapGen_freeCPow, one_mul, neg_mul, mul_neg, sub_neg_eq_add]
    rw [neg_add_eq_sub, ← neg_sub, map_h_commutator_x hπ, ← neg_smul, neg_add]
    congr 1
    simp [neg_mul, qInt_neg, inv_neg]
  · simp only [map_sub, map_smul, map_mul, lift_swapGen_freeX, neg_add]
    have e := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
      (u := freeX (-s) i (-r + -1 + 1) * freeX (-s) j (-l + -1) -
        ((qPow C q i ^ (((-s : ℤˣ) : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (freeX (-s) j (-l + -1) * freeX (-s) i (-r + -1 + 1))) (v := _)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨-s, i, j, -r + -1, -l + -1, rfl, rfl⟩))
    simp only [map_sub, map_smul, map_mul, neg_add_cancel_right, Units.val_neg, neg_mul, zpow_neg]
      at e
    generalize qPow C q i ^ ((s : ℤ) * C.cartan i j) = c at e ⊢
    have e' := congrArg ((c : ℂ) • ·) e
    simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← x.eq_def] at e'
    linear_combination (norm := module) -e'
  · simp only [map_sub, map_smul, map_mul, lift_swapGen_freeX, lift_swapGen_freeCPow, one_mul,
      lift_swapGen_freePhi, neg_neg, neg_add]
    rw [← neg_sub, toLoop_x_commutator, ← smul_neg, neg_sub, add_comm (-r)]
  · simp only [map_sub, map_zero, map_mul, lift_swapGen_freeX, neg_neg]
    rw [← map_mul, ← map_mul]
    rw [x_mul_x_of_ne hij.symm, sub_self]
  · rw [map_zero, lift_swapGen_freeSerre s hij r l]

variable (C q) in
/-- The exchange of the two halves of the loop algebra. -/
noncomputable def swap : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  RingQuot.liftAlgHom ℂ ⟨QuantumAffine.lift (swapGen C q) fun _ _ => lift_swapGen_rel, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one, cHalf, lift_mk, freeC, FreeAlgebra.lift_ι_apply]
    rfl⟩

/-- The exchange on the image of a word. -/
theorem swap_mk (u : FreeAlgebra ℂ (Gen I)) :
    swap C q (toLoop C q (mk C q u)) = FreeAlgebra.lift ℂ (swapGen C q) u :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (lift_mk _ _ u)

/-- The exchange on a current. -/
@[simp]
theorem swap_x (s : ℤˣ) (i : I) (r : ℤ) :
    swap C q (toLoop C q (x C q s i r)) = toLoop C q (x C q (-s) i (-r)) := by
  rw [x, swap_mk, lift_swapGen_freeX]

/-- The exchange on `k_i^s`. -/
@[simp]
theorem swap_k (s : ℤˣ) (i : I) :
    swap C q (toLoop C q (QuantumAffine.k C q s i)) =
      toLoop C q (QuantumAffine.k C q (-s) i) := by
  rw [QuantumAffine.k, swap_mk, lift_swapGen_freeK]

/-- The exchange on a Cartan mode. -/
@[simp]
theorem swap_h (i : I) (r : {r : ℤ // r ≠ 0}) :
    swap C q (toLoop C q (h C q i r)) =
      -toLoop C q (h C q i ⟨-r, neg_ne_zero.2 r.2⟩) := by
  rw [h, swap_mk, lift_swapGen_freeH]

/-- The exchange is an involution. -/
@[simp]
theorem swap_swap (a : QuantumLoop C q) : swap C q (swap C q a) = a := by
  suffices (swap C q).comp (swap C q) = AlgHom.id ℂ _ from DFunLike.congr_fun this a
  refine RingQuot.ringQuot_ext' _ _ _ (algHom_ext fun g => ?_)
  change swap C q (swap C q (toLoop C q (mk C q _))) = toLoop C q (mk C q _)
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · change swap C q (swap C q (toLoop C q (x C q s i r))) = toLoop C q (x C q s i r)
    simp
  · change swap C q (swap C q (toLoop C q (h C q i r))) = toLoop C q (h C q i r)
    simp
  · change swap C q (swap C q (toLoop C q (QuantumAffine.k C q s i))) =
      toLoop C q (QuantumAffine.k C q s i)
    simp
  · rw [swap_mk, FreeAlgebra.lift_ι_apply, swapGen, map_one]
    have hπ : toLoop C q (cHalf C q 1) = 1 :=
      (RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩).trans (map_one _)
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hπ.symm
    · have := map_cHalfPow hπ (-1)
      simpa [cHalfPow, freeCPow, freeC] using this.symm

end Loop

end GarsideBaxter
