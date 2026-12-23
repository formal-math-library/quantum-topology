import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.FurtherNotions.PerfectStacks.Supertrace

/-!
# The summand that an idempotent cuts out of an algebra

An idempotent `e` of the ground ring cuts a direct summand out of a dg algebra.  It has a periodic
resolution and is perfect, being a retract of the algebra.  Over an algebra in degree zero the
Euler characteristic of a finite resolution of it would be `e`.

## Main definitions

* `FurtherNotions.IdempotentModule.resolution`: the periodic resolution.

## Main results

* `FurtherNotions.IdempotentModule.isRetractOfFinite_resolution`: it is perfect.
* `FurtherNotions.IdempotentModule.sum_negOnePow_degree_eq`: the Euler characteristic.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.SemifreeModule

namespace FurtherNotions.IdempotentModule

variable {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) {e : k}

/-- The idempotent `1 - e` at even places and `e` at odd ones, as an element of the algebra. -/
def step (e : k) (n : ℕ) : A.carrier := algebraMap k A.carrier (if Even n then 1 - e else e)

theorem step_mem (n : ℕ) : step A e n ∈ A.deg 0 := SetLike.algebraMap_mem_graded A.deg _

theorem step_add_step_succ (e : k) (n : ℕ) : step A e n + step A e (n + 1) = 1 := by
  by_cases h : Even n <;> simp [step, h, Nat.even_add_one]

theorem step_mul_self (he : IsIdempotentElem e) (n : ℕ) :
    step A e n * step A e n = step A e n := by
  rw [step, ← map_mul]
  refine congrArg _ ?_
  split_ifs
  exacts [he.one_sub.eq, he.eq]

theorem step_succ_mul_step (he : IsIdempotentElem e) (n : ℕ) :
    step A e (n + 1) * step A e n = 0 := by
  have h := congrArg (· * step A e n) (step_add_step_succ A e n)
  simpa [add_mul, step_mul_self A he] using h

variable {A}

theorem step_smul_mem {N : DGModule A} (n : ℕ) {m : ℤ} {x : N.carrier} (hx : x ∈ N.deg m) :
    step A e n • x ∈ N.deg m := by
  simpa using N.smul_mem (step_mem A n) hx

theorem d_step_smul (N : DGModule A) (n : ℕ) (x : N.carrier) :
    N.d (step A e n • x) = step A e n • N.d x := by
  rw [N.d_smul x (step_mem A n), Int.negOnePow_zero, Units.val_one, one_smul, step,
    Algebra.algebraMap_eq_smul_one, map_smul, A.d_unit, smul_zero, zero_smul, zero_add]

variable (A)

theorem extendD_step {ι : Type u} (δ : ι → (ι →₀ A.carrier)) (i : ι) (n : ℕ) :
    extendD A δ (Finsupp.single i (step A e n)) = step A e n • δ i := by
  rw [extendD_single, Twist.twist_apply (step_mem A n), Int.negOnePow_zero, Units.val_one, one_smul,
    step, Algebra.algebraMap_eq_smul_one, map_smul, A.d_unit, smul_zero, Finsupp.single_zero,
    zero_add]

/-- The periodic resolution of the direct summand that an idempotent `e` of the ground ring cuts
out of the algebra: one generator in every degree `n ≥ 0`, whose differentials are multiples by
`1 - e` and `e` in turn. -/
noncomputable def resolution (he : IsIdempotentElem e) : SemifreeModule A where
  basis := ULift.{u} ℕ
  degree n := n.down
  rank n := n.down
  differential n := match n with
    | ⟨0⟩ => 0
    | ⟨n + 1⟩ => Finsupp.single ⟨n⟩ (step A e n)
  differential_mem := by
    rintro ⟨_ | n⟩ j
    · exact zero_mem _
    · classical
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        simpa using step_mem A n
      · exact zero_mem _
  rank_lt := by
    rintro ⟨_ | n⟩ j h
    · exact absurd rfl h
    · classical
      rw [Finsupp.single_apply] at h
      split_ifs at h with hj
      · subst hj
        exact Nat.lt_succ_self n
      · exact absurd rfl h
  differential_sq := by
    rintro ⟨_ | _ | n⟩
    · exact map_zero _
    · exact (extendD_step A _ _ 0).trans (smul_zero _)
    · exact (extendD_step A _ _ (n + 1)).trans ((Finsupp.smul_single _ _ _).trans
        ((congrArg (Finsupp.single _) (step_succ_mul_step A he n)).trans (Finsupp.single_zero _)))

variable (he : IsIdempotentElem e)

theorem d_gen_zero : (resolution A he).toDGModule.d ((resolution A he).gen ⟨0⟩).val = 0 :=
  (resolution A he).d_gen ⟨0⟩

theorem d_gen_succ (n : ℕ) : (resolution A he).toDGModule.d ((resolution A he).gen ⟨n + 1⟩).val =
    step A e n • ((resolution A he).gen ⟨n⟩).val :=
  ((resolution A he).d_gen ⟨n + 1⟩).trans ((Finsupp.smul_single _ _ _).trans
    (congrArg (Finsupp.single _) (mul_one _))).symm

/-- The values of the inclusion of the summand in the algebra. -/
noncomputable def inclusionValue (e : k) : ULift.{u} ℕ → (SemifreeModule.unit A).toDGModule.carrier
  | ⟨0⟩ => step A e 1 • ((SemifreeModule.unit A).gen ⟨⟩).val
  | ⟨_ + 1⟩ => 0

/-- The inclusion of the summand in the algebra. -/
noncomputable def toUnit : (resolution A he).toDGModule ⟶ (SemifreeModule.unit A).toDGModule :=
  (resolution A he).lift (inclusionValue A e)
    (by
      rintro ⟨_ | n⟩
      · exact step_smul_mem 1 ((SemifreeModule.unit A).gen_mem ⟨⟩)
      · exact zero_mem _)
    (by
      rintro ⟨_ | _ | n⟩
      · exact (d_step_smul _ 1 _).trans (((congrArg _ ((SemifreeModule.unit A).d_gen ⟨⟩)).trans
          (smul_zero _)).trans (map_zero _).symm)
      · refine (map_zero _).trans (Eq.symm ?_)
        refine (Finsupp.linearCombination_single _ _ _).trans ?_
        refine (smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (zero_smul _ _))
        exact (Algebra.commutes _ _).trans (step_succ_mul_step A he 0)
      · refine (map_zero _).trans (Eq.symm ?_)
        exact (Finsupp.linearCombination_single _ _ _).trans (smul_zero _))

/-- The projection of the algebra to the summand. -/
noncomputable def ofUnit : (SemifreeModule.unit A).toDGModule ⟶ (resolution A he).toDGModule :=
  (SemifreeModule.unit A).lift (fun _ => step A e 1 • ((resolution A he).gen ⟨0⟩).val)
    (fun _ => step_smul_mem 1 ((resolution A he).gen_mem ⟨0⟩))
    fun _ => (d_step_smul _ 1 _).trans (((congrArg _ (d_gen_zero A he)).trans
      (smul_zero _)).trans (map_zero _).symm)

theorem toUnit_gen (n : ULift.{u} ℕ) :
    (toUnit A he).toLinearMap ((resolution A he).gen n).val = inclusionValue A e n :=
  (resolution A he).lift_gen _ _ _ n

theorem ofUnit_gen : (ofUnit A he).toLinearMap ((SemifreeModule.unit A).gen ⟨⟩).val =
    step A e 1 • ((resolution A he).gen ⟨0⟩).val :=
  (SemifreeModule.unit A).lift_gen _ _ _ ⟨⟩

/-- The homotopy between the identity and the projection to the generator of degree zero. -/
theorem exists_homotopy :
    ∃ h ∈ gradedHom (resolution A he).toDGModule (resolution A he).toDGModule 1,
      ∀ n, h ((resolution A he).gen ⟨n⟩).val = step A e n • ((resolution A he).gen ⟨n + 1⟩).val :=
  ⟨(resolution A he).gradedExtend _ 1 fun n =>
      step A e n.down • ((resolution A he).gen ⟨n.down + 1⟩).val,
    gradedExtend_mem fun n =>
      step_smul_mem _ (show _ ∈ (resolution A he).toDGModule.deg ((n.down : ℤ) + 1) from
        Nat.cast_succ (R := ℤ) n.down ▸ (resolution A he).gen_mem ⟨n.down + 1⟩),
    fun _ => gradedExtend_gen _ _⟩

/-- The summand is a retract of the algebra up to homotopy. -/
theorem id_sub_comp_mem_homBoundaries :
    AddMonoidHom.id _ - (toHomCycle (ofUnit A he)).1.comp (toHomCycle (toUnit A he)).1 ∈
      homBoundaries (resolution A he).toDGModule (resolution A he).toDGModule 0 := by
  obtain ⟨h, hh, hg⟩ := exists_homotopy A he
  refine ⟨h, hh, ?_⟩
  have h₁ := homD_mem _ _ hh
  rw [sub_self] at h₁
  refine (resolution A he).gradedHom_ext (n := 0) h₁
    (sub_mem (toHomCycle (𝟙 _)).2.1 (toHomCycle (toUnit A he ≫ ofUnit A he)).2.1) ?_
  have hs : ∀ n x, h (step A e n • x) = step A e n • h x := fun n x => by
    rw [hh.2 (step_mem A n), mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro ⟨_ | n⟩
  · rw [homD_apply, hg, d_step_smul, d_gen_succ, d_gen_zero, map_zero, smul_zero, sub_zero]
    show _ = ((resolution A he).gen ⟨0⟩).val -
      (ofUnit A he).toLinearMap ((toUnit A he).toLinearMap ((resolution A he).gen ⟨0⟩).val)
    rw [toUnit_gen, inclusionValue, map_smul, ofUnit_gen, smul_smul, smul_smul, step_mul_self A he,
      step_mul_self A he, eq_sub_iff_add_eq, ← add_smul, step_add_step_succ, one_smul]
  · rw [homD_apply, hg, d_step_smul, d_gen_succ, d_gen_succ, hs, hg]
    show _ = ((resolution A he).gen ⟨n + 1⟩).val -
      (ofUnit A he).toLinearMap ((toUnit A he).toLinearMap ((resolution A he).gen ⟨n + 1⟩).val)
    rw [toUnit_gen, inclusionValue, map_zero, sub_zero, smul_smul, smul_smul, step_mul_self A he,
      step_mul_self A he, zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul,
      sub_neg_eq_add, ← add_smul, add_comm (step A e _), step_add_step_succ, one_smul]

/-- **The summand given by an idempotent is perfect.** -/
theorem isRetractOfFinite_resolution : (resolution A he).IsRetractOfFinite :=
  ⟨SemifreeModule.unit _, inferInstanceAs (Finite PUnit.{u + 1}), _, (toHomCycle (toUnit A he)).2,
    _, (toHomCycle (ofUnit A he)).2, id_sub_comp_mem_homBoundaries A he⟩

/-- A finite resolution of the summand has the idempotent as its Euler characteristic. -/
theorem sum_negOnePow_degree_eq (hA : ∀ a, a ∈ A.deg 0) (hc : ∀ a b : A.carrier, a * b = b * a)
    {F : SemifreeModule A} [Fintype F.basis]
    (hF : IsSemifreeResolution F (resolution A he).toDGModule) :
    ∑ b, (((F.degree b).negOnePow : ℤ) : A.carrier) = algebraMap k A.carrier e := by
  have : Fintype (SemifreeModule.unit A).basis := inferInstanceAs (Fintype PUnit.{u + 1})
  refine (Supertrace.supertrace_eq_of_isSemifreeResolution hA hc hF (toHomCycle (toUnit A he)).2
    (toHomCycle (ofUnit A he)).2 (id_sub_comp_mem_homBoundaries A he)).symm.trans ?_
  rw [Supertrace.supertrace_apply]
  have : Unique (SemifreeModule.unit A).basis := inferInstanceAs (Unique PUnit.{u + 1})
  refine (Fintype.sum_unique _).trans ?_
  have h : (toUnit A he).toLinearMap
      ((ofUnit A he).toLinearMap ((SemifreeModule.unit A).gen ⟨⟩).val) =
        step A e 1 • ((SemifreeModule.unit A).gen ⟨⟩).val := by
    rw [ofUnit_gen, map_smul, toUnit_gen, inclusionValue, smul_smul, step_mul_self A he]
  refine (congrArg (fun x => ((0 : ℤ).negOnePow : ℤ) •
    Supertrace.coeff (F := SemifreeModule.unit A) ⟨⟩ x) h).trans ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  exact (congrArg (step A e 1 * ·) Finsupp.single_eq_same).trans
    ((mul_one _).trans (congrArg _ (if_neg (by decide))))

end FurtherNotions.IdempotentModule
