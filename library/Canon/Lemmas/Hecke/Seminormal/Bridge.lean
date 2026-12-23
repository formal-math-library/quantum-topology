import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Lemmas.Hecke.Seminormal.Matrix
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField

/-!
# The two seminormal forms of the Hecke algebra have the same blocks

The library has two developments of the seminormal form of the Hecke algebra of type `A`:

* over a field with a generic parameter, the Specht modules
  `HeckeAlgebraB.Seminormal.Specht hq μ` on the standard tableaux of a Young diagram `μ`;
* over a commutative ring with an admissible unit, the matrix representation
  `HeckeAlgebraB.ContentRep.seminormalRep` on all standard tableaux with `m` cells, with its
  matrix units `HeckeAlgebraB.ContentRep.matUnit`.

Over a field they have the same parameters (`isGeneric_iff_admissible`), the same quantum
integers and the same Jucys–Murphy elements, and this file proves that the block of a shape `μ`
of the matrix representation and the Specht module of `μ` have the same annihilator:

* `HeckeAlgebraB.Seminormal.yrep_matUnit_apply`: a diagonal matrix unit acts on the Specht module
  of its shape as the projection onto its standard tableau, and by zero on the other Specht
  modules (`yrep_matUnit_single_of_ne`);
* `HeckeAlgebraB.Seminormal.yrep_eq_zero_iff_seminormalRep`: an element acts by zero on the Specht
  module of `μ` exactly when its matrix vanishes on the block of shape `μ`.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

variable {k : Type*} [Field k] {m : ℕ}

/-- The quantum integers of the two developments of the seminormal form agree. -/
theorem qInt_eq_qnum (t : kˣ) (d : ℤ) : qInt (t : k) d = ContentRep.qnum t d := by
  have hnat : ∀ n : ℕ, qInt (t : k) (n : ℤ) = ContentRep.qnum t (n : ℤ) := fun n => by
    rw [qInt_natCast, ContentRep.qnum_natCast]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · exact hnat n
  · rw [qInt_neg t.ne_zero, ContentRep.qnum_neg, hnat, ContentRep.zp, Units.val_zpow_eq_zpow_val]

/-- A unit of a field is a generic parameter exactly when it is admissible. -/
theorem isGeneric_iff_admissible (t : kˣ) : IsGeneric (t : k) ↔ ContentRep.Admissible t := by
  constructor
  · intro h j
    rw [← qInt_eq_qnum]
    exact isUnit_iff_ne_zero.2 (h.2 _ (by omega))
  · intro h
    exact ⟨t.ne_zero, fun d hd => by
      rw [qInt_eq_qnum]
      exact (h.isUnit_qnum hd).ne_zero⟩

/-- The Jucys–Murphy elements of the two developments of the seminormal form agree. -/
theorem jm_eq_contentRep_jm (t : kˣ) (m j : ℕ) : jm (t : k) m j = ContentRep.jm t m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [jm_succ, ContentRep.jm_succ, ih]
    have h1 : tg (t : k) m j = ContentRep.genN ((t : k) - 1) t m j := rfl
    rw [h1, Units.val_inv_eq_inv_val]

section Units

variable {t : kˣ} (ht : ContentRep.Admissible t) (hq : IsGeneric (t : k))

/-- A Jucys–Murphy element times a diagonal matrix unit is a multiple of the matrix unit. -/
theorem matUnit_mul_jm (U : YoungDiagram.Std m) (j : Fin m) :
    ContentRep.matUnit ht U U * jm (t : k) m j.val =
      ContentRep.qnum t (U.content j) • ContentRep.matUnit ht U U := by
  apply ContentRep.seminormalRep_injective ht m
  rw [map_mul, map_smul, jm_eq_contentRep_jm, ContentRep.seminormalRep_jm,
    ContentRep.seminormalRep_matUnit ht rfl]
  ext V W
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · rw [h.2, mul_comm]
  · rw [zero_mul, mul_zero]

include hq in
/-- A diagonal matrix unit of the ring-level seminormal form kills the standard tableaux other
than its own in every Specht module. -/
theorem yrep_matUnit_single_of_ne (U : YoungDiagram.Std m) (μ : YD m) (s : Std μ.1.cells m)
    (h : s.1 ≠ U.box) :
    yrep hq μ (ContentRep.matUnit ht U U) (Finsupp.single s 1) = 0 := by
  -- the contents of `s` and `U` differ at some position
  obtain ⟨j, hj⟩ : ∃ j : Fin m, content (s.1 j) ≠ U.content j := by
    by_contra hcon
    push Not at hcon
    refine h ?_
    have h1 : (stdEquiv μ.1 m s).1.content = U.content := funext fun j => hcon j
    have h2 := YoungDiagram.Std.content_injective h1
    rw [← h2]
    rfl
  have h1 := congrArg (fun x => yrep hq μ x (Finsupp.single s 1)) (matUnit_mul_jm ht U j)
  simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply] at h1
  have h2 := yrep_jm_single hq ⟨μ, s⟩ j.val j.isLt
  rw [h2, map_smul] at h1
  have h3 : wtAt (t : k) ⟨μ, s⟩ j.val = qInt (t : k) (content (s.1 j)) := by
    rw [wtAt, dif_pos j.isLt]
    rfl
  rw [h3, ← qInt_eq_qnum, ← sub_eq_zero, ← sub_smul] at h1
  rcases smul_eq_zero.1 h1 with h4 | h4
  · exact absurd (hq.qInt_injective (sub_eq_zero.1 h4)) hj
  · exact h4

include hq in
/-- A diagonal matrix unit of the ring-level seminormal form fixes its own standard tableau in
the Specht module of its shape. -/
theorem yrep_matUnit_single_of_eq (U : YoungDiagram.Std m) (μ : YD m) (s : Std μ.1.cells m)
    (h : s.1 = U.box) :
    yrep hq μ (ContentRep.matUnit ht U U) (Finsupp.single s 1) = Finsupp.single s 1 := by
  classical
  have h1 := congrArg (fun x => yrep hq μ x (Finsupp.single s 1)) (ContentRep.sum_matUnit_self ht m)
  simp only [map_sum, map_one, LinearMap.sum_apply, Module.End.one_apply] at h1
  rw [Finset.sum_eq_single U] at h1
  · exact h1
  · intro V _ hV
    refine yrep_matUnit_single_of_ne ht hq V μ s fun hs => hV ?_
    exact YoungDiagram.Std.ext fun j => by rw [← hs, h]
  · intro hU
    exact absurd (Finset.mem_univ U) hU

include hq in
/-- A diagonal matrix unit of the ring-level seminormal form acts on the Specht module of its
shape as the projection onto its own standard tableau. -/
theorem yrep_matUnit_apply (U : YoungDiagram.Std m) (μ : YD m) (s : Std μ.1.cells m)
    (h : s.1 = U.box) (v : Std μ.1.cells m →₀ k) :
    yrep hq μ (ContentRep.matUnit ht U U) v = v s • Finsupp.single s 1 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.add_apply, add_smul]
  | single s' c =>
    have hs' : (Finsupp.single s' c : Std μ.1.cells m →₀ k) = c • Finsupp.single s' 1 := by simp
    rw [hs', map_smul, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hss : s' = s
    · rw [if_pos hss, mul_one, hss, yrep_matUnit_single_of_eq ht hq U μ s h]
    · rw [if_neg hss, mul_zero, zero_smul,
        yrep_matUnit_single_of_ne ht hq U μ s' fun h' => hss (Subtype.ext (h'.trans h.symm)),
        smul_zero]

/-- Cutting an element of the Hecke algebra by two diagonal matrix units leaves the multiple of
an off-diagonal matrix unit by the corresponding matrix coefficient. -/
theorem matUnit_mul_mul_matUnit {U V : YoungDiagram.Std m} (h : U.shape = V.shape)
    (x : HeckeAlgebraB k ((t : k) - 1) t m) :
    ContentRep.matUnit ht U U * x * ContentRep.matUnit ht V V =
      ContentRep.seminormalRep ht m x U V • ContentRep.matUnit ht U V := by
  classical
  apply ContentRep.seminormalRep_injective ht m
  rw [map_mul, map_mul, map_smul, ContentRep.seminormalRep_matUnit ht rfl,
    ContentRep.seminormalRep_matUnit ht rfl, ContentRep.seminormalRep_matUnit ht h]
  ext A B
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hA : U = A
  · by_cases hB : V = B
    · subst hA hB
      simp
    · simp [hA, hB]
  · simp [hA]

include hq in
/-- **The two seminormal forms have the same blocks.** An element of the Hecke algebra at a
generic parameter acts by zero on the Specht module of a Young diagram `μ` exactly when its
matrix in the ring-level seminormal form vanishes on the block of the standard tableaux of shape
`μ`. -/
theorem yrep_eq_zero_iff_seminormalRep (μ : YD m) (x : HeckeAlgebraB k ((t : k) - 1) t m) :
    yrep hq μ x = 0 ↔ ∀ U V : YoungDiagram.Std m, U.shape = μ.1 → V.shape = μ.1 →
      ContentRep.seminormalRep ht m x U V = 0 := by
  constructor
  · intro hx U V hU hV
    have h1 := congrArg (fun y => yrep hq μ (y * ContentRep.matUnit ht V U))
      (matUnit_mul_mul_matUnit ht (hU.trans hV.symm) x)
    simp only [map_mul, smul_mul_assoc, map_smul] at h1
    rw [hx, mul_zero, zero_mul, ← map_mul,
      ContentRep.matUnit_mul_matUnit ht (hU.trans hV.symm) (hV.trans hU.symm), if_pos rfl] at h1
    have h2 := LinearMap.congr_fun h1 (Finsupp.single ((stdEquiv μ.1 m).symm ⟨U, hU⟩) 1)
    rw [zero_mul, LinearMap.zero_apply, LinearMap.smul_apply,
      yrep_matUnit_single_of_eq ht hq U μ _ rfl] at h2
    rcases smul_eq_zero.1 h2.symm with h3 | h3
    · exact h3
    · exact absurd (Finsupp.single_eq_zero.1 h3) one_ne_zero
  · intro hx
    apply hom_ext_single
    intro s
    rw [LinearMap.zero_apply]
    ext s'
    rw [Finsupp.zero_apply]
    have hU := (stdEquiv μ.1 m s').2
    have hV := (stdEquiv μ.1 m s).2
    have h1 := congrArg (fun y => yrep hq μ y (Finsupp.single s 1))
      (matUnit_mul_mul_matUnit ht (hU.trans hV.symm) x)
    simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply] at h1
    rw [hx _ _ hU hV, zero_smul, yrep_matUnit_single_of_eq ht hq _ μ s rfl,
      yrep_matUnit_apply ht hq _ μ s' rfl] at h1
    rcases smul_eq_zero.1 h1 with h3 | h3
    · exact h3
    · exact absurd (Finsupp.single_eq_zero.1 h3) one_ne_zero

include hq in
/-- An element of the Hecke algebra kills the Specht module of a Young diagram `μ` exactly when
its matrix in the ring-level seminormal form vanishes on the block of shape `μ`. -/
theorem Specht.forall_smul_eq_zero_iff_seminormalRep (μ : YD m)
    (x : HeckeAlgebraB k ((t : k) - 1) t m) :
    (∀ v : Specht hq μ, x • v = 0) ↔ ∀ U V : YoungDiagram.Std m, U.shape = μ.1 → V.shape = μ.1 →
      ContentRep.seminormalRep ht m x U V = 0 := by
  rw [← yrep_eq_zero_iff_seminormalRep ht hq μ x]
  constructor
  · intro h
    exact LinearMap.ext fun v => h v
  · intro h v
    rw [Specht.smul_def, h]
    rfl

end Units

end Seminormal

end HeckeAlgebraB
