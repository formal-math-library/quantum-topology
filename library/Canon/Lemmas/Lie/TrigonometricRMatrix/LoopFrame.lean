import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The frame of a family of trigonometric Cayley operators

In degree zero the subspace `upper` lies in a maximal solvable subalgebra `b` of `V 0`, and the
same holds of the reversed family with `b'`. If `z = [u, l]` with `u` in `upper n` and `l` in
`one (-n)`, then `one (-n)` is stable under `z` and orthogonal to `u`, so `z` is orthogonal to all
its replicas and hence nilpotent. It follows that `b` preserves `upper` and `one` in every degree.

The intersection `h = b ∩ b'` is abelian, acts semisimply and is its own centraliser in `V 0`.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.IsLoopBorel.lie_mem_upper`: stability under `b`.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.exists_frame`: the subalgebra `h`.
-/

noncomputable section

open Module Module.End Submodule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

namespace IsPeriodicGrading

variable {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L}

theorem isInternal (h : IsPeriodicGrading B N V) (hB : B.Nondegenerate) :
    DirectSum.IsInternal fun i : Fin N ↦ V (i : ℕ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    rw [disjoint_def]
    intro x hx hx'
    refine h.eq_zero_of_orthogonal hB hx fun y hy ↦ ?_
    clear hx
    induction hx' using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
    | mem j u hu =>
      induction hu using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw => rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
      | mem hj v hv =>
        refine h.form_eq_zero (fun hd ↦ hj (Fin.ext ?_)) hv hy
        have h1 : ((j : ℕ) : ℤ) % N = ((i : ℕ) : ℤ) % N :=
          (Int.modEq_iff_dvd.mpr (by rwa [← sub_eq_add_neg] at hd)).symm.eq
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
        omega
  · refine eq_top_iff.mpr (h.iSup_eq_top ▸ iSup_le fun n ↦ ?_)
    have hpos : (0 : ℤ) < N := by have := h.ne_zero; omega
    have hmod := Int.emod_lt_of_pos n hpos
    have hnn := Int.emod_nonneg n hpos.ne'
    refine le_iSup_of_le ⟨(n % N).toNat, by omega⟩ (le_of_eq (h.eq_of_dvd ?_))
    simp only [Int.toNat_of_nonneg hnn]
    exact Int.dvd_self_sub_emod

/-- The degrees other than the multiples of the period. -/
def offDegree (V : ℤ → Submodule K L) (N : ℕ) : Submodule K L :=
  ⨆ n : {n : ℤ // ¬(N : ℤ) ∣ n}, V n

theorem exists_zero_add_off (h : IsPeriodicGrading B N V) (x : L) :
    ∃ a ∈ V 0, ∃ w ∈ offDegree V N, a + w = x := by
  have hx : x ∈ ⨆ n, V n := by rw [h.iSup_eq_top]; trivial
  refine Submodule.mem_sup.mp ((iSup_le fun n ↦ ?_ : ⨆ n, V n ≤ V 0 ⊔ offDegree V N) hx)
  by_cases hd : (N : ℤ) ∣ n
  · exact le_sup_of_le_left (h.eq_of_dvd (by simpa using hd)).le
  · exact le_sup_of_le_right (le_iSup (fun n : {n : ℤ // ¬(N : ℤ) ∣ n} ↦ V n) ⟨n, hd⟩)

theorem form_off_eq_zero (h : IsPeriodicGrading B N V) {a w : L} (ha : a ∈ V 0)
    (hw : w ∈ offDegree V N) : B w a = 0 ∧ B a w = 0 := by
  induction hw using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => simp [hu.1, hu.2, hv.1, hv.2]
  | mem n u hu =>
    exact ⟨h.form_eq_zero (by simpa using n.2) hu ha, h.form_eq_zero (by simpa using n.2) ha hu⟩

/-- An element that preserves every degree has degree zero. -/
theorem mem_zero_of_lie_mem [FiniteDimensional K L] [IsKilling K L]
    (h : IsPeriodicGrading (killingForm K L) N V) {z : L}
    (hz : ∀ n, ∀ u ∈ V n, ⁅z, u⁆ ∈ V n) : z ∈ V 0 := by
  obtain ⟨a, ha, w, hw, rfl⟩ := h.exists_zero_add_off z
  suffices w = 0 by simpa [this] using ha
  refine (IsKilling.killingForm_nondegenerate K L).1 w fun y ↦ ?_
  obtain ⟨c, hc, v, hv, rfl⟩ := h.exists_zero_add_off y
  rw [map_add, (h.form_off_eq_zero hc hw).1, zero_add]
  have key : killingForm K L (a + w) v = 0 := by
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add u u' _ _ hu hu' => rw [map_add, hu, hu', add_zero]
    | mem m u hu =>
      rw [killingForm_apply_apply]
      have hNpos : 0 < N := Nat.pos_of_ne_zero h.ne_zero
      have hN : (0 : ℤ) < N := by exact_mod_cast hNpos
      refine LinearMap.trace_eq_zero_of_mapsTo_ne
        (h.isInternal (IsKilling.killingForm_nondegenerate K L))
        (fun i ↦ ⟨(((i : ℕ) : ℤ) + m.1) % N |>.toNat, by
          have := Int.emod_lt_of_pos (((i : ℕ) : ℤ) + m.1) hN
          omega⟩) (fun i hi ↦ m.2 ?_) fun i x hx ↦ ?_
      · have h1 := congrArg Fin.val hi
        have h2 := Int.emod_nonneg (((i : ℕ) : ℤ) + m.1) hN.ne'
        simp only at h1
        have h3 : (((i : ℕ) : ℤ) + m.1) % N = (i : ℕ) := by omega
        have h4 : (N : ℤ) ∣ ((i : ℕ) : ℤ) + m.1 - (((i : ℕ) : ℤ) + m.1) % N :=
          Int.dvd_self_sub_emod
        rwa [h3, add_sub_cancel_left] at h4
      · simp only [LinearMap.coe_comp, Function.comp_apply, ad_apply, SetLike.mem_coe]
        have h2 := Int.emod_nonneg (((i : ℕ) : ℤ) + m.1) hN.ne'
        rw [h.eq_of_dvd (n := ((i : ℕ) : ℤ) + m.1) (by
          simp only [Int.toNat_of_nonneg h2]
          exact Int.dvd_emod_sub_self)]
        exact hz _ _ (by rw [add_comm]; exact h.lie_mem hu hx)
  rw [map_add, LinearMap.add_apply, (h.form_off_eq_zero ha hv).2, zero_add] at key
  exact key

end IsPeriodicGrading

section Nilpotent

variable [FiniteDimensional K L] [IsAlgClosed K] [CharZero K] [IsKilling K L]

/-- A bracket `[x, y]` acts nilpotently when a subspace containing `y` is orthogonal to `x` and
stable under it. -/
theorem isNilpotent_ad_lie {x y : L} (Y : Submodule K L) (hy : y ∈ Y)
    (hx : ∀ w ∈ Y, killingForm K L x w = 0) (hY : ∀ w ∈ Y, ⁅⁅x, y⁆, w⁆ ∈ Y) :
    _root_.IsNilpotent (ad K L ⁅x, y⁆) := by
  refine isNilpotent_ad_of_forall_replica fun φ z hz ↦ ?_
  rw [LieModule.traceForm_comm, LieModule.traceForm_apply_lie_apply, ← lie_skew y z, map_neg,
    neg_eq_zero]
  exact hx _ (lie_mem_of_replica hz Y hY y hy)

end Nilpotent

namespace BelavinDrinfeld.IsLoopCayley

variable [FiniteDimensional K L] [IsAlgClosed K] {N : ℕ} {V : ℤ → Submodule K L}
  {F : ℤ → Module.End K L} {B : LinearMap.BilinForm K L}

/-- An element orthogonal to the opposite `one` lies in `upper`. -/
theorem mem_upper_of_orthogonal (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) {n : ℤ} {x : L}
    (hx : x ∈ V n) (h0 : ∀ y ∈ loopOne V F (-n), B x y = 0) : x ∈ loopUpper V F n := by
  obtain ⟨z, hz, u, hu, rfl⟩ := hF.exists_zero_add_upper hx
  suffices hz0 : z = 0 by rwa [hz0, zero_add]
  refine hF.grading.eq_zero_of_orthogonal hB hz.1 fun y hy ↦ ?_
  have hyS : y ∈ ⨆ b, loopEigen V F b (-n) := hF.le_iSup_eigen _ hy
  clear hy
  induction hyS using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | mem b v hv =>
    by_cases hb : b = 1
    · subst hb
      have h1 := h0 v hv
      have h2 : B u v = 0 := by
        clear h0 hx h1
        induction hu using Submodule.iSup_induction' with
        | zero => simp
        | add p q _ _ hp hq => rw [map_add, LinearMap.add_apply, hp, hq, add_zero]
        | mem a p hp => exact hF.form_eq_zero_of_add_ne_one (by simpa using a.2) hp hv
      rwa [map_add, LinearMap.add_apply, h2, add_zero] at h1
    · exact hF.form_eq_zero_of_add_ne_one (by simpa using hb) hz hv

variable [CharZero K] [IsKilling K L]

/-- A maximal solvable subalgebra of degree zero containing `upper 0`. -/
structure IsLoopBorel (V : ℤ → Submodule K L) (F : ℤ → Module.End K L) (b : LieSubalgebra K L) :
    Prop where
  solvable : IsSolvable b
  le_zero : b.toSubmodule ≤ V 0
  upper_le : loopUpper V F 0 ≤ b.toSubmodule
  normalizer_mem : ∀ z ∈ V 0, (∀ y ∈ b, ⁅z, y⁆ ∈ b) → z ∈ b

omit [IsAlgClosed K] [IsKilling K L] in
theorem exists_isLoopBorel (hF : IsLoopCayley (killingForm K L) N V F) :
    ∃ b, IsLoopBorel V F b := by
  classical
  let G : LieSubalgebra K L :=
    { toSubmodule := V 0
      lie_mem' := fun {x y} hx hy ↦ by simpa using hF.grading.lie_mem hx hy }
  let P : LieSubalgebra K L :=
    { toSubmodule := loopUpper V F 0
      lie_mem' := fun {x y} hx hy ↦ by simpa using hF.lie_mem_upper hx hy }
  let I : LieSubalgebra K L :=
    { toSubmodule := loopOne V F 0
      lie_mem' := fun {x y} hx hy ↦ by
        simpa using hF.lie_mem_one (one_le_upper 0 hx) hy }
  obtain ⟨M, hM, hle⟩ := hF.exists_isSolvable_middle
  have : IsSolvable I := isSolvable_of_killingForm_isotropic I fun x hx y hy ↦
    hF.form_eq_zero_of_add_ne_one (a := 1) (b := 1) (by norm_num) hx
      (by simp only [neg_zero]; exact hy)
  have : IsSolvable (M ⊓ P : LieSubalgebra K L) := by
    let φ : (M ⊓ P : LieSubalgebra K L) →ₗ⁅K⁆ M :=
      { toFun := fun x ↦ ⟨x.1, x.2.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    exact Function.Injective.lieAlgebra_isSolvable (f := φ)
      fun x y h ↦ Subtype.ext (Subtype.ext_iff.mp h :)
  have hP : IsSolvable P := by
    refine isSolvable_of_ideal_sup_eq (P := P) (I := I) (M := M ⊓ P) (fun x hx y hy ↦ ?_)
      (fun _ h ↦ h.2) ?_
    · change ⁅x, y⁆ ∈ loopOne V F 0
      simpa using hF.lie_mem_one (m := 0) (n := 0) hx hy
    · change loopUpper V F 0 ≤ loopOne V F 0 ⊔ _
      rw [upper_eq_one_sup_middle]
      exact sup_le_sup_left (fun x hx ↦ ⟨hle 0 hx, by
        change x ∈ loopUpper V F 0; exact middle_le_upper 0 hx⟩) _
  -- maximal among the solvable subalgebras of degree zero
  let P' : LieSubalgebra K G := P.comap G.incl
  have hP' : IsSolvable P' := by
    let φ : P' →ₗ⁅K⁆ P :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    exact Function.Injective.lieAlgebra_isSolvable (f := φ)
      fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h :))
  obtain ⟨c, hPc, hc⟩ := exists_maximal_isSolvable_ge hP'
  refine ⟨c.map G.incl, ?_, ?_, fun x hx ↦ ⟨⟨x, upper_le 0 hx⟩, hPc hx, rfl⟩, fun z hz hzb ↦ ?_⟩
  · have := hc.prop
    exact (solvable_iff_equiv_solvable
      (LieSubalgebra.equivMapOfInjective G.incl c G.toSubmodule.injective_subtype).symm).mpr this
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · refine ⟨⟨z, hz⟩, mem_of_maximal_isSolvable hc fun y hy ↦ ?_, rfl⟩
    obtain ⟨y', hy', he⟩ := hzb (y : L) ⟨y, hy, rfl⟩
    rwa [show ⁅(⟨z, hz⟩ : G), y⁆ = y' from Subtype.ext he.symm]

namespace IsLoopBorel

variable {b : LieSubalgebra K L}

omit [IsKilling K L] in
/-- An element of `b` that acts nilpotently is orthogonal to `b`. -/
theorem form_eq_zero_of_isNilpotent (hb : IsLoopBorel V F b) {x y : L} (hx : x ∈ b)
    (hn : _root_.IsNilpotent (ad K L x)) (hy : y ∈ b) : killingForm K L x y = 0 := by
  have := hb.solvable
  have := (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (L := b) (M := L) ⟨x, hx⟩ ⟨y, hy⟩).2 hn
  exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero

omit [IsKilling K L] in
theorem isNilpotent_lie (hb : IsLoopBorel V F b) {x y : L} (hx : x ∈ b) (hy : y ∈ b) :
    _root_.IsNilpotent (ad K L ⁅x, y⁆) := by
  have := hb.solvable
  exact (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (L := b) (M := L) ⟨x, hx⟩ ⟨y, hy⟩).1

omit [CharZero K] in
/-- The replicas of the elements of `b` lie in it. -/
theorem replica_mem (hb : IsLoopBorel V F b) (hF : IsLoopCayley (killingForm K L) N V F)
    {φ : K →+ K} {x z : L} (hx : x ∈ b)
    (hz : ∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅z, y⁆ = φ a • y) : z ∈ b := by
  refine hb.normalizer_mem z (hF.grading.mem_zero_of_lie_mem fun n u hu ↦ ?_)
    (lie_mem_of_replica hz b.toSubmodule fun _ hw ↦ b.lie_mem hx hw)
  exact lie_mem_of_replica hz (V n)
    (fun w hw ↦ by simpa using hF.grading.lie_mem (hb.le_zero hx) hw) u hu

/-- An element of degree zero orthogonal to `b` lies in it and acts nilpotently. -/
theorem isNilpotent_of_orthogonal (hb : IsLoopBorel V F b)
    (hF : IsLoopCayley (killingForm K L) N V F) {x : L} (hx : x ∈ V 0)
    (h0 : ∀ y ∈ b, killingForm K L x y = 0) :
    x ∈ loopOne V F 0 ∧ x ∈ b ∧ _root_.IsNilpotent (ad K L x) := by
  have h1 : x ∈ loopOne V F 0 :=
    hF.mem_one_of_orthogonal (IsKilling.killingForm_nondegenerate K L) hx fun y hy ↦
      h0 y (hb.upper_le (by simpa using hy))
  have h2 : x ∈ b := hb.upper_le (one_le_upper 0 h1)
  refine ⟨h1, h2, isNilpotent_ad_of_forall_replica fun φ z hz ↦ ?_⟩
  rw [LieModule.traceForm_comm]
  exact h0 z (hb.replica_mem hF h2 hz)

/-- The brackets of `upper n` with `one (-n)` are orthogonal to `b`. -/
theorem form_lie_eq_zero (hb : IsLoopBorel V F b) (hF : IsLoopCayley (killingForm K L) N V F)
    {n : ℤ} {u l y : L} (hu : u ∈ loopUpper V F n) (hl : l ∈ loopOne V F (-n)) (hy : y ∈ b) :
    killingForm K L ⁅u, l⁆ y = 0 := by
  have hz : ⁅u, l⁆ ∈ loopOne V F 0 := by simpa using hF.lie_mem_one hu hl
  refine hb.form_eq_zero_of_isNilpotent (hb.upper_le (one_le_upper 0 hz)) ?_ hy
  refine isNilpotent_ad_lie (loopOne V F (-n)) hl (fun w hw ↦ ?_) fun w hw ↦ ?_
  · rw [LieModule.traceForm_comm]
    exact hF.form_one_upper hw (by rwa [neg_neg])
  · simpa using hF.lie_mem_one (one_le_upper 0 hz) hw

/-- `b` preserves `upper`. -/
theorem lie_mem_upper (hb : IsLoopBorel V F b) (hF : IsLoopCayley (killingForm K L) N V F)
    {n : ℤ} {x u : L} (hx : x ∈ b) (hu : u ∈ loopUpper V F n) : ⁅x, u⁆ ∈ loopUpper V F n := by
  refine hF.mem_upper_of_orthogonal (IsKilling.killingForm_nondegenerate K L)
    (by simpa using hF.grading.lie_mem (hb.le_zero hx) (IsLoopCayley.upper_le n hu)) fun l hl ↦ ?_
  rw [LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm]
  exact hb.form_lie_eq_zero hF hu hl hx

/-- `b` preserves `one`. -/
theorem lie_mem_one (hb : IsLoopBorel V F b) (hF : IsLoopCayley (killingForm K L) N V F)
    {n : ℤ} {x l : L} (hx : x ∈ b) (hl : l ∈ loopOne V F n) : ⁅x, l⁆ ∈ loopOne V F n := by
  refine hF.mem_one_of_orthogonal (IsKilling.killingForm_nondegenerate K L)
    (by simpa using hF.grading.lie_mem (hb.le_zero hx) hl.1) fun u hu ↦ ?_
  rw [LieModule.traceForm_apply_lie_apply, ← lie_skew l u, map_neg, LieModule.traceForm_comm,
    neg_eq_zero]
  exact hb.form_lie_eq_zero hF hu (by rwa [neg_neg]) hx

end IsLoopBorel

omit [CharZero K] [IsKilling K L] in
/-- `V 0` is the sum of `b` and of the subalgebra of the reversed family. -/
theorem le_sup_borel (hF : IsLoopCayley (killingForm K L) N V F) {b b' : LieSubalgebra K L}
    (hb : IsLoopBorel V F b) (hb' : IsLoopBorel (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) b') :
    V 0 ≤ b.toSubmodule ⊔ b'.toSubmodule := by
  intro x hx
  obtain ⟨z, hz, u, hu, rfl⟩ := hF.exists_zero_add_upper hx
  refine add_mem (Submodule.mem_sup_right (hb'.upper_le ?_))
    (Submodule.mem_sup_left (hb.upper_le hu))
  refine one_le_upper 0 ?_
  rw [loopOne, eigen_dual, sub_self, neg_zero]
  exact hz

/-- There is a subalgebra of degree zero that is abelian, acts semisimply, is its own centraliser in
degree zero and preserves `upper` and `one` of the family and of the reversed one. -/
theorem exists_frame (hF : IsLoopCayley (killingForm K L) N V F) :
    ∃ h : LieSubalgebra K L, IsLieAbelian h ∧ h.toSubmodule ≤ V 0 ∧
      (∀ k ∈ h, ∀ (a : K), ∀ y ∈ (ad K L k).maxGenEigenspace a, ⁅k, y⁆ = a • y) ∧
      (∀ x ∈ V 0, (∀ k ∈ h, ⁅k, x⁆ = 0) → x ∈ h) ∧
      ∀ k ∈ h, ∀ n, (∀ x ∈ loopUpper V F n, ⁅k, x⁆ ∈ loopUpper V F n) ∧
        (∀ x ∈ loopOne V F n, ⁅k, x⁆ ∈ loopOne V F n) ∧
        (∀ x ∈ loopUpper (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n,
          ⁅k, x⁆ ∈ loopUpper (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n) ∧
        ∀ x ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n,
          ⁅k, x⁆ ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n := by
  classical
  set κ := killingForm K L with hκ
  have hnd : κ.Nondegenerate := IsKilling.killingForm_nondegenerate K L
  have hsymm : κ.IsRefl := (LieModule.traceForm_isSymm K L L).isRefl
  have hd := hF.dual
  obtain ⟨b, hb⟩ := hF.exists_isLoopBorel
  obtain ⟨b', hb'⟩ := hd.exists_isLoopBorel
  have hV' : ∀ {x}, x ∈ V 0 ↔ x ∈ (fun n ↦ V (-n)) 0 := fun {x} ↦ by simp
  -- nilpotent elements of the intersection vanish
  have hnil0 : ∀ x, x ∈ b → x ∈ b' → _root_.IsNilpotent (ad K L x) → x = 0 := by
    intro x hx hx' hn
    refine hF.grading.eq_zero_of_orthogonal hnd (hb.le_zero hx) fun y hy ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      Submodule.mem_sup.mp (hF.le_sup_borel hb hb' (by simpa using hy))
    rw [map_add, hb.form_eq_zero_of_isNilpotent hx hn hu,
      hb'.form_eq_zero_of_isNilpotent hx' hn hv, add_zero]
  have hab : ∀ x y, x ∈ b ⊓ b' → y ∈ b ⊓ b' → ⁅x, y⁆ = 0 := fun x y hx hy ↦
    hnil0 _ (b.lie_mem hx.1 hy.1) (b'.lie_mem hx.2 hy.2) (hb.isNilpotent_lie hx.1 hy.1)
  have hss : ∀ k ∈ b ⊓ b', ∀ (a : K), ∀ y ∈ (ad K L k).maxGenEigenspace a, ⁅k, y⁆ = a • y := by
    intro k hk a y hy
    obtain ⟨s, hs, hn, -⟩ := exists_semisimple_part (K := K) k
    have h0 : k - s = 0 := hnil0 _
      (sub_mem hk.1 (hb.replica_mem hF (φ := AddMonoidHom.id K) hk.1 hs))
      (sub_mem hk.2 (hb'.replica_mem hd (φ := AddMonoidHom.id K) hk.2 hs)) hn
    rw [sub_eq_zero.mp h0, hs a y hy]
  -- the two nilradicals
  set n := V 0 ⊓ κ.orthogonal b.toSubmodule
  set n' := V 0 ⊓ κ.orthogonal b'.toSubmodule
  set h := b ⊓ b'
  have hn : ∀ x ∈ n, x ∈ b ∧ _root_.IsNilpotent (ad K L x) := fun x hx ↦
    (hb.isNilpotent_of_orthogonal hF hx.1 fun y hy ↦ by
      rw [LieModule.traceForm_comm]; exact hx.2 y hy).2
  have hn' : ∀ x ∈ n', x ∈ b' ∧ _root_.IsNilpotent (ad K L x) := fun x hx ↦
    (hb'.isNilpotent_of_orthogonal hd (hV'.mp hx.1) fun y hy ↦ by
      rw [LieModule.traceForm_comm]; exact hx.2 y hy).2
  have hnlie : ∀ {c : LieSubalgebra K L}, c.toSubmodule ≤ V 0 → ∀ k ∈ c,
      ∀ x ∈ V 0 ⊓ κ.orthogonal c.toSubmodule, ⁅k, x⁆ ∈ V 0 ⊓ κ.orthogonal c.toSubmodule := by
    intro c hc k hk x hx
    refine ⟨by simpa using hF.grading.lie_mem (hc hk) hx.1, fun y hy ↦ ?_⟩
    change κ y ⁅k, x⁆ = 0
    rw [← LieModule.traceForm_apply_lie_apply]
    exact hx.2 _ (c.lie_mem hy hk)
  have hc0 : b'.toSubmodule ≤ V 0 := fun x hx ↦ hV'.mpr (hb'.le_zero hx)
  have hbiorth : ∀ {c : LieSubalgebra K L}, c.toSubmodule ≤ V 0 → ∀ x ∈ V 0,
      (∀ y ∈ V 0 ⊓ κ.orthogonal c.toSubmodule, κ y x = 0) → x ∈ c := by
    intro c hc x hx h0
    refine (LinearMap.BilinForm.orthogonal_orthogonal hnd hsymm c.toSubmodule).le fun z hz ↦ ?_
    obtain ⟨a, ha, w, hw, rfl⟩ := hF.grading.exists_zero_add_off z
    have hwx := (hF.grading.form_off_eq_zero hx hw).1
    change κ (a + w) x = 0
    rw [map_add, LinearMap.add_apply, hwx, add_zero]
    refine h0 a ⟨ha, fun y hy ↦ ?_⟩
    have h1 : κ y (a + w) = 0 := hz y hy
    rwa [map_add, (hF.grading.form_off_eq_zero (hc hy) hw).2, add_zero] at h1
  have htop : n ⊔ h.toSubmodule ⊔ n' ⊔ IsPeriodicGrading.offDegree V N = ⊤ := by
    set S := n ⊔ h.toSubmodule ⊔ n' ⊔ IsPeriodicGrading.offDegree V N
    have hS : κ.orthogonal S = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_
      obtain ⟨a, ha, w, hw, rfl⟩ := hF.grading.exists_zero_add_off z
      have ha' : ∀ y ∈ n ⊔ h.toSubmodule ⊔ n', y ∈ V 0 → κ y a = 0 := by
        intro y hy hy0
        have h1 : κ y (a + w) = 0 := hz y (Submodule.mem_sup_left hy)
        rwa [map_add, (hF.grading.form_off_eq_zero hy0 hw).2, add_zero] at h1
      have hab' : a ∈ h :=
        ⟨hbiorth hb.le_zero a ha fun y hy ↦
          ha' y (Submodule.mem_sup_left (Submodule.mem_sup_left hy)) hy.1,
        hbiorth hc0 a ha fun y hy ↦ ha' y (Submodule.mem_sup_right hy) hy.1⟩
      have ha0 : a = 0 := hnil0 a hab'.1 hab'.2 <| isNilpotent_ad_of_forall_replica fun φ r hr ↦
        ha' r (Submodule.mem_sup_left (Submodule.mem_sup_right
          ⟨hb.replica_mem hF hab'.1 hr, hb'.replica_mem hd hab'.2 hr⟩))
          (hb.le_zero (hb.replica_mem hF hab'.1 hr))
      subst ha0
      rw [zero_add] at hz ⊢
      refine hnd.1 w fun y ↦ ?_
      obtain ⟨c, hc, v, hv, rfl⟩ := hF.grading.exists_zero_add_off y
      rw [map_add, (hF.grading.form_off_eq_zero hc hw).1, zero_add, LieModule.traceForm_comm]
      exact hz v (Submodule.mem_sup_right hv)
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hsymm S, hS]
    exact eq_top_iff.mpr fun x _ y hy ↦ by simp [(Submodule.mem_bot K).mp hy]
  have hdec : ∀ x ∈ V 0, ∃ p ∈ n, ∃ k ∈ h, ∃ m ∈ n', p + k + m = x := by
    intro x hx
    have hx' : x ∈ n ⊔ h.toSubmodule ⊔ n' ⊔ IsPeriodicGrading.offDegree V N := by
      rw [htop]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨u', hu', m, hm, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨p, hp, k, hk, rfl⟩ := Submodule.mem_sup.mp hu'
    have hw0 : w ∈ V 0 := by
      have := sub_mem hx (add_mem (add_mem hp.1 (hb.le_zero hk.1)) hm.1)
      rwa [add_sub_cancel_left] at this
    have : w = 0 := hF.grading.eq_zero_of_orthogonal hnd hw0 fun y hy ↦
      (hF.grading.form_off_eq_zero (by simpa using hy) hw).1
    exact ⟨p, hp, k, hk, m, hm, by rw [this, add_zero]⟩
  have hnn' : ∀ x, x ∈ n → x ∈ n' → x = 0 := fun x hx hx' ↦
    hnil0 x (hn x hx).1 (hn' x hx').1 (hn x hx).2
  -- the centraliser in degree zero
  let C : Submodule K L :=
    { carrier := {x | x ∈ V 0 ∧ ∀ k ∈ h, ⁅k, x⁆ = 0}
      add_mem' := fun hx hy ↦
        ⟨add_mem hx.1 hy.1, fun k hk ↦ by rw [lie_add, hx.2 k hk, hy.2 k hk, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun k _ ↦ lie_zero k⟩
      smul_mem' := fun c x hx ↦
        ⟨(V 0).smul_mem c hx.1, fun k hk ↦ by rw [lie_smul, hx.2 k hk, smul_zero]⟩ }
  have hCdec : ∀ x ∈ C, ∃ p ∈ n, ∃ k ∈ h, ∃ m ∈ n', p + k + m = x ∧ p ∈ C ∧ m ∈ C := by
    intro x hx
    obtain ⟨p, hp, k, hk, m, hm, rfl⟩ := hdec x hx.1
    have key : ∀ q ∈ h, ⁅q, p⁆ = 0 ∧ ⁅q, m⁆ = 0 := by
      intro q hq
      have h0 := hx.2 q hq
      rw [lie_add, lie_add, hab q k hq hk, add_zero] at h0
      have h3 : ⁅q, p⁆ = 0 := hnn' _ (hnlie hb.le_zero q hq.1 p hp) (by
        rw [eq_neg_of_add_eq_zero_left h0]
        exact neg_mem (hnlie hc0 q hq.2 m hm))
      rw [h3, zero_add] at h0
      exact ⟨h3, h0⟩
    exact ⟨p, hp, k, hk, m, hm, rfl, ⟨hp.1, fun q hq ↦ (key q hq).1⟩,
      ⟨hm.1, fun q hq ↦ (key q hq).2⟩⟩
  -- `L` is the centraliser plus the image of `h`
  have hsup : ∀ y : L, ∃ c, (∀ k ∈ h, ⁅k, c⁆ = 0) ∧
      y - c ∈ Submodule.span K {z | ∃ k ∈ h, ∃ w : L, ⁅k, w⁆ = z} := by
    have : IsLieAbelian h := ⟨fun x y ↦ Subtype.ext (hab _ _ x.2 y.2)⟩
    intro y
    have hy : y ∈ ⨆ χ : LieModule.Weight K h L, (LieAlgebra.rootSpace h χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top']; trivial
    induction hy using Submodule.iSup_induction' with
    | zero => exact ⟨0, by simp, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨cu, hcu, hu'⟩ := hu
      obtain ⟨cv, hcv, hv'⟩ := hv
      refine ⟨cu + cv, fun k hk ↦ by rw [lie_add, hcu k hk, hcv k hk, add_zero], ?_⟩
      rw [add_sub_add_comm]
      exact add_mem hu' hv'
    | mem χ u hu =>
      have heq : ∀ k (hk : k ∈ h), ⁅k, u⁆ = χ ⟨k, hk⟩ • u := fun k hk ↦ by
        refine hss k hk _ u ((mem_maxGenEigenspace _ _ _).mpr ?_)
        obtain ⟨m, hm⟩ := (LieModule.mem_genWeightSpace _ _ _).mp hu ⟨k, hk⟩
        exact ⟨m, hm⟩
      by_cases h0 : ∀ q : h, χ q = 0
      · exact ⟨u, fun k hk ↦ by rw [heq k hk, h0, zero_smul], by simp⟩
      · push Not at h0
        obtain ⟨q, hq⟩ := h0
        refine ⟨0, by simp, ?_⟩
        rw [sub_zero]
        refine Submodule.subset_span ⟨q, q.2, (χ q)⁻¹ • u, ?_⟩
        rw [lie_smul, heq q q.2, inv_smul_smul₀ hq]
  have hCh : ∀ x ∈ C, ∀ y, (∀ z ∈ C, κ x z = 0) → κ x y = 0 := by
    intro x hx y h0
    obtain ⟨c, hc, hyc⟩ := hsup y
    have h1 : κ x (y - c) = 0 := by
      generalize y - c = u at hyc ⊢
      induction hyc using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨k, hk, w, rfl⟩ := hu
        rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, hx.2 k hk, neg_zero, map_zero,
          LinearMap.zero_apply]
      | zero => simp
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul a u _ hu => rw [map_smul, hu, smul_zero]
    obtain ⟨a, ha, w, hw, rfl⟩ := hF.grading.exists_zero_add_off c
    have haC : a ∈ C := by
      refine ⟨ha, fun k hk ↦ ?_⟩
      have h2 := hc k hk
      rw [lie_add] at h2
      have h3 : ⁅k, w⁆ ∈ IsPeriodicGrading.offDegree V N := by
        clear hc h1 hyc h2
        induction hw using Submodule.iSup_induction' with
        | zero => simp
        | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
        | mem m u hu =>
          exact Submodule.mem_iSup_of_mem m (by simpa using hF.grading.lie_mem (hb.le_zero hk.1) hu)
      refine hF.grading.eq_zero_of_orthogonal hnd
        (by simpa using hF.grading.lie_mem (hb.le_zero hk.1) ha) fun z hz ↦ ?_
      rw [eq_neg_of_add_eq_zero_left h2, map_neg, LinearMap.neg_apply,
        (hF.grading.form_off_eq_zero (by simpa using hz) h3).1, neg_zero]
    rw [map_sub, map_add, (hF.grading.form_off_eq_zero hx.1 hw).2, h0 a haC, add_zero, sub_zero]
      at h1
    exact h1
  -- the part of the centraliser in `n` acts nilpotently
  let P : LieSubalgebra K L :=
    { toSubmodule := n ⊓ C
      lie_mem' := fun {x y} hx hy ↦
        ⟨hnlie hb.le_zero x (hn x hx.1).1 y hy.1, by simpa using hF.grading.lie_mem hx.2.1 hy.2.1,
          fun k hk ↦ by rw [leibniz_lie, hx.2.2 k hk, hy.2.2 k hk, zero_lie, lie_zero, add_zero]⟩ }
  have hm0 : ∀ m ∈ n', m ∈ C → m = 0 := by
    by_contra! hne
    obtain ⟨m₀, hm₀, hm₀C, hm₀0⟩ := hne
    set W := (n ⊓ C) ⊔ h.toSubmodule
    have hWb : W ≤ b.toSubmodule := sup_le (fun x hx ↦ (hn x hx.1).1) (fun x hx ↦ hx.1)
    have : LieModule.IsNilpotent P L := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)]
      exact fun x ↦ (hn x x.2.1).2
    obtain ⟨r, hr⟩ := LieModule.IsNilpotent.nilpotent K P L
    have hex : ∃ j, C ⊓ (LieModule.lowerCentralSeries K P L j).toSubmodule ≤ W := ⟨r, by
      rw [hr]; simp⟩
    have hj0 : Nat.find hex ≠ 0 := by
      intro hj
      have := Nat.find_spec hex
      rw [hj] at this
      have hW : m₀ ∈ W := this ⟨hm₀C, by simp⟩
      exact hm₀0 (hnil0 m₀ (hWb hW) (hn' m₀ hm₀).1 (hn' m₀ hm₀).2)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    obtain ⟨y, hy, hyW⟩ := SetLike.not_le_iff_exists.mp
      (Nat.find_min hex (show j < Nat.find hex by omega))
    have hlow : ∀ p ∈ n ⊓ C, ⁅p, y⁆ ∈ W := by
      intro p hp
      refine Nat.find_spec hex ⟨⟨by simpa using hF.grading.lie_mem hp.2.1 hy.1.1,
        fun k hk ↦ by rw [leibniz_lie, hp.2.2 k hk, hy.1.2 k hk, zero_lie, lie_zero, add_zero]⟩, ?_⟩
      rw [hj]
      change ⁅p, y⁆ ∈ LieModule.lowerCentralSeries K P L (j + 1)
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨p, hp⟩ : P)) hy.2
    obtain ⟨p, hp, k, hk, m, hm, rfl, hpC, hmC⟩ := hCdec y hy.1
    have hmne : m ≠ 0 := by
      rintro rfl
      refine hyW ?_
      rw [add_zero]
      exact add_mem (Submodule.mem_sup_left ⟨hp, hpC⟩) (Submodule.mem_sup_right hk)
    have hpm : ∀ q ∈ n ⊓ C, ⁅q, m⁆ ∈ W := by
      intro q hq
      have h1 := hlow q hq
      rw [lie_add, lie_add] at h1
      have h2 : ⁅q, p⁆ + ⁅q, k⁆ ∈ W := by
        rw [← lie_skew q k, hq.2.2 k hk, neg_zero, add_zero]
        exact Submodule.mem_sup_left (P.lie_mem hq ⟨hp, hpC⟩)
      simpa using sub_mem h1 h2
    -- `W` and `m` span a solvable subalgebra
    let Q : LieSubalgebra K L :=
      { toSubmodule := W
        lie_mem' := by
          intro x y hx hy
          obtain ⟨p₁, hp₁, k₁, hk₁, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨p₂, hp₂, k₂, hk₂, rfl⟩ := Submodule.mem_sup.mp hy
          refine Submodule.mem_sup_left ?_
          rw [add_lie, lie_add, lie_add, hab k₁ k₂ hk₁ hk₂, add_zero, hp₂.2.2 k₁ hk₁, add_zero,
            ← lie_skew p₁ k₂, hp₁.2.2 k₂ hk₂, neg_zero, add_zero]
          exact P.lie_mem hp₁ hp₂ }
    have : IsSolvable Q := by
      have := hb.solvable
      let φ : Q →ₗ⁅K⁆ b :=
        { toFun := fun x ↦ ⟨x.1, hWb x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_lie' := fun {_ _} ↦ rfl }
      exact Function.Injective.lieAlgebra_isSolvable (f := φ)
        fun x y h ↦ Subtype.ext (Subtype.ext_iff.mp h :)
    let M : LieSubalgebra K L :=
      { toSubmodule := K ∙ m
        lie_mem' := by
          intro x y hx hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hy
          simp }
    have : IsLieAbelian M := ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hy
      ext
      simp⟩
    have hmQ : ∀ z ∈ W, ⁅m, z⁆ ∈ W := by
      intro z hz
      obtain ⟨q, hq, k₁, hk₁, rfl⟩ := Submodule.mem_sup.mp hz
      rw [lie_add, ← lie_skew m k₁, hmC.2 k₁ hk₁, neg_zero, add_zero, ← lie_skew]
      exact neg_mem (hpm q hq)
    let S : LieSubalgebra K L :=
      { toSubmodule := W ⊔ K ∙ m
        lie_mem' := by
          intro x y hx hy
          obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨u', hu', w', hw', rfl⟩ := Submodule.mem_sup.mp hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hw'
          refine Submodule.mem_sup_left ?_
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero]
          refine add_mem (add_mem (Q.lie_mem hu hu') (W.smul_mem c (hmQ u' hu')))
            (W.smul_mem c' ?_)
          rw [← lie_skew]
          exact neg_mem (hmQ u hu) }
    have : IsSolvable S := isSolvable_of_ideal_sup_eq (I := Q) (M := M)
      (fun x hx y hy ↦ by
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [add_lie, smul_lie]
        exact add_mem (Q.lie_mem hu hy) (W.smul_mem c (hmQ y hy)))
      (fun x hx ↦ Submodule.mem_sup_right hx) le_rfl
    refine hmne (hnd.1 m (fun z ↦ hCh m hmC z fun w hw ↦ ?_))
    obtain ⟨q, hq, k₁, hk₁, m₁, hm₁, rfl, hqC, -⟩ := hCdec w hw
    have hq0 : κ m q = 0 := by
      have := (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (L := S) (M := L)
        ⟨m, Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)⟩
        ⟨q, Submodule.mem_sup_left (Submodule.mem_sup_left ⟨hq, hqC⟩)⟩).2 (hn' m hm).2
      exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
    rw [map_add, map_add, hq0, hb'.form_eq_zero_of_isNilpotent (hn' m hm).1 (hn' m hm).2 hk₁.2,
      hb'.form_eq_zero_of_isNilpotent (hn' m hm).1 (hn' m hm).2 (hn' m₁ hm₁).1]
    simp
  refine ⟨h, ⟨fun x y ↦ Subtype.ext (hab _ _ x.2 y.2)⟩, fun x hx ↦ hb.le_zero hx.1, hss,
    fun x hx hcomm ↦ ?_, fun k hk n ↦ ⟨fun x hx ↦ hb.lie_mem_upper hF hk.1 hx,
      fun x hx ↦ hb.lie_mem_one hF hk.1 hx, fun x hx ↦ hb'.lie_mem_upper hd hk.2 hx,
      fun x hx ↦ hb'.lie_mem_one hd hk.2 hx⟩⟩
  obtain ⟨p, hp, k, hk, m, hm, rfl, hpC, hmC⟩ := hCdec x ⟨hx, hcomm⟩
  have hp0 : p = 0 := by
    refine hnd.1 p fun z ↦ hCh p hpC z fun w hw ↦ ?_
    obtain ⟨q, hq, k₁, hk₁, m₁, hm₁, rfl, -, hm₁C⟩ := hCdec w hw
    rw [hm0 m₁ hm₁ hm₁C, add_zero, map_add,
      hb.form_eq_zero_of_isNilpotent (hn p hp).1 (hn p hp).2 (hn q hq).1,
      hb.form_eq_zero_of_isNilpotent (hn p hp).1 (hn p hp).2 hk₁.1, add_zero]
  simpa [hp0, hm0 m hm hmC] using hk

end BelavinDrinfeld.IsLoopCayley

end LieAlgebra
