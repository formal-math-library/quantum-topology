import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Sl2
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley

/-!
# Weights of a torus in degree zero

Let a Lie algebra with nondegenerate Killing form be graded periodically by the integers, and let
`h` be a subalgebra of commuting semisimple elements of degree zero that contains all elements of
degree zero commuting with it. It plays the part of a Cartan subalgebra of the loop algebra. The
weights are written as elements `t` of `h` by the Killing form, with the degree `n` in the loop
algebra.

A weight with `t ≠ 0` has positive rational norm, gives `sl₂`-triples, and is a line.

## Main definitions

* `LieAlgebra.IsLoopTorus`: such a subalgebra.
* `LieAlgebra.loopWeight`: the vectors of weight `t` and degree `n`.

## Main results

* `LieAlgebra.IsLoopTorus.mem_iSup_inf_loopWeight`: the weight components of a stable subspace.
* `LieAlgebra.IsLoopTorus.exists_killingForm_self`: nonzero weights have positive norm.
* `LieAlgebra.IsLoopTorus.exists_isSl2Triple`: every weight vector lies in a triple.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A subalgebra of commuting semisimple elements of degree zero of a periodic grading that contains
all elements of degree zero commuting with it. -/
structure IsLoopTorus (N : ℕ) (V : ℤ → Submodule K L) (h : LieSubalgebra K L) : Prop where
  grading : IsPeriodicGrading (killingForm K L) N V
  le_zero : ∀ x ∈ h, x ∈ V 0
  lie_eq_zero : ∀ x ∈ h, ∀ y ∈ h, ⁅x, y⁆ = 0
  semisimple : ∀ x ∈ h, ∀ (a : K), ∀ y ∈ (ad K L x).maxGenEigenspace a, ⁅x, y⁆ = a • y
  mem_of_lie_eq_zero : ∀ x ∈ V 0, (∀ y ∈ h, ⁅y, x⁆ = 0) → x ∈ h

/-- The vectors of degree `n` on which `h` acts by the pairing with `t`. -/
def loopWeight (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (t : L) (n : ℤ) : Submodule K L :=
  V n ⊓ ⨅ x : h, eigenspace (ad K L (x : L)) (killingForm K L t x)

variable {N : ℕ} {V : ℤ → Submodule K L} {h : LieSubalgebra K L} {s t u v e f : L} {m n : ℤ}

theorem mem_loopWeight :
    v ∈ loopWeight V h t n ↔ v ∈ V n ∧ ∀ x ∈ h, ⁅x, v⁆ = killingForm K L t x • v := by
  simp only [loopWeight, Submodule.mem_inf, Submodule.mem_iInf, mem_eigenspace_iff, ad_apply,
    Subtype.forall]

namespace IsLoopTorus

variable (hV : IsLoopTorus N V h)
include hV

theorem loopWeight_eq_of_dvd (hd : (N : ℤ) ∣ m - n) : loopWeight V h t m = loopWeight V h t n := by
  rw [loopWeight, loopWeight, hV.grading.eq_of_dvd hd]

theorem lie_mem_loopWeight (hu : u ∈ loopWeight V h s m) (hv : v ∈ loopWeight V h t n) :
    ⁅u, v⁆ ∈ loopWeight V h (s + t) (m + n) := by
  refine mem_loopWeight.2 ⟨hV.grading.lie_mem hu.1 hv.1, fun x hx ↦ ?_⟩
  rw [leibniz_lie, (mem_loopWeight.1 hu).2 x hx, (mem_loopWeight.1 hv).2 x hx, smul_lie, lie_smul,
    map_add, LinearMap.add_apply, add_smul]

theorem pow_ad_mem_loopWeight (hu : u ∈ loopWeight V h t n) (hv : v ∈ loopWeight V h s m) (k : ℕ) :
    (ad K L u ^ k) v ∈ loopWeight V h (s + (k : ℤ) • t) (m + k * n) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ad_apply,
      show s + ((k + 1 : ℕ) : ℤ) • t = t + (s + (k : ℤ) • t) by push_cast; rw [add_smul]; module,
      show m + ((k + 1 : ℕ) : ℤ) * n = n + (m + k * n) by push_cast; ring]
    exact hV.lie_mem_loopWeight hu ih

theorem pow_ad_mem_loopWeight_sub (hf : f ∈ loopWeight V h (-t) (-n)) (hv : v ∈ loopWeight V h s m)
    (k : ℕ) : (ad K L f ^ k) v ∈ loopWeight V h (s - (k : ℤ) • t) (m - k * n) := by
  rw [sub_eq_add_neg, ← smul_neg, sub_eq_add_neg, ← mul_neg]
  exact hV.pow_ad_mem_loopWeight hf hv k

/-- The vectors of weight and degree zero are the elements of the torus. -/
theorem mem_loopWeight_zero : v ∈ loopWeight V h 0 0 ↔ v ∈ h := by
  rw [mem_loopWeight]
  refine ⟨fun hv ↦ hV.mem_of_lie_eq_zero v hv.1 fun k hk ↦ by simpa using hv.2 k hk,
    fun hv ↦ ⟨hV.le_zero v hv, fun k hk ↦ by simp [hV.lie_eq_zero k hk v hv]⟩⟩

section Decomposition

variable [FiniteDimensional K L] [IsAlgClosed K]

/-- The components of a vector of a stable subspace under the action of the torus. -/
theorem mem_iSup_inf {W : Submodule K L} (hW : ∀ k ∈ h, ∀ x ∈ W, ⁅k, x⁆ ∈ W) {x : L} (hx : x ∈ W) :
    x ∈ ⨆ χ : Dual K h, W ⊓ ⨅ k : h, eigenspace (ad K L (k : L)) (χ k) := by
  have : IsLieAbelian h := ⟨fun x y ↦ Subtype.ext (hV.lie_eq_zero x x.2 y y.2)⟩
  let W' : LieSubmodule K h L := { toSubmodule := W, lie_mem := fun {k y} hy ↦ hW k k.2 y hy }
  have hx' : (⟨x, hx⟩ : W') ∈ ⨆ χ : Weight K h W', (genWeightSpace W' χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
  have key : ∀ y : W', y ∈ ⨆ χ : Weight K h W', (genWeightSpace W' χ).toSubmodule →
      (y : L) ∈ ⨆ χ : Dual K h, W ⊓ ⨅ k : h, eigenspace (ad K L (k : L)) (χ k) := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | mem χ u hu =>
      have heig : ∀ k : h, ⁅(k : L), (u : L)⁆ = χ k • (u : L) := fun k ↦ by
        obtain ⟨m, hm⟩ := (mem_genWeightSpace _ _ _).mp hu k
        refine hV.semisimple k k.2 _ u ((mem_maxGenEigenspace _ _ _).mpr ⟨m, ?_⟩)
        have hcomm : ∀ (j : ℕ) (w : W'), ((((ad K L (k : L)) - χ k • 1) ^ j) (w : L)) =
            (((toEnd K h W' k - χ k • 1) ^ j) w : L) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            intro w
            rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
            rfl
        rw [hcomm, hm, ZeroMemClass.coe_zero]
      by_cases hu0 : (u : L) = 0
      · rw [hu0]; exact zero_mem _
      let l : Dual K h :=
        { toFun := χ
          map_add' := fun a b ↦ smul_left_injective K hu0 (by
            simp only [← heig, add_smul]
            exact add_lie (a : L) (b : L) (u : L))
          map_smul' := fun c a ↦ smul_left_injective K hu0 (by
            simp only [← heig, smul_assoc, RingHom.id_apply]
            exact smul_lie c (a : L) (u : L)) }
      refine Submodule.mem_iSup_of_mem l ⟨u.2, ?_⟩
      simp only [SetLike.mem_coe, Submodule.mem_iInf, mem_eigenspace_iff, ad_apply]
      exact heig
  exact key _ hx'

variable [IsKilling K L]

/-- The Killing form is nondegenerate on the torus. -/
theorem eq_zero_of_forall_killingForm {x : L} (hx : x ∈ h)
    (h0 : ∀ y ∈ h, killingForm K L x y = 0) : x = 0 := by
  refine hV.grading.eq_zero_of_orthogonal (IsKilling.killingForm_nondegenerate K L)
    (hV.le_zero x hx) fun y hy ↦ ?_
  rw [neg_zero] at hy
  have hy' := hV.mem_iSup_inf (W := V 0)
    (fun k hk z hz ↦ by simpa using hV.grading.lie_mem (hV.le_zero k hk) hz) hy
  clear hy
  induction hy' using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | mem χ u hu =>
    obtain ⟨hu0, hu⟩ := hu
    simp only [SetLike.mem_coe, Submodule.mem_iInf, mem_eigenspace_iff, ad_apply] at hu
    by_cases hχ : χ = 0
    · exact h0 u (hV.mem_of_lie_eq_zero u hu0 fun k hk ↦ by simpa [hχ] using hu ⟨k, hk⟩)
    · obtain ⟨k, hk⟩ : ∃ k, χ k ≠ 0 := by
        by_contra! h1
        exact hχ (LinearMap.ext h1)
      have h1 : killingForm K L ⁅x, (k : L)⁆ u = 0 := by
        rw [hV.lie_eq_zero x hx k k.2, map_zero, LinearMap.zero_apply]
      rw [LieModule.traceForm_apply_lie_apply, hu k, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hk

/-- Two elements of the torus are equal when they pair equally with it. -/
theorem eq_of_forall_killingForm {x y : L} (hx : x ∈ h) (hy : y ∈ h)
    (h0 : ∀ z ∈ h, killingForm K L x z = killingForm K L y z) : x = y :=
  sub_eq_zero.mp (hV.eq_zero_of_forall_killingForm (sub_mem hx hy) fun z hz ↦ by
    rw [map_sub, LinearMap.sub_apply, h0 z hz, sub_self])

/-- A linear form on the torus is the pairing with an element. -/
theorem exists_killingForm_eq (χ : Dual K h) : ∃ t ∈ h, ∀ k : h, killingForm K L t k = χ k := by
  have hnd : (LinearMap.BilinForm.restrict (killingForm K L) h.toSubmodule).Nondegenerate := by
    refine ⟨fun x h0 ↦ Subtype.ext (hV.eq_zero_of_forall_killingForm x.2 fun y hy ↦ h0 ⟨y, hy⟩),
      fun x h0 ↦ Subtype.ext (hV.eq_zero_of_forall_killingForm x.2 fun y hy ↦ ?_)⟩
    rw [LieModule.traceForm_comm]
    exact h0 ⟨y, hy⟩
  obtain ⟨t, ht⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective χ
  exact ⟨t, t.2, fun k ↦ LinearMap.congr_fun ht k⟩

/-- The weight components of a vector of a stable subspace of one degree. -/
theorem mem_iSup_inf_loopWeight {W : Submodule K L} (hW : ∀ k ∈ h, ∀ x ∈ W, ⁅k, x⁆ ∈ W)
    (hWV : W ≤ V n) {x : L} (hx : x ∈ W) : x ∈ ⨆ t : h, W ⊓ loopWeight V h t n := by
  refine (iSup_le fun χ ↦ ?_ : (⨆ χ : Dual K h, W ⊓ ⨅ k : h, eigenspace (ad K L (k : L)) (χ k)) ≤ _)
    (hV.mem_iSup_inf hW hx)
  obtain ⟨t, ht, hχ⟩ := hV.exists_killingForm_eq χ
  refine le_iSup_of_le ⟨t, ht⟩ fun u hu ↦ ⟨hu.1, hWV hu.1, ?_⟩
  simpa only [hχ] using hu.2

/-- To prove a linear statement for the vectors of a degree it suffices to treat weight vectors. -/
theorem induction_degree {p : L → Prop} (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (hp : ∀ t ∈ h, ∀ v ∈ loopWeight V h t n, p v) {v : L} (hv : v ∈ V n) : p v := by
  have hv' := hV.mem_iSup_inf_loopWeight (W := V n)
    (fun k hk z hz ↦ by simpa using hV.grading.lie_mem (hV.le_zero k hk) hz) le_rfl hv
  clear hv
  induction hv' using Submodule.iSup_induction' with
  | zero => exact h0
  | add u v _ _ hu hv => exact hadd u v hu hv
  | mem t u hu => exact hp t t.2 u hu.2

/-- To prove a linear statement for all vectors it suffices to treat weight vectors. -/
theorem induction_loopWeight {p : L → Prop} (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (hp : ∀ t ∈ h, ∀ n, ∀ v ∈ loopWeight V h t n, p v) (v : L) : p v := by
  have hv : v ∈ ⨆ n, V n := by rw [hV.grading.iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => exact h0
  | add u v _ _ hu hv => exact hadd u v hu hv
  | mem n u hu => exact hV.induction_degree h0 hadd (fun t ht ↦ hp t ht n) hu

/-- A weight is determined by any nonzero vector of it. -/
theorem eq_of_mem_loopWeight (hs : s ∈ h) (ht : t ∈ h) (h1 : v ∈ loopWeight V h s m)
    (h2 : v ∈ loopWeight V h t n) (hv : v ≠ 0) : s = t :=
  hV.eq_of_forall_killingForm hs ht fun x hx ↦ smul_left_injective K hv
    (((mem_loopWeight.1 h1).2 x hx).symm.trans ((mem_loopWeight.1 h2).2 x hx))

/-- Weight spaces pair only with those of opposite weight. -/
theorem killingForm_eq_zero_of_add_ne_zero (hs : s ∈ h) (ht : t ∈ h) (hu : u ∈ loopWeight V h s m)
    (hv : v ∈ loopWeight V h t n) (hst : s + t ≠ 0) : killingForm K L u v = 0 := by
  by_contra h0
  refine hst (hV.eq_zero_of_forall_killingForm (add_mem hs ht) fun x hx ↦ ?_)
  have h1 := LieModule.traceForm_apply_lie_apply' K L L x u v
  rw [(mem_loopWeight.1 hu).2 x hx, (mem_loopWeight.1 hv).2 x hx, map_smul, map_smul,
    LinearMap.smul_apply, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at h1
  rw [map_add, LinearMap.add_apply]
  exact h1.resolve_right h0

/-- Every nonzero weight vector pairs with one of opposite weight and degree. -/
theorem exists_killingForm_ne_zero (ht : t ∈ h) (hv : v ∈ loopWeight V h t n) (h0 : v ≠ 0) :
    ∃ w ∈ loopWeight V h (-t) (-n), killingForm K L v w ≠ 0 := by
  by_contra! hcon
  refine h0 (hV.grading.eq_zero_of_orthogonal (IsKilling.killingForm_nondegenerate K L) hv.1
    fun w hw ↦ hV.induction_degree (p := fun w ↦ killingForm K L v w = 0) (by simp)
      (fun u w h1 h2 ↦ by rw [map_add, h1, h2, add_zero]) (fun s hs w hw ↦ ?_) hw)
  by_cases hts : t + s = 0
  · rw [eq_neg_of_add_eq_zero_right hts] at hw
    exact hcon w hw
  · exact hV.killingForm_eq_zero_of_add_ne_zero ht hs hv hw hts

/-- A sum of weight vectors that pairs with a weight vector has a component of the opposite weight
and degree that does. -/
theorem exists_mem_of_killingForm_ne_zero {ι : Type*} {U : ι → Submodule K L} {a : ι → L}
    {d : ι → ℤ} (ha : ∀ i, a i ∈ h) (hU : ∀ i, U i ≤ loopWeight V h (a i) (d i)) (hu : u ∈ ⨆ i, U i)
    (ht : t ∈ h) (hv : v ∈ loopWeight V h (-t) (-n)) (huv : killingForm K L u v ≠ 0) :
    ∃ i, a i = t ∧ (N : ℤ) ∣ d i - n ∧ ∃ w ∈ U i, killingForm K L w v ≠ 0 := by
  obtain ⟨i, w, hw, hwv⟩ : ∃ i, ∃ w ∈ U i, killingForm K L w v ≠ 0 := by
    by_contra! hcon
    refine huv ?_
    clear huv
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | mem i w hw => exact hcon i w hw
  refine ⟨i, ?_, ?_, w, hw, hwv⟩
  · by_contra hne
    refine hwv (hV.killingForm_eq_zero_of_add_ne_zero (ha i) (neg_mem ht) (hU i hw) hv ?_)
    rwa [← sub_eq_add_neg, sub_ne_zero]
  · by_contra hd
    exact hwv (hV.grading.form_eq_zero hd (hU i hw).1 hv.1)

/-- The bracket of opposite weight vectors. -/
theorem lie_eq_smul (ht : t ∈ h) (he : e ∈ loopWeight V h t n) (hf : f ∈ loopWeight V h (-t) (-n)) :
    ⁅e, f⁆ = killingForm K L e f • t := by
  have hef : ⁅e, f⁆ ∈ h := by
    have := hV.lie_mem_loopWeight he hf
    rwa [add_neg_cancel, add_neg_cancel, hV.mem_loopWeight_zero] at this
  refine hV.eq_of_forall_killingForm hef (h.smul_mem _ ht) fun x hx ↦ ?_
  rw [map_smul, LinearMap.smul_apply, LieModule.traceForm_apply_lie_apply, ← lie_skew f x,
    (mem_loopWeight.1 hf).2 x hx]
  simp only [map_neg, map_smul, LinearMap.neg_apply, smul_eq_mul]
  ring

end Decomposition

end IsLoopTorus

/-- A weight with a degree: its vectors are not all zero. -/
def IsLoopWeight (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (t : L) (n : ℤ) : Prop :=
  t ∈ h ∧ loopWeight V h t n ≠ ⊥

theorem IsLoopWeight.exists_mem (ht : IsLoopWeight V h t n) : ∃ v ∈ loopWeight V h t n, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot ht.2

theorem isLoopWeight_of_mem (ht : t ∈ h) (hv : v ∈ loopWeight V h t n) (h0 : v ≠ 0) :
    IsLoopWeight V h t n :=
  ⟨ht, fun hb ↦ h0 (by simpa [hb] using hv)⟩

/-- The coroot of a weight. -/
def loopCoroot (t : L) : L := (2 / killingForm K L t t) • t

theorem loopCoroot_mem (ht : t ∈ h) : loopCoroot (K := K) t ∈ h := h.smul_mem _ ht

theorem lie_loopCoroot (ht : t ∈ h) (hv : v ∈ loopWeight V h s m) :
    ⁅loopCoroot (K := K) t, v⁆ = (2 * killingForm K L s t / killingForm K L t t) • v := by
  rw [(mem_loopWeight.1 hv).2 _ (loopCoroot_mem ht), loopCoroot, map_smul, smul_eq_mul,
    mul_div_right_comm]

namespace IsLoopTorus

variable (hV : IsLoopTorus N V h)
include hV

theorem isLoopWeight_iff_of_dvd (hd : (N : ℤ) ∣ m - n) :
    IsLoopWeight V h t m ↔ IsLoopWeight V h t n := by
  rw [IsLoopWeight, IsLoopWeight, hV.loopWeight_eq_of_dvd hd]

variable [FiniteDimensional K L] [IsAlgClosed K] [IsKilling K L]

theorem isLoopWeight_neg (ht : IsLoopWeight V h t n) : IsLoopWeight V h (-t) (-n) := by
  obtain ⟨v, hv, h0⟩ := ht.exists_mem
  obtain ⟨w, hw, hvw⟩ := hV.exists_killingForm_ne_zero ht.1 hv h0
  exact isLoopWeight_of_mem (neg_mem ht.1) hw fun e ↦ hvw (by simp [e])

/-- A torus has finitely many weights. -/
theorem finite_isLoopWeight : {t | ∃ n, IsLoopWeight V h t n}.Finite := by
  have : IsLieAbelian h := ⟨fun x y ↦ Subtype.ext (hV.lie_eq_zero x x.2 y y.2)⟩
  refine Set.Finite.of_finite_image (f := fun t ↦ fun x : h ↦ killingForm K L t x)
    ((finite_genWeightSpace_ne_bot K h L).subset ?_) ?_
  · rintro _ ⟨t, ⟨n, ht⟩, rfl⟩
    obtain ⟨v, hv, hv0⟩ := ht.exists_mem
    refine fun h0 ↦ hv0 ((LieSubmodule.mem_bot (R := K) (L := h) v).1 (h0 ▸ ?_))
    refine weightSpace_le_genWeightSpace L _ ((mem_weightSpace (L := h) _ _).2 fun x ↦ ?_)
    exact (mem_loopWeight.1 hv).2 x x.2
  · rintro s ⟨m, hs⟩ t ⟨n, ht⟩ hst
    exact hV.eq_of_forall_killingForm hs.1 ht.1 fun x hx ↦ congrFun hst ⟨x, hx⟩

variable [CharZero K]

/-- A nonzero weight has nonzero norm. -/
theorem killingForm_self_ne_zero (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) :
    killingForm K L t t ≠ 0 := by
  intro hz
  obtain ⟨e, he, he0⟩ := ht.exists_mem
  obtain ⟨f, hf, hef⟩ := hV.exists_killingForm_ne_zero ht.1 he he0
  refine ht0 (hV.eq_zero_of_forall_killingForm ht.1 fun x hx ↦ ?_)
  suffices hall : ∀ v : L, ⁅t, v⁆ = 0 by
    have : killingForm K L t x = 0 := by
      rw [LieModule.traceForm_apply_apply, show toEnd K L L t = 0 from LinearMap.ext hall,
        LinearMap.zero_comp, map_zero]
    exact this
  intro v
  induction v using hV.induction_loopWeight with
  | h0 => simp
  | hadd u w h1 h2 => simp [lie_add, h1, h2]
  | hp s hs i v hv =>
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [(mem_loopWeight.1 hv).2 t ht.1]
    set U : Submodule K L := ⨆ k : ℤ, loopWeight V h (s + k • t) (i + k * n) with hU
    have hUt : ∀ u ∈ U, ⁅t, u⁆ = killingForm K L s t • u := fun u hu ↦ by
      induction hu using Submodule.iSup_induction' with
      | mem k w hw =>
        rw [(mem_loopWeight.1 hw).2 t ht.1, map_add, map_zsmul, LinearMap.add_apply,
          LinearMap.smul_apply, hz, smul_zero, add_zero]
      | zero => simp
      | add u w _ _ h1 h2 => simp [lie_add, h1, h2]
    have hUe : ∀ u ∈ U, ad K L e u ∈ U := fun u hu ↦ by
      induction hu using Submodule.iSup_induction' with
      | mem k w hw =>
        refine Submodule.mem_iSup_of_mem (k + 1) ?_
        rw [show s + (k + 1) • t = t + (s + k • t) by module,
          show i + (k + 1) * n = n + (i + k * n) by ring]
        exact hV.lie_mem_loopWeight he hw
      | zero => simp
      | add u w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    have hUf : ∀ u ∈ U, ad K L f u ∈ U := fun u hu ↦ by
      induction hu using Submodule.iSup_induction' with
      | mem k w hw =>
        refine Submodule.mem_iSup_of_mem (k - 1) ?_
        rw [show s + (k - 1) • t = -t + (s + k • t) by module,
          show i + (k - 1) * n = -n + (i + k * n) by ring]
        exact hV.lie_mem_loopWeight hf hw
      | zero => simp
      | add u w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    have hprod : (ad K L e).restrict hUe * (ad K L f).restrict hUf -
        (ad K L f).restrict hUf * (ad K L e).restrict hUe =
          (killingForm K L e f * killingForm K L s t) • 1 := by
      refine LinearMap.ext fun u ↦ Subtype.ext ?_
      change ⁅e, ⁅f, (u : L)⁆⁆ - ⁅f, ⁅e, (u : L)⁆⁆ =
        (killingForm K L e f * killingForm K L s t) • (u : L)
      rw [← lie_lie, hV.lie_eq_smul ht.1 he hf, smul_lie, hUt _ u.2, smul_smul]
    have htr := congrArg (LinearMap.trace K U) hprod
    rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, LinearMap.trace_one,
      smul_eq_mul, eq_comm, mul_eq_zero, mul_eq_zero] at htr
    have : Nontrivial U := nontrivial_of_ne ⟨v, Submodule.mem_iSup_of_mem 0 (by simpa using hv)⟩ 0
      fun e ↦ hv0 (congrArg Subtype.val e)
    rw [(htr.resolve_right (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).resolve_left hef, zero_smul]

/-- A nonzero weight vector lies in an `sl₂`-triple with the coroot. -/
theorem exists_isSl2Triple (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) (he : e ∈ loopWeight V h t n)
    (he0 : e ≠ 0) : ∃ f ∈ loopWeight V h (-t) (-n), IsSl2Triple (loopCoroot (K := K) t) e f := by
  have hn := hV.killingForm_self_ne_zero ht ht0
  obtain ⟨f, hf, hef⟩ := hV.exists_killingForm_ne_zero ht.1 he he0
  set c : K := 2 / killingForm K L t t / killingForm K L e f with hc
  have hcf : c • f ∈ loopWeight V h (-t) (-n) := (loopWeight V h (-t) (-n)).smul_mem c hf
  refine ⟨c • f, hcf, ⟨smul_ne_zero (by simp [hn]) ht0, ?_, ?_, ?_⟩⟩
  · rw [lie_smul, hV.lie_eq_smul ht.1 he hf, smul_smul, loopCoroot]
    congr 1
    rw [hc]
    field_simp
  · rw [lie_loopCoroot ht.1 he, mul_div_assoc, div_self hn, mul_one, two_smul, two_nsmul]
  · rw [lie_loopCoroot ht.1 hcf, map_neg, LinearMap.neg_apply, mul_neg, neg_div, mul_div_assoc,
      div_self hn, mul_one, neg_smul, two_smul, two_nsmul]

/-- The pairing of a weight with a coroot is an integer. -/
theorem exists_int_killingForm (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0)
    (hs : IsLoopWeight V h s m) :
    ∃ c : ℤ, 2 * killingForm K L s t = c * killingForm K L t t := by
  obtain ⟨e, he, he0⟩ := ht.exists_mem
  obtain ⟨f, -, hsl⟩ := hV.exists_isSl2Triple ht ht0 he he0
  obtain ⟨v, hv, hv0⟩ := hs.exists_mem
  obtain ⟨c, hc⟩ := hsl.exists_int_of_lie_h (R := K) (M := L) hv0 (lie_loopCoroot ht.1 hv)
  exact ⟨c, by rw [← hc, div_mul_cancel₀ _ (hV.killingForm_self_ne_zero ht ht0)]⟩

/-- An element of the torus that pairs rationally with the weights has a nonnegative rational norm,
and only zero has norm zero. -/
theorem exists_rat_killingForm_self {x : L} (hx : x ∈ h)
    (hq : ∀ s m, IsLoopWeight V h s m → ∃ q : ℚ, killingForm K L s x = q) :
    ∃ q : ℚ, 0 ≤ q ∧ killingForm K L x x = q ∧ (q = 0 → x = 0) := by
  classical
  set T : Module.End K L := ad K L x with hT
  set E : ℚ → Submodule K L := fun q ↦ eigenspace T (q : K) with hE
  have hind : iSupIndep E := (eigenspaces_iSupIndep T).comp Rat.cast_injective
  have htop : ⨆ q, E q = ⊤ := Submodule.eq_top_iff'.2 fun v ↦ by
    induction v using hV.induction_loopWeight with
    | h0 => exact zero_mem _
    | hadd u w h1 h2 => exact add_mem h1 h2
    | hp s hs i v hv =>
      rcases eq_or_ne v 0 with rfl | hv0
      · exact zero_mem _
      obtain ⟨q, hsq⟩ := hq s i (isLoopWeight_of_mem hs hv hv0)
      exact Submodule.mem_iSup_of_mem q (mem_eigenspace_iff.2 (by
        rw [hT, ad_apply, (mem_loopWeight.1 hv).2 x hx, hsq]))
  have hfin : {q | E q ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hmaps : ∀ q, Set.MapsTo (T * T) (E q) (E q) := fun q v hv ↦ by
    simp only [SetLike.mem_coe, hE, mem_eigenspace_iff] at hv ⊢
    simp [Module.End.mul_apply, hv, smul_smul, mul_assoc]
  have htr := LinearMap.trace_eq_sum_trace_restrict'
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop) hfin hmaps
  have hterm : ∀ q : ℚ, LinearMap.trace K (E q) ((T * T).restrict (hmaps q)) =
      ((q ^ 2 * finrank K (E q) : ℚ) : K) := fun q ↦ by
    have : (T * T).restrict (hmaps q) = ((q : K) ^ 2) • 1 := by
      refine LinearMap.ext fun v ↦ Subtype.ext ?_
      change T (T v) = ((q : K) ^ 2) • (v : L)
      rw [mem_eigenspace_iff.1 v.2, map_smul, mem_eigenspace_iff.1 v.2, smul_smul, sq]
    rw [this, map_smul, LinearMap.trace_one, smul_eq_mul]
    push_cast
    ring
  refine ⟨∑ q ∈ hfin.toFinset, q ^ 2 * finrank K (E q), Finset.sum_nonneg fun q _ ↦ by positivity,
    ?_, fun h0 ↦ ?_⟩
  · rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp, Rat.cast_sum]
    exact htr.trans (Finset.sum_congr rfl fun q _ ↦ hterm q)
  · have hq0 : ∀ q : ℚ, q ≠ 0 → E q = ⊥ := fun q hq1 ↦ by
      by_contra hne
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ by positivity).1 h0 q
        (hfin.mem_toFinset.2 hne)
      have : Nontrivial (E q) := (Submodule.nontrivial_iff_ne_bot).2 hne
      have h2 := Module.finrank_pos (R := K) (M := E q)
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact hq1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
      · exact h2.ne' (by exact_mod_cast h3)
    have hT0 : T = 0 := by
      refine LinearMap.ext fun v ↦ ?_
      have hv : v ∈ ⨆ q, E q := by rw [htop]; trivial
      induction hv using Submodule.iSup_induction' with
      | zero => simp
      | add u w _ _ h1 h2 => rw [map_add, h1, h2, LinearMap.zero_apply, LinearMap.zero_apply,
          LinearMap.zero_apply, add_zero]
      | mem q u hu =>
        rcases eq_or_ne q 0 with rfl | hq1
        · rw [mem_eigenspace_iff.1 hu]; simp
        · rw [hq0 q hq1, Submodule.mem_bot] at hu
          simp [hu]
    refine hV.eq_zero_of_forall_killingForm hx fun y _ ↦ ?_
    rw [LieModule.traceForm_apply_apply, show toEnd K L L x = 0 from hT0, LinearMap.zero_comp,
      map_zero]

/-- Nonzero weights have positive norm. -/
theorem exists_killingForm_self (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ killingForm K L t t = q := by
  have hn := hV.killingForm_self_ne_zero ht ht0
  obtain ⟨q, hq0, hq, hq1⟩ := hV.exists_rat_killingForm_self (loopCoroot_mem (K := K) ht.1)
    fun s m hs ↦ by
      obtain ⟨c, hc⟩ := hV.exists_int_killingForm ht ht0 hs
      exact ⟨c, by
        rw [loopCoroot, map_smul, smul_eq_mul, div_mul_eq_mul_div, hc, mul_div_assoc, div_self hn]
        simp⟩
  have hq2 : q ≠ 0 := fun h0 ↦ ht0 ((smul_eq_zero.1 (hq1 h0)).resolve_left (by simp [hn]))
  refine ⟨4 / q, by positivity, ?_⟩
  have hqK : (q : K) ≠ 0 := Rat.cast_ne_zero.2 hq2
  simp only [loopCoroot, map_smul, LinearMap.smul_apply, smul_eq_mul] at hq
  field_simp at hq
  push_cast
  rw [eq_div_iff hqK]
  linear_combination -hq

/-- Weights pair rationally. -/
theorem exists_rat_killingForm (ht : IsLoopWeight V h t n) (hs : IsLoopWeight V h s m) :
    ∃ q : ℚ, killingForm K L s t = q := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc⟩ := hV.exists_int_killingForm ht ht0 hs
  obtain ⟨q, -, hq⟩ := hV.exists_killingForm_self ht ht0
  refine ⟨c * q / 2, ?_⟩
  push_cast
  rw [← hq, ← hc]
  ring

/-- Along a string, the lowering operator does not kill before the end. -/
theorem pow_ad_ne_zero (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0)
    (hsl : IsSl2Triple (loopCoroot (K := K) t) e f) (hv : v ∈ loopWeight V h s m) (hv0 : v ≠ 0)
    {c k : ℕ} (hc : 2 * killingForm K L s t = c * killingForm K L t t) (hk : k ≤ c) :
    (ad K L f ^ k) v ≠ 0 := by
  have hn := hV.killingForm_self_ne_zero ht ht0
  have h1 := hsl.pow_toEnd_f_ne_zero_of_lie_h (R := K) (M := L) hv0 (b := c) (by
    rw [lie_loopCoroot ht.1 hv, hc, mul_div_assoc, div_self hn, mul_one])
  exact fun h0 ↦ h1 (pow_map_zero_of_le hk h0)

/-- Along a string, the weights lowered by multiples of the root are weights. -/
theorem isLoopWeight_sub (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) (hs : IsLoopWeight V h s m)
    {c k : ℕ} (hc : 2 * killingForm K L s t = c * killingForm K L t t) (hk : k ≤ c) :
    IsLoopWeight V h (s - (k : ℤ) • t) (m - k * n) := by
  obtain ⟨e, he, he0⟩ := ht.exists_mem
  obtain ⟨f, hf, hsl⟩ := hV.exists_isSl2Triple ht ht0 he he0
  obtain ⟨v, hv, hv0⟩ := hs.exists_mem
  exact isLoopWeight_of_mem (sub_mem hs.1 (zsmul_mem ht.1 _)) (hV.pow_ad_mem_loopWeight_sub hf hv k)
    (hV.pow_ad_ne_zero ht ht0 hsl hv hv0 hc hk)

/-- Strings are symmetric: the top of a string is reached by the raising operator. -/
theorem loopWeight_le_map (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0)
    (hsl : IsSl2Triple (loopCoroot (K := K) t) e f) (he : e ∈ loopWeight V h t n)
    (hf : f ∈ loopWeight V h (-t) (-n)) {c : ℕ}
    (hc : 2 * killingForm K L s t = c * killingForm K L t t) :
    loopWeight V h s m ≤ (loopWeight V h (s - (c : ℤ) • t) (m - c * n)).map (ad K L e ^ c) := by
  have hn := hV.killingForm_self_ne_zero ht ht0
  set W := loopWeight V h (s - (c : ℤ) • t) (m - c * n) with hW
  have hEmem : ∀ w ∈ W, (ad K L e ^ c) w ∈ loopWeight V h s m := fun w hw ↦ by
    simpa using hV.pow_ad_mem_loopWeight he hw c
  let F : loopWeight V h s m →ₗ[K] W :=
    (ad K L f ^ c).restrict fun v hv ↦ hV.pow_ad_mem_loopWeight_sub hf hv c
  let E : W →ₗ[K] loopWeight V h s m := (ad K L e ^ c).restrict hEmem
  have hF : Function.Injective F := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    by_contra hv0
    exact hV.pow_ad_ne_zero ht ht0 hsl v.2 (fun e ↦ hv0 (Subtype.ext e)) hc le_rfl
      (congrArg Subtype.val hv)
  have hE : Function.Injective E := (injective_iff_map_eq_zero _).2 fun w hw ↦ by
    by_contra hw0
    refine hsl.pow_toEnd_e_ne_zero_of_lie_h (R := K) (M := L) (fun e ↦ hw0 (Subtype.ext e))
      (b := c) ?_ (congrArg Subtype.val hw)
    rw [lie_loopCoroot ht.1 w.2, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      zsmul_eq_mul, Int.cast_natCast, mul_sub, hc]
    congr 1
    field_simp
    ring
  have hfr : finrank K W = finrank K (loopWeight V h s m) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hE)
      (LinearMap.finrank_le_finrank_of_injective hF)
  intro v hv
  obtain ⟨w, hw⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hE ⟨v, hv⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit hV [IsKilling K L] [IsAlgClosed K] in
/-- A vector of weight orthogonal to a root is killed by the raising operator if by the lowering
one. -/
theorem lie_eq_zero_of_lie_eq_zero (ht : t ∈ h) (hsl : IsSl2Triple (loopCoroot (K := K) t) e f)
    (hv : v ∈ loopWeight V h s m) (hst : killingForm K L s t = 0) (h0 : ⁅f, v⁆ = 0) :
    ⁅e, v⁆ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hp : hsl.symm.HasPrimitiveVectorWith v (0 : K) :=
    ⟨hv0, by simp [lie_loopCoroot ht hv, hst], h0⟩
  simpa using hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)

/-- The space of a nonzero weight is a line. -/
theorem exists_eq_smul (ht : t ∈ h) (ht0 : t ≠ 0) (hv : v ∈ loopWeight V h t n) (hv0 : v ≠ 0)
    (hu : u ∈ loopWeight V h t n) : ∃ c : K, u = c • v := by
  have hw := isLoopWeight_of_mem ht hv hv0
  obtain ⟨f, hf, hsl⟩ := hV.exists_isSl2Triple hw ht0 hv hv0
  have hvf : killingForm K L v f ≠ 0 := fun e ↦ hsl.h_ne_zero (by
    rw [← hsl.lie_e_f, hV.lie_eq_smul ht hv hf, e, zero_smul])
  refine ⟨killingForm K L u f / killingForm K L v f, ?_⟩
  have hu' := sub_mem hu ((loopWeight V h t n).smul_mem
    (killingForm K L u f / killingForm K L v f) hv)
  by_contra hne
  refine hV.pow_ad_ne_zero hw ht0 hsl hu' (sub_ne_zero.2 hne) (c := 2) (k := 1)
    (by norm_num) one_le_two ?_
  rw [pow_one, ad_apply, ← lie_skew, hV.lie_eq_smul ht hu' hf, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hvf, sub_self,
    zero_smul, neg_zero]

/-- A multiple of a nonzero weight, at least twice it, is no weight of the multiple degree. -/
theorem loopWeight_smul_eq_bot (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) {i : ℕ} (hi : 2 ≤ i) :
    loopWeight V h ((i : ℤ) • t) (i * n) = ⊥ := by
  obtain ⟨e, he, he0⟩ := ht.exists_mem
  obtain ⟨f, hf, hsl⟩ := hV.exists_isSl2Triple ht ht0 he he0
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨w, hw, rfl⟩ := hV.loopWeight_le_map ht ht0 hsl he hf (c := 2 * i)
    (by rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; ring) hv
  have hu : (ad K L e ^ i) w ∈ h := by
    refine hV.mem_loopWeight_zero.1 ?_
    convert hV.pow_ad_mem_loopWeight he hw i using 2
    · push_cast; rw [mul_smul]; module
    · push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hu2 : ad K L e (ad K L e ((ad K L e ^ (k + 2)) w)) = 0 := by
    rw [ad_apply, ad_apply, ← lie_skew e ((ad K L e ^ (k + 2)) w), (mem_loopWeight.1 he).2 _ hu,
      lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
  rw [Submodule.mem_bot, two_mul, pow_add, Module.End.mul_apply]
  nth_rw 1 [pow_add]
  rw [Module.End.mul_apply, sq, Module.End.mul_apply, hu2, map_zero]

end IsLoopTorus

end LieAlgebra
