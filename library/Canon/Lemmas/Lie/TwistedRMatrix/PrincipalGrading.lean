import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Projection
import Canon.Lemmas.Lie.TwistedRMatrix.ObtuseFamily

/-!
# Principal gradings

A periodic grading is principal when its part of degree zero is a torus and its part of degree one
generates the algebra. These are the gradings by the eigenspaces of Coxeter automorphisms.

## Main definitions

* `LieAlgebra.IsPrincipalGrading`: the principal gradings.

## Main results

* `LieAlgebra.IsPrincipalGrading.le_span_lie_one`: every degree is spanned by the brackets of the
  previous one with the degree one.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L}

namespace IsPeriodicGrading

/-- A vector of a degree lies in a subspace `W` of it when it is orthogonal to the orthogonal of `W`
in the opposite degree. -/
theorem mem_of_orthogonal [FiniteDimensional K L] (hV : IsPeriodicGrading B N V)
    (hB : B.Nondegenerate) (hs : B.IsSymm) {n : ℤ} {W : Submodule K L} (hW : W ≤ V n) {x : L}
    (hx : x ∈ V n) (h : ∀ y ∈ V (-n), (∀ w ∈ W, B w y = 0) → B x y = 0) : x ∈ W := by
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hB hs.isRefl W]
  intro y hy
  change B y x = 0
  have key : ∀ w ∈ V n, B w (gradingProj N V (-n) y) = B w y := fun w hw ↦ by
    rw [← hV.form_gradingProj hB, hV.gradingProj_apply_self hB hw]
  rw [hs.eq, ← key x hx]
  refine h _ (gradingProj_mem N V (-n) y) fun w hw ↦ ?_
  rw [key w (hW hw)]
  exact hy w hw

/-- A degree is spanned by the brackets of the degree `d` with the difference, when no vector of the
opposite degree commutes with the degree `d`. -/
theorem le_span_lie [FiniteDimensional K L] (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (hinv : B.lieInvariant L) (d n : ℤ)
    (hd : ∀ x ∈ V (-n), (∀ e ∈ V d, ⁅e, x⁆ = 0) → x = 0) :
    V n ≤ Submodule.span K {z | ∃ e ∈ V d, ∃ y ∈ V (n - d), ⁅e, y⁆ = z} := by
  have hle : Submodule.span K {z | ∃ e ∈ V d, ∃ y ∈ V (n - d), ⁅e, y⁆ = z} ≤ V n := by
    rw [Submodule.span_le]
    rintro _ ⟨e, he, y, hy, rfl⟩
    simpa using hV.lie_mem he hy
  refine fun x hx ↦ hV.mem_of_orthogonal hB hs hle hx fun y hy h0 ↦ ?_
  suffices y = 0 by rw [this, map_zero]
  refine hd y hy fun e he ↦ hV.eq_zero_of_orthogonal (n := d - n) hB
    (by simpa [sub_eq_add_neg] using hV.lie_mem he hy) fun z hz ↦ ?_
  rw [hinv, hs.eq, h0 _ (Submodule.subset_span ⟨e, he, z, by rwa [neg_sub] at hz, rfl⟩), neg_zero]

end IsPeriodicGrading

/-- A periodic grading whose degree zero is a torus and whose degree one generates. -/
structure IsPrincipalGrading (N : ℕ) (V : ℤ → Submodule K L) (h : LieSubalgebra K L) : Prop
    extends IsLoopTorus N V h where
  mem_of_zero : ∀ x ∈ V 0, x ∈ h
  lieSpan_one : LieSubalgebra.lieSpan K L (V 1 : Set L) = ⊤

/-- A vector that commutes with generators is zero. -/
theorem eq_zero_of_lieSpan_eq_top [FiniteDimensional K L] [IsKilling K L] {s : Set L}
    (hs : LieSubalgebra.lieSpan K L s = ⊤) {x : L} (hx : ∀ e ∈ s, ⁅e, x⁆ = 0) : x = 0 := by
  have hall : ∀ y : L, ⁅y, x⁆ = 0 := fun y ↦ by
    have hy : y ∈ LieSubalgebra.lieSpan K L s := by rw [hs]; trivial
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem e he => exact hx e he
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
    | smul c u _ hu => rw [smul_lie, hu, smul_zero]
    | lie u v _ _ hu hv => rw [lie_lie, hu, hv, lie_zero, lie_zero, sub_zero]
  refine (IsKilling.killingForm_nondegenerate K L).1 x fun y ↦ ?_
  rw [LieModule.traceForm_apply_apply, show toEnd K L L x = 0 from LinearMap.ext fun z ↦ by
    rw [toEnd_apply_apply, ← lie_skew, hall, neg_zero, LinearMap.zero_apply], LinearMap.zero_comp,
    map_zero]

/-- A nonzero subspace stable under generators is everything. -/
theorem eq_top_of_lieSpan_eq_top [IsSimple K L] {s : Set L} (hs : LieSubalgebra.lieSpan K L s = ⊤)
    {U : Submodule K L} {x : L} (hx : x ∈ U) (hx0 : x ≠ 0) (hU : ∀ e ∈ s, ∀ y ∈ U, ⁅e, y⁆ ∈ U) :
    U = ⊤ := by
  have hall : ∀ z : L, ∀ y ∈ U, ⁅z, y⁆ ∈ U := fun z ↦ by
    have hz : z ∈ LieSubalgebra.lieSpan K L s := by rw [hs]; trivial
    induction hz using LieSubalgebra.lieSpan_induction with
    | mem e he => exact hU e he
    | zero => simp
    | add u v _ _ hu hv => exact fun y hy ↦ by rw [add_lie]; exact add_mem (hu y hy) (hv y hy)
    | smul c u _ hu => exact fun y hy ↦ by rw [smul_lie]; exact U.smul_mem c (hu y hy)
    | lie u v _ _ hu hv =>
      exact fun y hy ↦ by rw [lie_lie]; exact sub_mem (hu _ (hv y hy)) (hv _ (hu y hy))
  let I : LieIdeal K L := { U with lie_mem := fun {z y} hy ↦ hall z y hy }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun e ↦ hx0 (by
    have : x ∈ I := hx
    simpa [e] using this)
  exact eq_top_iff.2 fun y _ ↦ (show y ∈ I from hI ▸ LieSubmodule.mem_top y)

/-- An enumeration of the weights of degree one. -/
structure IsPrincipalLabelling {ι : Type*} (V : ℤ → Submodule K L) (h : LieSubalgebra K L)
    (γ : ι → L) : Prop where
  injective : Function.Injective γ
  isLoopWeight : ∀ i, IsLoopWeight V h (γ i) 1
  exists_eq : ∀ t, IsLoopWeight V h t 1 → ∃ i, γ i = t

namespace IsPrincipalGrading

variable {h : LieSubalgebra K L} {s t u v e f x : L} {m n : ℤ} [FiniteDimensional K L]

section Killing

variable [IsKilling K L] (hV : IsPrincipalGrading N V h)
include hV

/-- Every degree is spanned by the brackets of the previous one with the degree one. -/
theorem le_span_lie_one (n : ℤ) :
    V n ≤ Submodule.span K {z | ∃ e ∈ V 1, ∃ y ∈ V (n - 1), ⁅e, y⁆ = z} :=
  hV.grading.le_span_lie (IsKilling.killingForm_nondegenerate K L)
    ⟨LieModule.traceForm_comm K L L⟩ (LieModule.traceForm_lieInvariant K L L) 1 n
    fun _ _ hx ↦ eq_zero_of_lieSpan_eq_top hV.lieSpan_one hx

/-- There is no weight of degree zero but zero. -/
theorem eq_zero_of_mem_loopWeight_zero [IsAlgClosed K] (ht : t ∈ h) (ht0 : t ≠ 0)
    (hv : v ∈ loopWeight V h t 0) : v = 0 := by
  by_contra hv0
  exact ht0 (hV.eq_of_mem_loopWeight ht (zero_mem _) hv
    (hV.mem_loopWeight_zero.2 (hV.mem_of_zero v hv.1)) hv0)

/-- Weight vectors of degree one commute with those of degree minus one of another weight. -/
theorem lie_eq_zero_of_ne [IsAlgClosed K] (hs : s ∈ h) (ht : t ∈ h) (hst : s ≠ t)
    (hf : f ∈ loopWeight V h (-s) (-1)) (he : e ∈ loopWeight V h t 1) : ⁅f, e⁆ = 0 :=
  hV.eq_zero_of_mem_loopWeight_zero (add_mem (neg_mem hs) ht)
    (fun h0 ↦ hst (by rw [neg_add_eq_zero] at h0; exact h0))
    (by simpa using hV.lie_mem_loopWeight hf he)

variable [CharZero K] [IsAlgClosed K]

/-- Weight vectors of degree one of different orthogonal weights commute. -/
theorem lie_eq_zero_of_orthogonal (hs : s ∈ h) (ht : t ∈ h) (hst : s ≠ t)
    (h0 : killingForm K L s t = 0) (he : e ∈ loopWeight V h s 1) (hv : v ∈ loopWeight V h t 1) :
    ⁅e, v⁆ = 0 := by
  have key : ∀ {s t e v : L}, s ∈ h → t ∈ h → s ≠ t → s ≠ 0 → killingForm K L t s = 0 →
      e ∈ loopWeight V h s 1 → v ∈ loopWeight V h t 1 → ⁅e, v⁆ = 0 := by
    intro s t e v hs ht hst hs0 h0 he hv
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    obtain ⟨f, hf, hsl⟩ := hV.exists_isSl2Triple (isLoopWeight_of_mem hs he he0) hs0 he he0
    exact IsLoopTorus.lie_eq_zero_of_lie_eq_zero hs hsl hv h0 (hV.lie_eq_zero_of_ne hs ht hst hf hv)
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [← lie_skew, key ht hs hst.symm hst.symm h0 hv he, neg_zero]
  · exact key hs ht hst hs0 (by rwa [LieModule.traceForm_comm]) he hv

/-- Different weights of degree one have a nonpositive pairing. -/
theorem exists_rat_nonpos (hs : IsLoopWeight V h s 1) (ht : IsLoopWeight V h t 1) (hst : s ≠ t) :
    ∃ q : ℚ, q ≤ 0 ∧ killingForm K L s t = q := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨c, hc⟩ := hV.exists_int_killingForm ht ht0 hs
  obtain ⟨q, hq0, hq⟩ := hV.exists_killingForm_self ht ht0
  refine ⟨c * q / 2, ?_, by push_cast; rw [← hq, ← hc]; ring⟩
  have hc0 : c ≤ 0 := by
    by_contra! hpos
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = k := ⟨c.toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    obtain ⟨e, he, he0⟩ := ht.exists_mem
    obtain ⟨f, hf, hsl⟩ := hV.exists_isSl2Triple ht ht0 he he0
    obtain ⟨v, hv, hv0⟩ := hs.exists_mem
    refine hV.pow_ad_ne_zero ht ht0 hsl hv hv0 (c := k) (k := 1) (by exact_mod_cast hc)
      (by omega) ?_
    rw [pow_one, ad_apply, hV.lie_eq_zero_of_ne ht.1 hs.1 hst.symm hf hv]
  have : (c : ℚ) ≤ 0 := by exact_mod_cast hc0
  nlinarith

end Killing

section Simple

variable [IsSimple K L] [CharZero K] [IsAlgClosed K] (hV : IsPrincipalGrading N V h)
include hV

/-- The weights of degree one do not split into orthogonal parts. -/
theorem mem_of_orthogonal {S : Set L} (hne : S.Nonempty) (hS : ∀ s ∈ S, IsLoopWeight V h s 1)
    (horth : ∀ s ∈ S, ∀ t, IsLoopWeight V h t 1 → t ∉ S → killingForm K L s t = 0)
    (ht : IsLoopWeight V h t 1) : t ∈ S := by
  by_contra htS
  set G : Set L := {v | ∃ s ∈ S, v ∈ loopWeight V h s 1}
  set A := LieSubalgebra.lieSpan K L G
  have hzero : ∀ t, IsLoopWeight V h t 1 → t ∉ S → ∀ w ∈ loopWeight V h t 1, ∀ y ∈ A,
      ⁅w, y⁆ = 0 := by
    intro t ht htS w hw y hy
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      obtain ⟨s, hs, hu⟩ := hu
      exact hV.lie_eq_zero_of_orthogonal ht.1 (hS s hs).1 (fun e ↦ htS (e ▸ hs))
        (by rw [LieModule.traceForm_comm]; exact horth s hs t ht htS) hw hu
    | zero => simp
    | add u v _ _ h1 h2 => simp [lie_add, h1, h2]
    | smul c u _ h1 => simp [lie_smul, h1]
    | lie u v _ _ h1 h2 => simp [leibniz_lie w u v, h1, h2]
  obtain ⟨s, hs⟩ := hne
  obtain ⟨x, hx, hx0⟩ := (hS s hs).exists_mem
  have hA : A.toSubmodule = ⊤ := eq_top_of_lieSpan_eq_top hV.lieSpan_one
    (LieSubalgebra.subset_lieSpan ⟨s, hs, hx⟩) hx0 fun e he y hy ↦
      hV.induction_degree (p := fun e ↦ ⁅e, y⁆ ∈ A) (by simp)
      (fun u v hu hv ↦ by rw [add_lie]; exact add_mem hu hv) (fun t ht w hw ↦ by
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        by_cases htS : t ∈ S
        · exact A.lie_mem (LieSubalgebra.subset_lieSpan ⟨t, htS, hw⟩) hy
        · rw [hzero t (isLoopWeight_of_mem ht hw hw0) htS w hw y hy]; exact zero_mem _) he
  obtain ⟨w, hw, hw0⟩ := ht.exists_mem
  refine hw0 (eq_zero_of_lieSpan_eq_top hV.lieSpan_one fun e _ ↦ ?_)
  rw [← lie_skew, hzero t ht htS w hw e (hA.ge Submodule.mem_top), neg_zero]

/-- Zero is no weight of degree one. -/
theorem ne_zero_of_isLoopWeight_one (ht : IsLoopWeight V h t 1) : t ≠ 0 := by
  rintro rfl
  have hall : ∀ s, IsLoopWeight V h s 1 → s = 0 := fun s hs ↦
    hV.mem_of_orthogonal (S := {0}) ⟨0, rfl⟩ (by rintro _ rfl; exact ht)
      (by rintro _ rfl s _ _; simp) hs
  -- the torus commutes with the generators
  have hh : ∀ k ∈ h, k = 0 := fun k hk ↦ eq_zero_of_lieSpan_eq_top hV.lieSpan_one fun e he ↦
    hV.induction_degree (p := fun e ↦ ⁅e, k⁆ = 0) (by simp)
      (fun u v hu hv ↦ by rw [add_lie, hu, hv, add_zero]) (fun s hs w hw ↦ by
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        rw [← lie_skew, (mem_loopWeight.1 hw).2 k hk, hall s (isLoopWeight_of_mem hs hw hw0)]
        simp) he
  obtain ⟨x, hx, hx0⟩ := ht.exists_mem
  refine hx0 ((Submodule.mem_bot K).1 ((Submodule.span_le.2 ?_ : _ ≤ (⊥ : Submodule K L))
    (hV.le_span_lie_one 1 hx.1)))
  rintro _ ⟨e, -, y, hy, rfl⟩
  rw [hh y (hV.mem_of_zero y (by simpa using hy))]
  simp

/-- The weights of degree one are an obtuse family. -/
theorem isObtuseFamily {ι : Type*} {γ : ι → L} (hγ : IsPrincipalLabelling V h γ) :
    IsObtuseFamily N V h γ where
  torus := hV.toIsLoopTorus
  mem i := (hγ.isLoopWeight i).1
  exists_rat i _ _ hs := hV.exists_rat_killingForm (hγ.isLoopWeight i) hs
  exists_rat_self i := hV.exists_rat_killingForm (hγ.isLoopWeight i) (hγ.isLoopWeight i)
  exists_rat_nonpos i j hij := hV.exists_rat_nonpos (hγ.isLoopWeight i) (hγ.isLoopWeight j)
    fun e ↦ hij (hγ.injective e)
  eq_univ S hS horth := Set.eq_univ_of_forall fun i ↦ by
    obtain ⟨j, hj, hji⟩ : γ i ∈ γ '' S := hV.mem_of_orthogonal (hS.image γ)
      (by rintro _ ⟨i, -, rfl⟩; exact hγ.isLoopWeight i) (by
        rintro _ ⟨i, hi, rfl⟩ t ht hti
        obtain ⟨j, rfl⟩ := hγ.exists_eq t ht
        exact horth i hi j fun hj ↦ hti ⟨j, hj, rfl⟩) (hγ.isLoopWeight i)
    rwa [← hγ.injective hji]

end Simple

end IsPrincipalGrading

end LieAlgebra
