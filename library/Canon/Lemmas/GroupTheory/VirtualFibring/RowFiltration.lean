/-
The filtration of a division closure by the first row of coset matrices.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Transfer
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# The filtration by first rows

Let `R` be a transversal of a normal subgroup `N` of finite index of `H` and `ψ` a character of
`N`.  The elements of the division closure of `H` all of whose coefficients on the representatives
have valuation at least `r` form a filtration `VirtualFibring.Transversal.rowFiltration`.  On
combinations of group elements it is the filtration of supports by the height
`g ↦ ψ (g * t⁻¹)`, with `t` the representative of `g`; an approximable element, moved by a
representative, is a limit of such combinations.
-/

open Set MonoidAlgebra

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D] {ι : Γ →* D}

section Combination

variable (J : MonoidAlgebra ℚ Γ →+* D) (hJ : ∀ g, J (of ℚ Γ g) = ι g)

include J in
/-- A division ring receiving the rational group algebra has characteristic zero. -/
theorem charZero_of_monoidAlgebra : CharZero D :=
  charZero_of_injective_ringHom (J.comp singleOneRingHom).injective

include hJ in
/-- A single term. -/
theorem map_single_eq (g : Γ) (q : ℚ) : J (single g q) = ι g * (q : D) := by
  have := charZero_of_monoidAlgebra J
  have h : J (single (1 : Γ) q) = (q : D) := map_ratCast (J.comp singleOneRingHom) q
  rw [← hJ, ← h, ← map_mul, of_apply, single_mul_single, mul_one, one_mul]

/-- Rational numbers lie in the division closure of every subgroup. -/
theorem ratCast_mem_divClosure (H : Subgroup Γ) (q : ℚ) : (q : D) ∈ divClosure ι H :=
  SubfieldClass.ratCast_mem _ q

include hJ in
/-- Combinations of elements of a subgroup lie in its span over the trivial subgroup. -/
theorem map_mem_cosetSpan_bot {P : Subgroup Γ} {a : MonoidAlgebra ℚ Γ}
    (ha : ∀ g ∈ a.coeff.support, g ∈ P) : J a ∈ cosetSpan ι (⊥ : Subgroup Γ) P := by
  rw [← sum_coeff_single a, map_finsuppSum, Finsupp.sum]
  refine AddSubgroup.sum_mem _ fun g hg => ?_
  rw [map_single_eq J hJ]
  exact mem_cosetSpan_of (ha g hg) (ratCast_mem_divClosure _ _)

include hJ in
/-- Every element of the span over the trivial subgroup is a combination. -/
theorem exists_map_eq_of_mem_cosetSpan_bot {P : Subgroup Γ} {x : D}
    (hx : x ∈ cosetSpan ι (⊥ : Subgroup Γ) P) :
    ∃ a : MonoidAlgebra ℚ Γ, (∀ g ∈ a.coeff.support, g ∈ P) ∧ J a = x := by
  classical
  have := charZero_of_monoidAlgebra J
  have hbot : ∀ c ∈ divClosure ι (⊥ : Subgroup Γ), ∃ q : ℚ, (q : D) = c := fun c hc => by
    refine RingHom.mem_fieldRange.1 ((Subfield.closure_le.2 ?_) hc : c ∈ (Rat.castHom D).fieldRange)
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.coe_bot, mem_singleton_iff] at hg
    exact ⟨1, by simp [hg]⟩
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, hh, c, hc, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hbot c hc
    refine ⟨single h q, fun g hg => ?_, map_single_eq J hJ h q⟩
    rw [coeff_single] at hg
    rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]
  | zero => exact ⟨0, by simp, map_zero J⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    refine ⟨a + b, fun g hg => ?_, map_add J a b⟩
    rw [coeff_add] at hg
    exact (Finset.mem_union.1 (Finsupp.support_add hg)).elim (ha g) (hb g)
  | neg u _ hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨-a, fun g hg => ha g (by simpa using hg), map_neg J a⟩

end Combination

namespace Transversal

variable {N H : Subgroup Γ} (R : Transversal N H) (hι : CosetIndependent ι) (ψ : RealChars N)

/-- The elements whose coefficients on the representatives have valuation at least `r`. -/
def rowFiltration (r : ℝ) : AddSubgroup D where
  carrier := {x | x ∈ divClosure ι H ∧
    ∀ u ∈ R.reps, (r : WithTop ℝ) ≤ val ι ψ (R.entry ι x 1 u)}
  zero_mem' := ⟨zero_mem _, fun u hu => by
    rw [R.entry_eq_of_sum hι (zero_mem _) R.one_mem_reps (a := 0) (fun _ _ => zero_mem _) (by simp)
      hu]
    simp [val_zero hι]⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun u hu => by
    rw [R.entry_add hι hx.1 hy.1 R.one_mem_reps hu]
    exact (le_min (hx.2 u hu) (hy.2 u hu)).trans
      (min_val_le_val_add hι (R.entry_mem x 1 u) (R.entry_mem y 1 u))⟩
  neg_mem' := fun {x} hx => ⟨neg_mem hx.1, fun u hu => by
    rw [R.entry_neg hι hx.1 R.one_mem_reps hu, val_neg hι]
    exact hx.2 u hu⟩

variable {ψ}

theorem mem_rowFiltration {r : ℝ} {x : D} :
    x ∈ R.rowFiltration hι ψ r ↔ x ∈ divClosure ι H ∧
      ∀ u ∈ R.reps, (r : WithTop ℝ) ≤ val ι ψ (R.entry ι x 1 u) :=
  Iff.rfl

theorem rowFiltration_mono {r r' : ℝ} (h : r' ≤ r) :
    R.rowFiltration hι ψ r ≤ R.rowFiltration hι ψ r' := fun _ hx =>
  ⟨hx.1, fun u hu => (WithTop.coe_le_coe.2 h).trans (hx.2 u hu)⟩

/-- Only zero lies in every term. -/
theorem eq_zero_of_forall_mem_rowFiltration {x : D} (hx : ∀ r, x ∈ R.rowFiltration hι ψ r) :
    x = 0 := by
  have hx' := (hx 0).1
  have h0 : ∀ u ∈ R.reps, R.entry ι x 1 u = 0 := fun u hu => by
    by_contra hne
    obtain ⟨r, y, hy⟩ := exists_isLead (ψ := ψ) hι (R.entry_mem x 1 u) hne
    have := (hx (r + 1)).2 u hu
    rw [hy.val_eq hι, WithTop.coe_le_coe] at this
    linarith
  have h := R.sum_entry hx' R.one_mem_reps
  rw [map_one, one_mul] at h
  rw [← h]
  exact Finset.sum_eq_zero fun u hu => by rw [h0 u hu, zero_mul]

/-- Translating by an element of `N` shifts the filtration by the character. -/
theorem map_mul_mem_rowFiltration {r : ℝ} {x : D} (hx : x ∈ R.rowFiltration hι ψ r) {k : Γ}
    (hk : k ∈ N) : ι k * x ∈ R.rowFiltration hι ψ (r + charEval ψ k) := by
  have hkx := mul_mem (map_mem_divClosure (ι := ι) (R.le hk)) hx.1
  refine ⟨hkx, fun u hu => ?_⟩
  rw [R.entry_eq_of_sum hι hkx R.one_mem_reps (a := fun u => ι k * R.entry ι x 1 u)
    (fun u _ => mul_mem (map_mem_divClosure hk) (R.entry_mem x 1 u)) ?_ hu,
    val_mul hι (map_mem_divClosure hk) (R.entry_mem x 1 u), val_map hι hk,
    ← charEval_of_mem ψ hk, add_comm r, WithTop.coe_add]
  · exact add_le_add le_rfl (hx.2 u hu)
  · simp only [mul_assoc, ← Finset.mul_sum, R.sum_entry hx.1 R.one_mem_reps, map_one, one_mul]

/-- Multiplication on the right by a fixed element shifts the filtration by at most a constant. -/
theorem mul_mem_rowFiltration {r c : ℝ} {x y : D} (hx : x ∈ R.rowFiltration hι ψ r)
    (hy : y ∈ divClosure ι H) (hc : (c : WithTop ℝ) ≤ R.cosetVal ι ψ y) :
    x * y ∈ R.rowFiltration hι ψ (r + c) := by
  refine ⟨mul_mem hx.1 hy, fun v hv => ?_⟩
  rw [R.entry_mul hι hx.1 hy R.one_mem_reps hv]
  refine le_val_sum hι _ _ (fun u _ => mul_mem (R.entry_mem x 1 u) (R.entry_mem y u v))
    fun u hu => ?_
  rw [val_mul hι (R.entry_mem x 1 u) (R.entry_mem y u v), WithTop.coe_add]
  exact add_le_add (hx.2 u hu) (hc.trans (R.cosetVal_le hu hv))

/-- The filtration contains the identity somewhere. -/
theorem exists_one_mem_rowFiltration : ∃ r, (1 : D) ∈ R.rowFiltration hι ψ r := by
  obtain ⟨r, hr⟩ := R.exists_coe_le_cosetVal (ι := ι) (ψ := ψ) (1 : D)
  exact ⟨r, one_mem _, fun u hu => hr.trans (R.cosetVal_le R.one_mem_reps hu)⟩

section Support

variable (J : MonoidAlgebra ℚ Γ →+* D) (hJ : ∀ g, J (of ℚ Γ g) = ι g)
include hJ

/-- **The filtration on combinations of group elements** is that of supports. -/
theorem map_mem_rowFiltration_iff {r : ℝ} {a : MonoidAlgebra ℚ Γ}
    (ha : ∀ g ∈ a.coeff.support, g ∈ H) :
    J a ∈ R.rowFiltration hι ψ r ↔
      ∀ g ∈ a.coeff.support, ∀ u ∈ R.reps, g * u⁻¹ ∈ N → r ≤ charEval ψ (g * u⁻¹) := by
  classical
  have := charZero_of_monoidAlgebra J
  have hmem : J a ∈ divClosure ι H :=
    cosetSpan_le_divClosure bot_le (map_mem_cosetSpan_bot J hJ ha)
  let S : Γ → Finset Γ := fun u => a.coeff.support.filter fun g => g * u⁻¹ ∈ N
  let K : Γ → Finset Γ := fun u => (S u).image (· * u⁻¹)
  let c : Γ → Γ → D := fun u k => (a.coeff (k * u) : D)
  have hK : ∀ u, ∀ k ∈ K u, k ∈ N ∧ c u k ≠ 0 ∧ c u k ∈ divClosure ι (⊥ : Subgroup Γ) := by
    intro u k hk
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hg', hgN⟩ := Finset.mem_filter.1 hg
    refine ⟨hgN, ?_, ratCast_mem_divClosure _ _⟩
    simpa [c] using hg'
  have hentry : ∀ u ∈ R.reps, R.entry ι (J a) 1 u = ∑ k ∈ K u, ι k * c u k := fun u hu => by
    refine R.entry_eq_of_sum hι hmem R.one_mem_reps (a := fun u => ∑ k ∈ K u, ι k * c u k)
      (fun v _ => sum_mem fun k hk => mul_mem (map_mem_divClosure (hK v k hk).1)
        (ratCast_mem_divClosure _ _)) ?_ hu
    have hdisj : (R.reps : Set Γ).PairwiseDisjoint S := fun v hv w hw hne => by
      refine Finset.disjoint_left.2 fun g hgv hgw => hne (R.eq_of_mem v hv w hw ?_)
      simpa [mul_assoc] using
        N.mul_mem (N.inv_mem (Finset.mem_filter.1 hgv).2) (Finset.mem_filter.1 hgw).2
    have hun : R.reps.biUnion S = a.coeff.support := by
      ext g
      simp only [Finset.mem_biUnion, S, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h =>
        let ⟨t, ht, htN⟩ := R.exists_rep g (ha g h); ⟨t, ht, h, htN⟩⟩
    calc ∑ v ∈ R.reps, (∑ k ∈ K v, ι k * c v k) * ι v
        = ∑ v ∈ R.reps, ∑ g ∈ S v, ι g * (a.coeff g : D) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul, Finset.sum_image fun _ _ _ _ h => mul_right_cancel h]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [c, inv_mul_cancel_right]
          rw [mul_assoc, (Rat.cast_commute (a.coeff g) (ι v)).eq, ← mul_assoc, ← map_mul,
            inv_mul_cancel_right]
      _ = ι 1 * J a := by
          rw [← Finset.sum_biUnion hdisj, hun, map_one, one_mul]
          conv_rhs => rw [← sum_coeff_single a, map_finsuppSum, Finsupp.sum]
          exact Finset.sum_congr rfl fun g _ => (map_single_eq J hJ g _).symm
  constructor
  · intro h g hg u hu hgu
    have hmemK : g * u⁻¹ ∈ K u := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg, hgu⟩)
    obtain ⟨k, hk, hmin⟩ := (K u).exists_min_image (charEval ψ) ⟨_, hmemK⟩
    have hlead := isLead_sum (ψ := ψ) hι (bot_le (a := charKer ψ)) (hK u)
      (fun x _ y _ hxy => by rwa [Subgroup.mem_bot, inv_mul_eq_one] at hxy)
      (v := (K u).filter fun i => charEval ψ i = charEval ψ k) (Finset.filter_subset _ _)
      (k := k) (Finset.mem_filter.2 ⟨hk, rfl⟩) (fun i hi => (Finset.mem_filter.1 hi).2)
      fun i hi hni => lt_of_le_of_ne (hmin i hi) fun e => hni (Finset.mem_filter.2 ⟨hi, e.symm⟩)
    have := h.2 u hu
    rw [hentry u hu, hlead.val_eq hι, WithTop.coe_le_coe] at this
    exact this.trans (hmin _ hmemK)
  · refine fun h => ⟨hmem, fun u hu => ?_⟩
    rw [hentry u hu]
    refine le_val_sum hι _ _
      (fun k hk => mul_mem (map_mem_divClosure (hK u k hk).1) (ratCast_mem_divClosure _ _))
      fun k hk => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hg', hgN⟩ := Finset.mem_filter.1 hg
    rw [val_mul hι (map_mem_divClosure hgN) (ratCast_mem_divClosure _ _), val_map hι hgN,
      val_of_mem_bot hι (hK u _ hk).2.2 (hK u _ hk).2.1, add_zero, WithTop.coe_le_coe,
      ← charEval_of_mem ψ hgN]
    exact h g hg' u hu hgN

/-- An approximable element, moved by a representative, is a limit of combinations. -/
theorem exists_sub_map_mem_rowFiltration {x : D} (hx : R.IsApproximable ι ψ x) {t : Γ}
    (ht : t ∈ R.reps) (r : ℝ) :
    ∃ a : MonoidAlgebra ℚ Γ, (∀ g ∈ a.coeff.support, g ∈ H) ∧
      ι t * x - J a ∈ R.rowFiltration hι ψ r := by
  classical
  have hb : ∀ u ∈ R.reps, ∃ b : MonoidAlgebra ℚ Γ, (∀ g ∈ b.coeff.support, g ∈ N) ∧
      (r : WithTop ℝ) ≤ val ι ψ (R.entry ι x t u - J b) := fun u hu => by
    obtain ⟨z, hz, hle⟩ := hx.2 t ht u hu r
    obtain ⟨b, hbN, rfl⟩ := exists_map_eq_of_mem_cosetSpan_bot J hJ hz
    exact ⟨b, hbN, hle⟩
  choose! b hbN hble using hb
  let a := ∑ u ∈ R.reps, b u * of ℚ Γ u
  have haH : ∀ g ∈ a.coeff.support, g ∈ H := fun g hg => by
    simp only [a, coeff_sum] at hg
    obtain ⟨u, hu, hgu⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset _ _ hgu)
    rw [of_apply, coeff_single] at hz
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
    exact H.mul_mem (R.le (hbN u hu y hy)) (R.subset u hu)
  have he : ∀ u, u ∈ R.reps → R.entry ι x t u - J (b u) ∈ divClosure ι N := fun u hu =>
    sub_mem (R.entry_mem x t u)
      (cosetSpan_le_divClosure bot_le (map_mem_cosetSpan_bot J hJ (hbN u hu)))
  have hy : ι t * x - J a = ∑ u ∈ R.reps, (R.entry ι x t u - J (b u)) * ι u := by
    simp only [a, map_sum, map_mul, hJ, sub_mul, Finset.sum_sub_distrib, R.sum_entry hx.1 ht]
  have hmem : ι t * x - J a ∈ divClosure ι H :=
    sub_mem (mul_mem (map_mem_divClosure (R.subset t ht)) hx.1)
      (cosetSpan_le_divClosure bot_le (map_mem_cosetSpan_bot J hJ haH))
  refine ⟨a, haH, hmem, fun u hu => ?_⟩
  rw [R.entry_eq_of_sum hι hmem R.one_mem_reps he (by rw [← hy, map_one, one_mul]) hu]
  exact hble u hu

end Support

end Transversal

end VirtualFibring
