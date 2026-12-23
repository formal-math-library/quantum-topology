/-
One free class over the integers from one class over every prime field.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Int.Basic

/-!
# A differential over the integers with one class modulo every prime

Let `d` square to zero on the combinations of finitely many generators over the integers, and let
its reduction modulo every prime `q` have homology of dimension one.  Then the rank of `d` is the
same modulo every prime as over the integers, so its image is saturated and the homology over the
integers is free of rank one.  If moreover `d` exchanges two parts of the generators, some generator
of the homology lies in one of them.

## Main results

* `FloerTheory.exists_generator_of_prime_fields`: the homology is free on one class of one part.
-/

open Module

noncomputable section

namespace FloerTheory

variable {G : Type*} [Finite G]

/-- The reduction modulo `q` of a combination with integer coefficients. -/
abbrev reduceModulo (q : ℕ) : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ZMod q) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ (ZMod q))

omit [Finite G] in
/-- Reduction modulo `q` is onto. -/
theorem reduceModulo_surjective (q : ℕ) : Function.Surjective (reduceModulo (G := G) q) :=
  Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective

omit [Finite G] in
/-- Reduction modulo `q` kills only the multiples of `q`. -/
theorem exists_smul_of_reduceModulo_eq_zero {q : ℕ} {v : G →₀ ℤ} (h : reduceModulo q v = 0) :
    ∃ w, v = (q : ℤ) • w := by
  refine ⟨v.mapRange (· / (q : ℤ)) (Int.zero_ediv _), Finsupp.ext fun x => ?_⟩
  have hx : ((v x : ℤ) : ZMod q) = 0 := by simpa using DFunLike.congr_fun h x
  simpa using (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx)).symm

variable {d : Module.End ℤ (G →₀ ℤ)} {dq : ∀ q : ℕ, Module.End (ZMod q) (G →₀ ZMod q)}

omit [Finite G] in
/-- The image of the reduction is spanned by the reductions of a basis of the image. -/
theorem range_eq_span_reduceModulo (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v))
    (q : ℕ) {ι : Type*} [Fintype ι] (b : Basis ι ℤ (LinearMap.range d)) :
    LinearMap.range (dq q) =
      Submodule.span (ZMod q) (Set.range fun i => reduceModulo q (b i : G →₀ ℤ)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := reduceModulo_surjective q v
    have h := congrArg Subtype.val (b.sum_repr ⟨d u, u, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [hdq, ← h, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, ← Int.cast_smul_eq_zsmul (ZMod q)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (b i).2
    exact ⟨reduceModulo q u, by rw [hdq, hu]⟩

/-- **The rank is that modulo every prime**: twice it and one is the number of generators. -/
theorem two_mul_finrank_range (hd : ∀ v, d (d v) = 0)
    (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v)) {q : ℕ} [Fact q.Prime]
    (hq : finrank (ZMod q) (LinearMap.ker (dq q)) = finrank (ZMod q) (LinearMap.range (dq q)) + 1) :
    finrank (ZMod q) (LinearMap.range (dq q)) = finrank ℤ (LinearMap.range d) ∧
      2 * finrank ℤ (LinearMap.range d) + 1 = Nat.card G := by
  have := Fintype.ofFinite G
  have hn : finrank (ZMod q) (LinearMap.range (dq q)) + finrank (ZMod q) (LinearMap.ker (dq q)) =
      Nat.card G := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_finsupp_self,
      Nat.card_eq_fintype_card]
  have hz : finrank ℤ (LinearMap.range d) + finrank ℤ (LinearMap.ker d) = Nat.card G := by
    rw [← LinearEquiv.finrank_eq d.quotKerEquivRange, Submodule.finrank_quotient_add_finrank,
      Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hle : finrank ℤ (LinearMap.range d) ≤ finrank ℤ (LinearMap.ker d) :=
    Submodule.finrank_mono (LinearMap.range_le_ker_iff.2 (LinearMap.ext hd))
  have hge : finrank (ZMod q) (LinearMap.range (dq q)) ≤ finrank ℤ (LinearMap.range d) := by
    obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ G |>.map
      (Finsupp.linearEquivFunOnFinite ℤ ℤ G).symm) (LinearMap.range d)
    rw [finrank_eq_card_basis b, range_eq_span_reduceModulo hdq q b]
    exact finrank_range_le_card (R := ZMod q) fun i => reduceModulo q (b i : G →₀ ℤ)
  omega

/-- **The image is saturated at a prime.** -/
theorem mem_range_of_prime_smul (hd : ∀ v, d (d v) = 0)
    (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v)) {q : ℕ} [Fact q.Prime]
    (hq : finrank (ZMod q) (LinearMap.ker (dq q)) = finrank (ZMod q) (LinearMap.range (dq q)) + 1)
    {w : G →₀ ℤ} (hw : (q : ℤ) • w ∈ LinearMap.range d) : w ∈ LinearMap.range d := by
  classical
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ G |>.map
    (Finsupp.linearEquivFunOnFinite ℤ ℤ G).symm) (LinearMap.range d)
  have hli : LinearIndependent (ZMod q) fun i => reduceModulo q (b i : G →₀ ℤ) := by
    refine linearIndependent_iff_card_le_finrank_span.2 ?_
    rw [← finrank_eq_card_basis b, ← (two_mul_finrank_range hd hdq hq).1,
      range_eq_span_reduceModulo hdq q b, Set.finrank]
  let a := b.repr ⟨(q : ℤ) • w, hw⟩
  have hsum : ∑ i, a i • (b i : G →₀ ℤ) = (q : ℤ) • w :=
    by
      have h := congrArg Subtype.val (b.sum_repr ⟨(q : ℤ) • w, hw⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  have hzero : ∀ i, ((a i : ℤ) : ZMod q) = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun i => ((a i : ℤ) : ZMod q)) ?_
    simp_rw [Int.cast_smul_eq_zsmul, ← map_smul, ← map_sum, hsum, map_smul,
      ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast, ZMod.natCast_self, zero_smul]
  choose e he using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hzero i)
  have hw' : w = ∑ i, e i • (b i : G →₀ ℤ) := by
    refine smul_right_injective (G →₀ ℤ) (Int.natCast_ne_zero.2 (Fact.out : q.Prime).ne_zero) ?_
    simp only [Finset.smul_sum, smul_smul, ← he, hsum]
  rw [hw']
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (b i).2

/-- **The image is saturated**, when every prime field has one class. -/
theorem mem_range_of_smul (hd : ∀ v, d (d v) = 0)
    (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v))
    (hq : ∀ q : ℕ, q.Prime →
      finrank (ZMod q) (LinearMap.ker (dq q)) = finrank (ZMod q) (LinearMap.range (dq q)) + 1)
    {r : ℤ} (hr : r ≠ 0) {w : G →₀ ℤ} (hw : r • w ∈ LinearMap.range d) :
    w ∈ LinearMap.range d := by
  have key : ∀ n : ℕ, n ≠ 0 → ∀ w : G →₀ ℤ, (n : ℤ) • w ∈ LinearMap.range d →
      w ∈ LinearMap.range d := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun h => (h rfl).elim
    | one => exact fun _ w hw => by simpa using hw
    | prime p hp =>
      have : Fact p.Prime := ⟨hp⟩
      exact fun _ w hw => mem_range_of_prime_smul hd hdq (hq p hp) hw
    | mul a b ha hb =>
      intro h w hw
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      exact hb h₂ w (ha h₁ _ (by rwa [smul_smul, ← Nat.cast_mul]))
  refine key r.natAbs (Int.natAbs_ne_zero.2 hr) w ?_
  rcases Int.natAbs_eq r with h | h
  · rwa [← h]
  · rw [show ((r.natAbs : ℤ)) = -r by omega, neg_smul]
    exact neg_mem hw

/-- **The homology is free on one class of one part**: `d` squares to zero and carries the
combinations off a part `P` of the generators to those in it, and its homology modulo every prime
has dimension one. -/
theorem exists_generator_of_prime_fields (P : Set G) [DecidablePred (· ∈ P)] (hd : ∀ v, d (d v) = 0)
    (hP : ∀ v, (d v).filter (· ∈ P) = d (v.filter (· ∉ P)))
    (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v))
    (hq : ∀ q : ℕ, q.Prime →
      finrank (ZMod q) (LinearMap.ker (dq q)) = finrank (ZMod q) (LinearMap.range (dq q)) + 1) :
    ∃ v, (v ∈ Finsupp.supported ℤ ℤ P ∨ v ∈ Finsupp.supported ℤ ℤ Pᶜ) ∧ d v = 0 ∧
      (∀ r : ℤ, r • v ∈ LinearMap.range d → r = 0) ∧
      ∀ w, d w = 0 → ∃ r : ℤ, w - r • v ∈ LinearMap.range d := by
  classical
  have := Fintype.ofFinite G
  let B := (LinearMap.range d).submoduleOf (LinearMap.ker d)
  let Q := ↥(LinearMap.ker d) ⧸ B
  have : Module.Finite ℤ (LinearMap.ker d) := Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
  have : Module.IsTorsionFree ℤ Q := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    refine (eq_or_ne r 0).imp_right fun hr => (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact mem_range_of_smul hd hdq hq hr h
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have hle : LinearMap.range d ≤ LinearMap.ker d := LinearMap.range_le_ker_iff.2 (LinearMap.ext hd)
  have hrank : finrank ℤ Q = 1 := by
    have h₁ : finrank ℤ Q + finrank ℤ B = finrank ℤ (LinearMap.ker d) :=
      Submodule.finrank_quotient_add_finrank B
    rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at h₁
    have h₂ : finrank ℤ (LinearMap.range d) + finrank ℤ (LinearMap.ker d) = Nat.card G := by
      rw [← LinearEquiv.finrank_eq d.quotKerEquivRange, Submodule.finrank_quotient_add_finrank,
        Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (two_mul_finrank_range hd hdq (hq 2 Nat.prime_two)).2
    omega
  let e := Module.finBasisOfFinrankEq ℤ Q hrank
  obtain ⟨⟨v, hv⟩, hve⟩ := Submodule.Quotient.mk_surjective _ (e 0)
  replace hv : d v = 0 := hv
  have hgen : ∀ w, d w = 0 → ∃ r : ℤ, w - r • v ∈ LinearMap.range d := fun w hw => by
    refine ⟨e.repr (Submodule.Quotient.mk ⟨w, hw⟩) 0, ?_⟩
    have := e.sum_repr (Submodule.Quotient.mk ⟨w, hw⟩)
    rw [Fin.sum_univ_one, ← hve, ← Submodule.Quotient.mk_smul, eq_comm,
      Submodule.Quotient.eq] at this
    exact this
  have hfree : ∀ r : ℤ, r • v ∈ LinearMap.range d → r = 0 := fun r hr => by
    have h : r • e 0 = 0 := by
      rw [← hve, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hr
    simpa using congrArg (fun x => e.repr x 0) h
  -- the two parts of the generator
  have hin : v.filter (· ∈ P) ∈ Finsupp.supported ℤ ℤ P :=
    (Finsupp.mem_supported' _ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  have hout : v.filter (· ∉ P) ∈ Finsupp.supported ℤ ℤ Pᶜ :=
    (Finsupp.mem_supported' _ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  have hvs : v.filter (· ∈ P) + v.filter (· ∉ P) = v := Finsupp.filter_add_filter_not v _
  have hd₂ : d (v.filter (· ∉ P)) = 0 := by rw [← hP, hv, Finsupp.filter_zero]
  have hd₁ : d (v.filter (· ∈ P)) = 0 := by rw [← hvs, map_add, hd₂, add_zero] at hv; exact hv
  obtain ⟨a, ha⟩ := hgen _ hd₁
  obtain ⟨b, hb⟩ := hgen _ hd₂
  by_cases h₂ : b = 0
  · subst h₂
    rw [zero_smul, sub_zero] at hb
    refine ⟨v.filter (· ∈ P), Or.inl hin, hd₁, fun r hr => hfree r ?_, fun w hw => ?_⟩
    · rw [← hvs, smul_add]
      exact add_mem hr (Submodule.smul_mem _ r hb)
    · obtain ⟨r, hr⟩ := hgen w hw
      refine ⟨r, ?_⟩
      rw [show w - r • v.filter (· ∈ P) = w - r • v + r • v.filter (· ∉ P) by
        conv_rhs => enter [1]; rw [← hvs]
        rw [smul_add]; abel]
      exact add_mem hr (Submodule.smul_mem _ r hb)
  · -- a combination of the two parts is a boundary, so its part in `P` is one
    have hmem : b • v.filter (· ∈ P) - a • v.filter (· ∉ P) ∈ LinearMap.range d := by
      rw [show b • v.filter (· ∈ P) - a • v.filter (· ∉ P) =
        b • (v.filter (· ∈ P) - a • v) - a • (v.filter (· ∉ P) - b • v) by
          rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm a b]; abel]
      exact sub_mem (Submodule.smul_mem _ b ha) (Submodule.smul_mem _ a hb)
    obtain ⟨u, hu⟩ := hmem
    have hmem₁ : b • v.filter (· ∈ P) ∈ LinearMap.range d := ⟨u.filter (· ∉ P), by
      rw [← hP, hu, Finsupp.filter_sub, Finsupp.filter_smul, Finsupp.filter_smul,
        (Finsupp.filter_eq_self_iff _ _).2 fun x hx => hin (Finsupp.mem_support_iff.2 hx),
        (Finsupp.filter_eq_zero_iff _ (v.filter (· ∉ P))).2
          fun x hx => Finsupp.filter_apply_neg _ _ (not_not.2 hx), smul_zero, sub_zero]⟩
    have hmem₂ := mem_range_of_smul hd hdq hq h₂ hmem₁
    refine ⟨v.filter (· ∉ P), Or.inr hout, hd₂, fun r hr => hfree r ?_, fun w hw => ?_⟩
    · rw [← hvs, smul_add]
      exact add_mem (Submodule.smul_mem _ r hmem₂) hr
    · obtain ⟨r, hr⟩ := hgen w hw
      refine ⟨r, ?_⟩
      rw [show w - r • v.filter (· ∉ P) = w - r • v + r • v.filter (· ∈ P) by
        conv_rhs => enter [1]; rw [← hvs]
        rw [smul_add]; abel]
      exact add_mem hr (Submodule.smul_mem _ r hmem₂)

end FloerTheory

end
