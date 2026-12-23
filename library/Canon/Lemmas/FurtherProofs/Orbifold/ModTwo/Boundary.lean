/-
The boundary formula modulo two on a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteLevel
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.EndNumber
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup

/-!
# The boundary formula modulo two

The solutions of dimension one of a regular family of metrics and perturbations form curves.  They
end where a function of the parameters is zero, or where a trajectory is lost at one of the ends.
So the number of solutions on the level is given, modulo two, by the differentials of the ends.

## Main definitions

* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction N`: functions of the generators at all ends.
* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.boundary ε`: their boundary.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.parity_level_eq`: **the boundary formula**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {κ : Type*} (N : κ → ModTwoSlice)

/-- The functions modulo two of the generators at all ends. -/
abbrev EndFunction : Type _ := (∀ k, (N k).Generator) → ZMod 2

variable {N} [Fintype κ] {ε : κ → ℝ}

variable (ε) in
/-- The boundary of a function of the generators at all ends.  The ends with positive signs are
outgoing. -/
def EndFunction.boundary : EndFunction N →+ EndFunction N where
  toFun f x := ∑ k, QuaternionBundle.Ends.lossParity ε (fun k => (N k).differential) f x k
  map_zero' := funext fun x => Finset.sum_eq_zero fun k _ => by
    simp [QuaternionBundle.Ends.lossParity]
  map_add' f g := funext fun x => by
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [QuaternionBundle.Ends.lossParity, Pi.add_apply, mul_add]
    exact finsum_add_distrib (toFinite _) (toFinite _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (fun k => (N k).datum) ε}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {φ : Λ → ℝ} {c : ℝ}

section Regular

variable (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, ((P.problem fun _ _ => ()).level
  (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
include hφ h0

omit [Fintype κ] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ Λ] in
/-- There are no solutions of dimension zero on the level. -/
private theorem apply_ne_zero {x : ∀ k, (N k).Generator} {z : Λ × (M → FormSpace)}
    (hz : z ∈ (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x 0)) :
    φ z.1 ≠ 0 := fun h1 => by
  have h2 := hz.2.2.level hz.1.isField (F.theory.isCondition_of_contDiff hφ) 0
  have h3 := (h0 x).nonneg ⟨(Problem.mem_solutions_level.2 ⟨hz, h1⟩).1, hz.2.1⟩ h2 (by norm_num)
  norm_num at h3

omit [Fintype κ] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ Λ] in
/-- **The solutions of dimension zero** with `φ < 0` are regular. -/
theorem isRegularOver_lt (hP : P.IsCylindrical W) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1) :
    P.IsRegularOver W (fun _ _ => ()) {l | φ l < 0} 0 := by
  have h4 : closure {l | φ l < 0} ⊆ {l | φ l ≤ 0} := closure_lt_subset_le hφ.continuous
    continuous_const
  refine ⟨hP, F.theory.isCondition_of_contDiff contDiff_const, isOpen_lt hφ.continuous
    continuous_const, hφc.of_isClosed_subset isClosed_closure fun l hl => (h4 hl).trans hc.le,
    fun x z hz L hL hF hi => ?_, fun x z hz L hL hF hi => ?_, fun x z hz hf =>
    apply_ne_zero hφ h0 hz (frontier_lt_subset_eq hφ.continuous continuous_const hf)⟩
  · exact h1 x z ⟨hz.1, hz.2.1, (h4 hz.2.2).trans hc.le⟩ L hL hF (hi.trans zero_le_one)
  · exact h1 x z ⟨hz.1, hz.2.1, (h4 hz.2.2).trans hc.le⟩ L hL hF (hi.trans (by norm_num))

end Regular

omit [Fintype κ] in
/-- Lost trajectories, for numbers of solutions which are divisible by `m`. -/
private theorem exists_lossResidue_eq [Finite κ] {m : ℕ} {f : (∀ k, (N k).Generator) → ℤ}
    (hf : ∀ y, (m : ℤ) ∣ f y) (x : ∀ k, (N k).Generator) (k : κ) : ∃ a : ℤ,
      QuaternionBundle.Ends.lossResidue ε m (fun k => (N k).differential) f x k = (m * a : ℤ) ∧
        (a : ZMod 2) = QuaternionBundle.Ends.lossParity ε (fun k => (N k).differential)
          (fun y => (f y / m : ℤ)) x k := by
  classical
  have := Fintype.ofFinite (N k).Generator
  refine ⟨∑ s, (if 0 < ε k then (N k).differential s (x k) else (N k).differential (x k) s).val *
    (f (update x k s) / m), ?_, ?_⟩
  · rw [Finset.mul_sum, Int.cast_sum]
    refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [mul_left_comm, Int.mul_ediv_cancel' (hf _), Int.cast_mul, Int.cast_natCast]
  · rw [Int.cast_sum]
    refine ((finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun s _ => ?_)).symm
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

variable {Γ : Type*} [Group Γ] [Finite Γ] {V : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Γ → M → FormSpace}
  {h : ∀ g, F.IsTurn F (V g) (b g)} {Z : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **The boundary formula modulo two for shares.**  The numbers of solutions are divisible by the
order of a group of hidden automorphisms.  The quotients for `φ = 0` and those for solutions which
lose a trajectory at an end agree. -/
theorem number_div_level_eq (hΓ : W.AreHidden Z h) (hk : ∀ g l, (h g).Keeps (P.term l))
    (hS : ∀ k s, ∃ S : SliceTerm (N k).datum.bundle, (N k).datum.IsClock S s ∧ S.IsKeptBy (Z k))
    (hP : P.IsCylindrical W) {ν : ℕ} (hν : 1 < ν) (hW : W.HasInnerEnds Z)
    (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (hL : P.HasInnerLimits W {l | φ l ≤ c} ν)
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) (x : ∀ k, (N k).Generator) :
    Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 1))) ∧
    ((((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x} 1 /
        Nat.card Γ : ℤ) : ZMod 2) =
      EndFunction.boundary ε (fun y => ((P.problem fun _ _ => ()).number
        {z | z.2 ∈ W.withLimits y ∧ φ z.1 < 0} 1 / Nat.card Γ : ℤ)) x := by
  have hC : F.theory.IsCondition fun (_ : Λ) _ => () :=
    F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  have hN (k : κ) := (N k).isMorse
  have hΦ : finrank ℝ Unit + 1 < ν := by rwa [finrank_zero_of_subsingleton]
  have h2 : P.IsRegularOn W (fun _ _ => ()) {l | φ l ≤ c} 1 :=
    ⟨hP, hC, hφc, h1, fun x z hz L hL hF hi => h1 x z hz L hL hF (hi.trans (by norm_num))⟩
  have h3 {x} {z} := apply_ne_zero hφ h0 (x := x) (z := z)
  have h4 : closure {l | φ l < 0} ⊆ {l | φ l ≤ 0} := closure_lt_subset_le hφ.continuous
    continuous_const
  have h5 := isRegularOver_lt hφ h0 hP hc hφc h1
  have h6 (x : ∀ k, (N k).Generator) (k : κ) (B) (_ : (⟦B⟧ : (N k).Generator) = x k) :
      (N k).datum.bundle.IsIrreducible B.1 :=
    fun _ hφ h0 => (hN k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩
  have h7 (y) := hΓ.dvd_number hk hC (fun _ _ _ => rfl) hW (h6 y) {l | φ l < 0}
  have h8 (k : κ) := QuaternionBundle.Ends.hasLoss_lossResidue_of_hasInnerLimits h5 hN
    (fun ι l z t l₀ u q c₀ hl => hL l (h4.trans (fun _ h => h.trans hc.le) hl))
    (fun _ => hW.exists_time_pos)
    ((lt_add_one _).trans hΦ) x (k := k) (n := fun k => (N k).differential) (N k).isCount
    (N k).differential_self h7
  choose S hS hSZ using fun k => hS k (x k)
  have h10 := h2.breaksAtMostOnce_of_hasInnerLimits (x := x) (by norm_num) hN hL hΦ
  have (U : Set Λ) := W.isInvariant_ofDimension (P := P) x hC 1 U
  refine ⟨h10.finite_quotient_level hC hφ hc (fun U hU => Family.hasSlices (P := P) hC
    (fun _ => hW.exists_time_pos) (h6 x) hU 1) (fun k s z hz => h3 hz) (h0 _)
      fun k => ⟨S k, hS k⟩, ?_⟩
  have h11 := hΓ.number_level_add_sum_eq_zero hk hC (fun _ _ _ => rfl) hW (h6 x) hφ hc h10
    ((h1 _).mono fun z hz => ⟨hz.1, hz.2.trans hc.le⟩) (fun k s z hz => h3 hz) (h0 _) hS hSZ h8
  obtain ⟨n, hn⟩ : (Nat.card Γ : ℤ) ∣
      ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x} 1 := by
    have h12 : (Nat.card Γ : ℤ) ∣ ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).number
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ univ} 1 :=
      hΓ.dvd_number (C := fun l _ => ((), φ l - 0)) hk
        (F.theory.isCondition_of_contDiff (by fun_prop)) (fun _ _ _ => rfl) hW (h6 x) univ
    simpa only [mem_univ, and_true] using h12
  choose a ha ha' using exists_lossResidue_eq (ε := ε) h7 x
  have hm : (Nat.card Γ : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h12 : ((Nat.card Γ * (n + ∑ k, a k) : ℤ) : ZMod (2 * Nat.card Γ)) = 0 := by
    rw [mul_add, ← hn, Finset.mul_sum, Int.cast_add, Int.cast_sum, ← h11]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (ha k).symm)
  have h13 : (2 : ℤ) ∣ n + ∑ k, a k := by
    have h14 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h12
    rw [Nat.cast_mul, mul_comm] at h14
    exact_mod_cast (mul_dvd_mul_iff_left hm).1 h14
  rw [hn, Int.mul_ediv_cancel_left _ hm]
  have h14 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h13
  rw [Int.cast_add, Int.cast_sum] at h14
  exact (CharTwo.add_eq_zero.1 h14).trans (Finset.sum_congr rfl fun k _ => ha' k)

/-- **The boundary formula modulo two.**  The numbers of solutions with `φ = 0` and of those which
lose a trajectory at an end agree, if all strata reach the ends. -/
theorem parity_level_eq (hP : P.IsCylindrical W) {ν : ℕ} (hM : HasIndexStep ν I M) (hν : 1 < ν)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) (x : ∀ k, (N k).Generator) :
    Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 1))) ∧
    ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).parity {z | z.2 ∈ W.withLimits x} =
      EndFunction.boundary ε (fun y => (P.problem fun _ _ => ()).parity
        {z | z.2 ∈ W.withLimits y ∧ φ z.1 < 0}) x := by
  have (k : κ) := (N k).isMorse.connectedSpace
  have h2 := number_div_level_eq (W.areHidden_one _) (fun _ _ => QuaternionBundle.keeps_one _)
    (fun k s => ((N k).exists_isSmoothTerm_isClock s).imp fun S h =>
      ⟨h.2, S.isKeptBy_innerAutomorphisms⟩) hP hν (QuaternionBundle.Ends.hasInnerEnds fun U hU =>
        hW U (isClopenOnStrata hU)) hφ hc hφc (hP.hasInnerLimits hM hW
      (fun k => (N k).isMorse.isRegular) fun x d z hz hzc => by
        by_contra hd
        exact hd ((h1 x).nonneg ⟨hz.1, hz.2.1, hzc⟩ hz.2.2 (by omega))) h1 h0 x
  simp only [Nat.card_unique, Nat.cast_one, Int.ediv_one] at h2
  exact h2

end FurtherProofs.Orbifold.ModTwoSlice
