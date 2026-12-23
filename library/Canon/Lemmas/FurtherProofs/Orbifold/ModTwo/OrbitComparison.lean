/-
Homotopic data on orbifolds with ends, and solutions modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularPaths

/-!
# Two regular data have homotopic numbers

The solutions of dimension zero on a four-dimensional orbifold with ends are counted modulo two and
modulo automorphisms.  Two regular data are joined by a regular path, and the boundary formula for
this path compares the numbers.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_of_isUniformGroup`: the formula for
  a path.
* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq`: **two regular data**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open OrbifoldSpace

variable {κ : Type} {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (fun k => (N k).datum) ε} {C : Set M}

section Sides

variable {R : Family F (Unit × ℝ)} {P : ℤˣ → Family F Unit}
  (hRP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.CoincidesAt m (P i) m.1)
include hRP

omit [T2Space M] in
/-- The same problem at connections, which also agrees elsewhere with the data near the ends of the
path `R`. -/
private theorem exists_agreesNear : ∃ R' : Problem F.theory (Unit × ℝ) Unit,
    (R.problem fun _ _ => ()).Coincides R' ∧ ∀ i l,
      R'.AgreesNear (((P i).problem fun _ _ => ()).comp Prod.fst) (l, ((i : ℤ) : ℝ)) := by
  classical
  refine ⟨{ R.problem fun _ _ => () with
    term := fun m A => if F.IsConnection A then R.term m A else
      (P (if 0 < m.2 then 1 else -1)).term m.1 A }, ⟨rfl, rfl, fun m hA hw =>
    if_pos (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩, fun i l => ?_⟩
  have h1 : ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), (if 0 < m.2 then 1 else -1) = i := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact (continuous_snd.continuousAt.eventually_const_lt (u := 0) (by simp)).mono fun m hm =>
        if_pos hm
    · exact (continuous_snd.continuousAt.eventually_lt_const (u := 0) (by simp)).mono fun m hm =>
        if_neg hm.not_gt
  filter_upwards [hRP i l, h1] with m hm h1
  refine ⟨hm.1, funext fun A => ?_, rfl⟩
  by_cases hA : F.IsConnection A
  · exact (if_pos hA).trans (hm.2 A hA)
  · exact (if_neg hA).trans (congrArg (fun i => (P i).term m.1 A) h1)

/-- The homotopy formula for the path `R`, from a boundary formula `h` for its two sides. -/
private theorem exists_orbitBoundary_eq_aux [Fintype κ]
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hP : ∀ i l, ((P i).metric l, (P i).term l) ∈ F.commutingData (W.symmetries G))
    (hPr : ∀ i x, ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    {f : (∀ k, (N k).datum.Orbit (G k)) → ZMod 2}
    (h : ContDiff ℝ ∞ (fun z : Unit × ℝ => (0 : Unit → ℝ) z.1 + z.2 ^ 2 - 1) →
      IsCompact {z : Unit × ℝ | (0 : Unit → ℝ) z.1 + z.2 ^ 2 - 1 ≤ 1 / 2} →
      (∀ x, ((R.problem fun _ _ => ()).level
        (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) →
      (∀ x, Finite (Quotient (((R.problem fun _ _ => ()).level
        (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0).setoid
          (W.ofDimension (R.problem fun _ _ => ()) x 1)))) ∧
      ∀ s, (F.orbitNumber (W.symmetries G) ((R.problem fun _ _ => ()).level
        (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0) {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) =
          orbitBoundary G ε f s) (s : ∀ k, (N k).datum.Orbit (G k)) :
    (F.orbitNumber (W.symmetries G) ((P 1).problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) +
        F.orbitNumber (W.symmetries G) ((P (-1)).problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 = orbitBoundary G ε f s := by
  have hC : F.theory.IsCondition fun (_ : Unit) _ => () :=
    F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  let r := F.AreSymmetric (W.symmetries G)
  let P' (i : ℤˣ) := ((P i).problem fun _ _ => ()).coarsen r
  obtain ⟨R', h0, h1⟩ := exists_agreesNear hRP
  have h0' : ((R.problem fun _ _ => ()).level (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1)
      0).Coincides (R'.level (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0) :=
    ⟨h0.metric_eq, rfl, h0.term_eq⟩
  have hφ : ContDiff ℝ ∞ fun z : Unit × ℝ => (0 : Unit → ℝ) z.1 + z.2 ^ 2 - 1 :=
    (contDiff_const.add (contDiff_snd.pow 2)).sub contDiff_const
  obtain ⟨hf, hfs⟩ := h hφ
    ((isCompact_univ.prod (isCompact_closedBall (0 : ℝ) 2)).of_isClosed_subset
      (isClosed_le hφ.continuous continuous_const) fun z (hz : 0 + z.2 ^ 2 - 1 ≤ 1 / 2) =>
        ⟨trivial, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq (by linarith) zero_le_two)⟩)
    fun x => h0'.isRegularTo_iff.1 (Problem.isRegularTo_level h1 (fun _ _ _ _ _ => .rfl)
      fun i => hPr i x)
  have h2 {i : ℤˣ} {z : Unit × (M → FormSpace)} {x}
      (hz : ((P i).problem fun _ _ => ()).IsSolution z) (hx : z.2 ∈ W.withLimits x)
      (hr : ((P i).problem fun _ _ => ()).IsRegular z) :
      ((z.1, ((i : ℤ) : ℝ)), z.2) ∈ ((R.problem fun _ _ => ()).level
        (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0).solutions
          (W.ofDimension (R.problem fun _ _ => ()) x 1) := by
    have h3 := (h1 i z.1).isSolution_iff.2 hz
    obtain ⟨L, hL, h4⟩ := (h1 i z.1).hasDimension_iff.2 hr.hasDimension
    refine Problem.mem_solutions_level.2 ⟨⟨h0.isSolution_iff.1 h3, hx,
      ⟨L, (h0.isLinearization_iff h3.isField).1 hL, h4⟩⟩, ?_⟩
    rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num
  have h3 (i : ℤˣ) (x) : ((P i).problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ univ} fun _ => (i : ℤ) := by
    refine Problem.isCounted_of_finite (fun z hz w hw h3 h4 hr =>
      ⟨Family.isRegular_of_isGaugeEquivalent hC hz.1 hw.1 h3 h4 hr, rfl⟩) ?_
    have := hf x
    refine .of_injective (fun c => (⟦⟨_, h2 c.1.out.2.1 c.1.out.2.2.1 c.2⟩⟧ :
      Quotient (Problem.setoid _ _))) fun c c' hc => Subtype.ext ?_
    obtain ⟨h6, h7⟩ := Quotient.exact hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound ⟨(Prod.ext_iff.1 h6).1, h7⟩
  have h3 (i : ℤˣ) : (P' i).IsCounted {z | z.2 ∈ W.withOrbits G s} fun _ => (i : ℤ) := by
    simpa using QuaternionBundle.Ends.isCounted_withOrbits hG (fun k => (N k).isMorse) (hP i)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (h3 i) s
  have h4 := Problem.number_level_eq_sum (R := R'.coarsen r) (P := P') h1
    (h := 0) (fun _ _ _ _ _ => .rfl) (σ := fun i _ _ => (i : ℤ)) h3 (sgn := 1) (s := 1)
      fun i z hz L hL hLi => by
        rw [one_mul, ← Units.val_mul, Int.units_mul_self]
        rfl
  have h5 (i : ℤˣ) : (i : ℤ) * (P' i).number {z | z.2 ∈ W.withOrbits G s} (fun _ _ => (i : ℤ)) =
      F.orbitNumber (W.symmetries G) ((P i).problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s}
        1 := by
    rw [Problem.number, Problem.count, ← smul_eq_mul, smul_finsum]
    refine finsum_congr fun c => ?_
    split_ifs
    · rw [smul_eq_mul, ← Units.val_mul, Int.units_mul_self]
      rfl
    · exact smul_zero _
  have h6 : (((R.problem fun _ _ => ()).level
      (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0).coarsen r).Coincides
        ((R'.level (fun p _ => (0 : Unit → ℝ) p.1 + p.2 ^ 2 - 1) 0).coarsen r) :=
    ⟨h0'.metric_eq, h0'.condition_eq, h0'.term_eq⟩
  refine Eq.trans ?_ (hfs s)
  rw [← Int.cast_add]
  refine congrArg Int.cast (Eq.symm ((h6.number_eq 1).symm.trans (h4.trans ?_)))
  rw [one_mul, UnitsInt.univ, Finset.sum_pair (by decide), h5, h5]

end Sides

section Path

variable [Fintype κ] [SigmaCompactSpace M] {S : Family F (Unit × ℝ)} (hS : S.IsCylindrical W)
  (hSG : ∀ l, (S.metric l, S.term l) ∈ F.commutingData (W.symmetries G))
  (hL : S.HasInnerLimits W univ 2)
  (hSr : ∀ x, (S.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1)
  {P : ℤˣ → Family F Unit}
  (hSP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), S.CoincidesAt m (P i) m.1)
  (hP : ∀ i l, ((P i).metric l, (P i).term l) ∈ F.commutingData (W.symmetries G))
  (hPr : ∀ i x, ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
include hS hSG hL hSr hSP hP hPr

/-- **The homotopy formula for a path**: the sum of the numbers of solutions at its ends is a
boundary.  All parts of the orbifold have an end whose group acts freely. -/
theorem exists_orbitBoundary_eq_of_isUniformGroup (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U) :
    ∃ f, ∀ s, (F.orbitNumber (W.symmetries G) ((P 1).problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) +
        F.orbitNumber (W.symmetries G) ((P (-1)).problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 = orbitBoundary G ε f s :=
  ⟨_, exists_orbitBoundary_eq_aux hSP hG hP hPr fun hφ hφc h0 =>
    orbitNumber_level_eq_of_isUniformGroup hG hN hS hSG hW hφ one_half_pos hφc
      (fun _ l _ _ _ _ _ _ _ => hL l trivial) (fun x => (hSr x).mono fun _ hz => hz.1) h0⟩

end Path

/-- **Two regular data are homotopic**: the sum of their numbers of solutions modulo automorphisms
is a boundary. -/
theorem exists_orbitBoundary_eq [Fintype κ] [SigmaCompactSpace M] {ν : ℕ} (hM : HasIndexStep ν I M)
    (hν : 1 < ν) (hS : IsSharp I M)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U)
    (hC : ∀ x ∈ C, F.HasOuterExtension x) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x ∉ C, HasSignChart 4 I x) (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    {P P' : Family F Unit} (hP : IsRegularDatum P W G C) (hP' : IsRegularDatum P' W G C) :
    ∃ f, ∀ s, (F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) +
        F.orbitNumber (W.symmetries G) (P'.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1 =
      orbitBoundary G ε f s := by
  obtain ⟨P₀, rfl, rfl⟩ : ∃ P₀ : ℤˣ → Family F Unit, P₀ (-1) = P' ∧ P₀ 1 = P :=
    ⟨fun i => if i = 1 then P else P', if_neg (by decide), if_pos rfl⟩
  obtain ⟨S, P₁, hS1, hS2, hS3, hS4, hP₁⟩ := exists_regularPath hW hG (P := P₀) (C := C)
    (fun i => by rcases Int.units_eq_one_or i with rfl | rfl <;> assumption) (𝒮 := univ)
      (fun _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩) (fun _ _ => trivial)
      (fun _ _ => trivial) fun _ => trivial
  have h1 : S.HasInnerLimits W univ ν :=
    (hS2.hasDimensionsBelow (by decide)).hasRegluedDimensions.hasInnerLimits (m := 0) hM hS1
      (fun k => (N k).isRegular) hS (fun U hU hne =>
        let ⟨k, _, _, _, hp, h⟩ := hW U hU hne
        ⟨_, h, hp.trans_eq (W.time_map k hp).symm⟩) hC hI hI'
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_of_isUniformGroup hS1 (fun l => (hS3 l).1)
    (fun ι l z t l₀ u q c₀ h2 h3 h4 h5 h6 h7 =>
      (h1 l h2 h3 h4 h5 h6 h7).imp_right (Nat.cast_le.2 hν).trans)
    (fun x => (hS2.isRegularTo_self x).mono fun z hz => ⟨hz, trivial⟩)
    (fun i l => (hS4 i l).mono fun m hm => hm.coincidesAt)
    (fun i l => (hP₁ i).1.mem_commutingData)
    (fun i x => ((hP₁ i).1.isRegularBelow.isRegularTo_self x).mono fun z hz => ⟨hz, trivial⟩) hG hN
    fun U hU hne => (hW U hU hne).imp fun _ h => ⟨h.1, h.2.2⟩
  refine ⟨f, fun s => ?_⟩
  rw [← hf s, orbitNumber_eq_of_forall_isConnection (hP₁ 1).2.1 (hP₁ 1).2.2,
    orbitNumber_eq_of_forall_isConnection (hP₁ (-1)).2.1 (hP₁ (-1)).2.2]

end FurtherProofs.Orbifold.ModTwoSlice
