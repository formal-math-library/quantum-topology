/-
Regular equations over a four-orbifold with ends, and equations near them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SmallestDimension
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedDimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FinitelyMany
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicProblems
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegularMember

/-!
# Data near regular data

A family of equations on a four-orbifold with cylindrical ends is regular for one parameter, on all
bundles which are the same near a closed set.  Then it is regular for all parameters near this one.

## Main results

* `FurtherProofs.Orbifold.Family.IsRegularBelow.eventually_isRegularTo`: on one bundle.
* `FurtherProofs.Orbifold.Family.IsRegularBelow.eventually_member`: on all bundles.
-/

open scoped Manifold Topology
open Set Filter Module
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {C : Set M} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {ε : κ → ℝ}
  {N : κ → SliceDatum J} {W : F.Ends N ε} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l₀ : Λ} {ν : ℕ}
  (hr : (P.member l₀).IsRegularBelow W C univ 0) (hν : HasIndexStep ν I M)
  (hM : OrbifoldSpace.IsSharp I M) (hM' : ∀ x : M, HasSignChart 4 I x)
  (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hN : ∀ k, (N k).IsMorse) (hP : P.IsCylindrical W) (hPC : P.IsWithin C)
include hr hν hM hM' hI hW hWC hN hP hPC

/-- **On one bundle** the equations for near parameters are regular. -/
theorem Family.IsRegularBelow.eventually_isRegularTo : ∀ᶠ l in 𝓝 l₀, ∀ x,
    ((P.member l).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 := by
  have hν0 : 0 < ν := Nat.pos_of_dvd_of_pos hν.dvd (by norm_num)
  let Q : Family F (Unit × Λ) := P.comp (f := Prod.snd) contDiff_snd
  have hQ : Q.IsCylindrical W := ⟨fun l => hP.isStraight l.2, hP.isAdapted, hP.exists_isLocalOver⟩
  have h1 : Q.HasInnerLimits W {((), l₀)} (ν + finrank ℝ (Unit × Λ)) :=
    hasInnerLimits (P := Q) (l₀ := ((), l₀)) hr hN hQ ⟨hPC.1, hPC.2⟩ hν hM hM' hI hW hWC
  refine h1.eventually_isRegularTo hQ hN ?_ hW fun y =>
    (hr.isRegularTo_self y).mono fun z hz => ⟨hz, trivial⟩
  rw [finrank_prod, finrank_zero_of_subsingleton (M := Unit)]
  omega

/-- **Data near regular data** are regular. -/
theorem Family.IsRegularBelow.eventually_member {R : ℝ} (hR : 0 < R)
    (hPR : P.IsWithin {x | R ≤ W.time x}) :
    ∀ᶠ l in 𝓝 l₀, (P.member l).IsRegularBelow W C univ 0 := by
  have (k : κ) := (hN k).connectedSpace
  have hPC' (l : Λ) : (P.member l).IsWithin C := ⟨hPC.1, hPC.2⟩
  by_contra h0
  -- solutions on other bundles which are not regular
  obtain ⟨l, hl, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h0)
  have h2 (n : ℕ) : ∃ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (h : F'.IsRelative F C)
      (x : ∀ k, (N k).CriticalClass), ¬ ((h.carryFamily hr.isClosed (hPC' (l n))).problem
        fun _ _ => ()).IsRegularTo {z | z.2 ∈ (h.ends W hr.mem).withLimits x ∧ z.1 ∈ univ} 0 := by
    by_contra! h2
    exact h1 n ⟨hr.isClosed, hr.mem, hPC' (l n), fun {T' F'} => h2 T' F'⟩
  choose T' F' hF x hx using h2
  have hP' (n : ℕ) := hP.carry_of_isRelative (hF n) hr.isClosed hPC hr.mem
  have h3 (n : ℕ) : ∃ (A : M → FormSpace) (d : ℤ), d ≤ 0 ∧
      (l n, A) ∈ (((hF n).carryFamily hr.isClosed hPC).problem fun _ _ => ()).solutions
        (((hF n).ends W hr.mem).ofDimension (((hF n).carryFamily hr.isClosed hPC).problem
          fun _ _ => ()) (x n) (d + finrank ℝ Λ)) := by
    have h3 := hx n
    simp only [Problem.IsRegularTo, not_forall] at h3
    obtain ⟨⟨⟨⟩, A⟩, hz, L, hL, hL', hi, -⟩ := h3
    refine ⟨A, _, hi, ⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1, ?_⟩
    have h4 := ((hP' n).hasDimension_comp_iff hN (f := fun _ : Unit => l n) contDiff_const hz.1
      hz.2.1).1 ⟨L, hL, hL', rfl⟩
    rwa [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero] at h4
  choose A d hd hA using h3
  -- almost all of these bundles are isomorphic
  have hl' := hl.mono_left Nat.hyperfilter_le_atTop
  have hν0 : 0 < ν := Nat.pos_of_dvd_of_pos hν.dvd (by norm_num)
  obtain ⟨m, hm⟩ := (HasRegluedDimensions.eventually_areIsomorphicAlong hr.isClosed hr.mem
    subset_rfl hWC hM hI hM' (fun n => (hasDimensionsBelow_singleton
      (P := (hF n).carryFamily hr.isClosed hPC) (hr.carryFamily (hF n)) hN (hP' n)
        ((hF n).isWithin_carryFamily hr.isClosed hPC)).hasRegluedDimensions) hν hP hW hR
    hPR hN (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) (mem_singleton l₀) hl'
    (fun n => by have := hd n; omega) hA).exists
  obtain ⟨n, hn, h4⟩ := (hm.and (hl'.eventually (eventually_isRegularTo
    (P := (hF m).carryFamily hr.isClosed hPC) (hr.carryFamily (hF m)) hν hM hM' hI hW hWC hN (hP' m)
      ((hF m).isWithin_carryFamily hr.isClosed hPC)))).exists
  exact hx n (hn.symm.isRegularTo (P := P.member (l n)) hR (hF n) (hF m) hr.isClosed hr.mem
    (hPC' (l n)) ⟨hPR.1, hPR.2⟩ ((h4 (x n)).mono fun z hz => hz.1))

end FurtherProofs.Orbifold
