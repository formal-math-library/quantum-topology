/-
The boundary formula modulo two for solutions modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OtherInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Symmetric
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ChangedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitNumbers

/-!
# The boundary formula modulo automorphisms

If the perturbation over an orbifold with ends commutes with a group of automorphisms, then
solutions are counted modulo these automorphisms.  The boundary formula modulo two holds for these
numbers as well, with the differential on the orbits of generators.  Automorphisms which move no
limits are no obstacle: the numbers of solutions with given limits are divisible by their number.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.orbitDifferential_orbit_left`,
  `FurtherProofs.Orbifold.ModTwoSlice.orbitDifferential_orbit_right`: the differential on orbits.
* `FurtherProofs.Orbifold.ModTwoSlice.orbitSum_boundary`: the boundary of sums over limits.
* `FurtherProofs.Orbifold.ModTwoSlice.orbitNumber_level_eq`,
  `FurtherProofs.Orbifold.ModTwoSlice.orbitNumber_level_eq_of_isUniformGroup`: **the boundary
  formula**, for groups which act freely over the slices and for uniform groups.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open OrbifoldSpace

section Differential

variable {N : ModTwoSlice} {G : Subgroup (N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  (hG : N.datum.IsUniformGroup G)
include hG

/-- Permutations by symmetries keep the differential. -/
private theorem differential_perm_apply {p : Equiv.Perm N.Generator}
    (hp : p ∈ N.datum.permutations G) (x y : N.Generator) :
    N.differential (p x) (p y) = N.differential x y := by
  obtain ⟨u, hu, c, h, hp⟩ := hp
  exact (differential_eq_of_carries (hG.keeps h hu) (hp x) (hp y)).symm

open Classical in
/-- The differential on orbits, from the orbit of `x`. -/
theorem orbitDifferential_orbit_left (x : N.Generator) (t : N.datum.Orbit G) :
    N.orbitDifferential G (SliceDatum.orbit G x) t =
      ∑ᶠ y : N.Generator, if SliceDatum.orbit G y = t then N.differential x y else 0 := by
  obtain ⟨p, hp, hx⟩ := hG.orbit_eq_iff.1 (Quot.out_eq (SliceDatum.orbit G x)).symm
  refine (finsum_comp_equiv p).symm.trans (finsum_congr fun y => ?_)
  rw [← differential_perm_apply hG hp x y, hx, ← hG.orbit_eq_iff.2 ⟨p, hp, rfl⟩]

open Classical in
/-- The differential on orbits, to the orbit of `y`. -/
theorem orbitDifferential_orbit_right (s : N.datum.Orbit G) (y : N.Generator) :
    N.orbitDifferential G s (SliceDatum.orbit G y) =
      ∑ᶠ x : N.Generator, if SliceDatum.orbit G x = s then N.differential x y else 0 := by
  have := Fintype.ofFinite N.Generator
  have := Fintype.ofFinite (N.datum.permutations G)
  have h1 (b) (hb : b ∈ N.datum.permutations G) (x) (hx : b x = x) := hG.eq_one_of_apply_eq hb hx
  have h2 (x y : N.Generator) := hG.orbit_eq_iff (x := x) (y := y)
  obtain ⟨x, rfl⟩ := Quot.exists_rep s
  rw [finsum_eq_sum_of_fintype]
  refine (orbitDifferential_orbit_left hG x _).trans ((finsum_eq_sum_of_fintype _).trans ?_)
  refine (sum_orbit h1 h2 y fun y => N.differential x y).trans (Eq.trans ?_
    (sum_orbit h1 h2 x fun x => N.differential x y).symm)
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun b => ?_
  exact ((differential_perm_apply hG (inv_mem b.2) _ _).symm.trans (by simp))

end Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

variable {κ : Type*} {N : κ → ModTwoSlice} {ε : κ → ℝ} {W : F.Ends (fun k => (N k).datum) ε}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- Finitely many solutions on a level can be counted. -/
private theorem isCounted_level {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ) {x : ∀ k, (N k).Generator}
    (hf : Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 1)))) :
    ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsCounted
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ univ} 1 := by
  set Q := (P.problem fun _ _ => ()).level (fun l _ => φ l) 0
  refine Problem.isCounted_of_finite (fun z hz w hw h1 h2 hr => ⟨?_, rfl⟩) ?_
  · exact Family.isRegular_of_isGaugeEquivalent (C := fun l _ => ((), φ l - 0))
      (F.theory.isCondition_of_contDiff (by fun_prop)) hz.1 hw.1 h1 h2 hr
  · have h1 (c : {c : Quotient (Q.setoid {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ univ}) //
        Q.IsRegular c.out.1}) :
        c.1.out.1 ∈ Q.solutions (W.ofDimension (P.problem fun _ _ => ()) x 1) :=
      ⟨c.1.out.2.1, c.1.out.2.2.1, c.2.hasDimension.of_level⟩
    refine .of_injective (fun c => (⟦⟨_, h1 c⟩⟧ : Quotient (Q.setoid _))) fun c c' h => ?_
    refine Subtype.ext ?_
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := Q.setoid {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ univ})
      (Quotient.exact (s := Q.setoid (W.ofDimension (P.problem fun _ _ => ()) x 1)) h)

section Sums

variable [Fintype κ] (W) (G)

omit [T2Space M] in
/-- Sums over limits modulo two. -/
private theorem intCast_orbitSum (f : (∀ k, (N k).Generator) → ℤ)
    (s : ∀ k, (N k).datum.Orbit (G k)) :
    ((W.orbitSum G f s : ℤ) : ZMod 2) = W.orbitSum G (fun x => (f x : ZMod 2)) s := by
  refine ((Int.castAddHom (ZMod 2)).map_finsum (toFinite _)).trans (finsum_congr fun o => ?_)
  split_ifs <;> simp

omit [T2Space M] in
/-- Sums over limits of several functions. -/
private theorem orbitSum_sum (f : κ → (∀ k, (N k).Generator) → ZMod 2)
    (s : ∀ k, (N k).datum.Orbit (G k)) :
    W.orbitSum G (fun x => ∑ k, f k x) s = ∑ k, W.orbitSum G (f k) s := by
  refine (finsum_congr fun o => ?_).trans (finsum_sum_comm _ _ fun k _ => toFinite _)
  split_ifs <;> simp

/-- **The boundary of sums over limits** is the sum of the boundary. -/
theorem orbitSum_boundary (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) {f : EndFunction N}
    (hf : ∀ x y, W.limitSetoid G x y → f x = f y) (s : ∀ k, (N k).datum.Orbit (G k)) :
    W.orbitSum G (EndFunction.boundary ε f) s = orbitBoundary G ε (W.orbitSum G f) s := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ k, (N k).Generator, (fun k => SliceDatum.orbit (G k) (x k)) = s :=
    ⟨fun k => (s k).out, funext fun k => (s k).out_eq⟩
  refine (orbitSum_sum W G _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (W.orbitSum_update hG (fun k => (N k).isMorse) hf (k := k) (t := fun x y =>
    if 0 < ε k then (N k).differential y (x k) else (N k).differential (x k) y) ?_ x).trans ?_
  · rintro x x' y y' - ⟨u, hu, c, h, hx, hy⟩
    have h1 := (hG k).keeps h hu
    simp only [differential_eq_of_carries h1 hx hy, differential_eq_of_carries h1 hy hx]
  · refine finsum_congr fun o => congrArg (· * _) ?_
    split_ifs with h
    · exact (orbitDifferential_orbit_right (hG k) o (x k)).symm
    · exact (orbitDifferential_orbit_left (hG k) (x k) o).symm

end Sums

variable [Fintype κ] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] {φ : Λ → ℝ} {c : ℝ}

/-- The boundary formula for uniform groups with given subgroups of the elements which keep the
classes, and with clocks which these elements keep. -/
private theorem orbitNumber_level_eq_of_isStabilizer
    {Z : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) (hZ : ∀ k, (N k).datum.IsStabilizer (G k) (Z k))
    (hS : ∀ k s, ∃ S : SliceTerm (N k).datum.bundle, (N k).datum.IsClock S s ∧ S.IsKeptBy (Z k))
    (hP : P.IsCylindrical W) (hPG : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
    (hW : W.HasInnerEnds Z) (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (hL : P.HasInnerLimits W {l | φ l ≤ c} 2)
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) :
    (∀ x, Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 1)))) ∧
    ∀ s, (F.orbitNumber (W.symmetries G) ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0)
        {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) =
      orbitBoundary G ε (fun t => F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
        {z | z.2 ∈ W.withOrbits G t ∧ φ z.1 < 0} 1) s := by
  have hN (k : κ) := (N k).isMorse
  have h2 (x) := (number_div_level_eq (W.areHidden_one Z) (fun _ _ => QuaternionBundle.keeps_one _)
    hS hP one_lt_two hW hφ hc hφc hL h1 h0 x).1
  refine ⟨h2, fun s => ?_⟩
  -- the numbers are sums over limits
  set m := F.innerAutomorphisms.relIndex (W.symmetries Z)
  set a : (∀ k, (N k).Generator) → ℤ := fun x => ((P.problem fun _ _ => ()).level
    (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits x} 1 / m
  set b : (∀ k, (N k).Generator) → ℤ := fun x => (P.problem fun _ _ => ()).number
    {z | z.2 ∈ W.withLimits x ∧ φ z.1 < 0} 1 / m
  have h3 : F.orbitNumber (W.symmetries G) ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0)
      {z | z.2 ∈ W.withOrbits G s} 1 = W.orbitSum G a s := by
    have h3 := QuaternionBundle.Ends.orbitNumber_eq_orbitSum_relIndex hG hZ hN hW hPG
      (fun _ _ _ _ => rfl) (σ := 1) (V := univ) (fun _ _ _ _ _ _ _ => rfl)
      (fun x => isCounted_level hφ (h2 x)) s
    simp only [mem_univ, and_true] at h3
    exact h3
  have h4 (x) : (P.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits x ∧ φ z.1 < 0} 1 :=
    (isRegularOver_lt hφ h0 hP hc hφc h1).isCounted_one_of_hasInnerLimits le_rfl hN
      (hL.mono ((closure_lt_subset_le hφ.continuous continuous_const).trans fun l hl =>
        le_trans hl hc.le)) (fun _ => hW.exists_time_pos)
          (by simp [Module.finrank_zero_of_subsingleton])
  have h5 (t) : F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
      {z | z.2 ∈ W.withOrbits G t ∧ φ z.1 < 0} 1 = W.orbitSum G b t :=
    QuaternionBundle.Ends.orbitNumber_eq_orbitSum_relIndex hG hZ hN hW hPG (fun _ _ _ _ => rfl)
      (σ := 1) (V := {l | φ l < 0}) (fun _ _ _ _ _ _ _ => rfl) h4 t
  simp only [h3, h5]
  by_cases hm : Finite (W.HiddenGroup Z)
  · obtain ⟨U, c', h, hU⟩ := W.exists_areHidden (fun k => (hG k).le_automorphisms) hZ
    have h6 (x) := (number_div_level_eq hU (fun g l => hPG l (U g)
      (QuaternionBundle.Ends.symmetries_le hZ (hU.mem_staticSymmetries g).1) (c' g) (h g)) hS hP
        one_lt_two hW hφ hc hφc hL h1 h0 x).2
    simp only [intCast_orbitSum]
    refine Eq.trans (congrArg (fun f => W.orbitSum G f s) (funext h6))
      (orbitSum_boundary W G hG (f := fun x => (b x : ZMod 2)) (fun y z h => ?_) s)
    exact congrArg (fun n : ℤ => ((n / m : ℤ) : ZMod 2))
      (QuaternionBundle.Ends.count_eq_of_limitSetoid hG hPG (fun _ _ _ _ => rfl)
        (V := {l | φ l < 0}) (fun _ _ _ _ _ _ _ => rfl) h4 h)
  · have h6 : m = 0 := by
      have := not_finite_iff_infinite.1 hm
      exact (W.natCard_hiddenGroup Z).symm.trans Nat.card_eq_zero_of_infinite
    simp [a, b, h6, QuaternionBundle.Ends.orbitSum, orbitBoundary]

/-- **The boundary formula modulo two for solutions modulo automorphisms** in uniform groups, if on
an end of each component they act freely over the slices. -/
theorem orbitNumber_level_eq_of_isUniformGroup (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hP : P.IsCylindrical W) (hPG : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U)
    (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (hL : P.HasInnerLimits W {l | φ l ≤ c} 2)
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) :
    (∀ x, Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 1)))) ∧
    ∀ s, (F.orbitNumber (W.symmetries G) ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0)
        {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) =
      orbitBoundary G ε (fun t => F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
        {z | z.2 ∈ W.withOrbits G t ∧ φ z.1 < 0} 1) s := by
  have hZ (k : κ) : ∃ Z, (N k).datum.IsStabilizer (G k) Z ∧
      ((N k).datum.IsSymmetryGroup (G k) → Z ≤ (N k).datum.bundle.innerAutomorphisms) := by
    by_cases h : (N k).datum.IsSymmetryGroup (G k)
    · exact ⟨_, h.isStabilizer, fun _ => le_rfl⟩
    · exact (hG k).exists_isStabilizer.imp fun _ hZ => ⟨hZ, fun h' => (h h').elim⟩
  choose Z hZ hZG using hZ
  have (k : κ) := (N k).connectedSpace
  exact orbitNumber_level_eq_of_isStabilizer hG hZ
    (fun k => (hZ k).exists_isClock (hG k) (hN k) (N k).isRegular) hP hPG
    (fun U hU hU' => (hW U hU hU').imp fun k h => ⟨hZG k h.1, h.2⟩) hφ hc hφc hL h1 h0

/-- **The boundary formula modulo two for solutions modulo automorphisms**, if solutions of
dimension at most one have limits without bubbles. -/
theorem orbitNumber_level_eq (hG : ∀ k, (N k).datum.IsSymmetryGroup (G k))
    (hP : P.IsCylindrical W) (hPG : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
    (hL : P.HasInnerLimits W {l | φ l ≤ c} 2)
    (h1 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1)
    (h0 : ∀ x, ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0) :
    (∀ x, Finite (Quotient (((P.problem fun _ _ => ()).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 1)))) ∧
    ∀ s, (F.orbitNumber (W.symmetries G) ((P.problem fun _ _ => ()).level (fun l _ => φ l) 0)
        {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) =
      orbitBoundary G ε (fun t => F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
        {z | z.2 ∈ W.withOrbits G t ∧ φ z.1 < 0} 1) s :=
  orbitNumber_level_eq_of_isStabilizer (fun k => (hG k).isUniformGroup)
    (fun k => (hG k).isStabilizer) (fun k s => ((N k).exists_isSmoothTerm_isClock s).imp fun S h =>
      ⟨h.2, S.isKeptBy_innerAutomorphisms⟩) hP hPG (QuaternionBundle.Ends.hasInnerEnds hW) hφ hc hφc
        hL h1 h0

end FurtherProofs.Orbifold.ModTwoSlice
