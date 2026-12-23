/-
Numbers of solutions modulo two on isomorphic bordisms, which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Models
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Invariant
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptComparison
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Equivalence

/-!
# Isomorphic bordisms modulo two

Let two isomorphic bordisms have symmetries which correspond.  Data which live late on the ends and
which the symmetries keep are carried from the one to the other, with the same numbers of solutions.
So all data which the symmetries keep have the same numbers modulo two on both bordisms, up to the
boundary of a function which the symmetries keep.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.parity_eq`: images of families
  have the same numbers of solutions modulo two.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.exists_boundary_eq`: **isomorphic bordisms**.
* `FurtherProofs.Orbifold.Bordism.IsSymmetry.exists_boundary_eq`: two data on one bordism.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [I.Boundaryless] [I'.Boundaryless]
  [T2Space M] [T2Space N] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {h : F'.IsEquivalence F j V K}

/-- **Images of families** have the same numbers of solutions. -/
theorem QuaternionBundle.IsEquivalence.IsImage.parity_eq {P : Family F Λ} {P' : Family F' Λ}
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) {W : F.Ends S ε}
    {W' : F'.Ends S ε} {R : ℝ}
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (x : ∀ k, (S k).CriticalClass) :
    (P'.problem fun _ _ => ()).parity {z | z.2 ∈ W'.withLimits x} =
      (P.problem fun _ _ => ()).parity {z | z.2 ∈ W.withLimits x} := by
  have hc (y : M) : Continuous fun l => (P.metric l).toFun y :=
    continuous_matrix fun i k => (P.isSmoothFamily_metric.contDiff y i k).continuous
  have hc' (y : N) : Continuous fun l => (P'.metric l).toFun y :=
    continuous_matrix fun i k => (P'.isSmoothFamily_metric.contDiff y i k).continuous
  have h2 : (hP.transfer hc hc').isomorphism.pairs ⁻¹' {z | z.2 ∈ W'.withLimits x} =
      {z | z.2 ∈ W.withLimits x} := Set.ext fun z => h.carry_mem_withLimits hj
  rw [← h2]
  exact (congrArg Int.cast ((hP.transfer hc hc').isomorphism.count_eq (σ := fun _ => 1)
    fun z hz w hw h3 h4 hr => ⟨Family.isRegular_of_isGaugeEquivalent
      (F'.theory.isCondition_of_contDiff contDiff_const) hz.1 hw.1 h3 h4 hr, rfl⟩)).symm

end

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice}
  {X X' : Bordism N N'} {Γ : Type*} {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {U' : Γ → X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : ∀ e, (slice N N' e).Symmetries Γ}

/-- **Isomorphic bordisms**: the numbers are equal up to a boundary which the automorphisms
keep. -/
theorem IsIsomorphism.exists_boundary_eq {j V} (h : X.IsIsomorphism X' j V)
    (hX : X.IsSymmetry U u) (hX' : X'.IsSymmetry U' u)
    (hU : ∀ g x q, V x (U g x q) = U' g (j x) (V x q)) (hu : ∀ e, (u e).Detects)
    {c c' : ModTwoSlice.EndFunction (Sum.elim N N')} (hc : X.IsKeptCount U c)
    (hc' : X'.IsKeptCount U' c') : ∃ b : ModTwoSlice.EndFunction (Sum.elim N N'),
      (∀ g x, b (fun e => (u e).perm g (x e)) = b x) ∧
        c + c' = ModTwoSlice.EndFunction.boundary (endSign ι κ) b := by
  have (e : ι ⊕ κ) : PreconnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (PreconnectedSpace (Sum.elim N N' e).datum.Slice)
  have (e : ι ⊕ κ) : Finite (slice N N' e).CriticalClass :=
    inferInstanceAs (Finite (Sum.elim N N' e).Generator)
  obtain ⟨m, P, -, ⟨R, hR, hPs⟩, hP, hk, rfl⟩ := hc
  obtain ⟨m', P', -, ⟨R', hR', hPs'⟩, hP', hk', rfl⟩ := hc'
  have hm := hk.isSymmetry hX
  have hm' := hk'.isSymmetry hX'
  choose b t ht using hk.exists_keeps
  choose b' t' ht' using hk'.exists_keeps
  obtain ⟨ρ, hρ, hj, hE⟩ := h.exists_isEquivalence m m'
  obtain ⟨P₀, h0, hw, hs, hP₀, hr, hk₀⟩ := hm'.exists_isRegularTo t'
    (fun _ hU => m'.exists_time_pos (isClopenOnStrata hU)) (fun e => (Sum.elim N N' e).isRegular)
    hu (R' := ρ + 2) (by linarith)
  -- the image on `X` of a datum on `X'` which begins late
  have hj' k t y (ht : ρ + 1 < endSign ι κ k * t) := hj k t y ((lt_add_one ρ).trans ht)
  have hG (l x) : ((P₀.metric l).toFun x).PosDef := by
    have h1 : (P₀.metric l).toFun x = 1 := congrArg (fun G => G.toFun x) h0
    exact h1 ▸ Matrix.PosDef.one
  have hC : IsClosed {x | ρ + 2 ≤ m'.ends.time x} :=
    isClosed_le continuous_const m'.ends.isEndSystem.contMDiff.continuous
  have hK (x) (hx : m.ends.time x ≤ ρ) : ¬ρ + 2 ≤ m'.ends.time (j x) := fun h1 => by
    have h2 := hE.max_time_eq hj le_rfl hρ x
    rw [max_eq_left hx, max_eq_right (by linarith)] at h2
    linarith
  have h1 := Family.IsSliced.carry hE hj' (fun x hx => hx.trans (lt_add_one ρ).le) (by linarith)
    (by linarith) (fun y hy => hy) hw hC hK (hs.isSliced (by linarith) (by linarith))
  have h2 := Family.isImage_carry hw hE hC hK hG (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  have h3 (x) : (P₀.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m'.ends.withLimits x} 0 :=
    fun z hz L hL hF hi => hr x z hz L hL hF (hi.trans zero_le_one)
  have key {X : Bordism N N'} {m : X.Model} {R} {P : Family m.bundle Unit}
      (h : P.IsSliced m.ends R) : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R :=
    ⟨R, QuaternionBundle.Ends.slicedData_subset
      (fun _ hU => m.exists_time_pos (isClopenOnStrata hU)) (h.mem_slicedData ())⟩
  obtain ⟨f, hf, h5⟩ := ModTwoSlice.exists_boundary_eq_of_isKeptDatum (N := Sum.elim N N')
    (h := t) (P := P) (P' := P₀.carry hw hE hC hK) X.hasIndexStep one_lt_two
    (fun _ => m.exists_time_pos) hm hu
    ⟨hP.isCylindrical, key (hPs.isSliced hR hR), ht,
      fun x => (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩⟩
    ⟨hP₀.carry hw hE hC hK hj, key h1, fun g => Family.keeps_carry hw hE hC hK (t g) (hU g) (hk₀ g),
      fun x => (h2.isRegularTo_iff (fun _ => continuous_of_discreteTopology)
        (fun _ => continuous_of_discreteTopology) hj).2 (h3 x)⟩
  obtain ⟨f', hf', h6⟩ := ModTwoSlice.exists_boundary_eq_of_isKeptDatum (N := Sum.elim N N')
    (h := t') (P := P₀) (P' := P') X'.hasIndexStep one_lt_two (fun _ => m'.exists_time_pos) hm' hu
    ⟨hP₀, key (hs.isSliced (by linarith) one_pos), hk₀, h3⟩
    ⟨hP'.isCylindrical, key (hPs'.isSliced hR' hR'), ht',
      fun x => (hP'.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩⟩
  refine ⟨f + f', fun g x => congrArg₂ (· + ·) (hf g x) (hf' g x), ?_⟩
  have h7 (p q r : ZMod 2) : p + r = p + q + (q + r) := by
    revert p q r
    decide
  rw [map_add, ← h5, ← h6]
  exact funext fun x =>
    (h7 _ _ _).trans (congrArg (· + _) (congrArg (_ + ·) (h2.parity_eq hj x).symm))

/-- **Two data on one bordism**: the numbers are equal up to a boundary which the automorphisms
keep. -/
theorem IsSymmetry.exists_boundary_eq (hX : X.IsSymmetry U u) (hu : ∀ e, (u e).Detects)
    {c c' : ModTwoSlice.EndFunction (Sum.elim N N')} (hc : X.IsKeptCount U c)
    (hc' : X.IsKeptCount U c') : ∃ b : ModTwoSlice.EndFunction (Sum.elim N N'),
      (∀ g x, b (fun e => (u e).perm g (x e)) = b x) ∧
        c + c' = ModTwoSlice.EndFunction.boundary (endSign ι κ) b :=
  X.isIsomorphism_refl.exists_boundary_eq hX hX (fun _ _ _ => rfl) hu hc hc'

end Bordism

end FurtherProofs.Orbifold
