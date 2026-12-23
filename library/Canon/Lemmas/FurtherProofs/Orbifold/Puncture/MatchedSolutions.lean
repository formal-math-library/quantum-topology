/-
Regular solutions over punctured four-orbifolds which tend to given connections at the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SolutionPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SameLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds

/-!
# Regular solutions over punctured four-orbifolds and their limits

Let a regular solution over a four-orbifold tend to given connections at the ends.  Without finitely
many points it is gauge equivalent to a regular solution which tends to the same connections at the
old ends, and conversely.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsRegularSolution`: such solutions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.exists_isRegularSolution_pull`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.exists_isRegularSolution`
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace M'] [OrbifoldSpace I M'] [MeasurableSpace M'] [BorelSpace M']
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type} {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {W : F.Ends N ε} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ} {l : Λ}
  {x : ∀ k, (N k).CriticalClass} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : M → FormSpace}

variable (W P l x B A) in
/-- The connection `A` is a regular solution with the parameter `l`.  At the ends it tends to the
connections `B`, and its limits have the classes `x`. -/
structure IsRegularSolution : Prop where
  isSolution : (P.problem fun _ _ => ()).IsSolution (l, A)
  isRegular : (P.problem fun _ _ => ()).IsRegular (l, A)
  mem_withLimits : A ∈ W.withLimits x
  isAsymptotic : W.IsAsymptotic A B

/-- The ends in another order. -/
theorem IsReindexed.isRegularSolution_iff {κ' : Type} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
    {V : F.Ends N' ε'} {e : κ' ≃ κ} (h : V.IsReindexed W e) {x' : ∀ k, (N' k).CriticalClass}
    (hx : ∀ k, HEq (x' k) (x (e k))) {B' : ∀ k, (N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, HEq (B' k) (B (e k))) :
    V.IsRegularSolution P l x' B' A ↔ W.IsRegularSolution P l x B A :=
  ⟨fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, (h.withLimits_eq hx).subset h3, (h.isAsymptotic_iff hB).1 h4⟩, fun ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, (h.withLimits_eq hx).superset h3, (h.isAsymptotic_iff hB).2 h4⟩⟩

/-- Gauge equivalent connections with limits. -/
theorem IsRegularSolution.of_isGaugeEquivalent [T2Space M] [Finite κ] (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).IsMorse) (hA : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hr : (P.problem fun _ _ => ()).IsRegular (l, A)) (hx : A ∈ W.withLimits x) {A' : M → FormSpace}
    (h : F.IsGaugeEquivalent A A') (hB : W.IsAsymptotic A' B) :
    W.IsRegularSolution P l x B A' := by
  have hc := F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()
  obtain ⟨h1, B', -, rfl, h2⟩ := exists_isCritical_of_isSolution hP hc hN hA hx h hB
  exact ⟨h1, hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem hc) hA.isField h1.isField h,
    W.near_subset _ h2, hB⟩

namespace Puncture.IsPulled

variable [T2Space M] [SigmaCompactSpace M] [T2Space M'] [SigmaCompactSpace M'] [Finite κ] [Finite ι]
  [FiniteDimensional ℝ Λ] {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} {p : Puncture W' W j q K}
  (hP : p.IsPulled P' P) (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) (hN : ∀ k, (N k).IsMorse)
  (hN' : ∀ i, (N₀ i).IsMorse)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hPc : P.IsCylindrical W) (hPc' : P'.IsCylindrical W')
include hP h0 hN hN' hM hPc hPc'

/-- **Regular solutions** are regular without the points and tend to the same connections at the old
ends, after a gauge transformation. -/
theorem exists_isRegularSolution_pull (h : W.IsRegularSolution P l x B A) :
    ∃ (A' : M' → FormSpace) (y : ∀ i, (N₀ i).CriticalClass)
      (C : ∀ i, (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), F'.IsGaugeEquivalent (p.pull A) A' ∧
        W'.IsRegularSolution P' l (Sum.rec x y) (Sum.rec B C) A' := by
  have hNM : ∀ k, (Sum.elim N N₀ k).IsMorse := Sum.rec hN hN'
  have := fun k => (hN k).connectedSpace
  have := fun k => (hNM k).connectedSpace
  have hA := h.isSolution.isField.1
  -- the limits without the points
  obtain ⟨-, B₁, hB₁, -, hAB⟩ := exists_isCritical_of_isSolution hPc
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hN h.isSolution h.mem_withLimits (.refl A)
    h.isAsymptotic
  obtain ⟨u, hu, A₁, hA₁, hA₁B, δ, hδ, hd⟩ := W.exists_orderSize_sub_le_exp_of_mem_near
    (fun k => (hN k).isRegular) hA hAB
    (hPc.isAdapted.exists_isSolutionAfter hA h.isSolution.equation_eq_zero)
  obtain ⟨C, hC⟩ := hd 1
  have hA₂ := hA.gaugeTransform hu
  obtain ⟨r, hr⟩ := p.exists_pull_mem_near h0
  have h1 := hr B₁ _ δ C 1 hA₂ hδ fun k z hz => by
    have h2 := (exists_norm_le_of_exp (hA₂.1.sub hA₁.1) hδ hC).1 ((W.endAt k).map z)
    rwa [hA₁B k z.1 z.2 hz, W.time_map k (one_pos.trans hz)] at h2
  -- the solution without the points
  obtain ⟨y, hy⟩ := p.exists_pull_mem_withLimits h0
  have h2 := (hP.isSolution_iff hA).2 h.isSolution
  have h3 : F'.IsGaugeEquivalent (p.pull A) (p.pull (F.gaugeTransform u A)) :=
    p.isBundleMap.isGaugeEquivalent p.source_eq ⟨u, hu, rfl⟩
  have h4 := Family.isSolution_of_isGaugeEquivalent
    (F'.theory.isCondition_of_subsingleton fun _ _ => ()) h2
    (isField_of_mem_near (p.isConnection_pull hA₂) h1) h3
  obtain ⟨v, hv, h5⟩ := exists_isAsymptotic_of_mem_near (fun k => (hNM k).isRegular) h4.isField.1 h1
    (hPc'.isAdapted.exists_isSolutionAfter h4.isField.1 h4.equation_eq_zero)
  have h6 : (fun k => (Sum.rec B₁ r k : {B // (Sum.elim N N₀ k).term.IsCritical B}).1) =
      Sum.rec B fun i => (r i).1 := funext (Sum.rec hB₁ fun _ => rfl)
  have h7 := h3.trans ⟨v, hv, rfl⟩
  exact ⟨_, y, _, h7, .of_isGaugeEquivalent hPc' hNM h2
    ((hP.isRegular_iff h0 (fun k => (hN k).isRegular) (fun i => (hN' i).isRegular) hM hPc hPc'
      h.isSolution h.mem_withLimits).2 h.isRegular) ((hy _ _ hA).1 h.mem_withLimits) h7 (h6 ▸ h5)⟩

/-- **Regular solutions without the points** are regular with them and tend to the same connections
at the old ends, on a bundle which is the same near `C` and after a gauge transformation. -/
theorem exists_isRegularSolution
    (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms)) {C : Set M}
    (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C) (hCK : Disjoint C K) (hPC : P.IsWithin C)
    {x B} {A' : M' → FormSpace} (hA' : W'.IsRegularSolution P' l x B A') :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F C)
      (p₁ : Puncture W' (h.ends W hWC) j q K) (A : M → FormSpace),
      F'.IsGaugeEquivalent (p₁.pull A) A' ∧ (h.ends W hWC).IsRegularSolution
        (h.carryFamily hC hPC) l (fun k => x (.inl k)) (fun k => B (.inl k)) A := by
  have hNM : ∀ k, (Sum.elim N N₀ k).IsMorse := Sum.rec hN hN'
  have := fun k => (hN k).connectedSpace
  have := fun k => (hN' k).connectedSpace
  have hc := F'.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()
  obtain ⟨-, B₁, hB, rfl, hAB⟩ := exists_isCritical_of_isSolution hPc' hc hNM hA'.isSolution
    hA'.mem_withLimits (.refl A') hA'.isAsymptotic
  obtain ⟨T₁, F₁, h, p₁, A, hA, hAB₁, hg⟩ := hP.exists_isSolution_of_mem_near h0
    (fun k => (hN k).isRegular) (fun i => (hN' i).isRegular) ht hPc' hC hWC hCK hPC hA'.isSolution
    hAB
  have hPc₁ := hPc.carry_of_isRelative h hC hPC hWC
  obtain ⟨v, hv, h1⟩ := exists_isAsymptotic_of_mem_near (fun k => (hN k).isRegular) hA.isField.1
    hAB₁ (hPc₁.isAdapted.exists_isSolutionAfter hA.isField.1 hA.equation_eq_zero)
  have h2 := hP.carry_of_isRelative h hC hWC hCK hPC p₁
  have h3 := (h.ends W hWC).near_subset _ hAB₁
  have h4 : (h.carryFamily hC hPC).problem (fun _ _ => ()) |>.IsRegular (l, A) :=
    (h2.isRegular_iff h0 (fun k => (hN k).isRegular) (fun i => (hN' i).isRegular) hM hPc₁ hPc' hA
      h3).1 (hA'.isRegular.of_isGaugeEquivalent (P'.isGaugeInvariant_problem hc)
        hA'.isSolution.isField ((h2.isSolution_iff hA.isField.1).2 hA).isField hg.symm)
  exact ⟨T₁, F₁, h, p₁, _,
    .trans (.symm (p₁.isBundleMap.isGaugeEquivalent p₁.source_eq ⟨v, hv, rfl⟩)) hg,
    .of_isGaugeEquivalent hPc₁ hN hA h4 h3 ⟨v, hv, rfl⟩ ((funext fun k => hB (.inl k)) ▸ h1)⟩

end Puncture.IsPulled

end FurtherProofs.Orbifold.QuaternionBundle.Ends
