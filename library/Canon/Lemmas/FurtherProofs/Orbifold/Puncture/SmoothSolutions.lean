/-
Solutions on a four-orbifold without finitely many points which come from smooth ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Removable

/-!
# Smooth solutions on punctured four-orbifolds

Near the points which are left out there are no perturbations.  So a solution of the equation of
anti-self-duality without these points is gauge equivalent to a solution with them, on a bundle
which is the same as the given one off a neighbourhood of the points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.carry_of_isRelative`: **bundles
  which are the same near `C`**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.exists_isSolution`: **solutions
  without the points**.
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M'] [OrbifoldSpace I M'] [T2Space M']
  [MeasurableSpace M'] [BorelSpace M']
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type} [Finite κ] [Finite ι]
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M}

omit [Finite κ] [J.Boundaryless] [T2Space M'] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace M'] [BorelSpace M'] [MeasurableSpace E] [BorelSpace E] in
/-- **Connections without the points** are off `K` the same as some connections. -/
theorem exists_isConnection_eq (p : Puncture W' W j q K) {A' : M' → FormSpace}
    (hA' : F'.IsConnection A') : ∃ A, F.IsConnection A ∧ ∀ y, j y ∉ K → A' y = A (j y) := by
  have hq : Disjoint (range q) (interior K)ᶜ := disjoint_compl_right_iff_subset.2 <|
    range_subset_iff.2 fun i => mem_interior_iff_mem_nhds.2 (p.mem_nhds i)
  obtain ⟨χ, hχ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds (I := I)
    (finite_range q).isClosed isOpen_interior.isClosed_compl hq
  have hs := p.isBundleMap.symm p.isPositive
  refine ⟨fun x => χ x • (formMap (p.matrix (j.symm x))⁻¹ (p.turn (j.symm x)).symm.symm
    (A' (j.symm x)) + -formMap (p.matrix (j.symm x))⁻¹ (p.turn (j.symm x) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (p.shift (j.symm x))), ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩,
        fun y hy => ?_⟩
  · by_cases hx : x ∈ j.target
    · exact .smul (hχ.isSmoothFunctionAt x)
        ((hs.isSmoothAt_form hx (hA'.1.isSmoothAt _)).add (hs.isSmoothAt_shift hx))
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      rw [p.target_eq, notMem_compl_iff] at hx
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with x hx
      rw [hx, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, PiLp.add_apply, formMap_apply_eq, Quaternion.re_smul, Quaternion.re_add,
      hs.re_eq_zero, add_zero, re_apply_of_map_mul (by simp [p.isBundleMap.map_mul]),
      InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA'.2], smul_zero]
  · obtain ⟨h2, h3, h4⟩ := p.eq_of_notMem hy
    beta_reduce
    rw [h1.self_of_nhdsSet _ fun h => hy (interior_subset h), j.left_inv (p.source_eq ▸ mem_univ y),
      h2, h3, h4]
    simp

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ}
  {C : Set M}

omit [Finite κ] [J.Boundaryless] [T2Space M'] in
/-- **A bundle which is the same near `C`** has the same perturbations without the points. -/
theorem IsPulled.carry_of_isRelative {p : Puncture W' W j q K} (hP : p.IsPulled P' P)
    {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁} (h : F₁.IsRelative F C) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hCK : Disjoint C K) (hPC : P.IsWithin C)
    (p₁ : Puncture W' (h.ends W hWC) j q K) : p₁.IsPulled P' (h.carryFamily hC hPC) := by
  refine ⟨fun l _ => hP.metric_eq_one l, hP.metric_eq, fun l A x hx =>
    (h.isWithin_carryFamily hC hPC).term_eq_zero (fun h => disjoint_left.1 hCK h hx) l A,
    fun l A A' hA hA' hAA' y => ?_⟩
  obtain ⟨B, hB, hBA⟩ := p.exists_isConnection_eq hA'
  rw [hP.term_eq l hB hA' hBA]
  refine congrFun (h.term_carryFamily hC hPC hB hA (fun x hx => ?_) l).symm _
  have h2 := disjoint_left.1 hCK hx
  obtain ⟨y, rfl⟩ : ∃ y, j y = x := ⟨_, j.right_inv (p.mem_target h2)⟩
  exact (hBA y h2).symm.trans (hAA' y h2)

section Solutions

variable [∀ k, ConnectedSpace (N k).Slice] [∀ i, ConnectedSpace (N₀ i).Slice]
  {p : Puncture W' W j q K} (hP : p.IsPulled P' P) (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
  (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ i, (N₀ i).term.IsRegular)
  (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms))
  (hPc' : P'.IsCylindrical W') (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
  (hCK : Disjoint C K) (hPC : P.IsWithin C) {l : Λ} {A' : M' → FormSpace}
  (hA' : (P'.problem fun _ _ => ()).IsSolution (l, A'))
include hP h0 hN hN' ht hPc' hCK hA'

/-- **Solutions without the points** are gauge equivalent to solutions with them which have the same
limits, on a bundle which is the same near `C`. -/
theorem IsPulled.exists_isSolution_of_mem_near
    {B : ∀ k, {B // (Sum.elim N N₀ k).term.IsCritical B}} (hB : A' ∈ W'.near B) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F C)
      (p₁ : Puncture W' (h.ends W hWC) j q K) (A : M → FormSpace),
      ((h.carryFamily hC hPC).problem fun _ _ => ()).IsSolution (l, A) ∧
        (A ∈ (h.ends W hWC).near fun k => B (.inl k)) ∧ F'.IsGaugeEquivalent (p₁.pull A) A' := by
  obtain ⟨T₁, F₁, h, hW, p₁, A, ⟨hA, hAB⟩, hg⟩ := p.exists_isGaugeEquivalent_pull h0 hN hN' ht
    hA'.isField.1 hB
    (Family.IsAdapted.exists_isSolutionAfter hPc'.isAdapted hA'.isField.1 hA'.equation_eq_zero)
  have h₁ : F₁.IsRelative F C :=
    h.mono fun x hx hxK => disjoint_left.1 hCK hx (interior_subset hxK)
  exact ⟨T₁, F₁, h₁, p₁, A, ((hP.carry_of_isRelative h₁ hC hWC hCK hPC p₁).isSolution_iff hA.1).1
    (Family.isSolution_of_isGaugeEquivalent (F'.theory.isCondition_of_subsingleton fun _ _ => ())
      hA' ⟨p₁.isConnection_pull hA.1, (p₁.exists_norm_pull_le_iff hA.1).2 hA.2⟩ hg.symm), hAB, hg⟩

/-- **Solutions without the points** are gauge equivalent to solutions with them, on a bundle which
is the same near `C`. -/
theorem IsPulled.exists_isSolution {x} (hx : A' ∈ W'.withLimits x) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F C)
      (p₁ : Puncture W' (h.ends W hWC) j q K) (A : M → FormSpace),
      p₁.IsPulled P' (h.carryFamily hC hPC) ∧
        ((h.carryFamily hC hPC).problem fun _ _ => ()).IsSolution (l, A) ∧
          A ∈ (h.ends W hWC).withLimits (fun k => x (.inl k)) ∧
            F'.IsGaugeEquivalent (p₁.pull A) A' := by
  obtain ⟨A₀, R, hA₀, ⟨u, hu, hn⟩, hR⟩ := hx
  choose B hBx hB using hR
  obtain rfl : (fun k => ⟦B k⟧) = x := funext hBx
  have h1 : F'.gaugeTransform u A' ∈ W'.near B := ⟨A₀, R, hA₀, hn, hB⟩
  obtain ⟨T₁, F₁, h, p₁, A, hA, hAB, hg⟩ := hP.exists_isSolution_of_mem_near h0 hN hN' ht hPc' hC
    hWC hCK hPC (Family.isSolution_of_isGaugeEquivalent
      (F'.theory.isCondition_of_subsingleton fun _ _ => ()) hA'
      (isField_of_mem_near (hA'.isField.1.gaugeTransform hu) h1) ⟨u, hu, rfl⟩) h1
  exact ⟨T₁, F₁, h, p₁, A, hP.carry_of_isRelative h hC hWC hCK hPC p₁, hA,
    (h.ends W hWC).near_subset _ hAB, hg.trans (.symm ⟨u, hu, rfl⟩)⟩

end Solutions

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
