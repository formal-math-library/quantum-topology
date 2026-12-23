/-
Generic conditions on the solutions of Seiberg-Witten equations without parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.RegularZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FurtherParameters

/-!
# Generic conditions

Conditions on the monopoles of one metric and perturbation may depend on parameters, although the
equations do not.  Let the monopoles be regular, and let the conditions take all values to first
order if some further parameters vary.  Then the problem is regular for generic values of the
further parameters, as far as the dimension is at most one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.surjective_comp`: conditions which take all
  values to first order.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isGδ_constant`: generic parameters.
-/

open scoped Manifold ContDiff
open Function MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

section Comp

variable {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : S.Family Λ'} {f : Λ → Λ'}
  {hf : ContDiff ℝ ∞ f} {C : Λ → (M → PairSpace) → Φ} {z : Λ × (M → PairSpace)}
  {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
  (hL : ((P.comp hf).problem C).IsLinearization z L)
include hL

/-- The linearised problem in the direction of parameters on which the equations do not depend. -/
theorem linearization_comp_apply {l : Λ} (hl : ∀ s : ℝ, f (z.1 + s • l) = f z.1) {b : Φ}
    (h : HasDerivAt (fun s : ℝ => C (z.1 + s • l) z.2) b 0) : L (l, 0) = (0, b) := by
  have h1 := hL l 0 0 .zero
  have h2 (s : ℝ) : s • (fun _ : M => S.theory.inclusion 0) = 0 := by
    funext q
    exact (congrArg (s • ·) (map_zero _)).trans (smul_zero s)
  refine Prod.ext (Lp.ext ?_) (h1.2.unique (h.congr_of_eventuallyEq (.of_forall fun s => ?_)))
  · filter_upwards [h1.1, Lp.coeFn_zero PairSpace 2 T.volume] with q h3 h4
    let F (l' : Λ') (w : M → PairSpace) : PairSpace := (P.problem fun _ _ => ()).equation
      (l', z.2 + w) q + S.theory.fixing (P.metric (f z.1)) z.2 w q
    exact (h3.unique ((hasDerivAt_const (0 : ℝ) (F (f z.1) 0)).congr_of_eventuallyEq
      (.of_forall fun s => congrArg₂ F (hl s) (h2 s)))).trans h4.symm
  · exact congrArg (C (z.1 + s • l)) ((congrArg (z.2 + ·) (h2 s)).trans (add_zero z.2))

/-- **Conditions which take all values** to first order if those parameters vary on which the
equations do not depend. -/
theorem surjective_comp {π : Λ →L[ℝ] Λ'} (hπ : ∀ m, f (z.1 + m) = f z.1 + π m) (hπs : Surjective π)
    {L₀ : Λ' × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (h0 : (P.problem fun _ _ => ()).IsLinearization (f z.1, z.2) L₀) (hs : Surjective L₀)
    (h : ∀ b, ∃ l, π l = 0 ∧ HasDerivAt (fun s : ℝ => C (z.1 + s • l) z.2) b 0) :
    Surjective L := by
  rintro ⟨a, b⟩
  obtain ⟨⟨m, J⟩, hJ⟩ := hs (a, ())
  obtain ⟨m, rfl⟩ := hπs m
  have h1 : ((P.comp hf).problem fun _ _ => ()).IsLinearization z
      ((ContinuousLinearMap.fst ℝ _ Φ ∘L L).prod 0) :=
    fun l J w hJ => ⟨(hL l J w hJ).1, hasDerivAt_const _ _⟩
  have h2 := h0.comp (Λ' := Λ) (f := f) (l' := z.1) hπ
  have h3 : (L (m, J)).1 = a :=
    (congrArg Prod.fst (DFunLike.congr_fun (h1.eq h2) (m, J))).trans (congrArg Prod.fst hJ)
  obtain ⟨l, hl, hlb⟩ := h (b - (L (m, J)).2)
  refine ⟨(l + m, J), ?_⟩
  have h4 : L (l + m, J) = L (l, 0) + L (m, J) := by rw [← map_add, Prod.mk_add_mk, zero_add]
  rw [h4, linearization_comp_apply hL (fun s => by rw [hπ, map_smul, hl, smul_zero, add_zero]) hlb]
  exact Prod.ext ((zero_add _).trans h3) (sub_add_cancel _ _)

end Comp

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

/-- **Generic values of further parameters** `x`: the problem is regular at solutions where the
equations are regular and the conditions take all values to first order if `x` varies, too. -/
theorem exists_isGδ_constant (hE : finrank ℝ E = 4) {P : S.Family Unit} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : Λ × X → (M → PairSpace) → Φ}
    (hP : (P.constant (Λ × X)).HasRegularEnds W C) : ∃ G : Set X, IsGδ G ∧ Dense G ∧
      ∀ x ∈ G, ∀ z, ((P.constant Λ).problem fun l => C (l, x)).IsSolution z →
        (∃ a, z.2 ∈ withLimits W.toEnd a) →
          ∀ L₀, (P.problem fun _ _ => ()).IsLinearization ((), z.2) L₀ → Surjective L₀ →
            (∀ b, ∃ m : Λ × X, HasDerivAt (fun s : ℝ => C ((z.1, x) + s • m) z.2) b 0) →
              ∀ L, ((P.constant Λ).problem fun l => C (l, x)).IsLinearization z L →
                L.IsFredholm → L.toLinearMap.index ≤ 1 → Surjective L := by
  obtain ⟨G, hG, hGd, h⟩ := hP.exists_isGδ_surjective hE
  refine ⟨G, hG, hGd, fun x hx z hz hza L₀ h0 hs hb L hL hF hi => ?_⟩
  have hz' : ((P.constant (Λ × X)).problem C).IsSolution ((z.1, x), z.2) := ⟨hz.1, hz.2, hz.3⟩
  obtain ⟨L', hL'⟩ := W.exists_isLinearization hP.isRegular hP.hasEnds hz' hP.isCondition
  exact h x hx z hz' hza ⟨L', hL', surjective_comp (f := fun _ => ()) (hf := contDiff_const)
    (π := 0) hL' (fun _ => rfl) (fun _ => ⟨0, rfl⟩) h0 hs fun b => (hb b).imp fun m hm =>
      ⟨rfl, hm⟩⟩ L hL hF hi

end FurtherProofs.MonopoleKnot.SpincBundle.Family
