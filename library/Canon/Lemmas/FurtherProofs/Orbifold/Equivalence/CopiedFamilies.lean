/-
Copies of families of equations over orbifolds with a given perturbation on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.LivingFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily

/-!
# Copies of families with a given perturbation on the ends

A family of equations on a four-orbifold with ends has a copy on an equivalent one.  The perturbation
of the copy on the ends can be chosen.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_isOver`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {N : Type*} [TopologicalSpace N] [T2Space N] [OrbifoldSpace I' N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {C : Set M} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {E₀ : Type*} [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {κ : Type} {S : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε} {Q' : Perturbation F'} {R R' c : ℝ}

/-- **Copies with a given perturbation on the ends.**  Let the perturbation of a family which does
not change be that of the slices after the time `R`.  Then it may be chosen for the copy. -/
theorem QuaternionBundle.IsEquivalence.exists_isOver (h : F'.IsEquivalence F j U K)
    (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C ∧ W'.time x ≤ 0)
    (hj : ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {G : T'.Stretch} (hGK : ∀ x ∉ K, G.toFun x = 1) (hGs : ∀ x, IsStraight (G.toFun x))
    (hP : P.IsCylindricalAfter W c) (hG : ∀ x ∈ K, ∀ᶠ y in 𝓝 (j x), ∀ l, (P.metric l).toFun y = 1)
    (hPC : ∀ l, F.LivesOn C (P.term l)) (hQ : F.LivesOn C P.fixedTerm.toFun) (hR : 0 ≤ R)
    (hRc : R + 1 ≤ c) (hQR : ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
    (hQl : P.fixedTerm.IsLocalOver fun x => max R (W.time x))
    (hQR' : ∀ k, (W'.toEnd k).IsSliceTermAfter Q'.toFun R) (hQl' : Q'.IsLocalOver W'.time)
    (hR' : ∀ x ∈ Q'.support, R' ≤ W'.time x)
    (hPR : ∀ {x}, R' ≤ W'.time x → x ∉ K ∧ ∀ᶠ y in 𝓝 (j x), ∀ l, (P.metric l).toFun y = 1) :
    ∃ P' : Family F' Λ, P'.IsOver W' Q' ∧ P'.IsCylindricalAfter W' c ∧
      ∀ l, P'.IsCopyAt l P l j C G.toFun := by
  obtain ⟨P₁, h1, h2, h3⟩ := h.exists_isCopyAt hC (fun x hx => (hK x hx).1) hj
    (fun x hx => (hK x hx).2.trans (by linarith)) (by linarith) hGK hGs hP hG hQ hPC
  -- the perturbation which does not change
  have h4 : (P.fixedTerm.family Λ).IsCylindricalAfter W R :=
    ⟨fun _ _ => .one, False.elim, hQR, hQl, Empty.rec⟩
  obtain ⟨P₂, h5, h6, -⟩ := h.exists_isCopyAt hC (fun x hx => (hK x hx).1) hj
    (fun x hx => (hK x hx).2.trans hR) hR (G := 1) (fun _ _ => rfl) (fun _ => .one) h4
    (fun _ _ => .of_forall fun _ _ => rfl) hQ fun l => by rwa [P.fixedTerm.family_term]
  have h7 (l : Λ) (x : N) : (P₂.metric l).toFun x = 1 := ((h6 l).metric_eq x).trans (mul_one _)
  obtain ⟨P₃, h8, h9, h10, -⟩ := h5.exists_isOver_support_subset hR (R := R')
    (fun _ => .of_forall fun y l => h7 l y) hR' hQl' hQR'
  replace h9 := h9.mono hRc
  let P' : Family F' Λ :=
    { metric := P₁.metric
      isSmoothFamily_metric := P₁.isSmoothFamily_metric
      core := P₃.core ∪ P₁.core
      isCompact_core := P₃.isCompact_core.union P₁.isCompact_core
      metric_eq_one := fun l {_} hx => P₁.metric_eq_one l fun h => hx (.inr h)
      fixedTerm := P₃.fixedTerm
      Index := P₃.Index ⊕ P₁.Index
      localTerm := Sum.elim P₃.localTerm P₁.localTerm
      hasCompactDomain := Sum.rec P₃.hasCompactDomain P₁.hasCompactDomain
      support_subset := Sum.rec (fun m => (P₃.support_subset m).trans subset_union_left)
        fun m => (P₁.support_subset m).trans subset_union_right
      coefficient := Sum.elim P₃.coefficient P₁.coefficient
      contDiff_coefficient := Sum.rec P₃.contDiff_coefficient P₁.contDiff_coefficient }
  have h11 : P'.IsCylindricalAfter W' c := ⟨h1.isStraight, fun hx => hx.elim (h9.time_le ·)
    (h1.time_le ·), h9.isSliceTermAfter, h9.isLocalOver,
      Sum.rec h9.isLocalOver_localTerm h1.isLocalOver_localTerm⟩
  refine ⟨P', ⟨h11.isCylindrical, h8.fixedTerm_eq, fun l x hx => ?_⟩, h11, fun l =>
    (h2 l).congr ⟨rfl, fun A' hA' => funext fun x => ?_⟩⟩
  · obtain ⟨h12, h13⟩ := hPR (closure_minimal hR' (isClosed_le continuous_const
      W'.isEndSystem.contMDiff.continuous) hx)
    filter_upwards [(h.continuous.tendsto x).eventually h13,
      h.isCompact.isClosed.isOpen_compl.mem_nhds h12] with y hy hy'
    rw [show (P'.metric l).toFun y = _ from (h2 l).metric_eq y, hy, hGK y hy', one_mul]
  · obtain ⟨A, rfl⟩ := h.carry.surjective A'
    have hA := h.isConnection_carry.1 hA'
    have h12 : P₃.term l (h.carry A) x = P₁.fixedTerm.toFun (h.carry A) x := by
      rw [(h10 l).2 _ hA', (h6 l).term_eq x hA' hA fun x hx => h.carry_eq fun h' => (hK x h').1 hx,
        P.fixedTerm.family_term, h3 A hA]
    show P₃.fixedTerm.toFun (h.carry A) x + ∑ m : P₃.Index ⊕ P₁.Index, _ = _
    rw [Fintype.sum_sum_type, ← add_assoc]
    exact congrArg (· + _) h12

end FurtherProofs.Orbifold
