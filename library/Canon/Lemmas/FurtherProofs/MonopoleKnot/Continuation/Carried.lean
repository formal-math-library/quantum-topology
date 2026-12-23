/-
Single equations and their continuation maps on the other side of an isomorphism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Transport

/-!
# Equations on the other side of an isomorphism

An isomorphism of spin-c structures over two four-manifolds with the same ends carries the monopoles
of an equation to those of the equation which corresponds to it, with the same limits.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.keeps`: allowed limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.HasSign.isMapOf`: continuation maps.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot
open Continuation (slices)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum} {W : S.Continuation N N'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [T2Space M'] [SigmaCompactSpace M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {F : S'.Transport S} {W' : S'.Continuation N N'} {θ : ∀ k, (slices N N' k).Slice → Circle}
  {C : Set (N.CriticalClass × N'.CriticalClass)}

open Continuation in
/-- **Monopoles on the other side** of an isomorphism have the same limits and the same
dimension. -/
theorem Transport.IsFlat.isSolution_carry (h : F.IsFlat W' W θ) {Q' : Equation T'} {Q : Equation T}
    (hQ : F.Relates Q' Q) {v : M → PairSpace} {a : N.CriticalClass} {b : N'.CriticalClass} {j : ℤ}
    (hvx : v ∈ withLimits W.toEnd (limits a b)) (hv : (S.problem Q).IsSolution ((), v))
    (hd : (S.problem Q).HasDimension ((), v) j) :
    F.carry v ∈ withLimits W'.toEnd (limits a b) ∧
      (S'.problem Q').IsSolution ((), F.carry v) ∧
        (S'.problem Q').HasDimension ((), F.carry v) j := by
  let e := (F.transfer (P' := S'.problem Q') (P := S.problem Q) (fun _ => hQ.metric_eq_one)
    (fun _ => hQ.metric_eq) fun _ _ => hQ.term_eq).isomorphism
  exact ⟨(h.carry_mem_withLimits_iff hv.isField.1).2 hvx, (e.isSolution_iff _ _).2 hv,
    (e.hasDimension_iff hv).2 hd⟩

/-- **Equations on the other side** of an isomorphism keep the allowed limits. -/
theorem Transport.IsFlat.keeps (h : F.IsFlat W' W θ) {Q' : Equation T'} {Q : Equation T}
    (hQ : F.Relates Q' Q) (hk : W'.Keeps C Q') : W.Keeps C Q := by
  let e := (F.transfer (P' := S'.problem Q') (P := S.problem Q) (fun _ => hQ.metric_eq_one)
    (fun _ => hQ.metric_eq) fun _ _ => hQ.term_eq).isomorphism
  refine ⟨fun {v x} hv hvx hx hA => ?_, fun {v a b} hvx hv hd => ?_⟩
  · have h1 (k) := (slices N N' k).gaugeField_mem_allowed_iff (h.mem_gaugeGroup k) (x := x k)
    exact (h1 (.inr ())).1 (hk.mem_allowed ((e.isSolution_iff _ _).2 hv)
      ((h.isAsymptotic_carry_iff (fun k => (hx k).smooth) fun _ => rfl).2 hvx)
      (fun k => (hx k).gaugeField (slices N N' k).isTame (slices N N' k).field_ne_zero
        (SeibergWitten.contMDiff_direction _ _ (slices N N' k).contMDiff_field
          (slices N N' k).field_ne_zero) (h.mem_gaugeGroup k)) ((h1 (.inl ())).2 hA))
  · have ⟨h1, h2, h3⟩ := h.isSolution_carry hQ hvx hv hd
    exact hk.mem h1 h2 h3

/-- **Continuation maps on the other side** of an isomorphism. -/
theorem Transport.HasSign.isMapOf {χ : ℤˣ} (hχ : F.HasSign W' W χ) (h : F.IsFlat W' W θ)
    {Q' : Equation T'} {P : S.Family Unit} {B' : Set (M' → PairSpace)} {B : Set (M → PairSpace)} {f}
    (hQ : F.Relates Q' (P.equation ())) (hP : P.IsOver W) (hB : ∀ η ∈ B, S.IsForm η)
    (hB' : ∀ η ∈ B', ∃ ζ ∈ B, ∀ x, η x = F.value x (ζ (F.map x))) (hf : W'.IsMapOf Q' B' f) :
    W.IsMapOf (P.equation ()) B (χ • f) := by
  obtain ⟨P', hr, hP', ⟨η, hη, hη'⟩, rfl⟩ := hf
  obtain ⟨ζ, hζ, hζη⟩ := hB' η hη
  let P₁ := P.addForm (contDiff_const (c := 1)) (hB ζ hζ)
  have hP₁ : P₁.IsOver W := ⟨hP.posDef, hP.exists_endTerm, hP.isInner, hP.disjoint⟩
  have h1 (v x) : P₁.term () v x = P.term () v x + ζ x :=
    (P.addForm_term (contDiff_const (c := 1)) (hB ζ hζ) () v x).trans (by rw [one_smul])
  have hc : F.Carries P' P₁ := ⟨fun _ => (congrArg Equation.metric hη').trans hQ.metric_eq_one,
    fun _ => hQ.metric_eq, fun _ u x hu => by
      have h2 := congrFun (congrFun (congrArg Equation.term hη') (F.carry u)) x
      rw [h1, map_add, ← hζη]
      exact h2.trans (congrArg (· + η x) (hQ.term_eq x hu))⟩
  refine ⟨P₁, h.isRegularOver hP₁ hc hr, hP₁,
    ⟨ζ, hζ, congrArg (Equation.mk _) (funext fun v => funext (h1 v))⟩, ?_⟩
  rw [hχ _ _ hc, smul_smul, Int.units_mul_self, one_smul]

end FurtherProofs.MonopoleKnot.SpincBundle
