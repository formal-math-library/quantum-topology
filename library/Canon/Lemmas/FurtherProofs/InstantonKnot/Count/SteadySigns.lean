/-
Signs of operators whose further unknowns and equations do not change with the metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.MetricSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SameBorder

/-!
# Signs of operators with steady borders

The metric of a four-manifold changes smoothly, and the perturbation stays what it is.  Consider
invertible operators which contain the linearised equations at one connection for these data and
have the same further unknowns and equations.  Their signs are all the same.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_isOver`: the metrics of data form a family.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.sign_eq_of_haveSameBorder`: **the
  signs**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {Q : Perturbation F} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Family F Unit} (hP : ∀ l, (P l).IsOver W Q)
  (hG : MetricFrame.IsSmoothFamily fun l => (P l).metric ()) {K : Set M} (hK : IsCompact K)
  (hGK : ∀ l, ∀ x ∉ K, ((P l).metric ()).toFun x = 1)
  (hGQ : ∀ l, ∀ x ∈ closure Q.support, ∀ᶠ z : Λ × M in 𝓝 (l, x), ((P z.1).metric ()).toFun z.2 = 1)
include hP hG hK hGK hGQ

/-- **The metrics of the data `P l`** form a family without further perturbations. -/
theorem Family.exists_isOver : ∃ P₀ : Family F Λ, P₀.IsOver W Q ∧
    ∀ l, P₀.metric l = (P l).metric () ∧ P₀.term l = Q.toFun := by
  have hQ (l : Λ) {x : M} (hx : x ∈ closure Q.support) :
      ∀ᶠ y in 𝓝 x, ((P l).metric ()).toFun y = 1 :=
    ((Continuous.prodMk_right l).tendsto x).eventually (hGQ l x hx)
  let P₀ : Family F Λ :=
    { metric := fun l => (P l).metric ()
      isSmoothFamily_metric := hG
      core := K
      isCompact_core := hK
      metric_eq_one := fun l {x} => hGK l x
      fixedTerm := Q
      Index := Empty
      localTerm := Empty.elim
      hasCompactDomain := Empty.rec
      support_subset := Empty.rec
      coefficient := Empty.elim
      contDiff_coefficient := Empty.rec
      isSeparated := fun l x => by
        by_cases hx : x ∈ closure Q.support
        · refine .inl ?_
          filter_upwards [hGQ l x hx, (hQ l hx).prod_inr_nhds l] with z h1 h2 using h1.trans h2.symm
        · have h1 : ∀ᶠ y in 𝓝 x, y ∉ closure Q.support := isClosed_closure.isOpen_compl.mem_nhds hx
          exact .inr ((h1.prod_inr_nhds l).mono fun z hz =>
            ⟨fun h => hz (subset_closure h), Empty.rec⟩) }
  have h0 := hP 0
  refine ⟨P₀, ⟨⟨fun l => (hP l).posDef (), ?_, ?_⟩, rfl, hQ⟩, fun l => ⟨rfl, ?_⟩⟩
  · have h := h0.isAdapted
    rwa [Family.IsAdapted, h0.fixedTerm_eq] at h
  · obtain ⟨r, h1, -⟩ := h0.exists_isLocalOver
    rw [h0.fixedTerm_eq] at h1
    exact ⟨r, h1, Empty.rec⟩
  · exact funext fun A => funext fun x => add_zero _

variable [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ Λ] {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace} {C : ℝ≥0}

/-- **The signs of operators** with the same further unknowns and equations. -/
theorem QuaternionBundle.Ends.SignSystem.sign_eq_of_haveSameBorder (σ : W.SignSystem Q r d o₀)
    (hA : F.theory.IsField A) (hC : F.imaginaryForms.IsEmbedded C) (hAx : A ∈ W.withLimits x)
    (hP' : ∀ l l', (P l).term () = (P l').term ()) {p q : ℕ}
    {S : Λ → F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} (hS : ∀ l l', HaveSameBorder (S l) (S l'))
    (hSP : ∀ l, corner (S l) = (P l).operator () A) (hi : ∀ l, (S l).IsInvertible) (l l' : Λ) :
    (σ.signs (hP l) x).sign ⟨((), A), hAx⟩ (S l) =
      (σ.signs (hP l') x).sign ⟨((), A), hAx⟩ (S l') := by
  obtain ⟨P₀, h₀, h⟩ := Family.exists_isOver hP hG hK hGK hGQ
  have h1 : Continuous fun l => corner (S l) :=
    (Family.continuous_operator_of_metric_eq hA hC (fun l => (h l).1)
      (fun l l' => (h l).2.trans (h l').2.symm) hP').congr fun l => (hSP l).symm
  exact σ.sign_eq_of_continuousOn hA hC hAx h₀ hP (m := fun _ => ()) (fun l => (h l).1.symm)
    isPreconnected_univ (HaveSameBorder.continuous hS h1).continuousOn (fun l _ => hSP l)
      (fun l _ => hi l) trivial trivial

end FurtherProofs.InstantonKnot
