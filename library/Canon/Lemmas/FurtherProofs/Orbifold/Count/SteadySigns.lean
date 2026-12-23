/-
Signs of operators over orbifolds whose further unknowns and equations do not change with the
metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SameBorder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoincidingSigns

/-!
# Signs of operators with steady borders over orbifolds

The metric of a four-orbifold changes smoothly, and the perturbation stays what it is.  Consider
invertible operators which contain the linearised equations at one connection for these data and
have the same further unknowns and equations.  Their signs are all the same.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.sign_eq_of_haveSameBorder`: **the
  signs**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (HaveSameBorder ImaginaryForm corner)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {Q : Perturbation F} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace} {C : ℝ≥0}

/-- **The signs of operators** with the same further unknowns and equations. -/
theorem QuaternionBundle.Ends.SignSystem.sign_eq_of_haveSameBorder (σ : W.SignSystem Q r d o₀)
    {P : Λ → Family F Unit} (hP : ∀ l, (P l).IsOver W Q)
    (hG : MetricFrame.IsSmoothFamily fun l => (P l).metric ()) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ l, ∀ x ∉ K, ((P l).metric ()).toFun x = 1) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) (hAx : A ∈ W.withLimits x)
    (hP' : ∀ l l', (P l).term () = (P l').term ()) {p q : ℕ}
    {S : Λ → F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} (hS : ∀ l l', HaveSameBorder (S l) (S l'))
    (hSP : ∀ l, corner (S l) = (P l).operator () A) (hi : ∀ l, (S l).IsInvertible) (l l' : Λ) :
    (σ.signs (hP l) x).sign ⟨((), A), hAx⟩ (S l) =
      (σ.signs (hP l') x).sign ⟨((), A), hAx⟩ (S l') := by
  -- the data as one family
  let R : Family F Λ :=
    { metric := fun l => (P l).metric ()
      isSmoothFamily_metric := hG
      core := K ∪ (P 0).core
      isCompact_core := hK.union (P 0).isCompact_core
      metric_eq_one := fun l {x} hx => hGK l x fun h => hx (.inl h)
      fixedTerm := (P 0).fixedTerm
      Index := (P 0).Index
      localTerm := (P 0).localTerm
      hasCompactDomain := (P 0).hasCompactDomain
      support_subset := fun m => ((P 0).support_subset m).trans subset_union_right
      coefficient := fun m _ => (P 0).coefficient m ()
      contDiff_coefficient := fun _ => contDiff_const }
  have hR : R.IsOver W Q :=
    ⟨⟨fun l => (hP l).isStraight (), (hP 0).isAdapted, (hP 0).exists_isLocalOver⟩,
      (hP 0).fixedTerm_eq, fun l => (hP l).eventually_eq_one ()⟩
  have hRP (l : Λ) : R.AgreesAt l (P l) () := ⟨rfl, hP' 0 l⟩
  have h1 (l : Λ) : corner (S l) = R.operator l A :=
    (hSP l).trans ((hRP l).coincidesAt.operator_eq hC A).symm
  have h2 : Continuous S := HaveSameBorder.continuous hS
    ((R.continuous_operator hA hC).congr fun l => (h1 l).symm)
  let f (l : Λ) : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x} := ⟨(l, A), hAx⟩
  have hf : Continuous f := LipschitzWith.continuous (K := 1) fun t s => by
    rw [ENNReal.coe_one, one_mul]
    exact max_le le_rfl ((T.sectionDist_self A).trans_le zero_le)
  have h3 : IsLocallyConstant fun l => (σ.signs hR x).sign (f l) (S l) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun l => ((hf.prodMk h2).continuousAt.eventually
      ((σ.signs hR x).eventually_sign_eq (h1 l) (hi l))).mono fun l' h => h (h1 l')
  rw [← σ.sign_eq hR (hP l) (hRP l) x hAx, ← σ.sign_eq hR (hP l') (hRP l') x hAx]
  exact h3.apply_eq_of_preconnectedSpace l l'

end FurtherProofs.Orbifold
