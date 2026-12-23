/-
Glued operators and their signs in the frames of a longer neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedGlueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StretchedSigns

/-!
# Glued operators in the frames of another metric

A neck is longer for another metric of the manifold.  The linearised equations in the frames of both
metrics correspond, and so do operators which are glued from the same halves.  Their signs are the
same.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.frameJets`,
  `FurtherProofs.InstantonKnot.Family.frameValues`: sections in the frames of another metric.

## Main results

* `FurtherProofs.InstantonKnot.Family.operator_stretch`: the linearised equation.
* `FurtherProofs.InstantonKnot.Family.carried_glued`: glued operators.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.sign_stretch_glued`: their signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G : T.Stretch} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) {C : Set M}
  (hC : IsCompact C) (hG : ∀ x ∉ C, G.toFun x = 1)

namespace Family

/-- The equations of the family correspond to those in the frames of the metric `G`. -/
private def frameTransfer :
    (P.problem fun _ _ => ()).Transfer ((P.stretch hC hG).problem fun _ _ => ()) :=
  (P.isImage_stretch (c := fun _ _ => ()) (c' := fun _ _ => ()) hC hG fun _ _ => rfl).transfer
    P.continuous_metric (P.stretch hC hG).continuous_metric

/-- One-forms of class `L²_1` in the frames of the metric `G`. -/
def frameJets : F.imaginaryForms.jets ≃L[ℝ] (F.stretch G).imaginaryForms.jets :=
  (P.frameTransfer hC hG).jets

/-- Square integrable values in the frames of the metric `G`. -/
def frameValues :
    Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 (T.stretch G).volume :=
  (P.frameTransfer hC hG).values 0

/-- One-forms do not change where the metric does not change. -/
theorem exists_isJet_frameJets {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) : ∃ w', (F.stretch G).imaginaryForms.IsJet
      (P.frameJets hC hG J).1 w' ∧ ∀ x, G.toFun x = 1 → w' x = w x := by
  refine ⟨_, ((P.frameTransfer hC hG).isJet_iff J w).2 hJ, fun x hx => toForm.injective ?_⟩
  have h := F.isEquivalence_stretch hC hG
  have h1 (A : M → FormSpace) : h.carry A x = A x := by
    rw [QuaternionBundle.carry_stretch F hC hG, MetricFrame.Stretch.components_of_eq_one _ _ hx]
  have h2 := (h1 fun _ => toForm (w x)).symm.trans (h.carry_apply _ x)
  have h3 := (h1 0).symm.trans (h.carry_apply _ x)
  refine (h.toForm_variation x (w x)).trans ?_
  simp only [Pi.zero_apply, map_zero, zero_add] at h3
  rw [← h3, add_zero] at h2
  exact h2.symm

/-- Self-dual forms and functions do not change. -/
theorem coeFn_frameValues (f : Lp (ImaginaryForm 4) 2 T.volume) :
    P.frameValues hC hG f =ᵐ[T.volume] f := by
  refine ((P.frameTransfer hC hG).ae_iff (fun x => P.frameValues hC hG f x = f x)).1 ?_
  filter_upwards [(P.frameTransfer hC hG).coeFn_values 0 f] with x hx
  exact toForm.injective (hx.trans (P.formMap_valueTurn_stretch hC hG 0 x _))

/-- **The linearised equation** in the frames of the metric `G`. -/
theorem operator_stretch [FiniteDimensional ℝ Λ] (l : Λ) (A : M → FormSpace) :
    (P.stretch hC hG).operator l (G.components A) =
      (P.frameValues hC hG : _ →L[ℝ] _) ∘L P.operator l A ∘L
        ((P.frameJets hC hG).symm : _ →L[ℝ] _) := by
  let S := P.frameTransfer hC hG
  have h := F.isEquivalence_stretch hC hG
  have hv (l l' : Λ) : S.value l = S.value l' := funext fun x => ContinuousLinearEquiv.ext <|
    funext fun a => (P.formMap_valueTurn_stretch hC hG l x a).trans
      (P.formMap_valueTurn_stretch hC hG l' x a).symm
  refine ContinuousLinearMap.ext fun J => ?_
  obtain ⟨J, rfl⟩ := (P.frameJets hC hG).surjective J
  refine Eq.trans ?_ (congrArg (fun J => P.frameValues hC hG (P.operator l A J))
    ((P.frameJets hC hG).symm_apply_apply J)).symm
  rw [← F.carry_stretch hC hG]
  by_cases hA : F.theory.IsField A
  · have h1 (f : Lp (ImaginaryForm 4) 2 T.volume) : S.values l f = P.frameValues hC hG f :=
      Lp.ext <| by
        filter_upwards [S.coeFn_values l f, S.coeFn_values 0 f] with x h2 h3
        exact toForm.injective
          (h2.trans ((DFunLike.congr_fun (congrFun (hv l 0) x) _).trans h3.symm))
    exact (S.fieldOperator_pairs hv hA J).trans (h1 _)
  · have hA' : ¬(F.stretch G).theory.IsField (h.carry A) := fun hA' => hA (h.isField_carry.1 hA')
    have h1 : (P.stretch hC hG).operator l (h.carry A) = 0 := if_neg hA'
    have h2 : P.operator l A = 0 := if_neg hA
    rw [h1, h2]
    exact (map_zero (P.frameValues hC hG)).symm

end Family

section Glued

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s s₁ : L → ℝ} {s' s₁' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {K' : Set L} {K'' : Set R} {a b : ℝ}
  {X : LongNeck T' s T'' s' T a} {Y : LongNeck T' s₁ T'' s₁' (T.stretch G) b}
  (h : X.AgreeOn Y K') (h' : X.swap.AgreeOn Y.swap K'')
  {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
  {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right}
  {hL₁ : F'.imaginaryForms.IsIdentification (F.stretch G).imaginaryForms Y.left}
  {hR₁ : F''.imaginaryForms.IsIdentification (F.stretch G).imaginaryForms Y.right}
  {p q p' q' : ℕ} {S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T''.volume × (Fin q' → ℝ)} (hS' : LivesIn K' S') (hS'' : LivesIn K'' S'')
include h h' hS' hS''

/-- **Glued operators** in the frames of a metric for which the neck is longer. -/
theorem Family.carried_glued [FiniteDimensional ℝ Λ] (l : Λ) (A : M → FormSpace) :
    carried (P.frameJets hC hG) (P.frameValues hC hG)
        ((X.pieces (ImaginaryForm 4) hL hR).glued (P.operator l A) (together S' S'')) =
      (Y.pieces (ImaginaryForm 4) hL₁ hR₁).glued ((P.stretch hC hG).operator l (G.components A))
        (together S' S'') := by
  rw [P.operator_stretch hC hG]
  exact LongNeck.carried_glued h h' (fun J w hJ => P.exists_isJet_frameJets hC hG hJ)
    (P.coeFn_frameValues hC hG) hS' hS'' _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- **The signs of glued operators** in the frames of a metric for which the neck is longer. -/
theorem QuaternionBundle.Ends.SignSystem.sign_stretch_glued (σ : W.SignSystem Q r d o₀) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsOver W Q) (hW : ∀ x, 0 < W.time x → G.toFun x = 1) {l : Λ}
    {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace} (hA : A ∈ W.withLimits x)
    (hA' : G.components A ∈ (W.stretch le_rfl hW).withLimits x) :
    (σ.stretch hP hC hG hW x).sign ⟨(l, G.components A), hA'⟩
      ((Y.pieces (ImaginaryForm 4) hL₁ hR₁).glued ((P.stretch hC hG).operator l (G.components A))
        (together S' S'')) =
      (σ.signs hP x).sign ⟨(l, A), hA⟩
        ((X.pieces (ImaginaryForm 4) hL hR).glued (P.operator l A) (together S' S'')) := by
  rw [← P.carried_glued hC hG h h' (hL := hL) (hR := hR) hS' hS'']
  have h1 : (F.isEquivalence_stretch hC hG).carry.symm (G.components A) = A :=
    (Equiv.symm_apply_eq _).2 (F.carry_stretch hC hG A).symm
  have h2 (S : F.imaginaryForms.jets × (Fin (p + p') → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (q + q') → ℝ)) :
      carried (P.frameJets hC hG).symm (P.frameValues hC hG).symm
        (carried (P.frameJets hC hG) (P.frameValues hC hG) S) = S := by
    ext x <;> simp [carried]
  exact congrArg₂ (fun z S => (σ.signs hP x).sign z S) (Subtype.ext (Prod.ext rfl h1)) (h2 _)

end Glued

end FurtherProofs.InstantonKnot
