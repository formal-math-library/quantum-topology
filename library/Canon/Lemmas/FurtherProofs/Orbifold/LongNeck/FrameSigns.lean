/-
Glued operators over orbifolds and their signs in the frames of a longer neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedGlueing
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StretchedSigns

/-!
# Glued operators over orbifolds in the frames of another metric

A neck is longer for another metric of the orbifold.  The linearised equations in the frames of both
metrics correspond, and so do operators which are glued from the same halves.  Their signs are the
same.

## Main definitions

* `FurtherProofs.Orbifold.Family.frameJets`,
  `FurtherProofs.Orbifold.Family.frameValues`: sections in the frames of another metric.

## Main results

* `FurtherProofs.Orbifold.Family.operator_stretch`: the linearised equation.
* `FurtherProofs.Orbifold.Family.carried_glued`: glued operators.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.sign_stretch_glued`: their signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ImaginaryForm carried formMap toForm together)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : T.Stretch}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) {C : Set M}
  (hC : IsCompact C) (hG : ∀ x ∉ C, G.toFun x = 1)

namespace Family

/-- The equations of the family correspond to those in the frames of the metric `G`. -/
private def frameTransfer :
    (P.problem fun _ _ => ()).Transfer ((P.stretch hC hG).problem fun _ _ => ()) :=
  (P.isImage_stretch hC hG).transfer P.continuous_metric (P.stretch hC hG).continuous_metric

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
  have h1 {A : M → FormSpace} (hA : F.IsConnection A) : h.carry A x = A x := by
    rw [QuaternionBundle.carry_stretch F hC hG hA, MetricFrame.Stretch.components_of_eq_one _ _ hx]
  have h2 := (h1 (QuaternionBundle.isConnection_toForm hJ.isSmooth)).symm.trans (h.carry_apply _ x)
  have h3 := (h1 F.isConnection_zero).symm.trans (h.carry_apply _ x)
  refine (h.toForm_variation x (w x)).trans ?_
  simp only [Pi.zero_apply, map_zero, zero_add] at h3
  rw [← h3, add_zero] at h2
  exact h2.symm

/-- The values of the equations do not change at almost all points. -/
private theorem ae_value_eq :
    ∀ᵐ x ∂(T.stretch G).volume, ∀ l, (P.frameTransfer hC hG).value l x = .refl ℝ _ := by
  refine (T.stretch G).ae_volume_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (T.stretch G).volume_cover_compl_regular]
    with y hy l
  have h1 : valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    rw [InstantonKnot.valueTurn_eq_sum (one_mem _)]
    simp [Matrix.one_apply, InstantonKnot.symbolMatrix]
  have h2 (a : FormSpace) : (P.frameTransfer hC hG).value l (proj y) a =
      formMap (valueTurn ((F.isEquivalence_stretch hC hG).turn ((P.stretch hC hG).metric l)
        (P.metric l) (proj y))) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm a := rfl
  refine ContinuousLinearEquiv.ext (funext fun a => (h2 a).trans ?_)
  rw [P.turn_stretch hC hG l (lift_mem_regular_iff.2 (not_not.1 hy)), h1]
  exact congrArg (fun L : _ →L[ℝ] _ => L a) InstantonKnot.formMap_one_id

/-- Square integrable values do not change. -/
private theorem coeFn_values (l : Λ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    (P.frameTransfer hC hG).values l f =ᵐ[(T.stretch G).volume] f := by
  filter_upwards [(P.frameTransfer hC hG).coeFn_values l f, P.ae_value_eq hC hG] with x hx h1
  rw [h1 l] at hx
  exact toForm.injective hx

/-- Self-dual forms and functions do not change. -/
theorem coeFn_frameValues (f : Lp (ImaginaryForm 4) 2 T.volume) :
    P.frameValues hC hG f =ᵐ[T.volume] f :=
  ((P.frameTransfer hC hG).ae_iff (fun x => P.frameValues hC hG f x = f x)).1
    (P.coeFn_values hC hG 0 f)

/-- **The linearised equation** in the frames of the metric `G`. -/
theorem operator_stretch [FiniteDimensional ℝ Λ] (l : Λ) {A : M → FormSpace}
    (hA : F.theory.IsField A) : (P.stretch hC hG).operator l (G.components A) =
      (P.frameValues hC hG : _ →L[ℝ] _) ∘L P.operator l A ∘L
        ((P.frameJets hC hG).symm : _ →L[ℝ] _) := by
  refine ContinuousLinearMap.ext fun J => ?_
  obtain ⟨J, rfl⟩ := (P.frameJets hC hG).surjective J
  refine Eq.trans ?_ (congrArg (fun J => P.frameValues hC hG (P.operator l A J))
    ((P.frameJets hC hG).symm_apply_apply J)).symm
  rw [← F.carry_stretch hC hG hA.1]
  refine ((P.frameTransfer hC hG).fieldOperator_pairs hA ((P.ae_value_eq hC hG).mono
    fun x hx l l' => (hx l).trans (hx l').symm) J).trans (Lp.ext ?_)
  exact (P.coeFn_values hC hG l _).trans (P.coeFn_values hC hG 0 _).symm

end Family

section Glued

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s s₁ : L → ℝ}
  {s' s₁' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {K' : Set L}
  {K'' : Set R} {a b : ℝ} {X : LongNeck T' s T'' s' T a}
  {Y : LongNeck T' s₁ T'' s₁' (T.stretch G) b} (h : X.AgreeOn Y K') (h' : X.swap.AgreeOn Y.swap K'')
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
theorem Family.carried_glued [FiniteDimensional ℝ Λ] (l : Λ) {A : M → FormSpace}
    (hA : F.theory.IsField A) : carried (P.frameJets hC hG) (P.frameValues hC hG)
        ((X.pieces (ImaginaryForm 4) hL hR).glued (P.operator l A) (together S' S'')) =
      (Y.pieces (ImaginaryForm 4) hL₁ hR₁).glued ((P.stretch hC hG).operator l (G.components A))
        (together S' S'') := by
  rw [P.operator_stretch hC hG l hA]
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
    (hA₀ : F.theory.IsField A) (hA' : G.components A ∈ (W.stretch le_rfl hW).withLimits x) :
    (σ.stretch hP hC hG hW x).sign ⟨(l, G.components A), hA'⟩
      ((Y.pieces (ImaginaryForm 4) hL₁ hR₁).glued ((P.stretch hC hG).operator l (G.components A))
        (together S' S'')) =
      (σ.signs hP x).sign ⟨(l, A), hA⟩
        ((X.pieces (ImaginaryForm 4) hL hR).glued (P.operator l A) (together S' S'')) := by
  rw [← P.carried_glued hC hG h h' (hL := hL) (hR := hR) hS' hS'' l hA₀]
  have h1 : (F.isEquivalence_stretch hC hG).carry.symm (G.components A) = A :=
    (Equiv.symm_apply_eq _).2 (F.carry_stretch hC hG hA₀.1).symm
  have h2 (S : F.imaginaryForms.jets × (Fin (p + p') → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (q + q') → ℝ)) :
      carried (P.frameJets hC hG).symm (P.frameValues hC hG).symm
        (carried (P.frameJets hC hG) (P.frameValues hC hG) S) = S := by
    ext x <;> simp [carried]
  exact congrArg₂ (fun z S => (σ.signs hP x).sign z S) (Subtype.ext (Prod.ext rfl h1)) (h2 _)

end Glued

end FurtherProofs.Orbifold
