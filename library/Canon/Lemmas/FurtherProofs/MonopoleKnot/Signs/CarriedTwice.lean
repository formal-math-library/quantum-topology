/-
Sections, one-forms and signs which are carried along two diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedForms

/-!
# Composites

Isomorphisms of sections along two diffeomorphisms are composed.  For one-forms and isometries they
are those along the composite.  If signs are carried along up to factors, the factors multiply.

## Main results

* `FurtherProofs.InstantonKnot.IsMultiple.carried_trans`: **signs**.
* `FurtherProofs.InstantonKnot.IsCarriedAlong.trans`: **sections**.
* `FurtherProofs.InstantonKnot.MetricBundle.CarriesForms.trans`: **one-forms**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Borders

variable {E F E' F' E'' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F'']
  [NormedSpace ℝ F''] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {a' : E' ≃L[ℝ] E''} {b' : F' ≃L[ℝ] F''}
  {𝒟 : Set (E →L[ℝ] F)} {σ τ : BorderFunction E F} {𝒟' : Set (E' →L[ℝ] F')}
  {σ' : BorderFunction E' F'} {σ'' : BorderFunction E'' F''} {c c' : ℤ}

/-- The factor between two signs of a class is unique. -/
theorem IsMultiple.unique (h : IsMultiple c 𝒟 σ τ) (h' : IsMultiple c' 𝒟 σ τ) (hσ : Orients 𝒟 σ)
    (h𝒟 : IsOperatorClass 𝒟) : c = c' := by
  obtain ⟨p, q, S, hS, i⟩ := h𝒟.exists_isInvertible
  have h1 := (h S hS i).symm.trans (h' S hS i)
  linear_combination σ S * h1 - (c - c') * hσ.mul_self hS i

/-- **Signs which are carried along twice**: the factors multiply. -/
theorem IsMultiple.carried_trans (h : IsMultiple c 𝒟 σ (σ'.carried a.symm b.symm))
    (h' : IsMultiple c' 𝒟' σ' (σ''.carried a'.symm b'.symm))
    (h𝒟 : ∀ D ∈ 𝒟, b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈ 𝒟') :
    IsMultiple (c' * c) 𝒟 σ (σ''.carried (a.trans a').symm (b.trans b').symm) := by
  intro p q S hS i
  rw [mul_assoc, ← h S hS i]
  exact h' (carried a b S) (by rw [corner_carried]; exact h𝒟 _ hS) (isInvertible_carried i)

end Borders

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L]
  [IsManifold I'' ∞ L]

/-- The frames of two metrics correspond along an isometry up to rotations. -/
private theorem turnAlong_mem {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    {G : T.Stretch} {G' : T'.Stretch} {j : OpenPartialHomeomorph N M}
    (h : (T'.stretch G').IsIsometry (T.stretch G) j) {x : N} (hx : x ∈ j.source) :
    G'.turnAlong G j x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  obtain ⟨R, hR, h1⟩ := h.exists_mul_derivMatrix_eq hx
  rwa [MetricFrame.Stretch.turnAlong, h1, Matrix.mul_nonsing_inv_cancel_right _ _
    (G.det_pos _).ne'.isUnit]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E'']
  [MeasurableSpace L] [BorelSpace L]

/-- **Sections which are carried along twice.** -/
theorem IsCarriedAlong.trans {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    {T'' : MetricFrame I'' L n} {V V' V'' W W' W'' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W''] {F : MetricBundle T V}
    {F' : MetricBundle T' V'} {F'' : MetricBundle T'' V''} {a : F.jets ≃L[ℝ] F'.jets}
    {b : Lp W 2 T.volume ≃L[ℝ] Lp W' 2 T'.volume} {φ : N → M} {A : N → V →L[ℝ] V'}
    {B : N → W →L[ℝ] W'} (h : IsCarriedAlong a b φ A B) {a' : F'.jets ≃L[ℝ] F''.jets}
    {b' : Lp W' 2 T'.volume ≃L[ℝ] Lp W'' 2 T''.volume} {φ' : L → N} {A' : L → V' →L[ℝ] V''}
    {B' : L → W' →L[ℝ] W''} (h' : IsCarriedAlong a' b' φ' A' B') :
    IsCarriedAlong (a.trans a') (b.trans b') (φ ∘ φ') (fun x => A' x ∘L A (φ' x))
      fun x => B' x ∘L B (φ' x) where
  tendsto_ae := h.tendsto_ae.comp h'.tendsto_ae
  jetValue_eq u := by
    filter_upwards [h'.jetValue_eq (a u), h'.tendsto_ae (h.jetValue_eq u)] with x h1 h2
    exact h1.trans (congrArg (A' x) h2)
  apply_eq f := by
    filter_upwards [h'.apply_eq (b f), h'.tendsto_ae (h.apply_eq f)] with x h1 h2
    exact h1.trans (congrArg (B' x) h2)

/-- **One-forms which are carried along two isometries.** -/
theorem MetricBundle.CarriesForms.trans {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
    {T'' : MetricFrame I'' L 4} {F : MetricBundle T V} {F' : MetricBundle T' V}
    {F'' : MetricBundle T'' V} {j : OpenPartialHomeomorph N M} {j' : OpenPartialHomeomorph L N}
    {G : T.Metric} {G' : T'.Metric} {G'' : T''.Metric} {a : F.forms.jets ≃L[ℝ] F'.forms.jets}
    {b : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume ≃L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume} {a' : F'.forms.jets ≃L[ℝ] F''.forms.jets}
    {b' : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume ≃L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T''.volume}
    (h : CarriesForms a b j (fun _ => .refl ℝ V) G G')
    (h' : CarriesForms a' b' j' (fun _ => .refl ℝ V) G' G'') (hj : j.source = univ)
    (hj' : j'.source = univ) (hG : (T'.stretch G'.toStretch).IsIsometry (T.stretch G.toStretch) j)
    (hG' : (T''.stretch G''.toStretch).IsIsometry (T'.stretch G'.toStretch) j') :
    CarriesForms (a.trans a') (b.trans b') (j'.trans j) (fun _ => .refl ℝ V) G G'' := by
  have h1 (x : L) := MetricFrame.derivMatrix_comp (T := T) (T' := T') (T'' := T'') (f := j')
    (g := j) (x := x)
    ((hG.contMDiffOn.contMDiffAt (hj ▸ Filter.univ_mem)).mdifferentiableAt (by simp))
    ((hG'.contMDiffOn.contMDiffAt (hj' ▸ Filter.univ_mem)).mdifferentiableAt (by simp))
  have h2 (x : L) : G''.turnAlong G.toStretch (j ∘ j') x =
      G''.turnAlong G'.toStretch j' x * G'.turnAlong G.toStretch j (j' x) := by
    rw [MetricFrame.Stretch.turnAlong, h1, ← Matrix.mul_assoc, ← G''.turnAlong_mul G'.toStretch,
      Matrix.mul_assoc (G''.turnAlong _ _ _), ← G'.turnAlong_mul G.toStretch, ← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos _).ne'.isUnit
  have h3 (A B : Matrix (Fin 4) (Fin 4) ℝ) :
      formMap A (.id ℝ V) ∘L formMap B (.id ℝ V) = formMap (A * B) (.id ℝ V) :=
    ContinuousLinearMap.ext (formMap_formMap A B _ _)
  refine (congrArg₂ (IsCarriedAlong (a.trans a') (b.trans b') (j ∘ j')) (funext fun x => ?_)
    (funext fun x => ?_)).mp (IsCarriedAlong.trans h h')
  · exact (h3 _ _).trans (congrArg (formMap · (.id ℝ V)) (h1 x).symm)
  · refine (h3 _ _).trans (congrArg (formMap · (.id ℝ V)) ?_)
    rw [← valueTurn_mul (turnAlong_mem hG' (hj' ▸ mem_univ x)) (turnAlong_mem hG (hj ▸ mem_univ _))]
    exact congrArg valueTurn (h2 x).symm

end FurtherProofs.InstantonKnot
