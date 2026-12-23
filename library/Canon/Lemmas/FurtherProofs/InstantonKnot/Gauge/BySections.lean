/-
Isomorphisms and identifications of bundles by their sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Maps of bundles by their sections

Isometries of the fibres over a partial diffeomorphism are an isomorphism of bundles if they carry
smooth sections to smooth ones.  It is an identification if it is the identity on the fibres and the
derivatives of sections agree.  A product of sections is parallel if the Leibniz rule holds.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isCovered_of_forall`: isomorphisms.
* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_of_forall`: identifications.
* `FurtherProofs.InstantonKnot.MetricBundle.isParallelPairing_of_forall`: parallel products.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}

/-- The sections of a gauge. -/
private theorem isSmoothAt_turn_symm (F : MetricBundle T V) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (p : V) : F.IsSmoothAt (fun y => (F.turn k y).symm p) x :=
  (isSmoothAt_iff hk).2 ((contMDiffAt_const (c := p)).congr_of_eventuallyEq
    (.of_forall fun _ => (F.turn k _).apply_symm_apply p))

/-- The potential of the connection is the derivative of the sections of a gauge. -/
private theorem turn_deriv_turn_symm (F : MetricBundle T V) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (i : Fin n) (p : V) :
    F.turn k x (F.deriv i (fun y => (F.turn k y).symm p) x) = F.form k i x p := by
  have h : F.read k (fun y => (F.turn k y).symm p) = fun _ => p :=
    funext fun y => (F.turn k y).apply_symm_apply p
  rw [turn_deriv hk (F.isSmoothAt_turn_symm hk p).isDiffAt, h, frameDeriv_fun_const, zero_add]

/-- **Isomorphisms carry smooth sections to smooth ones.** -/
theorem isCovered_of_forall {U : N → V ≃ₗᵢ[ℝ] V} (h : ∀ φ : M → V, ∀ x ∈ j.source,
    F.IsSmoothAt φ (j x) → F'.IsSmoothAt (fun y => (U y).symm (φ (j y))) x) :
    F'.IsCovered F j U := by
  intro k l x hx hk hl
  have h1 (y : N) : (F'.readMap F j U k l y).inverse =
      (((F'.turn l y).symm.trans ((U y).trans (F.turn k (j y)))).symm.toContinuousLinearEquiv :
        V →L[ℝ] V) := ContinuousLinearMap.inverse_equiv _
  have h2 : ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ (fun y => (F'.readMap F j U k l y).inverse) x :=
    contMDiffAt_clm_of_apply fun p => ((isSmoothAt_iff hl).1 (h _ x hx
      (F.isSmoothAt_turn_symm hk p))).congr_of_eventuallyEq (.of_forall fun y =>
        congrArg (fun L : V →L[ℝ] V => L p) (h1 y))
  have h3 (y : N) : (F'.readMap F j U k l y).inverse.inverse = F'.readMap F j U k l y := by
    rw [h1]
    exact ContinuousLinearMap.inverse_equiv _
  have h4 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (F'.readMap F j U k l x).inverse := by
    rw [h1]
    exact contDiffAt_map_inverse _
  exact (h4.comp_contMDiffAt (f := fun y => (F'.readMap F j U k l y).inverse)
    h2).congr_of_eventuallyEq (.of_forall fun y => (h3 y).symm)

/-- **Identifications** are the maps for which smooth sections and their derivatives agree. -/
theorem isIdentification_of_forall (hj : T'.IsIdentification T j)
    (h : ∀ φ : M → V, ∀ x ∈ j.source, F.IsSmoothAt φ (j x) → F'.IsSmoothAt (φ ∘ j) x ∧
      ∀ i, F'.deriv i (φ ∘ j) x = F.deriv i φ (j x)) : F'.IsIdentification F j where
  toIsIdentification := hj
  contMDiffAt_transition {k l x} hx hk hl := (isCovered_of_forall (U := fun _ => .refl ℝ V)
    fun φ x hx hφ => (h φ x hx hφ).1) k l x hx hk hl
  transition_form {k l x} i p hx hk hl := by
    have hA : MDifferentiableAt I' 𝓘(ℝ, V →L[ℝ] V) (F'.transition F j k l) x :=
      (isCovered_of_forall (U := fun _ => .refl ℝ V) (fun φ x hx hφ => (h φ x hx hφ).1) k l x hx hk
        hl).mdifferentiableAt (by simp)
    set q := F'.transition F j k l x p with hq
    have hφ := F.isSmoothAt_turn_symm hk q
    obtain ⟨h1, h2⟩ := h _ x hx hφ
    have hr : F.read k (fun y => (F.turn k y).symm q) = fun _ => q :=
      funext fun y => (F.turn k y).apply_symm_apply q
    have hp : F'.read l ((fun y => (F.turn k y).symm q) ∘ j) x = p := by
      rw [read, Function.comp_apply, hq, transition_apply]
      simp
    have h4 := congrArg (F'.transition F j k l x) (turn_deriv hl h1.isDiffAt i)
    have h5 := frameDeriv_fun_apply T'.frame i hA ((isDiffAt_iff hl).1 h1.isDiffAt)
    simp only [transition_read] at h5
    rw [hp, h2, map_add, transition_apply, LinearIsometryEquiv.symm_apply_apply,
      F.turn_deriv_turn_symm hk] at h4
    rw [hp, hr] at h5
    rw [h4, ← add_assoc, ← h5, frameDeriv_fun_const, zero_add]

variable {V' V'' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']

/-- **A product is parallel** if the gauges respect it and the Leibniz rule holds. -/
theorem isParallelPairing_of_forall {F₁ : MetricBundle T V'} {F₂ : MetricBundle T V''}
    {C : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (ht : ∀ k, ∀ x ∈ T.source k, ∀ p q,
      F₂.turn k x (C p q) = C (F.turn k x p) (F₁.turn k x q))
    (hd : ∀ (u : M → V) (v : M → V') (x : M), F.IsSmoothAt u x → F₁.IsSmoothAt v x → ∀ i,
      F₂.deriv i (fun y => C (u y) (v y)) x =
        C (F.deriv i u x) (v x) + C (u x) (F₁.deriv i v x)) : IsParallelPairing F F₁ F₂ C where
  turn hk p q := ht _ _ hk p q
  form {k x} hk i p q := by
    have h1 := congrArg (F₂.turn k x) (hd _ _ x (F.isSmoothAt_turn_symm hk p)
      (F₁.isSmoothAt_turn_symm hk q) i)
    have h2 : (fun y => C ((F.turn k y).symm p) ((F₁.turn k y).symm q)) =ᶠ[𝓝 x]
        fun y => (F₂.turn k y).symm (C p q) := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
      refine (F₂.turn k y).injective ?_
      simp [ht k y hy]
    rw [deriv_congr_of_eventuallyEq h2, map_add, ht k x hk, ht k x hk] at h1
    simpa only [turn_deriv_turn_symm _ hk, LinearIsometryEquiv.apply_symm_apply] using h1

end FurtherProofs.InstantonKnot.MetricBundle
