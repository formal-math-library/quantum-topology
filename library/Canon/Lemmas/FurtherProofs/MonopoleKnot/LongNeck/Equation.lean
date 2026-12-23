/-
The Seiberg-Witten equations for other metrics on two four-manifolds which are partly identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SpinorIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Identification

/-!
# The equations for other metrics on two manifolds

Let open sets of two four-manifolds with spin-c structures be identified, and let other metrics be
given on both.  Where these agree, the Levi-Civita connections do, and so do the Seiberg-Witten
equations for these metrics and the gauge fixing.

## Main results

* `FurtherProofs.MonopoleKnot.deriv_forms_stretch`: derivatives of one-forms for another metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.isIdentification_pairs`,
  `FurtherProofs.MonopoleKnot.SpincBundle.isIdentification_targets`: the bundles of pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.theory_equation_comp`: the equations agree.
* `FurtherProofs.MonopoleKnot.SpincBundle.theory_fixing_comp`: the gauge fixing agrees.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F' : MetricBundle T' V} {F : MetricBundle T V} {b : Fin n → M → V →ₗ[ℝ] V}
  {b' : Fin n → N → V →ₗ[ℝ] V}

/-- **Bundles are identified** after the connections are changed in the same way. -/
theorem MetricBundle.IsIdentification.twist (h : F'.IsIdentification F j) (hb' : F'.IsSkewForm b')
    (hb : F.IsSkewForm b) (hbb' : ∀ i, ∀ x ∈ j.source, b' i x = b i (j x)) :
    (F'.twist hb').IsIdentification (F.twist hb) j where
  toIsIdentification := h.toIsIdentification
  contMDiffAt_transition := h.contMDiffAt_transition
  transition_form {k l x} i p hx hk hl := by
    have h1 := h.transition_form i p hx hk hl
    change F'.transition F j k l x (F'.form l i x p + F'.turn l x (b' i x ((F'.turn l x).symm p))) =
      frameDeriv T'.frame i (F'.transition F j k l) x p + (F.form k i (j x)
        (F'.transition F j k l x p) + F.turn k (j x) (b i (j x) ((F.turn k (j x)).symm
          (F'.transition F j k l x p))))
    rw [map_add, h1, hbb' i x hx, add_assoc]
    simp [transition_apply]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot WithLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {j : OpenPartialHomeomorph L M} {x : L} {G : T.Stretch} {G' : T'.Stretch}

/-- One-forms in a gauge. -/
private theorem forms_read (T : MetricFrame I M 4) (k : T.Index)
    (a : M → PiLp 2 fun _ : Fin 4 => ℝ) : (MetricBundle.trivial T ℝ).forms.read k a =
      fun y => toLp 2 ((T.turn k y).mulVec (a y)) := by
  funext y
  ext m
  rw [MetricBundle.read, MetricBundle.forms_turn_apply]
  rfl

/-- The covariant derivatives of one-forms for another metric. -/
theorem deriv_forms_stretch (i : Fin 4) (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (x : M) :
    (MetricBundle.trivial (T.stretch G) ℝ).forms.deriv i a x =
      ∑ m, G.toFun x i m • (MetricBundle.trivial T ℝ).forms.deriv m a x -
        toLp 2 ((stretchForm G i x).mulVec (a x)) := by
  have h1 (T : MetricFrame I M 4) (k : T.Index) (m : Fin 4) (v : PiLp 2 fun _ : Fin 4 => ℝ) :
      (MetricBundle.trivial T ℝ).forms.form k m x v = -toLp 2 ((T.connection k m x).mulVec v) := by
    ext a
    rw [MetricBundle.forms_form_apply]
    simp [Matrix.mulVec, dotProduct]
  have h2 (T : MetricFrame I M 4) (F : MetricBundle T (PiLp 2 fun _ : Fin 4 => ℝ)) :
      F.turn (T.index x) x (F.deriv i a x) = frameDeriv T.frame i (F.read (T.index x) a) x +
        F.form (T.index x) i x (F.read (T.index x) a x) :=
    (F.turn _ x).apply_symm_apply _
  obtain ⟨k, hk⟩ : ∃ k : T.Index, k = T.index x := ⟨_, rfl⟩
  set F := (MetricBundle.trivial T ℝ).forms with hF
  set F' := (MetricBundle.trivial (T.stretch G) ℝ).forms
  have h3 (a : M → PiLp 2 fun _ : Fin 4 => ℝ) : F'.read k a = F.read k a :=
    (forms_read (T.stretch G) k a).trans (forms_read T k a).symm
  have h4 : F.turn k x (F'.deriv i a x) = frameDeriv (T.stretch G).frame i (F.read k a) x +
      F'.form k i x (F.read k a x) := by
    have h5 : F.turn k x (F'.deriv i a x) = F'.turn k x (F'.deriv i a x) :=
      congrFun (h3 fun _ => F'.deriv i a x).symm x
    rw [h5, ← h3, hk]
    exact h2 (T.stretch G) F'
  have h5 : F.turn k x ((F.stretch G).deriv i a x) =
      frameDeriv (T.stretch G).frame i (F.read k a) x +
        (∑ m, G.toFun x i m • F.form k m x) (F.read k a x) := by
    rw [hk]
    exact h2 (T.stretch G) (F.stretch G)
  have h6 : F.turn k x (toLp 2 ((stretchForm G i x).mulVec (a x))) =
      toLp 2 ((gaugeStretchForm G k i x).mulVec (F.read k a x)) := by
    have h7 := congrFun (forms_read T k fun _ => toLp 2 ((stretchForm G i x).mulVec (a x))) x
    refine h7.trans ?_
    rw [forms_read, ← turn_mul_stretchForm (hk ▸ T.mem_source_index x)]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, T.transpose_mul_turn, Matrix.mul_one]
  have h7 (v : PiLp 2 fun _ : Fin 4 => ℝ) :
      F'.form k i x v = -toLp 2 (((T.stretch G).connection k i x).mulVec v) :=
    h1 (T.stretch G) k i v
  rw [← MetricBundle.deriv_stretch]
  refine (F.turn k x).injective ?_
  rw [map_sub, h6, h4, h5, add_sub_assoc, h7]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hF, h1, gaugeStretchForm,
    Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, toLp_sub, toLp_sum, toLp_smul,
    smul_neg, Finset.sum_neg_distrib]
  abel

/-- The difference of the Levi-Civita connections is carried along. -/
private theorem stretchForm_comp (h : T'.IsIdentification T j)
    (hG : ∀ y ∈ j.source, G.toFun (j y) = G'.toFun y) (hx : x ∈ j.source) (i : Fin 4) :
    stretchForm G' i x = stretchForm G i (j x) := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  set v : PiLp 2 fun _ : Fin 4 => ℝ := toLp 2 (Pi.single l 1)
  obtain ⟨f, hf, h1⟩ : ∃ f : M → PiLp 2 fun _ : Fin 4 => ℝ, f (j x) = v ∧
      (MetricBundle.trivial T ℝ).forms.IsDiffAt f (j x) := by
    set F := (MetricBundle.trivial T ℝ).forms
    refine ⟨fun y => (F.turn (T.index (j x)) y).symm (F.turn (T.index (j x)) (j x) v),
      (F.turn _ (j x)).symm_apply_apply v, ?_⟩
    have h : F.read (T.index (j x)) (fun y => (F.turn (T.index (j x)) y).symm
        (F.turn (T.index (j x)) (j x) v)) = fun _ => F.turn (T.index (j x)) (j x) v :=
      funext fun y => (F.turn _ y).apply_symm_apply _
    rw [MetricBundle.IsDiffAt, h]
    exact mdifferentiableAt_const
  have h2 : (MetricBundle.trivial (T.stretch G) ℝ).forms.IsDiffAt f (j x) := by
    rw [MetricBundle.IsDiffAt, forms_read] at h1 ⊢
    exact h1
  have h3 := ((h.stretch hG).trivial (V := ℝ)).forms.deriv_comp hx h2 i
  have h4 (m : Fin 4) := (h.trivial (V := ℝ)).forms.deriv_comp hx h1 m
  rw [deriv_forms_stretch, deriv_forms_stretch, Function.comp_apply, hf] at h3
  simp only [h4, hG x hx] at h3
  exact toLp_injective 2 (sub_right_injective h3)

namespace SpincBundle

/-- Pairs on two manifolds with the same spin-c structure are identified. -/
theorem isIdentification_pairs (hp : S'.plus.IsIdentification S.plus j) :
    S'.pairs.IsIdentification S.pairs j :=
  hp.toIsIdentification.trivial.forms.prod hp

/-- The values of the linearised equations are identified. -/
theorem isIdentification_targets (hm : S'.minus.IsIdentification S.minus j) :
    S'.targets.IsIdentification S.targets j :=
  hm.toIsIdentification.trivial.values.prod hm

/-- Positive spinors for other metrics are identified. -/
theorem isIdentification_stretch_plus (hp : S'.plus.IsIdentification S.plus j)
    (hG : ∀ y ∈ j.source, G.toFun (j y) = G'.toFun y) :
    (S'.stretch G').plus.IsIdentification (S.stretch G).plus j :=
  (hp.stretch hG).twist (S'.isSkewForm_left G') (S.isSkewForm_left G) fun i x hx => by
    rw [stretchForm_comp hp.toIsIdentification hG hx]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A pair in the frames of the two metrics. -/
private theorem stretchPair_comp (v : M → PairSpace) (h : G.toFun (j x) = G'.toFun x) :
    stretchPair G' (v ∘ j) x = stretchPair G v (j x) := by
  refine congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => toLp 2 (a, (v (j x)).snd)) ?_
  ext i
  rw [G'.components_apply, G.components_apply, h]
  rfl

/-- **The gauge fixings for other metrics agree** where the metrics do. -/
theorem theory_fixing_comp (hp : S'.plus.IsIdentification S.plus j) (hx : x ∈ j.source)
    (hG : ∀ᶠ y in 𝓝 x, G.toFun (j y) = G'.toFun y) (u : M → PairSpace) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) :
    S'.theory.fixing G' (u ∘ j) (v ∘ j) x = S.theory.fixing G u v (j x) := by
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 hG
  have h1 : (fun y => (stretchPair G' (v ∘ j) y).fst) =ᶠ[𝓝 x]
      (fun y => (stretchPair G v y).fst) ∘ j := by
    filter_upwards [hG] with y hy using congrArg _ (stretchPair_comp v hy)
  have h2 := (hp.restrOpen hso).toIsIdentification.stretch (G := G) (G' := G') fun y hy => hs y hy.2
  have h3 := (h2.trivial (V := ℝ)).divergence_comp ⟨hx, hxs⟩
    ((MetricBundle.isSmooth_prod.1 (S.isSmooth_stretchPair G hv)).1.isDiffAt _)
  have h4 : (MetricBundle.trivial (T'.stretch G') ℝ).divergence
      (fun y => (stretchPair G' (v ∘ j) y).fst) x =
        (MetricBundle.trivial (T.stretch G) ℝ).divergence (fun y => (stretchPair G v y).fst)
          (j x) := by
    refine Eq.trans ?_ h3
    simp only [MetricBundle.divergence, MetricBundle.deriv_congr_of_eventuallyEq h1]
    rfl
  rw [theory_fixing, theory_fixing, fixing, fixing, h4]
  rfl

variable [BoundarylessManifold I M] [BoundarylessManifold I' L]

/-- **The equations for other metrics agree** where the metrics do. -/
theorem theory_equation_comp (hp : S'.plus.IsIdentification S.plus j) (hx : x ∈ j.source)
    (hG : ∀ᶠ y in 𝓝 x, G.toFun (j y) = G'.toFun y) {v : M → PairSpace} (hv : S.pairs.IsSmooth v) :
    S'.theory.equation G' (v ∘ j) x = S.theory.equation G v (j x) := by
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 hG
  have h1 : stretchPair G' (v ∘ j) =ᶠ[𝓝 x] stretchPair G v ∘ j := by
    filter_upwards [hG] with y hy using stretchPair_comp v hy
  have h2 := isIdentification_stretch_plus (hp.restrOpen hso) (G := G) (G' := G') fun y hy =>
    hs y hy.2
  refine (equation_congr h1).trans ?_
  exact equation_comp h2 ⟨hx, hxs⟩ ((S.isSmooth_stretchPair G hv).isDiffAt _)

end SpincBundle

end FurtherProofs.MonopoleKnot
