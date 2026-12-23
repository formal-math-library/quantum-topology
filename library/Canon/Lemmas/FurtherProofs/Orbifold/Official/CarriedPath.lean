/-
Critical connections and trajectories under isomorphisms of marked bundles.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Conjugation
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses

/-!
# Trajectories and isomorphisms of marked bundles

An isomorphism of marked bundles which keeps the values of the perturbation keeps its gradient.  So
it carries critical connections and trajectories to such, and trajectories have the same index.

## Main definition

* `Keeps π L L' τ`: the isomorphism `τ` keeps the perturbation.

## Main results

* `Keeps.gradient_eq`: the gradient of the perturbation.
* `Keeps.mem_criticalSet_iff`: critical connections.
* `Keeps.hasIndex`: the index along paths of connections.
* `Keeps.isFlowLine`: trajectories and their indices.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open GaugeAnalysis.TwistedOrientation
open FarTopology.Excision (PairPaths conjugateBy orientingSections)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- Decaying sections are sections on which the orienting operators act. -/
theorem mem_orientingSections_of_mem_cylinderSections {u : PairPaths A}
    (hu : u ∈ cylinderSections P) : u ∈ orientingSections P := by
  obtain ⟨h1, h2, δ, hδ, h3⟩ := hu
  refine ⟨h1, h2, ⟨δ, hδ, fun i C hC hCD k => ?_⟩, fun η hη i C hC hCD k => ?_⟩
  · obtain ⟨c, hc⟩ := h3 i C hC hCD k
    exact ⟨c, fun t _ => hc t (mem_univ t)⟩
  · obtain ⟨c, hc⟩ := h3 i C hC hCD k
    have h (t : ℝ) : c * Real.exp (-δ * |t|) ≤ |c| * Real.exp (η * |t|) :=
      mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg c)
    exact ⟨|c|, fun t _ x hx => ⟨(hc t (mem_univ t) x hx).1.trans (h t), fun μ =>
      ((hc t (mem_univ t) x hx).2 μ).trans (h t)⟩⟩

/-- Exponential smallness in terms of bounds. -/
theorem isExpSmall_iff {T : Set ℝ} {u : PairPaths A} :
    IsExpSmall T u ↔ ∃ δ > 0, HasPairBounds T (fun t => Real.exp (-δ * |t|)) u := by
  simp only [IsExpSmall, hasPairBounds_iff fun t _ => (Real.exp_pos _).le]

/-- An isomorphism of bundles carries decaying sections to decaying sections. -/
theorem conjugateBy_mem_cylinderSections (hτ : P.IsBundleIso Q τ) {u : PairPaths A}
    (hu : u ∈ cylinderSections P) : conjugateBy τ u ∈ cylinderSections Q := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨δ, hδ, h3⟩ := isExpSmall_iff.1 h3
  have h4 i := bounds_conj (A.isOpen_domain i) (hτ.1 i) (h2 i).1
  have h5 i μ := bounds_conj (A.isOpen_domain i) (hτ.1 i) ((h2 i).2 μ)
  exact ⟨fun t => isForms_conjugateBy hτ (h1 t).1 (h1 t).2,
    fun i => ⟨(h4 i).1, fun μ => (h5 i μ).1⟩, isExpSmall_iff.2 ⟨δ, hδ, fun i =>
      ⟨(h4 i).2 _ _ (h3 i).1, fun μ => (h5 i μ).2 _ _ ((h3 i).2 μ)⟩⟩⟩

/-- The difference of two carried connections. -/
theorem carriedForm_sub_carriedForm {α β : FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (i : A.Index) (x : Coord 3) (μ : Fin 3) :
    (carriedForm τ α - carriedForm τ β) i x μ = τ i x * (α - β) i x μ * star (τ i x) := by
  by_cases hx : x ∈ A.domain i
  · simp [carriedForm, hx, mul_sub, sub_mul]
  · simp [carriedForm, hx, hα.2.1 i x hx, hβ.2.1 i x hx]

/-- A smooth path of connections, carried along an isomorphism of bundles, is smooth, and it tends
exponentially to carried connections. -/
theorem isExpSmall_carriedForm (hτ : P.IsBundleIso Q τ) {α : FrameOneForm A}
    {B : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => carriedForm τ (B p.1) i p.2 μ)
      (univ ×ˢ A.domain i)) ∧ ∀ T, IsExpSmall T (fun t => ((0 : FrameZeroForm A), B t - α)) →
        IsExpSmall T fun t => ((0 : FrameZeroForm A), carriedForm τ (B t) - carriedForm τ α) := by
  have h0 {C : FrameOneForm A} {R : BifoldBundle A} (hC : R.IsConnection C) (i : A.Index)
      (μ : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => C i p.2 μ) (univ ×ˢ A.domain i) :=
    (hC.1 i μ).comp contDiffOn_snd fun _ hq => hq.2
  have h1 i μ := bounds_conj (A.isOpen_domain i) (hτ.1 i)
    (F := fun p => (B p.1 - α) i p.2 μ) ((hs i μ).sub (h0 hα i μ))
  have h2 (t : ℝ) := carriedForm_sub_carriedForm (τ := τ) (hB t) hα
  refine ⟨fun i μ => ?_, fun T hT => ?_⟩
  · have h3 := (h1 i μ).1.add (h0 (isConnection_carriedForm hτ hα) i μ)
    exact h3.congr fun q _ => eq_add_of_sub_eq (h2 q.1 i q.2 μ)
  · obtain ⟨δ, hδ, h3⟩ := isExpSmall_iff.1 hT
    refine isExpSmall_iff.2 ⟨δ, hδ, fun i => ⟨hasBounds_zero, fun μ => ?_⟩⟩
    simp only [h2]
    exact (h1 i μ).2 _ _ ((h3 i).2 μ)

/-- The isomorphism `τ` of marked bundles keeps the values of the perturbation. -/
def Keeps (π : Perturbation A U w) (L : SpinLift P (U \ (S ∪ w))) (L' : SpinLift Q (U \ (S ∪ w)))
    (τ : FrameZeroForm A) : Prop :=
  ∀ B, P.IsConnection B → π.eval L' (carriedForm τ B) = π.eval L B

variable {π : Perturbation A U w} {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))}

/-- Isomorphisms which lift to determinant one keep the perturbation. -/
theorem keeps_of_isCompatible [IsManifold I ∞ M] (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) : Keeps π L L' τ :=
  fun _ hB => (perturbationEval_eq π hτ (carries_carriedForm hτ) hB
    (isConnection_carriedForm hτ hB) hL).symm

variable {g : BifoldMetric A} {B B' : FrameOneForm A} (hτ : P.IsBundleIso Q τ)
  (h : Keeps π L L' τ)
include hτ h

/-- The values of the perturbation at corresponding connections. -/
theorem Keeps.eval_eq (hB : P.IsConnection B) (hB' : Q.IsConnection B') (hc : Carries τ B B') :
    π.eval L' B' = π.eval L B := by
  rw [eq_carriedForm_of_carries hτ.2.1 hB'.2.1 hc]
  exact h B hB

/-- The inverse isomorphism keeps the perturbation as well. -/
theorem Keeps.symm : Keeps π L' L fun i x => star (τ i x) := by
  intro B hB
  have hσ := isBundleIso_star hτ
  have hc := carries_symm hσ.1 hσ.2.1 (carries_carriedForm hσ (B := B))
  simp only [star_star] at hc
  exact (h.eval_eq hτ (isConnection_carriedForm hσ hB) hB hc).symm

/-- An isomorphism which keeps the perturbation carries gradients to gradients. -/
theorem Keeps.isGradient (hB : P.IsConnection B) (hB' : Q.IsConnection B') (hc : Carries τ B B')
    {ν : FrameOneForm A} (hν : π.IsGradient g L B ν) : π.IsGradient g L' B' (conjForm τ ν) := by
  refine ⟨isOneForm_conjForm hτ hν.1, fun i K hK hreg hinj b' hb' hsupp => ?_⟩
  set b := conjForm (fun i x => star (τ i x)) b' with hb
  have hbP : P.IsOneForm b := isOneForm_conjForm (isBundleIso_star hτ) hb'
  have he : conjForm τ b = b' := conjForm_conjForm hτ.2.1 hb'.2.1
  have hd := hν.2 i K hK hreg hinj b hbP fun j y hy hyK => funext fun μ => by
    simp [hb, conjForm, hsupp j y hy hyK]
  have hf (s : ℝ) : π.eval L' (B' + s • b') = π.eval L (B + s • b) :=
    h.eval_eq hτ (isConnection_add hB (GaugeAnalysis.isOneForm_smul s hbP))
      (isConnection_add hB' (GaugeAnalysis.isOneForm_smul s hb')) (he ▸ carries_add_smul hτ.2.1 hc b s)
  simp only [hf]
  refine hd.congr_deriv (MeasureTheory.setIntegral_congr_fun hK.measurableSet fun x hx => ?_)
  rw [← he, innerDensity_conjForm g (hτ.2.1 i x (hreg x hx).1)]

variable [IsManifold I ∞ M] [T2Space M]

/-- The gradient of the perturbation at corresponding connections. -/
theorem Keeps.gradient_eq_of_carries (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hc : Carries τ B B') : π.gradient g L' B' = conjForm τ (π.gradient g L B) := by
  by_cases h0 : ∃ ν, π.IsGradient g L B ν
  · obtain ⟨ν, hν⟩ := h0
    rw [gradient_eq_of_isGradient hν, gradient_eq_of_isGradient (h.isGradient hτ hB hB' hc hν)]
  · have h1 : ¬ ∃ ν, π.IsGradient g L' B' ν := fun ⟨ν, hν⟩ => h0 ⟨_,
      (h.symm hτ).isGradient (isBundleIso_star hτ) hB' hB (carries_symm hτ.1 hτ.2.1 hc) hν⟩
    rw [Perturbation.gradient, Perturbation.gradient,
      dif_neg fun e => h1 e.exists, dif_neg fun e => h0 e.exists]
    funext i x μ
    simp [conjForm]

/-- The gradient of the perturbation. -/
theorem Keeps.gradient_eq (hB : P.IsConnection B) :
    π.gradient g L' (carriedForm τ B) = conjForm τ (π.gradient g L B) :=
  h.gradient_eq_of_carries hτ hB (isConnection_carriedForm hτ hB) (carries_carriedForm hτ)

/-- The derivative of the gradient at corresponding connections. -/
theorem Keeps.gradientDeriv_eq (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hc : Carries τ B B') {b : FrameOneForm A} (hb : P.IsOneForm b) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (μ : Fin 3) : π.gradientDeriv g L' B' (conjForm τ b) i x μ =
      τ i x * π.gradientDeriv g L B b i x μ * star (τ i x) := by
  have hr := (hτ.2.1 i x hx).1
  have hf (s : ℝ) : π.gradient g L' (B' + s • conjForm τ b) i x μ =
      τ i x * π.gradient g L (B + s • b) i x μ * star (τ i x) := by
    rw [h.gradient_eq_of_carries hτ (isConnection_add hB (GaugeAnalysis.isOneForm_smul s hb))
      (isConnection_add hB' (GaugeAnalysis.isOneForm_smul s (isOneForm_conjForm hτ hb)))
      (carries_add_smul hτ.2.1 hc b s)]
    rfl
  simp only [Perturbation.gradientDeriv, hf]
  by_cases hd : DifferentiableAt ℝ (fun s : ℝ => π.gradient g L (B + s • b) i x μ) 0
  · exact ((hd.hasDerivAt.const_mul (τ i x)).mul_const (star (τ i x))).deriv
  · rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt fun h' => hd ?_,
      mul_zero, zero_mul]
    simpa [mul_assoc, hr, ← mul_assoc (star (τ i x)) (τ i x)] using
      (h'.const_mul (star (τ i x))).mul_const (τ i x)

/-- The extended Hessians at corresponding connections. -/
theorem Keeps.extendedHessian_eq (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hc : Carries τ B B') {u : FramePair A} (h0 : P.IsZeroForm u.1) (h1 : P.IsOneForm u.2)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    (extendedHessian g π L' B' (conjPair τ u)).1 i x =
        τ i x * (extendedHessian g π L B u).1 i x * star (τ i x) ∧
      ∀ μ, (extendedHessian g π L' B' (conjPair τ u)).2 i x μ =
        τ i x * (extendedHessian g π L B u).2 i x μ * star (τ i x) := by
  have h2 : (conjPair τ u).2 = conjForm τ u.2 := rfl
  have h3 : (conjPair τ u).1 = conjSection τ u.1 := rfl
  refine ⟨?_, fun μ => ?_⟩
  · simp only [extendedHessian, Pi.neg_apply, h2, covAdjoint_conj g hτ hc h1 hx, mul_neg_end3,
      neg_mul_end3]
  · simp only [extendedHessian, Pi.sub_apply, Pi.add_apply, h2, h3,
      h.gradientDeriv_eq hτ hB hB' hc h1 hx μ, covDeriv_conj hτ hc h0 hx μ,
      starTwo_conj g (fun κ η => covCurl_conj hτ hc h1 hx κ η) μ, mul_add, add_mul, mul_sub,
      sub_mul]

/-- The gradient of the perturbed Chern-Simons functional at corresponding connections. -/
theorem Keeps.vectorField_eq (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hc : Carries τ B B') {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    vectorField g π L' B' i x μ = τ i x * vectorField g π L B i x μ * star (τ i x) := by
  have h1 (κ η : Fin 3) : curvature B' i x κ η = τ i x * curvature B i x κ η * star (τ i x) := by
    rw [← curvature_mul_of_carries hτ.1 hB.1 hB'.1 hc hx κ η, mul_assoc,
      mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
  simp only [vectorField, Pi.add_apply, starTwo_conj g h1 μ,
    h.gradient_eq_of_carries hτ hB hB' hc, conjForm, mul_add, add_mul]

/-- Isomorphisms which keep the perturbation carry critical connections to such. -/
theorem Keeps.mem_criticalSet (hB' : Q.IsConnection B') (hc : Carries τ B B')
    (hB : B ∈ criticalForms g π L) : B' ∈ criticalForms g π L' :=
  ⟨hB', fun i x hx => funext fun μ => by simp [h.vectorField_eq hτ hB.1 hB' hc hx, hB.2 i x hx]⟩

/-- **Critical connections.** -/
theorem Keeps.mem_criticalSet_iff (hB : P.IsConnection B) :
    carriedForm τ B ∈ criticalForms g π L' ↔ B ∈ criticalForms g π L :=
  ⟨(h.symm hτ).mem_criticalSet (isBundleIso_star hτ) hB
    (carries_symm hτ.1 hτ.2.1 (carries_carriedForm hτ)),
    h.mem_criticalSet hτ (isConnection_carriedForm hτ hB) (carries_carriedForm hτ)⟩

section Index

variable {B B' : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
  (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t))
include hB hB' hc

/-- The linearised equation along corresponding paths of connections. -/
theorem Keeps.agreeOnCharts {u y z : PairPaths A} (hu : u ∈ cylinderSections P)
    (h0 : AgreeOnCharts (linearizedOperator g π L B u + z) y) :
    AgreeOnCharts (linearizedOperator g π L' B' (conjLinear τ u) + conjLinear τ z)
      (conjLinear τ y) := by
  intro t i x hx
  obtain ⟨h1, h2⟩ := h.extendedHessian_eq (g := g) hτ (hB t) (hB' t) (hc t) (hu.1 t).1 (hu.1 t).2 hx
  obtain ⟨h3, h4⟩ := h0 t i x hx
  have hn := (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds (mk_mem_prod (mem_univ t) hx)
  have hd : DifferentiableAt ℝ (fun s => (u s).1 i x) t :=
    ((((hu.2.1 i).1.contDiffAt hn)).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have hd' (μ : Fin 3) : DifferentiableAt ℝ (fun s => (u s).2 i x μ) t :=
    (((((hu.2.1 i).2 μ).contDiffAt hn)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h5 (a b c : End3) : τ i x * a * star (τ i x) + τ i x * b * star (τ i x) +
      τ i x * c * star (τ i x) = τ i x * (a + b + c) * star (τ i x) := by
    simp only [mul_add, add_mul]
  refine ⟨(congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ h1) rfl).trans ((h5 _ _ _).trans
    (congrArg (τ i x * · * star (τ i x)) h3)), funext fun μ =>
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (h2 μ)) rfl).trans ((h5 _ _ _).trans
        (congrArg (τ i x * · * star (τ i x)) (congrFun h4 μ)))⟩
  · exact ((hd.hasDerivAt.const_mul _).mul_const _).deriv
  · exact (((hd' μ).hasDerivAt.const_mul _).mul_const _).deriv

/-- Solutions of the linearised equation along corresponding paths of connections. -/
theorem Keeps.isSolution {u : PairPaths A} (hu : u ∈ cylinderSections P)
    (h0 : AgreeOnCharts (linearizedOperator g π L B u) 0) :
    AgreeOnCharts (linearizedOperator g π L' B' (conjLinear τ u)) 0 := by
  have h1 := h.agreeOnCharts (g := g) (z := 0) hτ hB hB' hc hu
    ((add_zero (linearizedOperator g π L B u)).symm ▸ h0)
  rwa [(conjLinear τ).map_zero, add_zero] at h1

/-- **The index along corresponding paths of connections.** -/
theorem Keeps.hasIndex {k : ℤ} (hk : HasIndex g π L B k) : HasIndex g π L' B' k := by
  obtain ⟨a, b, v, z, hk, hv, hv0, hs, hz, hy⟩ := hk
  set σ : FrameZeroForm A := fun i x => star (τ i x)
  have hσ : Q.IsBundleIso P σ := isBundleIso_star hτ
  have hσk : Keeps π L' L σ := h.symm hτ
  have hσc (t : ℝ) : Carries σ (B' t) (B t) := carries_symm hτ.1 hτ.2.1 (hc t)
  have h1 {u : PairPaths A} (hu : u ∈ cylinderSections P) : conjLinear σ (conjLinear τ u) = u :=
    (conjugateBy_star_conjugateBy hτ.2.1 (mem_orientingSections_of_mem_cylinderSections hu)).1
  have h2 {u : PairPaths A} (hu : u ∈ cylinderSections Q) : conjLinear τ (conjLinear σ u) = u :=
    (conjugateBy_star_conjugateBy hτ.2.1 (mem_orientingSections_of_mem_cylinderSections hu)).2
  have h3 (ρ : FrameZeroForm A) (c : Fin b → ℝ) (z : Fin b → PairPaths A) :
      conjLinear ρ (∑ j, c j • z j) = ∑ j, c j • conjLinear ρ (z j) :=
    (map_sum (conjLinear ρ).toAddMonoidHom _ _).trans
      (Finset.sum_congr rfl fun j _ => (conjLinear ρ).map_smul _ _)
  refine ⟨a, b, conjLinear τ ∘ v, conjLinear τ ∘ z, hk, ?_, fun j =>
    ⟨conjugateBy_mem_cylinderSections hτ (hv0 j).1,
      h.isSolution hτ hB hB' hc (hv0 j).1 (hv0 j).2⟩, fun u hu h0 => ?_,
    fun j => conjugateBy_mem_cylinderSections hτ (hz j), fun y hyQ => ?_⟩
  · exact .of_comp (conjLinear σ) ((funext fun j => h1 (hv0 j).1 :
      conjLinear σ ∘ conjLinear τ ∘ v = v).symm ▸ hv)
  · have h4 := Submodule.mem_map_of_mem (f := conjLinear τ)
      (hs _ (conjugateBy_mem_cylinderSections hσ hu) (hσk.isSolution hσ hB' hB hσc hu h0))
    rw [Submodule.map_span, ← range_comp] at h4
    exact (h2 hu) ▸ h4
  · refine (existsUnique_congr fun c => ?_).1 (hy _ (conjugateBy_mem_cylinderSections hσ hyQ))
    constructor
    · rintro ⟨u, hu, h0⟩
      have h4 := h.agreeOnCharts hτ hB hB' hc hu h0
      rw [h3] at h4
      exact ⟨_, conjugateBy_mem_cylinderSections hτ hu, (h2 hyQ) ▸ h4⟩
    · rintro ⟨u, hu, h0⟩
      have h4 := hσk.agreeOnCharts hσ hB' hB hσc hu h0
      rw [h3] at h4
      simp only [Function.comp_apply, h1 (hz _)] at h4
      exact ⟨_, conjugateBy_mem_cylinderSections hσ hu, h4⟩

end Index

/-- **Trajectories** and their indices. -/
theorem Keeps.isFlowLine {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (hB : IsFlowLine g π L α β B) :
    IsFlowLine g π L' (carriedForm τ α) (carriedForm τ β) (fun t => carriedForm τ (B t)) ∧
      ∀ k, HasIndex g π L B k → HasIndex g π L' (fun t => carriedForm τ (B t)) k := by
  obtain ⟨hB, hs, hd, hl, hr⟩ := hB
  have hB' (t : ℝ) := isConnection_carriedForm hτ (hB t)
  have hc (t : ℝ) : Carries τ (B t) (carriedForm τ (B t)) := carries_carriedForm hτ
  obtain ⟨hs', hl'⟩ := isExpSmall_carriedForm hτ hα hB hs
  refine ⟨⟨hB', hs', fun t i μ x hx => ?_, hl' _ hl, (isExpSmall_carriedForm hτ hβ hB hs).2 _ hr⟩,
    fun k => h.hasIndex hτ hB hB' hc⟩
  have h1 : DifferentiableAt ℝ (fun s => B s i x μ) t :=
    (((hs i μ).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
      (mk_mem_prod (mem_univ t) hx))).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h2 : deriv (fun s => carriedForm τ (B s) i x μ) t =
      τ i x * deriv (fun s => B s i x μ) t * star (τ i x) := by
    simp only [carriedForm, if_pos hx]
    exact (((h1.hasDerivAt.const_mul _).sub_const _).mul_const _).deriv
  rw [h2, h.vectorField_eq hτ (hB t) (hB' t) (hc t) hx, ← add_mul, ← mul_add, hd t i μ x hx,
    mul_zero, zero_mul]

end FurtherProofs.Orbifold.Official
