/-
The index of a path of connections under isomorphisms of marked bundles.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Conjugation
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Solutions

/-!
# The index and isomorphisms of marked bundles

An isomorphism of marked bundles conjugates the decaying sections and the linearised operators along
paths of connections, so it keeps the index.

## Main results

* `conjugate_mem_cylinderSections`: the decaying sections.
* `hasIndex_of_carries`: the index.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.TwistedOrientation GaugeAnalysis.BifoldConnection
open InstantonFloer.Admissible FarTopology.Excision.FrameHolonomy

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- An isomorphism of bundles carries decaying sections to decaying sections. -/
theorem conjugate_mem_cylinderSections (hτ : P.IsBundleIso Q τ) {u : FramePairPath A}
    (hu : u ∈ cylinderSections P) : conjugate τ u ∈ cylinderSections Q := by
  obtain ⟨h1, h2, δ, hδ, h3⟩ := hu
  have h4 (t : ℝ) (_ : t ∈ univ) := (Real.exp_pos (-δ * |t|)).le
  have h5 := (hasPairBounds_iff h4).2 h3
  have h6 i := bounds_conj (A.isOpen_domain i) (hτ.1 i) (h2 i).1
  have h7 i μ := bounds_conj (A.isOpen_domain i) (hτ.1 i) ((h2 i).2 μ)
  exact ⟨fun t => isForms_conjugateBy hτ (h1 t).1 (h1 t).2,
    fun i => ⟨(h6 i).1, fun μ => (h7 i μ).1⟩, δ, hδ, (hasPairBounds_iff h4).1 fun i =>
      ⟨(h6 i).2 _ _ (h5 i).1, fun μ => (h7 i μ).2 _ _ ((h5 i).2 μ)⟩⟩

variable [IsManifold I ∞ M] [T2Space M] {g : BifoldMetric A} {w : Set M} {π : Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {L' : SpinLift Q (univ \ (∅ ∪ w))} {B B' : ℝ → FrameOneForm A}

/-- The linearised operator of a conjugated section. -/
theorem linearizedOperator_conjugate (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ) (hB : ∀ t, P.IsConnection (B t))
    (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t)) {u : FramePairPath A}
    (hu : u ∈ cylinderSections P) : AgreeOnCharts (linearizedOperator g π L' B' (conjugate τ u))
      (conjugate τ (linearizedOperator g π L B u)) := by
  intro t i x hx
  obtain ⟨h1, h2⟩ := extendedHessian_conj g π hτ (hc t) (hB t) (hB' t) hL (hu.1 t).1 (hu.1 t).2 hx
  have hn := (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds (mk_mem_prod (mem_univ t) hx)
  have hd : DifferentiableAt ℝ (fun s => (u s).1 i x) t :=
    ((((hu.2.1 i).1.contDiffAt hn)).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have hd' (μ : Fin 3) : DifferentiableAt ℝ (fun s => (u s).2 i x μ) t :=
    (((((hu.2.1 i).2 μ).contDiffAt hn)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h3 (a b : End3) : τ i x * (a + b) * star (τ i x) =
      τ i x * a * star (τ i x) + τ i x * b * star (τ i x) := by rw [mul_add, add_mul]
  refine ⟨(congrArg₂ (· + ·) ?_ h1).trans (h3 _ _).symm, funext fun μ =>
    (congrArg₂ (· + ·) ?_ (h2 μ)).trans (h3 _ _).symm⟩
  · exact ((hd.hasDerivAt.const_mul _).mul_const _).deriv
  · exact (((hd' μ).hasDerivAt.const_mul _).mul_const _).deriv

/-- An isomorphism carries solutions of the linearised equation to solutions. -/
theorem isSolution_conjugate (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ)
    (hB : ∀ t, P.IsConnection (B t)) (hB' : ∀ t, Q.IsConnection (B' t))
    (hc : ∀ t, Carries τ (B t) (B' t)) {u : FramePairPath A} (hu : u ∈ cylinderSections P)
    (h : AgreeOnCharts (linearizedOperator g π L B u) 0) :
    AgreeOnCharts (linearizedOperator g π L' B' (conjugate τ u)) 0 := by
  intro t i x hx
  obtain ⟨h1, h2⟩ := linearizedOperator_conjugate (g := g) (π := π) hτ hL hB hB' hc hu t i x hx
  obtain ⟨h3, h4⟩ := h t i x hx
  have h5 {a : End3} (ha : a = 0) : τ i x * a * star (τ i x) = 0 :=
    (congrArg (· * star (τ i x)) (ha ▸ mul_zero (τ i x))).trans (zero_mul _)
  exact ⟨h1.trans (h5 h3), h2.trans (funext fun μ => h5 (congrFun h4 μ))⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- The components of a path of pairs plus a combination. -/
theorem add_sum_apply {m : ℕ} (c : Fin m → ℝ) (z : Fin m → FramePairPath A) (u : FramePairPath A)
    (t : ℝ) (i : A.Index) (x : Coord 3) :
    ((u + ∑ j, c j • z j) t).1 i x = (u t).1 i x + ∑ j, c j • (z j t).1 i x ∧
      ∀ μ, ((u + ∑ j, c j • z j) t).2 i x μ = (u t).2 i x μ + ∑ j, c j • (z j t).2 i x μ := by
  constructor
  · simp [Prod.fst_sum]
  · intro μ
    simp [Prod.snd_sum]

/-- Solutions of the linearised equation up to given sections. -/
theorem agreeOnCharts_conjugate (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ) (hB : ∀ t, P.IsConnection (B t))
    (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t)) {m : ℕ} {c : Fin m → ℝ}
    {z : Fin m → FramePairPath A} {u y : FramePairPath A} (hu : u ∈ cylinderSections P)
    (h : AgreeOnCharts (linearizedOperator g π L B u + ∑ j, c j • z j) y) :
    AgreeOnCharts (linearizedOperator g π L' B' (conjugate τ u) + ∑ j, c j • conjugate τ (z j))
      (conjugate τ y) := by
  intro t i x hx
  obtain ⟨h1, h2⟩ := linearizedOperator_conjugate (g := g) (π := π) hτ hL hB hB' hc hu t i x hx
  obtain ⟨h3, h4⟩ := h t i x hx
  obtain ⟨h5, h6⟩ := add_sum_apply c z (linearizedOperator g π L B u) t i x
  obtain ⟨h7, h8⟩ := add_sum_apply c (fun j => conjugate τ (z j))
    (linearizedOperator g π L' B' (conjugate τ u)) t i x
  have h9 (a b : End3) : τ i x * a * star (τ i x) + τ i x * b * star (τ i x) =
      τ i x * (a + b) * star (τ i x) := by rw [mul_add, add_mul]
  refine ⟨?_, funext fun μ => ?_⟩
  · rw [h7, h1]
    refine (congrArg _ (sum_smul_conj _ _ c fun j => (z j t).1 i x)).trans ((h9 _ _).trans ?_)
    rw [← h5, h3]
    rfl
  · rw [h8, congrFun h2 μ]
    refine (congrArg _ (sum_smul_conj _ _ c fun j => (z j t).2 i x μ)).trans ((h9 _ _).trans ?_)
    rw [← h6, h4]
    rfl

/-- **The index is kept by isomorphisms of marked bundles.** -/
theorem hasIndex_of_carries (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ)
    (hB : ∀ t, P.IsConnection (B t)) (hB' : ∀ t, Q.IsConnection (B' t))
    (hc : ∀ t, Carries τ (B t) (B' t)) {k : ℤ} (h : HasIndex g π L B k) :
    HasIndex g π L' B' k := by
  obtain ⟨a, b, v, z, hk, hv, hv0, hs, hz, hy⟩ := h
  set σ : FrameZeroForm A := fun i x => star (τ i x)
  have hσ := isBundleIso_star hτ
  have hσL := isCompatible_symm hτ hL
  have hσc t := carries_star hτ (hc t)
  have h1 {u : FramePairPath A} (hu : u ∈ cylinderSections P) : conjugate σ (conjugate τ u) = u :=
    (conjugateBy_star_conjugateBy hτ.2.1 (mem_weightedSections_of_mem_cylinderSections hu)).1
  have h2 {u : FramePairPath A} (hu : u ∈ cylinderSections Q) : conjugate τ (conjugate σ u) = u :=
    (conjugateBy_star_conjugateBy hτ.2.1 (mem_weightedSections_of_mem_cylinderSections hu)).2
  refine ⟨a, b, fun j => conjugate τ (v j), fun j => conjugate τ (z j), hk, ?_, fun j =>
    ⟨conjugate_mem_cylinderSections hτ (hv0 j).1,
      isSolution_conjugate hτ hL hB hB' hc (hv0 j).1 (hv0 j).2⟩, fun u hu h0 => ?_,
    fun j => conjugate_mem_cylinderSections hτ (hz j), fun y hyQ => ?_⟩
  · have h4 : (conjLinear σ ∘ fun j => conjugate τ (v j)) = v := funext fun j => h1 (hv0 j).1
    exact .of_comp (conjLinear σ) (h4.symm ▸ hv)
  · have h4 := hs _ (conjugate_mem_cylinderSections hσ hu)
      (isSolution_conjugate hσ hσL hB' hB hσc hu h0)
    have h5 := Submodule.mem_map_of_mem (f := conjLinear τ) h4
    rw [Submodule.map_span, ← range_comp] at h5
    exact (h2 hu) ▸ h5
  · refine (existsUnique_congr fun c => ?_).1 (hy _ (conjugate_mem_cylinderSections hσ hyQ))
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨_, conjugate_mem_cylinderSections hτ hu, ?_⟩
      have h4 := agreeOnCharts_conjugate hτ hL hB hB' hc hu h
      rwa [h2 hyQ] at h4
    · rintro ⟨u, hu, h⟩
      refine ⟨_, conjugate_mem_cylinderSections hσ hu, ?_⟩
      have h4 := agreeOnCharts_conjugate hσ hσL hB' hB hσc hu h
      rwa [show ∑ j, c j • conjugate σ (conjugate τ (z j)) = ∑ j, c j • z j from
        Finset.sum_congr rfl fun j _ => congrArg _ (h1 (hz j))] at h4

end FurtherProofs.InstantonKnot.Official
