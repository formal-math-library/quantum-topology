/-
Trajectories of the complex of a strongly marked bifold.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Orientations
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryClass

/-!
# Trajectories of a strongly marked bifold

An isomorphism of marked bundles carries trajectories to trajectories and keeps their index.  With
strong marking, marked connections have no automorphisms.  So the trajectories between two classes,
up to isomorphism and translation in time, are the trajectories which start at one connection of
the first class, up to translation alone.

## Main results

* `GaugeAnalysis.StrongMarking.isFlowLine_carriedForm`: isomorphisms carry trajectories.
* `GaugeAnalysis.StrongMarking.hasIndex_of_carries`: they keep the index.
* `GaugeAnalysis.StrongMarking.nonempty_unparametrisedTrajectory_equiv`: the case of strong marking.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FarTopology.Excision FarTopology.Excision.FrameHolonomy
open GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking GaugeAnalysis.TwistedOrientation

noncomputable section

namespace GaugeAnalysis.StrongMarking

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- Exponential smallness in terms of bounds. -/
theorem isExpSmall_iff {T : Set ℝ} {u : PairPaths A} :
    IsExpSmall T u ↔ ∃ δ > 0, HasPairBounds T (fun t => Real.exp (-δ * |t|)) u := by
  simp only [IsExpSmall, hasPairBounds_iff fun t _ => (Real.exp_pos _).le]

/-- Decaying sections are orienting sections. -/
theorem mem_orientingSections {u : PairPaths A} (hu : u ∈ cylinderSections P) :
    u ∈ orientingSections P := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨δ, hδ, h⟩ := isExpSmall_iff.1 h3
  have hle {c : ℝ} (hc : -δ ≤ c) (t : ℝ) : Real.exp (-δ * |t|) ≤ Real.exp (c * |t|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (abs_nonneg t))
  have hm {T : Set ℝ} {D : Set (Coord 3)} {e : ℝ → ℝ} {F : ℝ × Coord 3 → End3}
      (h : HasBounds D univ e F) : HasBounds D T e F := fun C hC hCD k => by
    obtain ⟨c, hc, h'⟩ := h C hC hCD k
    exact ⟨c, hc, fun t _ => h' t (mem_univ t)⟩
  refine mem_orientingSections_iff.2
    ⟨h1, h2, ⟨δ, hδ, fun i => ⟨hm (h i).1, fun μ => hm ((h i).2 μ)⟩⟩,
    fun η hη i => ⟨(hm (h i).1).mono fun t _ => hle (by linarith) t,
      fun μ => (hm ((h i).2 μ)).mono fun t _ => hle (by linarith) t⟩⟩

/-- An isomorphism of bundles carries decaying sections to decaying sections. -/
theorem conjugateBy_mem_cylinderSections (hτ : P.IsBundleIso Q τ) {u : PairPaths A}
    (hu : u ∈ cylinderSections P) : conjugateBy τ u ∈ cylinderSections Q := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨δ, hδ, h⟩ := isExpSmall_iff.1 h3
  have h6 i := bounds_conj (A.isOpen_domain i) (hτ.1 i) (h2 i).1
  have h7 i μ := bounds_conj (A.isOpen_domain i) (hτ.1 i) ((h2 i).2 μ)
  exact ⟨fun t => isForms_conjugateBy hτ (h1 t).1 (h1 t).2,
    fun i => ⟨(h6 i).1, fun μ => (h7 i μ).1⟩, isExpSmall_iff.2 ⟨δ, hδ, fun i =>
      ⟨(h6 i).2 _ _ (h i).1, fun μ => (h7 i μ).2 _ _ ((h i).2 μ)⟩⟩⟩

variable [IsManifold I ∞ M] [T2Space M] {g : BifoldMetric A} {π : Perturbation A U w}
  {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))} {B B' : ℝ → FrameOneForm A}

/-- The linearised operator of a conjugated section. -/
theorem linearizedOperator_conjugateBy (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) (hB : ∀ t, P.IsConnection (B t))
    (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t)) {u : PairPaths A}
    (hu : u ∈ cylinderSections P) : AgreeOnCharts (linearizedOperator g π L' B' (conjugateBy τ u))
      (conjugateBy τ (linearizedOperator g π L B u)) := by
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

omit [IsManifold I ∞ M] [T2Space M] in
/-- The components of a path of pairs plus a combination. -/
theorem add_sum_apply {m : ℕ} (c : Fin m → ℝ) (z : Fin m → PairPaths A) (u : PairPaths A)
    (t : ℝ) (i : A.Index) (x : Coord 3) :
    ((u + ∑ j, c j • z j) t).1 i x = (u t).1 i x + ∑ j, c j • (z j t).1 i x ∧
      ∀ μ, ((u + ∑ j, c j • z j) t).2 i x μ = (u t).2 i x μ + ∑ j, c j • (z j t).2 i x μ := by
  constructor
  · simp [Prod.fst_sum]
  · intro μ
    simp [Prod.snd_sum]

/-- Solutions of the linearised equation up to given sections. -/
theorem agreeOnCharts_conjugateBy (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) (hB : ∀ t, P.IsConnection (B t))
    (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t)) {m : ℕ} {c : Fin m → ℝ}
    {z : Fin m → PairPaths A} {u y : PairPaths A} (hu : u ∈ cylinderSections P)
    (h : AgreeOnCharts (linearizedOperator g π L B u + ∑ j, c j • z j) y) :
    AgreeOnCharts (linearizedOperator g π L' B' (conjugateBy τ u) + ∑ j, c j • conjugateBy τ (z j))
      (conjugateBy τ y) := by
  intro t i x hx
  obtain ⟨h1, h2⟩ := linearizedOperator_conjugateBy (g := g) (π := π) hτ hL hB hB' hc hu t i x hx
  obtain ⟨h3, h4⟩ := h t i x hx
  obtain ⟨h5, h6⟩ := add_sum_apply c z (linearizedOperator g π L B u) t i x
  obtain ⟨h7, h8⟩ := add_sum_apply c (fun j => conjugateBy τ (z j))
    (linearizedOperator g π L' B' (conjugateBy τ u)) t i x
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
theorem hasIndex_of_carries (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (U \ (S ∪ w)) τ)
    (hB : ∀ t, P.IsConnection (B t)) (hB' : ∀ t, Q.IsConnection (B' t))
    (hc : ∀ t, Carries τ (B t) (B' t)) {k : ℤ} (h : HasIndex g π L B k) :
    HasIndex g π L' B' k := by
  obtain ⟨a, b, v, z, hk, hv, hv0, hs, hz, hy⟩ := h
  set σ : FrameZeroForm A := fun i x => star (τ i x)
  have hσ := isBundleIso_star hτ
  have hσL := isCompatible_symm hτ hL
  have hσc t := carries_star hτ (hc t)
  have h1 {u : PairPaths A} (hu : u ∈ cylinderSections P) : conjugateBy σ (conjugateBy τ u) = u :=
    (conjugateBy_star_conjugateBy hτ.2.1 (mem_orientingSections hu)).1
  have h2 {u : PairPaths A} (hu : u ∈ cylinderSections Q) : conjugateBy τ (conjugateBy σ u) = u :=
    (conjugateBy_star_conjugateBy hτ.2.1 (mem_orientingSections hu)).2
  have h0 {P Q : BifoldBundle A} {τ : FrameZeroForm A} {L : SpinLift P (U \ (S ∪ w))}
      {L' : SpinLift Q (U \ (S ∪ w))} {B B' : ℝ → FrameOneForm A} (hτ : P.IsBundleIso Q τ)
      (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) (hB : ∀ t, P.IsConnection (B t))
      (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t)) {u : PairPaths A}
      (hu : u ∈ cylinderSections P) (h : AgreeOnCharts (linearizedOperator g π L B u) 0) :
      AgreeOnCharts (linearizedOperator g π L' B' (conjugateBy τ u)) 0 := by
    have h' := agreeOnCharts_conjugateBy (m := 0) (c := 0) (z := 0) (y := 0) hτ hL hB hB' hc hu
      (by simpa using h)
    rw [show conjugateBy τ (0 : PairPaths A) = 0 from (conjLinear τ).map_zero] at h'
    simpa using h'
  refine ⟨a, b, fun j => conjugateBy τ (v j), fun j => conjugateBy τ (z j), hk, ?_, fun j =>
    ⟨conjugateBy_mem_cylinderSections hτ (hv0 j).1, h0 hτ hL hB hB' hc (hv0 j).1 (hv0 j).2⟩,
    fun u hu hu0 => ?_, fun j => conjugateBy_mem_cylinderSections hτ (hz j), fun y hyQ => ?_⟩
  · have h4 : (conjLinear σ ∘ fun j => conjugateBy τ (v j)) = v := funext fun j => h1 (hv0 j).1
    exact .of_comp (conjLinear σ) (h4.symm ▸ hv)
  · have h4 := hs _ (conjugateBy_mem_cylinderSections hσ hu) (h0 hσ hσL hB' hB hσc hu hu0)
    have h5 := Submodule.mem_map_of_mem (f := conjLinear τ) h4
    rw [Submodule.map_span, ← range_comp] at h5
    exact (h2 hu) ▸ h5
  · refine (existsUnique_congr fun c => ?_).1 (hy _ (conjugateBy_mem_cylinderSections hσ hyQ))
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨_, conjugateBy_mem_cylinderSections hτ hu, ?_⟩
      have h4 := agreeOnCharts_conjugateBy hτ hL hB hB' hc hu h
      rwa [h2 hyQ] at h4
    · rintro ⟨u, hu, h⟩
      refine ⟨_, conjugateBy_mem_cylinderSections hσ hu, ?_⟩
      have h4 := agreeOnCharts_conjugateBy hσ hσL hB' hB hσc hu h
      rwa [show ∑ j, c j • conjugateBy σ (conjugateBy τ (z j)) = ∑ j, c j • z j from
        Finset.sum_congr rfl fun j _ => congrArg _ (h1 (hz j))] at h4

omit [IsManifold I ∞ M] [T2Space M] in
/-- The difference of two carried connections. -/
theorem carriedForm_sub_carriedForm {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (i : A.Index) (x : Coord 3) (μ : Fin 3) :
    (carriedForm τ B - carriedForm τ B') i x μ = τ i x * (B - B') i x μ * star (τ i x) := by
  by_cases hx : x ∈ A.domain i
  · simp [carriedForm, hx, mul_sub, sub_mul]
  · simp [carriedForm, hx, hB.2.1 i x hx, hB'.2.1 i x hx]

/-- **Isomorphisms of marked bundles carry trajectories to trajectories.** -/
theorem isFlowLine_carriedForm (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (U \ (S ∪ w)) τ)
    {α β : FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : IsFlowLine g π L α β B) :
    IsFlowLine g π L' (carriedForm τ α) (carriedForm τ β) fun t => carriedForm τ (B t) := by
  obtain ⟨hB, hs, hd, hl, hr⟩ := h
  have hB' t := isConnection_carriedForm hτ (hB t)
  have h1 {C : FrameOneForm A} (hC : P.IsConnection C) (i : A.Index) (μ : Fin 3) :=
    bounds_conj (A.isOpen_domain i) (hτ.1 i) (F := fun q => (B q.1 - C) i q.2 μ)
      ((hs i μ).sub ((hC.1 i μ).comp contDiffOn_snd fun _ hq => hq.2))
  have h2 {C : FrameOneForm A} (hC : P.IsConnection C) {T : Set ℝ}
      (hT : IsExpSmall T fun t => ((0 : FrameZeroForm A), B t - C)) :
      IsExpSmall T fun t => ((0 : FrameZeroForm A), carriedForm τ (B t) - carriedForm τ C) := by
    obtain ⟨δ, hδ, h3⟩ := isExpSmall_iff.1 hT
    refine isExpSmall_iff.2 ⟨δ, hδ, fun i => ⟨hasBounds_zero, fun μ => ?_⟩⟩
    simp only [carriedForm_sub_carriedForm (hB _) hC]
    exact (h1 hC i μ).2 _ _ ((h3 i).2 μ)
  refine ⟨hB', fun i μ => ?_, fun t i μ x hx => ?_, h2 hα hl, h2 hβ hr⟩
  · refine ((h1 hα i μ).1.add (((isConnection_carriedForm hτ hα).1 i μ).comp contDiffOn_snd
      fun _ hq => hq.2)).congr fun q _ => ?_
    exact eq_add_of_sub_eq (carriedForm_sub_carriedForm (τ := τ) (hB q.1) hα i q.2 μ)
  · have hc : Carries τ (B t) (carriedForm τ (B t)) := carries_carriedForm hτ
    have h4 (κ η : Fin 3) : curvature (carriedForm τ (B t)) i x κ η =
        τ i x * curvature (B t) i x κ η * star (τ i x) := by
      rw [← curvature_mul_of_carries hτ.1 (hB t).1 (hB' t).1 hc hx κ η, mul_assoc,
        mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
    have h5 := hd t i μ x hx
    have h6 : DifferentiableAt ℝ (fun s => B s i x μ) t :=
      (((hs i μ).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
        (mk_mem_prod (mem_univ t) hx))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h7 : deriv (fun s => carriedForm τ (B s) i x μ) t =
        τ i x * deriv (fun s => B s i x μ) t * star (τ i x) := by
      simp only [carriedForm, if_pos hx]
      exact (((h6.hasDerivAt.const_mul _).sub_const _).mul_const _).deriv
    rw [vectorField, Pi.add_apply, Pi.add_apply, Pi.add_apply] at h5 ⊢
    rw [h7, starTwo_conj g h4 μ, gradient_eq_conjForm π g hτ hc (hB t) (hB' t) hL, conjForm,
      ← add_mul, ← add_mul, ← mul_add, ← mul_add, h5, mul_zero, zero_mul]

omit [IsManifold I ∞ M] [T2Space M] in
/-- An isomorphism that carries one trajectory to another carries its start to the start. -/
theorem carries_start {α β α' β' : FrameOneForm A} (h : IsFlowLine g π L α β B)
    (h' : IsFlowLine g π L' α' β' B') {s : ℝ} (hc : ∀ t, Carries τ (B (t + s)) (B' t)) :
    Carries τ α α' := by
  intro i x hx μ
  have hs : Tendsto (fun t : ℝ => t + s) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  have e {C : ℝ → FrameOneForm A} {γ : FrameOneForm A}
      (h : IsExpSmall (Iic 0) fun t => ((0 : FrameZeroForm A), C t - γ)) :
      Tendsto (fun t => C t i x μ) atBot (𝓝 (γ i x μ)) := by
    simpa using (tendsto_of_isExpSmall h (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hx μ).add_const
      (γ i x μ)
  exact tendsto_nhds_unique ((e h'.2.2.2.1).mul_const _)
    ((((e h.2.2.2.1).comp hs).const_mul (τ i x)).sub_const _ |>.congr fun t => (hc t i x hx μ).symm)

omit [IsManifold I ∞ M] [T2Space M] in
/-- An isomorphism carries a connection to one connection only. -/
theorem eq_carriedForm_of_carries (hτ : P.IsBundleIso Q τ) {C C' : FrameOneForm A}
    (hC' : Q.IsConnection C') (h : Carries τ C C') : C' = carriedForm τ C := by
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · rw [carriedForm, if_pos hx, ← h i x hx μ, mul_assoc, mul_star_of_isRotation (hτ.2.1 i x hx),
      mul_one]
  · rw [carriedForm, if_neg hx, hC'.2.1 i x hx]
    rfl

section Count

variable (a : FloerData I S U w)

variable {a}

/-- **Trajectories of a strongly marked bifold.**  If marked connections have no automorphisms,
the trajectories between two classes up to isomorphism and translation are the trajectories from
one connection of the first class up to translation alone. -/
theorem nonempty_unparametrisedTrajectory_equiv
    (h : ∀ (c : MarkedConnection a.atlas U w) τ, c.IsIso c τ →
      ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1) (c : a.CriticalPoint) (y : a.CriticalClass)
    {X : Set (ℝ → FrameOneForm a.atlas)} (hX : ∀ B, B ∈ X ↔ ∃ (β : FrameOneForm a.atlas)
      (hβ : β ∈ criticalForms a.metric a.perturbation c.1.spin),
        IsFlowLine a.metric a.perturbation c.1.spin c.1.form β B ∧
          HasIndex a.metric a.perturbation c.1.spin B 1 ∧
            Quot.mk _ ⟨⟨c.1.bundle, β, hβ.1, c.1.spin, c.1.isMarking⟩, hβ⟩ = y) :
    Nonempty ((Quot fun B B' : X => ∃ s, ∀ t, B'.1 t = B.1 (t + s)) ≃
      a.UnparametrisedTrajectory (Quot.mk _ c) y) := by
  let f (B : X) : a.Trajectory (Quot.mk _ c) y :=
    ⟨(c.1, B.1), by
      obtain ⟨β, hβ, h1, h2, h3⟩ := (hX _).1 B.2
      exact ⟨c.2, β, hβ, h1, h2, rfl, h3⟩⟩
  let F : (Quot fun B B' : X => ∃ s, ∀ t, B'.1 t = B.1 (t + s)) →
      a.UnparametrisedTrajectory (Quot.mk _ c) y :=
    Quot.map f fun B B' ⟨s, hs⟩ => ⟨fun _ _ => 1, s, isBundleIso_refl _, isCompatible_refl _,
      fun t => by rw [show (f B').1.2 t = (f B).1.2 (t + s) from hs t]; exact carries_refl _⟩
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · rintro ⟨B⟩ ⟨B'⟩ e
    obtain ⟨τ, s, hτ⟩ := (unparametrisedTrajectory_eq_iff a (f B) (f B')).1 e
    obtain ⟨β, hβ, h1, -, -⟩ := (hX _).1 B.2
    obtain ⟨β', hβ', h1', -, -⟩ := (hX _).1 B'.2
    have h0 := h c.1 τ ⟨(hτ 0).1, carries_start h1 h1' fun t => (hτ t).2.1, (hτ 0).2.2⟩
    refine Quot.sound ⟨s, fun t => ?_⟩
    have h2 : Carries (fun _ _ => 1) (B.1 (t + s)) (B'.1 t) := fun i x hx μ => by
      have e : pderiv μ (τ i) x = pderiv μ (fun _ => (1 : End3)) x := by
        rw [pderiv, pderiv, EventuallyEq.fderiv_eq (mem_of_superset
          ((a.atlas.isOpen_domain i).mem_nhds hx) fun y hy => h0 i y hy)]
      have := (hτ t).2.1 i x hx μ
      rwa [h0 i x hx, e] at this
    exact (eq_carriedForm_of_carries (isBundleIso_refl _) (h1'.1 t) h2).trans
      (eq_carriedForm_of_carries (isBundleIso_refl _) (h1.1 (t + s)) (carries_refl _)).symm
  · rintro ⟨T⟩
    obtain ⟨hx, β, hβ, h1, h2, ex, ey⟩ := T.2
    obtain ⟨τ, hτ, hc, hL⟩ := (criticalClass_eq_iff a _ _).1 ex
    have h3 := isFlowLine_carriedForm hτ hL hx.1 hβ.1 h1
    rw [← eq_carriedForm_of_carries hτ c.1.isConnection hc] at h3
    let d : MarkedConnection a.atlas U w := ⟨T.1.1.bundle, β, hβ.1, T.1.1.spin, T.1.1.isMarking⟩
    let d' : MarkedConnection a.atlas U w :=
      ⟨c.1.bundle, _, isConnection_carriedForm hτ hβ.1, c.1.spin, c.1.isMarking⟩
    have h4 : d.IsIso d' τ := ⟨hτ, carries_carriedForm hτ, hL⟩
    have h5 := mem_criticalSet_of_isIso a.metric a.perturbation h4 hβ
    refine ⟨Quot.mk _ ⟨fun t => carriedForm τ (T.1.2 t), (hX _).2 ⟨_, h5, h3,
      hasIndex_of_carries hτ hL h1.1 h3.1 (fun t => carries_carriedForm hτ) h2,
      ((criticalClass_eq_iff a ⟨d, hβ⟩ ⟨d', h5⟩).2 ⟨τ, h4⟩).symm.trans ey⟩⟩, ?_⟩
    exact (Quot.sound ⟨τ, 0, hτ, hL, fun t => by rw [add_zero]; exact carries_carriedForm hτ⟩).symm

end Count

end GaugeAnalysis.StrongMarking
