/-
The instanton complex sees a perturbation only near the trajectories which it counts.
-/
import Canon.InstantonFloer.Admissible.Operators
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.InstantonFloer.Admissible.TangentVectors
import Canon.Lemmas.InstantonFloer.Admissible.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ComplexStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.OperatorCongr

/-!
# Perturbations with one gradient near the trajectories

Two good perturbations with the same critical connections may have one gradient near each critical
connection and near each trajectory of index at most four of either of them.  Then the orientations
of the generators serve both, and the signed counts and the integrals over the moduli spaces of
trajectories are the same.

## Main definition

* `AgreeNear`: two perturbations have one gradient near a connection.

## Main result

* `exists_orientationData_of_agreeNear`: counts and integrals for the second perturbation.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonFloer.Admissible GaugeAnalysis
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {w : Set M}

section Agree

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {π π' : Perturbation A univ w}
  {P : BifoldBundle A} {L : SpinLift P (univ \ (∅ ∪ w))}

variable (g π π' L) in
/-- Two perturbations have one gradient near a connection, on each line through it. -/
def AgreeNear (B : FrameOneForm A) : Prop :=
  ∀ b, P.IsOneForm b → ∀ᶠ s in 𝓝 (0 : ℝ),
    π'.gradient g L (B + s • b) = π.gradient g L (B + s • b)

namespace AgreeNear

variable {B : FrameOneForm A} (h : AgreeNear g π π' L B)

include h

/-- The two perturbations may be exchanged. -/
theorem symm : AgreeNear g π' π L B :=
  fun b hb => (h b hb).mono fun _ => Eq.symm

/-- The gradients at the connection are equal. -/
theorem gradient_eq : π'.gradient g L B = π.gradient g L B := by
  have h0 : B + (0 : ℝ) • (0 : FrameOneForm A) = B :=
    funext fun i => funext fun x => funext fun μ =>
      (congrArg (B i x μ + ·) (FlatModel.zero_smul_end 0)).trans (add_zero _)
  have h1 := (h 0 (pairForms P).zero_mem.2).self_of_nhds
  rwa [h0] at h1

/-- The derivatives of the gradients are equal. -/
theorem gradientDeriv_eq {b : FrameOneForm A} (hb : P.IsOneForm b) :
    π'.gradientDeriv g L B b = π.gradientDeriv g L B b :=
  funext fun i => funext fun x => funext fun μ => EventuallyEq.deriv_eq
    ((h b hb).mono fun _ hs => congrArg (fun ν : FrameOneForm A => ν i x μ) hs)

/-- The extended Hessians are equal on pairs of forms. -/
theorem extendedHessian_eq {u : FramePair A} (hu : P.IsOneForm u.2) :
    extendedHessian g π' L B u = extendedHessian g π L B u := by
  rw [extendedHessian, h.gradientDeriv_eq hu, extendedHessian]

end AgreeNear

variable {B : ℝ → FrameOneForm A} (h : ∀ t, AgreeNear g π π' L (B t))

include h

/-- A gradient line for one perturbation is one for the other. -/
theorem isFlowLine_of_agreeNear {α β : FrameOneForm A} (hB : IsFlowLine g π L α β B) :
    IsFlowLine g π' L α β B :=
  ⟨hB.1, hB.2.1, fun t i μ x hx => by
    rw [vectorField, (h t).gradient_eq]
    exact hB.2.2.1 t i μ x hx, hB.2.2.2⟩

/-- The linearised operators are equal on sections over the cylinder. -/
theorem linearizedOperator_eq {u : ℝ → FramePair A} (hu : u ∈ cylinderSections P) :
    linearizedOperator g π' L B u = linearizedOperator g π L B u :=
  funext fun t => by
    rw [linearizedOperator, (h t).extendedHessian_eq (hu.1 t).2, linearizedOperator]

/-- The index of a path is the same for both perturbations. -/
theorem hasIndex_of_agreeNear {k : ℤ} (hB : HasIndex g π L B k) : HasIndex g π' L B k := by
  obtain ⟨n, m, v, z, hd, hv, hk, hs, hz, hy⟩ := hB
  refine ⟨n, m, v, z, hd, hv, fun j => ⟨(hk j).1, ?_⟩, fun u hu hu0 => hs u hu ?_, hz,
    fun y hy' => (existsUnique_congr fun c => exists_congr fun u =>
      and_congr_right fun hu => ?_).1 (hy y hy')⟩
  · rw [linearizedOperator_eq h (hk j).1]
    exact (hk j).2
  · rwa [← linearizedOperator_eq h hu]
  · rw [linearizedOperator_eq h hu]

/-- The operators which orient trajectories are equal on pairs of forms. -/
theorem pathOperator_eq (hA : A.IsOriented) (ξ : UnitField g) (s : ℝ → ℝ) {u : FramePairPath A}
    (hu : ∀ t, u t ∈ pairForms P) : pathOperator ξ π' L B s u = pathOperator ξ π L B s u :=
  funext fun t => by
    rw [pathOperator, pathOperator, deformedHessian, deformedHessian,
      (h t).extendedHessian_eq (hu t).2,
      (h t).extendedHessian_eq (pairI_mem_pairForms hA ξ (hu t)).2]

/-- The operators which orient trajectories are equal on smooth sections with compact support. -/
theorem pathOperator_test (hA : A.IsOriented) (ξ : UnitField g) (s : ℝ → ℝ) :
    ∀ u ∈ testSections P, pathOperator ξ π' L B s u = pathOperator ξ π L B s u :=
  fun _ hu => pathOperator_eq h hA ξ s hu.1

end Agree

/-- Quotients of subtypes by equal relations. -/
private theorem biTotal_quot {α : Type*} {F F' : α → Prop} {R R' : α → α → Prop}
    (hF : F = F') (hR : R = R') :
    Relator.BiTotal fun (o : Quot fun b c : {b // F b} => R b.1 c.1)
      (o' : Quot fun b c : {b // F' b} => R' b.1 c.1) =>
        ∀ b, (∃ h : F b, Quot.mk _ ⟨b, h⟩ = o) ↔ ∃ h : F' b, Quot.mk _ ⟨b, h⟩ = o' := by
  subst hF hR
  exact ⟨fun o => ⟨o, fun _ => Iff.rfl⟩, fun o => ⟨o, fun _ => Iff.rfl⟩⟩

/-- **The orientations of two operators** which agree on smooth sections with compact support are
given by the same framings. -/
theorem biTotal_orientations {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}
    {D D' : FramePairPath A → FramePairPath A} (h : ∀ u ∈ testSections P, D u = D' u) :
    Relator.BiTotal fun (o : DetOrientation P D) (o' : DetOrientation P D') =>
      ∀ b, o.IsGivenBy b ↔ o'.IsGivenBy b :=
  biTotal_quot (F := IsFraming P D) (F' := IsFraming P D') (R := fun b c => HasRelSign P D b c 1)
    (R' := fun b c => HasRelSign P D' b c 1) (funext fun _ => propext (isFraming_congr h))
    (funext fun b => funext fun c => by simp only [HasRelSign, extend_congr h])

/-- A signed sum depends only on the signs of its members. -/
theorem signedSum_congr {α : Type*} {S : Set α} {R R' : α → ℤ → Prop}
    (h : ∀ x ∈ S, ∀ σ, R x σ ↔ R' x σ) :
    InstantonFloer.Closed.signedSum S R = InstantonFloer.Closed.signedSum S R' := by
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [show R x = R' x from funext fun σ => propext (h x hx σ)]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {a : InstantonFloer.Admissible.FloerData o w} {π' : Perturbation a.atlas univ w}

variable (a π') in
/-- The data with another perturbation. -/
abbrev changedData (hg : IsGoodUpTo a.metric π' 5) : InstantonFloer.Admissible.FloerData o w :=
  { a with perturbation := π', isGood := hg }

variable {hg : IsGoodUpTo a.metric π' 5}

/-- The operators along a path near which the gradients agree, on smooth sections with compact
support. -/
theorem pathOperator_testSections {P : BifoldBundle a.atlas} {L : SpinLift P (univ \ (∅ ∪ w))}
    {B : ℝ → FrameOneForm a.atlas} (h : ∀ t, AgreeNear a.metric a.perturbation π' L (B t))
    (ξ : UnitField a.metric) (s : ℝ → ℝ) :
    ∀ u ∈ testSections P, pathOperator ξ π' L B s u = pathOperator ξ a.perturbation L B s u :=
  fun _ hu => pathOperator_eq h a.isOriented _ _ hu.1

/-- The representatives and orientations of the generators serve the other perturbation. -/
theorem exists_changedOrientation (d : OrientationData a)
    (hc : ∀ c : MarkedConnection a.atlas univ w,
      c.form ∈ criticalForms a.metric π' c.spin ↔
        c.form ∈ criticalForms a.metric a.perturbation c.spin)
    (hn : ∀ c : MarkedConnection a.atlas univ w, c.form ∈ criticalForms a.metric π' c.spin →
      AgreeNear a.metric a.perturbation π' c.spin c.form) :
    ∃ (d' : OrientationData (changedData a π' hg))
      (e : a.CriticalClass ≃ (changedData a π' hg).CriticalClass), d'.field = d.field ∧
        ∀ x, d'.rep (e x) = d.rep x ∧
          ∀ b, (d'.orientation (e x)).IsGivenBy b ↔ (d.orientation x).IsGivenBy b := by
  let e₀ : a.toWebData.CriticalPoint ≃ (changedData a π' hg).toWebData.CriticalPoint :=
    Equiv.subtypeEquivRight fun c => (hc c).symm
  let e : a.CriticalClass ≃ (changedData a π' hg).CriticalClass :=
    Quot.congr e₀ fun ⟨_, _⟩ ⟨_, _⟩ => Iff.rfl
  have h (x : (changedData a π' hg).CriticalClass) :
      ∃ (c : {c : (changedData a π' hg).toWebData.CriticalPoint // Quot.mk _ c = x})
        (O : DetOrientation c.1.1.bundle (endOperator d.field π' c.1.1.spin c.1.1.form)),
        c.1.1 = d.rep (e.symm x) ∧ ∀ b, O.IsGivenBy b ↔ (d.orientation (e.symm x)).IsGivenBy b := by
    have h1 := (hc (d.rep (e.symm x))).2 (d.representative (e.symm x)).1.2
    obtain ⟨O, hO⟩ := (biTotal_orientations (pathOperator_test
      (fun _ => hn (d.rep (e.symm x)) h1) a.isOriented d.field _)).right (d.orientation (e.symm x))
    exact ⟨⟨⟨d.rep (e.symm x), h1⟩, (congrArg e (d.representative (e.symm x)).2).trans
      (e.apply_symm_apply x)⟩, O, rfl, hO⟩
  choose c O hcO using h
  refine ⟨⟨d.field, c, O⟩, e, rfl, fun x => ?_⟩
  have h1 := hcO (e x)
  rw [e.symm_apply_apply] at h1
  exact h1

variable {d : OrientationData a} {d' : OrientationData (changedData a π' hg)}
  {x y : a.CriticalClass} {x' y' : (changedData a π' hg).CriticalClass}
  (hf : d'.field = d.field)
  (hx : d'.rep x' = d.rep x ∧ ∀ b, (d'.orientation x').IsGivenBy b ↔ (d.orientation x).IsGivenBy b)
  (hy : d'.rep y' = d.rep y ∧ ∀ b, (d'.orientation y').IsGivenBy b ↔ (d.orientation y).IsGivenBy b)
  {B : ℝ → FrameOneForm a.atlas}

include hf hx hy in
/-- The signs of frames along a path near which the gradients agree. -/
theorem isFrameSign_changed_iff
    (h : ∀ t, AgreeNear a.metric a.perturbation π' (d.rep x).spin (B t))
    {k : ℕ} {v : Fin k → FramePairPath a.atlas} {σ : ℤ} :
    d'.IsFrameSign x' y' B v σ ↔ d.IsFrameSign x y B v σ := by
  have h0 : Relator.BiTotal fun (p' : DetOrientation (d'.rep x').bundle
        (pathOperator d'.field π' (d'.rep x').spin B fun _ => 0)) (p : d.PathOrientation x B) =>
      ∀ b, p'.IsGivenBy b ↔ p.IsGivenBy b := by
    rw [hf, hx.1]
    exact biTotal_orientations (pathOperator_test h a.isOriented d.field _)
  refine h0.rel_exists fun p' p hp => and_congr ?_ ?_
  · simp only [DetOrientation.IsGivenByKernel, hp, hf]
    rw [hx.1]
    refine and_congr_left' (forall_congr' fun j => and_congr_right fun hv => ?_)
    rw [pathOperator_eq h a.isOriented _ _ hv.1]
    simp only [extend_congr (pathOperator_test h a.isOriented d.field _)]
  · have h1 {τ β} : d'.IsEnd x' y' τ β ↔ d.IsEnd x y τ β :=
      OrientationData.isEnd_iff_of_rep_eq hx.1 hy.1
    simp only [OrientationData.GluesWithSign, h1, hp, hf, hx.2, hy.2]
    rw [hx.1]
    refine and_congr_right fun _ => exists_congr fun τ => exists_congr fun β =>
      and_congr_right fun _ => and_congr
        ⟨isFlowLine_of_agreeNear fun t => (h t).symm, isFlowLine_of_agreeNear h⟩
          (exists_congr fun b => exists_congr fun f => exists_congr fun g => exists_congr fun c =>
            and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
              and_congr_right fun _ => and_congr
                (isComplexFraming_congr (pathOperator_test h a.isOriented d.field _))
                (isTransportSign_congr fun T r =>
                  pathOperator_test (fun t => h _) a.isOriented d.field _))

variable [T2Space M] (hc : ∀ c : MarkedConnection a.atlas univ w,
    c.form ∈ criticalForms a.metric π' c.spin ↔
      c.form ∈ criticalForms a.metric a.perturbation c.spin)
  (hB : ∀ (c : MarkedConnection a.atlas univ w) (β : FrameOneForm a.atlas)
    (B : ℝ → FrameOneForm a.atlas), c.form ∈ criticalForms a.metric π' c.spin →
      β ∈ criticalForms a.metric π' c.spin → ∀ k ≤ 4,
        IsFlowLine a.metric a.perturbation c.spin c.form β B ∧
            HasIndex a.metric a.perturbation c.spin B k ∨
          IsFlowLine a.metric π' c.spin c.form β B ∧ HasIndex a.metric π' c.spin B k →
        ∀ t, AgreeNear a.metric a.perturbation π' c.spin (B t))

include hc hB

/-- Near the trajectories of index at most four the gradients agree. -/
theorem agreeNear_of_isEnd {τ : FrameZeroForm a.atlas} {β : FrameOneForm a.atlas}
    (hβ : d.IsEnd x y τ β) {k : ℤ} (hk : k ≤ 4)
    (h : IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B ∧
        HasIndex a.metric a.perturbation (d.rep x).spin B k ∨
      IsFlowLine a.metric π' (d.rep x).spin (d.rep x).form β B ∧
        HasIndex a.metric π' (d.rep x).spin B k) (t : ℝ) :
    AgreeNear a.metric a.perturbation π' (d.rep x).spin (B t) := by
  have h1 : (d.rep y).IsIso
    ⟨(d.rep x).bundle, β, hβ.1, (d.rep x).spin, (d.rep x).isMarking⟩ τ := hβ.2
  exact hB _ β B ((hc _).2 (d.representative x).1.2)
    (mem_criticalSet_of_isIso _ _ h1 ((hc _).2 (d.representative y).1.2)) k hk h t

include hx hy

/-- The trajectories of index at most four are the same. -/
theorem trajectories_changed {k : ℤ} (hk : k ≤ 4) :
    d'.trajectories x' y' k = d.trajectories x y k := by
  ext B
  refine exists_congr fun τ => exists_congr fun β => ?_
  rw [OrientationData.isEnd_iff_of_rep_eq hx.1 hy.1, hx.1]
  refine and_congr_right fun hβ => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := agreeNear_of_isEnd hc hB hβ hk (Or.inr h)
    exact ⟨isFlowLine_of_agreeNear (fun t => (h1 t).symm) h.1,
      hasIndex_of_agreeNear (fun t => (h1 t).symm) h.2⟩
  · have h1 := agreeNear_of_isEnd hc hB hβ hk (Or.inl h)
    exact ⟨isFlowLine_of_agreeNear h1 h.1, hasIndex_of_agreeNear h1 h.2⟩

include hf

/-- The signs of frames along trajectories of index at most four are the same. -/
theorem isFrameSign_trajectory_iff {k : ℤ} (hk : k ≤ 4) (h : B ∈ d.trajectories x y k) {n : ℕ}
    {v : Fin n → FramePairPath a.atlas} {σ : ℤ} :
    d'.IsFrameSign x' y' B v σ ↔ d.IsFrameSign x y B v σ := by
  obtain ⟨τ, β, hβ, h⟩ := h
  exact isFrameSign_changed_iff hf hx hy (agreeNear_of_isEnd hc hB hβ hk (Or.inl h))

/-- The parametrised pieces of the spaces of trajectories are the same. -/
theorem isParametrisation_changed_iff {k : ℕ} (hk : k ≤ 4) {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
    {v : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas}
    {σ : EuclideanSpace ℝ (Fin k) → ℤ} :
    d'.IsParametrisation x' y' V φ v σ ↔ d.IsParametrisation x y V φ v σ := by
  have hk' : (k : ℤ) ≤ 4 := mod_cast hk
  rw [OrientationData.isParametrisation_iff, OrientationData.isParametrisation_iff,
    trajectories_changed hx hy hc hB hk', hx.1]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun s _ => and_congr_right fun h =>
      and_congr_left' (isFrameSign_trajectory_iff hf hx hy hc hB hk' h)

/-- The integrals over the spaces of trajectories are the same. -/
theorem isModuliIntegral_changed_iff {k : ℕ} (hk : k ≤ 4) {Ω : TrajectoryForm a.atlas k} {r : ℝ} :
    d'.IsModuliIntegral x' y' Ω r ↔ d.IsModuliIntegral x y Ω r := by
  simp only [OrientationData.IsModuliIntegral, IsSignedIntegral,
    isParametrisation_changed_iff hf hx hy hc hB hk,
    trajectories_changed hx hy hc hB (mod_cast hk : (k : ℤ) ≤ 4)]

/-- The signed counts of trajectories are the same. -/
theorem count_changed : d'.count x' y' = d.count x y := by
  rw [OrientationData.count, trajectories_changed hx hy hc hB (by norm_num)]
  refine signedSum_congr fun O hO σ => ?_
  obtain ⟨B, ⟨τ, β, hβ, h⟩, rfl⟩ := hO
  exact forall₂_congr fun C ⟨_, hC⟩ =>
    and_congr (by rw [trajectories_changed hx hy hc hB (by norm_num)])
      (hC ▸ isFrameSign_changed_iff hf hx hy fun _ =>
        agreeNear_of_isEnd hc hB hβ (by norm_num) (Or.inl h) _)

omit hf hx hy

/-- **Counts and integrals depend on the perturbation only near the trajectories.** -/
theorem exists_orientationData_of_agreeNear (hg : IsGoodUpTo a.metric π' 5)
    (hn : ∀ c : MarkedConnection a.atlas univ w, c.form ∈ criticalForms a.metric π' c.spin →
      AgreeNear a.metric a.perturbation π' c.spin c.form) (d : OrientationData a) :
    ∃ (d' : OrientationData (changedData a π' hg))
      (e : a.CriticalClass ≃ (changedData a π' hg).CriticalClass),
      (∀ x, d'.rep (e x) = d.rep x) ∧ (∀ x y, d'.count (e x) (e y) = d.count x y) ∧
        ∀ x y, ∀ k : ℕ, k ≤ 4 → ∀ (Ω : TrajectoryForm a.atlas k) (r : ℝ),
          d'.IsModuliIntegral (e x) (e y) Ω r ↔ d.IsModuliIntegral x y Ω r := by
  obtain ⟨d', e, hf, h⟩ := exists_changedOrientation (hg := hg) d hc hn
  exact ⟨d', e, fun x => (h x).1, fun x y => count_changed hf (h x) (h y) hc hB,
    fun x y k hk Ω r => isModuliIntegral_changed_iff hf (h x) (h y) hc hB hk⟩

end FurtherProofs.InstantonKnot.Official
