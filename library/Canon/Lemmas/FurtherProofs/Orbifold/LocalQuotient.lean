/-
Orbifolds with bundles as quotients by finite groups near their points.
-/
import Mathlib.GroupTheory.CosetCover
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Local quotients

Near each of its points a Riemannian orbifold is the quotient of Euclidean space by a finite group
of isometries, and a bundle of quaternion algebras over it is the quotient of the trivial one by an
action of the group on the fibre.  Where the moves change the signs of coordinates, the group
consists of rotations of order two.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsLocalQuotient`: such presentations.

## Main results

* `FurtherProofs.Orbifold.IsLinearFrame.exists_isLocalQuotient`: linear charts.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isLocalQuotient`: they exist.
* `FurtherProofs.Orbifold.QuaternionBundle.IsLocalQuotient.involutive`: sign changes.
* `FurtherProofs.Orbifold.QuaternionBundle.IsLocalQuotient.exists_fixed`: vectors which the group
  keeps.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Metric Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A linear map which at each vector agrees with one of finitely many is one of them. -/
private theorem exists_eq_of_forall_exists {ι : Type*} [Finite ι] {P Q : Type*} [AddCommGroup P]
    [Module ℝ P] [AddCommGroup Q] [Module ℝ Q] {f : P →ₗ[ℝ] Q} {g : ι → P →ₗ[ℝ] Q}
    (h : ∀ v, ∃ i, f v = g i v) : ∃ i, f = g i := by
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun i => LinearMap.eqLocus f (g i)) (eq_univ_of_forall fun v => mem_iUnion.2 (h v))
  exact ⟨i, LinearMap.ext fun v => (hi ▸ Submodule.mem_top : v ∈ LinearMap.eqLocus f (g i))⟩

/-- If near the origin a differentiable map carries a linear map to one of finitely many others at
each point, then so does its derivative. -/
private theorem exists_fderiv_comp_eq {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {ι : Type*} [Finite ι] {c : P → Q}
    (hc : DifferentiableAt ℝ c 0) {g : P →L[ℝ] P} {A : ι → Q →L[ℝ] Q}
    (h : ∀ᶠ z in 𝓝 0, ∃ i, c (g z) = A i (c z)) :
    ∃ i, ∀ w, fderiv ℝ c 0 (g w) = A i (fderiv ℝ c 0 w) := by
  obtain ⟨i, hi⟩ := exists_eq_of_forall_exists (f := ((fderiv ℝ c 0).comp g).toLinearMap)
    (g := fun i => ((A i).comp (fderiv ℝ c 0)).toLinearMap) fun w => by
      obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ t : ℝ in 𝓝[≠] 0, c (t • g w) = A i (c (t • w)) := by
        by_contra! h1
        have h2 : Tendsto (fun t : ℝ => t • w) (𝓝[≠] 0) (𝓝 0) := by
          have h3 : Continuous fun t : ℝ => t • w := by fun_prop
          simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
        obtain ⟨t, ⟨i, ht⟩, ht'⟩ := ((h2.eventually h).and (eventually_all.2 h1)).exists
        rw [map_smul] at ht
        exact ht' i ht
      have h1 (w : P) : HasDerivAt (fun t : ℝ => c (t • w)) (fderiv ℝ c 0 w) 0 := by
        have h2 : HasFDerivAt c (fderiv ℝ c 0) ((0 : ℝ) • w) := by
          rw [zero_smul]
          exact hc.hasFDerivAt
        simpa [Function.comp_def] using
          h2.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const w)
      have h2 := (A i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1 w)
      refine ⟨i, (uniqueDiffWithinAt_iff_accPt.2 (accPt_iff_frequently_nhdsNE.2 hi)).eq_deriv _
        (h1 (g w)).hasDerivWithinAt (h2.hasDerivWithinAt.congr (fun t ht => ht) ?_)⟩
      exact tendsto_nhds_unique_of_frequently_eq ((h1 (g w)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hi
  exact ⟨i, LinearMap.congr_fun hi⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- In a linear chart the moves are a group of isometries. -/
private theorem IsLinearChart.exists_subgroup {k : T.cover.Index}
    {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
    {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
    {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : IsLinearChart T k p r R θ s L) :
    ∃ G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ g, g ∈ G ↔ ∃ m ∈ s, L m = g := by
  have hL {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
      proj (p (L m z) : Cover I X) = proj (p z : Cover I X) := by
    rw [h.apply_isometry hm hz, proj_move m (h.isUniformized.subset_source hm ⟨z, hz, rfl⟩)]
  have hb {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
      (a : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : a z ∈ ball 0 R := by
    simpa using hz
  -- isometries over the identity
  have key {a b : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
      (hab : ∀ z ∈ ball 0 R, proj (p (a z) : Cover I X) = proj (p (b z) : Cover I X)) :
      ∃ m ∈ s, L m * b = a := by
    obtain ⟨⟨m, hm⟩, hma⟩ := exists_eq_of_forall_exists (f := a.toLinearEquiv.toLinearMap)
      (g := fun m : s => (L m * b).toLinearEquiv.toLinearMap) fun v => by
        have ht : 0 < R / (‖v‖ + 1) := div_pos h.pos (by positivity)
        have hz : (R / (‖v‖ + 1)) • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div,
            div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left (lt_add_one _) h.pos
        obtain ⟨m, hm, h1 : move m (p (b _)) = p (a _)⟩ :=
          h.isUniformized.surjOn ⟨_, hb hz b, rfl⟩ ⟨⟨_, hb hz a, rfl⟩, hab _ hz⟩
        rw [← h.apply_isometry hm (hb hz b)] at h1
        have h2 := congrArg r (Subtype.ext h1)
        rw [h.left_inv _ (hb (hb hz b) _), h.left_inv _ (hb hz a)] at h2
        simp only [map_smul] at h2
        exact ⟨⟨m, hm⟩, (smul_right_injective _ ht.ne' h2).symm⟩
    exact ⟨m, hm, LinearIsometryEquiv.ext fun v => (LinearMap.congr_fun hma v).symm⟩
  refine ⟨{ carrier := {g | ∃ m ∈ s, L m = g}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ },
    fun _ => Iff.rfl⟩
  · rintro _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
    exact key (b := 1) fun z hz => (hL hm (hb hz _)).trans (hL hm' hz)
  · exact key (b := 1) fun z hz => rfl
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨m', hm', h1⟩ := key (a := 1) fun z hz => (hL hm hz).symm
    exact ⟨m', hm', eq_inv_of_mul_eq_one_left h1⟩

/-- In the chart `φ` at `x` the orbifold is the quotient by the group `G` of isometries, and in the
frame `P` the bundle is the quotient of the trivial one by the action `U` on the fibre. -/
structure QuaternionBundle.IsLocalQuotient (F : QuaternionBundle T) (x : X)
    (φ : OpenPartialHomeomorph (Cover I X) (EuclideanSpace ℝ (Fin n)))
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (U : G → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  finite : Finite G
  lift_mem : lift x ∈ φ.source
  apply_lift : φ (lift x) = 0
  isClopen_singleton : (∀ v, (∀ g : G, g.1 v = v) → v = 0) → IsClopenOnStratumAt I {x} x
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ.symm φ.target
  proj_eq_iff {u v : Cover I X} : u ∈ φ.source → v ∈ φ.source →
    (proj u = proj v ↔ ∃ g : G, g.1 (φ u) = φ v)
  eq_one {u : Cover I X} {g : G} : u ∈ φ.source → u ∈ regular → g.1 (φ u) = φ u → g = 1
  isSmoothAt {u : Cover I X} (q : ℍ[ℝ]) : u ∈ φ.source →
    F.cover.IsSmoothAt (fun z => (P z).symm q) u
  map_mul (u : Cover I X) (p q : ℍ[ℝ]) : P u (p * q) = P u p * P u q
  apply_eq {u v : Cover I X} {g : G} (q : ℍ[ℝ]) : u ∈ φ.source → v ∈ φ.source → u ∈ regular →
    g.1 (φ u) = φ v → P v q = U g (P u q)
  mul_apply (g k : G) (q : ℍ[ℝ]) : U (g * k) q = U g (U k q)
  apply_mul (g : G) (p q : ℍ[ℝ]) : U g (p * q) = U g p * U g q

/-- **A linear chart with a linear frame** is such a presentation, with the isometries of the
chart. -/
theorem IsLinearFrame.exists_isLocalQuotient [I.Boundaryless] {F : QuaternionBundle T} {x : X}
    {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
    {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
    {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hQ : IsLinearFrame F p R s L Q C) (h : IsLinearChart T k p r R θ s L)
    (hp0 : (p 0 : Cover I X) = lift x) :
    ∃ φ G U P, F.IsLocalQuotient x φ G U P ∧ ∀ g, g ∈ G ↔ ∃ m ∈ s, L m = g := by
  classical
  obtain ⟨G, hG⟩ := h.exists_subgroup
  -- the chart
  let f (u : Cover I X) : EuclideanSpace ℝ (Fin n) :=
    if hu : u ∈ T.cover.source k then r ⟨u, hu⟩ else 0
  have hf {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) : f (p z) = z :=
    (dif_pos (p z).2).trans (h.left_inv z hz)
  have hfs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f
      ((fun z => (p z : Cover I X)) '' ball 0 R) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContDiffAt ℝ ∞ (fun z => f (p z)) z := contDiffAt_id.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hf hy)
    exact ((h.contMDiffAt_iff le_rfl hz).2 h1).contMDiffWithinAt
  have hps : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (fun z => (p z : Cover I X))
      (ball 0 R) := fun z hz => (h.contMDiffAt_val hz).contMDiffWithinAt
  let φ : OpenPartialHomeomorph (Cover I X) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := f
      invFun z := p z
      source := (fun z => (p z : Cover I X)) '' ball 0 R
      target := ball 0 R
      map_source' := by
        rintro _ ⟨z, hz, rfl⟩
        rwa [hf hz]
      map_target' z hz := ⟨z, hz, rfl⟩
      left_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        exact congrArg (fun z => (p z : Cover I X)) (hf hz)
      right_inv' z hz := hf hz
      open_source := h.isUniformized.isOpen
      open_target := isOpen_ball
      continuousOn_toFun := hfs.continuousOn
      continuousOn_invFun := hps.continuousOn }
  -- the moves of the elements of the group
  choose m hm hmL using fun g : G => (hG g).1 g.2
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  have hb (g : G) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) : g.1 z ∈ ball 0 R := by
    simpa using hz
  have hp (g : G) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
      (p (g.1 z) : Cover I X) = move (m g) (p z) := by
    rw [← h.apply_isometry (hm g) hz, hmL]
  have hps' (g : G) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
      (p z : Cover I X) ∈ (move (m g)).source := h.isUniformized.subset_source (hm g) ⟨z, hz, rfl⟩
  have hr (g : G) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
      (hz' : (p z : Cover I X) ∈ regular) : (p (g.1 z) : Cover I X) ∈ regular := by
    rw [hp g hz]
    exact (move_mem_regular_iff _ (hps' g hz)).2 hz'
  have hU (g : G) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
      (hz' : (p z : Cover I X) ∈ regular) (q : ℍ[ℝ]) : Q (g.1 z) q = C (m g) (Q z q) := by
    rw [← hQ.apply_isometry (hm g) hz hz', hmL]
  obtain ⟨z₀, hz₀, hz₀r⟩ := closure_nonempty_iff.1 ⟨0, h.subset_closure h0⟩
  refine ⟨φ, G, fun g => C (m g), fun u => Q (f u), ⟨?_, ⟨0, h0, hp0⟩, ?_, fun hv => ?_, hfs, hps,
    ?_, ?_, ?_, fun u => hQ.map_mul _, ?_, fun g k q => ?_, fun g a b => ?_⟩, hG⟩
  · exact .of_injective (fun g : G => (⟨m g, hm g⟩ : s)) fun g k e => Subtype.ext
      ((hmL g).symm.trans ((congrArg (fun m : s => L m) e).trans (hmL k)))
  · show f (lift x) = 0
    rw [← hp0, hf h0]
  · refine ⟨(fun z => (p z : Cover I X)) '' ball 0 R, s, ⟨0, h0, hp0⟩, h.isUniformized,
      fun l hl => ?_, ?_⟩
    · rw [← hp0, ← h.apply_isometry hl h0, map_zero]
    · rintro _ ⟨z, hz, rfl⟩ hs
      have hz0 : z = 0 := hv z fun g => by
        have h1 := congrArg f ((hp g hz).trans (hs _ (hm g)))
        rwa [hf (hb g hz), hf hz] at h1
      refine iff_of_true ?_ rfl
      show proj (p z : Cover I X) = x
      rw [hz0, hp0, proj_lift]
  · rintro _ _ ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩
    show _ ↔ ∃ g : G, g.1 (f (p z)) = f (p y)
    rw [hf hz, hf hy]
    refine ⟨fun e => ?_, ?_⟩
    · obtain ⟨l, hl, h1, -⟩ := hQ.exists_apply_eq hz hy e.symm
      exact ⟨⟨L l, (hG _).2 ⟨l, hl, rfl⟩⟩, h1⟩
    · rintro ⟨g, rfl⟩
      exact ((congrArg proj (hp g hz)).trans (proj_move _ (hps' g hz))).symm
  · rintro _ g ⟨z, hz, rfl⟩ hzr (hg : g.1 (f (p z)) = f (p z))
    rw [hf hz] at hg
    have h1 := h.isUniformized.injOn ⟨z, hz, rfl⟩ hzr (hm g) (hm 1)
      ((hp g hz).symm.trans ((congrArg (fun z => (p z : Cover I X)) hg).trans (hp 1 hz)))
    exact Subtype.ext (by rw [← hmL g, h1, hmL])
  · rintro _ q ⟨z, hz, rfl⟩
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2).2 ((hQ.contMDiffAt_iff le_rfl hz _).2
      ((contDiffAt_const (c := q)).congr_of_eventuallyEq ?_))
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [hf hy, LinearIsometryEquiv.apply_symm_apply]
  · rintro _ _ g q ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩ hzr (hg : g.1 (f (p z)) = f (p y))
    rw [← hg, hf hz, hU g hz hzr]
  · obtain ⟨q, rfl⟩ := (Q z₀).surjective q
    rw [← hU _ hz₀ hz₀r, ← hU _ hz₀ hz₀r, ← hU _ (hb _ hz₀) (hr _ hz₀ hz₀r)]
    rfl
  · obtain ⟨a, rfl⟩ := (Q z₀).surjective a
    obtain ⟨b, rfl⟩ := (Q z₀).surjective b
    rw [← hQ.map_mul, ← hU _ hz₀ hz₀r, ← hU _ hz₀ hz₀r, ← hU _ hz₀ hz₀r, hQ.map_mul]

/-- **Orbifolds with bundles are quotients by finite groups** near each of their points. -/
theorem QuaternionBundle.exists_isLocalQuotient [I.Boundaryless] (F : QuaternionBundle T) (x : X) :
    ∃ φ G U P, F.IsLocalQuotient x φ G U P := by
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, h, hp0, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
  obtain ⟨Q, C, hQ⟩ := h.exists_isLinearFrame F
  obtain ⟨φ, G, U, P, h1, -⟩ := hQ.exists_isLocalQuotient h hp0
  exact ⟨φ, G, U, P, h1⟩

namespace QuaternionBundle.IsLocalQuotient

variable {F : QuaternionBundle T} {x : X}
  {φ : OpenPartialHomeomorph (Cover I X) (EuclideanSpace ℝ (Fin n))}
  {G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
  {U : G → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsLocalQuotient x φ G U P)
include h

/-- **Where the moves change signs of coordinates**, the group consists of rotations of order
two. -/
theorem involutive (hx : HasSignChart n I x) (g : G) :
    g * g = 1 ∧ LinearMap.det (g.1.toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 := by
  have hφ := h.lift_mem
  have h0 := h.apply_lift
  obtain ⟨ψ, S, ⟨v, hv, rfl⟩, hψ⟩ := hx
  have hb : move (base (ψ v)) (lift (proj (ψ v))) = ψ v := move_base _
  have hbs : lift (proj (ψ v)) ∈ (move (base (ψ v))).source := lift_mem_source _
  set b := base (ψ v)
  have hφb : φ.symm 0 = lift (proj (ψ v)) := by rw [← h0, φ.left_inv hφ]
  let c := (φ.symm.trans (move b)).trans ψ.toOpenPartialHomeomorph.symm
  have hc : ContDiffOn ℝ ∞ c c.source := (ψ.contMDiffOn_invFun.comp'
    ((contMDiffOn_move b).comp' h.contMDiffOn_symm)).contDiffOn
  have hc' : ContDiffOn ℝ ∞ c.symm c.target := ((h.contMDiffOn.comp'
    ((contMDiffOn_move_symm b).comp' ψ.contMDiffOn_toFun)).mono
      fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩).contDiffOn
  have h0c : 0 ∈ c.source := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact h0 ▸ φ.map_source hφ
    · show φ.symm 0 ∈ (move b).source
      rwa [hφb]
    · show move b (φ.symm 0) ∈ ψ.target
      rw [hφb, hb]
      exact ψ.map_source hv
  let A (s : {s : Fin n → ℤˣ // ∏ k, s k = 1}) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin (Matrix.diagonal fun k => ((s.1 k : ℤ) : ℝ))
  have hA (s) (v : EuclideanSpace ℝ (Fin n)) (k) : A s v k = ((s.1 k : ℤ) : ℝ) * v k := by
    simp [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hAdet (s) : (A s).det = 1 := by
    simp only [A, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
      Matrix.det_diagonal]
    simpa using congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) s.2
  obtain ⟨s, hs⟩ := exists_fderiv_comp_eq (c := c)
    ((hc.contDiffAt (c.open_source.mem_nhds h0c)).differentiableAt (by simp))
    (g := g.1.toContinuousLinearEquiv.toContinuousLinearMap)
    (A := fun s => (A s).toContinuousLinearMap) (by
      have hg : Tendsto g.1 (𝓝 0) (𝓝 0) := by simpa using g.1.continuous.tendsto 0
      filter_upwards [c.open_source.mem_nhds h0c, hg (c.open_source.mem_nhds h0c)] with z hz hgz
      have key {z} (hz : z ∈ c.source) : proj (ψ (c z)) = (proj (φ.symm z) : X) :=
        (congrArg proj (ψ.right_inv hz.2)).trans (proj_move b hz.1.2)
      have h1 : proj (φ.symm z) = (proj (φ.symm (g.1 z)) : X) :=
        (h.proj_eq_iff (φ.map_target hz.1.1) (φ.map_target hgz.1.1)).2
          ⟨g, by rw [φ.right_inv hz.1.1, φ.right_inv hgz.1.1]⟩
      obtain ⟨s, -, hs, h2⟩ := (hψ _ (c.map_source hz).1 _ (c.map_source hgz).1).1
        ((key hz).trans (h1.trans (key hgz).symm))
      exact ⟨⟨s, hs⟩, PiLp.ext fun k => (h2 k).trans (hA ⟨s, hs⟩ _ k).symm⟩)
  have hD (w) : fderiv ℝ c.symm (c 0) (fderiv ℝ c 0 w) = w := by
    have h1 := ((hc'.contDiffAt (c.open_target.mem_nhds (c.map_source h0c))).differentiableAt
      (by simp)).hasFDerivAt.comp 0
        ((hc.contDiffAt (c.open_source.mem_nhds h0c)).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [c.open_source.mem_nhds h0c] with z hz using (c.left_inv hz).symm)
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id _)) w
  set D := fderiv ℝ c 0
  have hAA (w) : A s (A s w) = w := PiLp.ext fun k => by
    rw [hA, hA, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  constructor
  · exact Subtype.ext (LinearIsometryEquiv.ext fun w => Function.LeftInverse.injective hD
      ((hs (g.1 w)).trans ((congrArg (A s) (hs w)).trans (hAA _))))
  · have h1 : D.toLinearMap ∘ₗ g.1.toLinearEquiv = A s ∘ₗ D.toLinearMap := LinearMap.ext hs
    have h2 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, LinearMap.det_comp, hAdet, one_mul] at h2
    refine (mul_eq_left₀ fun h3 => ?_).1 h2
    have h4 := congrArg LinearMap.det (LinearMap.ext hD :
      (fderiv ℝ c.symm (c 0)).toLinearMap ∘ₗ D.toLinearMap = LinearMap.id)
    rw [LinearMap.det_comp, h3, mul_zero, LinearMap.det_id] at h4
    exact zero_ne_one h4

/-- **If the stratum of the point is not a single point**, the group keeps a vector. -/
theorem exists_fixed [T1Space X] (hx : ¬IsClopenOnStrata I {x}) :
    ∃ v ≠ 0, ∀ g : G, g.1 v = v := by
  by_contra! h1
  refine hx fun y => ?_
  by_cases hy : y = x
  · refine hy ▸ h.isClopen_singleton fun v hv => by_contra fun h0 => ?_
    obtain ⟨g, hg⟩ := h1 v h0
    exact hg (hv g)
  · exact isClopenOnStratumAt ((isOpen_compl_singleton.eventually_mem hy).mono fun z hz =>
      iff_of_false hz hy)

end QuaternionBundle.IsLocalQuotient

end FurtherProofs.Orbifold
