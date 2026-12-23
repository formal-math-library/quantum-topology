/-
Frames of the regular differentials over the model families.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Atlas
import Canon.Lemmas.GromovWitten.Hodge.NearLimit

/-!
# Frames of the regular differentials

Over a model family of stable curves the coefficients of the regular differentials at `g` points of
the core are coordinates on the spaces of regular differentials near the centre of the family.
Differentials on converging curves converge when their coordinates do.

## Main definitions

* `GromovWitten.coreCoordinate`: a coordinate of the core on the curves of the family.
* `GromovWitten.framePoint`: the test points.
* `GromovWitten.frameDomain`: the parameters where the coefficients there are coordinates.
* `GromovWitten.hodgeFrame`: the frame.

## Main results

* `GromovWitten.IsModelLimit.isCurveLimit`.
* `GromovWitten.isOpen_frameDomain`.
* `GromovWitten.tendsToForm_hodgeFrame`: with converging coordinates the differentials converge.
-/

open Filter Set Topology Metric StableMappingClass.Moduli Module
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

open RiemannSurface

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}

/-- Curves of a model family which tend to one of its members converge to it by the maps. -/
theorem IsModelLimit.isNearLimit (H : IsModelLimit F hN a p h) :
    IsNearLimit (F.curveFamily hN a) (fun k => F.curveFamily hN (p k)) h :=
  H.isNearlyWithinBy

/-- Curves of a model family which tend to one of its members converge to it. -/
theorem IsModelLimit.isCurveLimit (H : IsModelLimit F hN a p h) :
    IsCurveLimit atTop (F.curveFamily hN a).node (fun k => (F.curveFamily hN (p k)).node) h
      (range (specialPoint (F.curveFamily hN a))) :=
  H.isNearLimit.isCurveLimit

/-! ### Coordinates on the core -/

/-- A point of `C` on a curve of the model family, when it lies in the core. -/
abbrev familyPoint (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ)
    (x : C.carrier) : (F.curveFamily hN a).carrier :=
  F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x

/-- A coordinate of `C`, read on the core of a curve of the model family. -/
def coreCoordinate (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ)
    (e : OpenPartialHomeomorph C.carrier ℂ) :
    OpenPartialHomeomorph (F.curveFamily hN a).carrier ℂ :=
  (F.corePatch (F.familyParam a) (F.norm_familyParam_lt a)).symm.trans e

variable {e : OpenPartialHomeomorph C.carrier ℂ}

variable (hN a) in
/-- The coordinate at a point of the core. -/
theorem coreCoordinate_familyPoint {x : C.carrier} (hx : x ∈ F.core) (he : x ∈ e.source) :
    familyPoint F hN a x ∈ (coreCoordinate F hN a e).source ∧
      coreCoordinate F hN a e (familyPoint F hN a x) = e x := by
  set P := F.corePatch (F.familyParam a) (F.norm_familyParam_lt a) with hP
  have h1 : familyPoint F hN a x = P x := by
    rw [hP, F.corePatch_apply _ _ hx, familyPoint, F.corePoint_eq _ hx]
  have h2 : x ∈ P.source := by rwa [hP, F.source_corePatch]
  have h3 := P.left_inv h2
  rw [h1]
  exact ⟨⟨P.map_source h2, by change P.symm (P x) ∈ e.source; rwa [h3]⟩, congrArg e h3⟩

variable (hN a) in
/-- The point with a given coordinate. -/
theorem coreCoordinate_symm {v : ℂ} (hv : v ∈ e.target) (hx : e.symm v ∈ F.core) :
    v ∈ (coreCoordinate F hN a e).target ∧
      (coreCoordinate F hN a e).symm v = familyPoint F hN a (e.symm v) := by
  obtain ⟨h1, h2⟩ := coreCoordinate_familyPoint hN a hx (e.map_target hv)
  rw [e.right_inv hv] at h2
  exact ⟨h2 ▸ (coreCoordinate F hN a e).map_source h1, by
    rw [← h2, (coreCoordinate F hN a e).left_inv h1, h2]⟩

variable (F hN a) in
/-- The coordinates on the core are holomorphic. -/
theorem coreCoordinate_mem (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) :
    coreCoordinate F hN a e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (F.curveFamily hN a).carrier := by
  set P := F.corePatch (F.familyParam a) (F.norm_familyParam_lt a)
  have := F.riemannSurface_carrier (F.familyParam a) (F.norm_familyParam_lt a)
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (coreCoordinate F hN a e)
      (coreCoordinate F hN a e).source :=
    ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).comp
      ((mdifferentiableOn_symm_of_holomorphic (F.mdifferentiableOn_patches _ _).2).mono
        fun y hy => hy.1) fun y hy => hy.2
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn (coreCoordinate F hN a e).open_source hd)
    (contMDiffOn_omega_of_mdifferentiableOn (coreCoordinate F hN a e).open_target
      (mdifferentiableOn_symm_of_holomorphic hd))

/-- The coordinates on the core follow each other. -/
theorem IsModelLimit.isCoordinateLimit (H : IsModelLimit F hN a p h)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' F.testSet (3 / 2)) :
    IsCoordinateLimit atTop h (coreCoordinate F hN a e) c r
      fun k => coreCoordinate F hN (p k) e := by
  have hcore : ∀ v ∈ closedBall c r, e.symm v ∈ F.core := fun v hv =>
    F.testSet_subset_core (by norm_num) (hsub hv).2
  have hev : ∀ᶠ k in atTop, ∀ v ∈ closedBall c r, h k ((coreCoordinate F hN a e).symm v) =
      (coreCoordinate F hN (p k) e).symm v := by
    filter_upwards [H.apply_corePoint] with k hk v hv
    rw [(coreCoordinate_symm hN a (hsub hv).1 (hcore v hv)).2,
      (coreCoordinate_symm hN (p k) (hsub hv).1 (hcore v hv)).2]
    exact hk _ (hsub hv).2
  have htgt : ∀ b, closedBall c r ⊆ (coreCoordinate F hN b e).target := fun b v hv =>
    (coreCoordinate_symm hN b (hsub hv).1 (hcore v hv)).1
  refine ⟨coreCoordinate_mem F hN a he, hr, htgt a, ?_, Metric.tendstoUniformlyOn_iff.2
    fun ε hε => ?_⟩
  · filter_upwards [hev] with k hk
    have hhalf : ball c (r / 2) ⊆ closedBall c r :=
      (ball_subset_ball (by linarith)).trans ball_subset_closedBall
    refine ⟨coreCoordinate_mem F hN (p k) he, fun v hv => ?_, hhalf.trans (htgt (p k)), ?_⟩
    · beta_reduce
      rw [hk v (ball_subset_closedBall hv)]
      exact (coreCoordinate F hN (p k) e).map_target (htgt _ (ball_subset_closedBall hv))
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, mem_image_of_mem _ (ball_subset_ball (by linarith) hv), hk v (hhalf hv)⟩
  · filter_upwards [hev] with k hk v hv
    rw [hk v (ball_subset_closedBall hv),
      (coreCoordinate F hN (p k) e).right_inv (htgt _ (ball_subset_closedBall hv))]
    simpa using hε

/-! ### Test points and frames -/

variable (F hN) in
/-- The curve at the centre of the family is `C`, with the same points of the core. -/
theorem exists_iso_familyPoint :
    ∃ e, ∃ _ : IsNodalIso C (F.curveFamily hN 0) e, ∀ x ∈ F.core,
      e.toEquiv x = familyPoint F hN 0 x := by
  have key : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), w = 0 →
      ∃ e, ∃ _ : IsNodalIso C (F.curve w hN hw) e, ∀ x ∈ F.core,
        e.toEquiv x = F.corePoint w hw x := by
    rintro w hw rfl
    obtain ⟨φ, hφ, happ⟩ := F.isModelCurve_base.exists_nodalIso
      (CoverDiscs.isModelCurve_curve hN hw)
    refine ⟨φ, hφ, fun x hx => ?_⟩
    have h := happ (F.ofCore 0 F.norm_zero_lt ⟨x, hx⟩)
    rw [F.baseHomeomorph_ofCore] at h
    rw [F.corePoint_eq _ hx]
    exact h
  exact key _ _ (by rw [F.familyParam_eq (by simp), map_zero])

variable (F hN) in
/-- There are test points at which the values determine the regular differentials of the curve at
the centre. -/
theorem exists_framePoint :
    ∃ y : Fin g → C.carrier, Function.Injective y ∧ (∀ i, y i ∈ F.testSet (3 / 2)) ∧
      Function.Injective (regularValues (F.curveFamily hN 0).node
        fun i => familyPoint F hN 0 (y i)) := by
  have := C.compactSpace
  have h := exists_regularValues_bijective (node := C.node)
    (F.isOpen_testSet (ρ := 3 / 2) (by norm_num)) (F.nonempty_testSet_inter (by norm_num))
  rw [finrank_regularOneForms] at h
  obtain ⟨y, hy, hyU, hbij⟩ := h
  obtain ⟨e, he, hex⟩ := exists_iso_familyPoint F hN
  refine ⟨y, hy, fun i => (hyU i).1, ?_⟩
  have h1 := regularValues_injective_of_nodalIso he (fun i => (hyU i).2) hbij.1
  rwa [show (fun i => e.toEquiv (y i)) = fun i => familyPoint F hN 0 (y i) from
    funext fun i => hex _ (F.testSet_subset_core (by norm_num) (hyU i).1)] at h1

variable (F hN) in
/-- The test points of the frame. -/
def framePoint : Fin g → C.carrier :=
  (exists_framePoint F hN).choose

variable (F hN) in
/-- The test points lie in the core. -/
theorem framePoint_mem_core (i : Fin g) : framePoint F hN i ∈ F.core :=
  F.testSet_subset_core (by norm_num) ((exists_framePoint F hN).choose_spec.2.1 i)

variable (hN a) in
/-- The test points are different. -/
theorem familyPoint_framePoint_injective :
    Function.Injective fun i => familyPoint F hN a (framePoint F hN i) := fun i j h => by
  simp only [familyPoint, F.corePoint_eq _ (framePoint_mem_core F hN _)] at h
  exact (exists_framePoint F hN).choose_spec.1
    (congrArg Subtype.val ((F.model _ (F.norm_familyParam_lt a)).inl_injective h))

variable (F hN) in
/-- The parameters over which the values at the test points determine the regular differentials. -/
def frameDomain : Set (Fin F.paramDim → ℂ) :=
  {a | ‖F.paramEquiv a‖ < 1 / 8 ∧ Function.Injective (regularValues (F.curveFamily hN a).node
    fun i => familyPoint F hN a (framePoint F hN i))}

/-- The centre is such a parameter. -/
theorem zero_mem_frameDomain : 0 ∈ frameDomain F hN :=
  ⟨by simp, (exists_framePoint F hN).choose_spec.2.2⟩

variable (F hN a) in
/-- The coefficients of the regular differentials at the test points. -/
def frameValues : regularOneForms (F.curveFamily hN a).node →ₗ[ℂ] Fin g → ℂ :=
  LinearMap.pi fun i => (coefficient (coreCoordinate F hN a (chartAt ℂ (framePoint F hN i)))
    (familyPoint F hN a (framePoint F hN i))).comp (Submodule.subtype _)

/-- Over the domain the coefficients at the test points are coordinates. -/
theorem frameValues_bijective (ha : a ∈ frameDomain F hN) :
    Function.Bijective (frameValues F hN a) := by
  have := (F.curveFamily hN a).compactSpace
  have hinj : Function.Injective (frameValues F hN a) := fun θ η h =>
    eq_of_coefficient_eq ha.2 (fun i => ⟨coreCoordinate_mem F hN a
      (IsManifold.chart_mem_maximalAtlas _), (coreCoordinate_familyPoint hN a
        (framePoint_mem_core F hN i) (mem_chart_source ℂ _)).1⟩) (congrFun h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_regularOneForms, Module.finrank_pi, Fintype.card_fin])).1 hinj⟩

/-- The test points of the frame have pole coordinates along curves which tend to a member. -/
theorem IsModelLimit.exists_poleCoordinates (H : IsModelLimit F hN a p h) :
    ∃ P : PoleCoordinates atTop h (fun i => familyPoint F hN a (framePoint F hN i))
        (range (specialPoint (F.curveFamily hN a))),
      (P.chart = fun i => coreCoordinate F hN a (chartAt ℂ (framePoint F hN i))) ∧
        P.coord = fun i k => coreCoordinate F hN (p k) (chartAt ℂ (framePoint F hN i)) := by
  have hy := (exists_framePoint F hN).choose_spec
  have hr : ∀ i, ∃ r > 0, closedBall (chartAt ℂ (framePoint F hN i) (framePoint F hN i)) r ⊆
      (chartAt ℂ (framePoint F hN i)).target ∩
        (chartAt ℂ (framePoint F hN i)).symm ⁻¹' F.testSet (3 / 2) := fun i =>
    Metric.nhds_basis_closedBall.mem_iff.1 (((chartAt ℂ _).isOpen_inter_preimage_symm
      (F.isOpen_testSet (by norm_num))).mem_nhds ⟨mem_chart_target ℂ _, by
        rw [mem_preimage, (chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
        exact hy.2.1 i⟩)
  choose r hr hsub using hr
  refine H.isCurveLimit.exists_poleCoordinates (familyPoint_framePoint_injective hN a)
    (fun i => ?_) (r := r) (fun i => (coreCoordinate_familyPoint hN a (framePoint_mem_core F hN i)
      (mem_chart_source ℂ _)).1) fun i => ?_
  · rw [range_specialPoint]
    exact corePoint_notMem_special F hN a (hy.2.1 i)
  · rw [(coreCoordinate_familyPoint hN a (framePoint_mem_core F hN i) (mem_chart_source ℂ _)).2]
    exact H.isCoordinateLimit (IsManifold.chart_mem_maximalAtlas _) (hr i) (hsub i)

/-- The test points tend to the test points. -/
theorem IsModelLimit.isPoleFamily (H : IsModelLimit F hN a p h) :
    IsPoleFamily atTop h (fun i => familyPoint F hN a (framePoint F hN i))
      fun k i => familyPoint F hN (p k) (framePoint F hN i) := fun i V hV => by
  filter_upwards [H.apply_corePoint] with k hk
  exact ⟨_, mem_of_mem_nhds hV, hk _ ((exists_framePoint F hN).choose_spec.2.1 i)⟩

/-- The parameters over which the test points are test points form an open set. -/
theorem isOpen_frameDomain : IsOpen (frameDomain F hN) := by
  refine isOpen_iff_mem_nhds.2 fun a ha => by_contra fun hn => ?_
  obtain ⟨p, hp, hpn⟩ := Filter.exists_seq_forall_of_frequently
    (not_eventually.1 (show ¬∀ᶠ b in 𝓝 a, b ∈ frameDomain F hN from hn))
  obtain ⟨h, H⟩ := exists_isModelLimit hN ha.1 hp
  obtain ⟨P, -, -⟩ := H.exists_poleCoordinates
  have hopen : IsOpen {a : Fin F.paramDim → ℂ | ‖F.paramEquiv a‖ < 1 / 8} :=
    isOpen_lt F.paramEquiv.continuous.norm continuous_const
  obtain ⟨k, h1, h2⟩ := ((hp.eventually (hopen.mem_nhds ha.1)).and
    (eventually_regularValues_injective P H.isCurveLimit H.isPoleFamily
      (familyPoint_framePoint_injective hN a) ha.2)).exists
  exact hpn k ⟨h1, h2⟩

open scoped Classical in
variable (F hN a) in
/-- **The frame of the regular differentials** over a model family: the coefficients at the test
points, and any coordinates where these are none. -/
def hodgeFrame : regularOneForms (F.curveFamily hN a).node ≃ₗ[ℂ] (Fin g → ℂ) :=
  if ha : a ∈ frameDomain F hN then .ofBijective (frameValues F hN a) (frameValues_bijective ha)
  else
    have := (F.curveFamily hN a).compactSpace
    .ofFinrankEq _ _ (by rw [finrank_regularOneForms, Module.finrank_pi, Fintype.card_fin])

/-- Over the domain the frame gives the coefficients at the test points. -/
theorem hodgeFrame_apply (ha : a ∈ frameDomain F hN)
    (θ : regularOneForms (F.curveFamily hN a).node) :
    hodgeFrame F hN a θ = frameValues F hN a θ := by
  rw [hodgeFrame, dif_pos ha]
  rfl

/-- **Differentials with converging coordinates converge.** -/
theorem tendsToForm_hodgeFrame (H : IsModelLimit F hN a p h) (ha : a ∈ frameDomain F hN)
    {y : ℕ → Fin g → ℂ} {y₀ : Fin g → ℂ} (hy : Tendsto y atTop (𝓝 y₀)) :
    TendsToForm atTop h (range (specialPoint (F.curveFamily hN a)))
      (fun k => ((hodgeFrame F hN (p k)).symm (y k) :
        atlas ℂ (F.curveFamily hN (p k)).carrier → ℂ → ℂ))
      ((hodgeFrame F hN a).symm y₀ : atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ) := by
  obtain ⟨P, hchart, hcoord⟩ := H.exists_poleCoordinates
  refine tendsToForm_of_tendsto P H.isCurveLimit H.isPoleFamily
    (familyPoint_framePoint_injective hN a) ha.2 fun j => ?_
  rw [hchart, hcoord]
  have h1 : ∀ b ∈ frameDomain F hN, ∀ v, frameValues F hN b ((hodgeFrame F hN b).symm v) = v :=
    fun b hb v => by rw [← hodgeFrame_apply hb, LinearEquiv.apply_symm_apply]
  have h2 := (tendsto_pi_nhds.1 hy) j
  rw [← congrFun (h1 a ha y₀) j] at h2
  refine h2.congr' ?_
  filter_upwards [H.tendsto.eventually (isOpen_frameDomain.mem_nhds ha)] with k hk
  exact (congrFun (h1 _ hk (y k)) j).symm

end GromovWitten
