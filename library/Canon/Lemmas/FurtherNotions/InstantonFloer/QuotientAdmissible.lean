/-
Constant cylinder functions on the quotients of the three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.BinaryIcosahedralQuotient
import Canon.Lemmas.GaugeAnalysis.SphereAdmissible
import Canon.Lemmas.Manifold3.ProjectiveSpace

/-!
# Admissible perturbations with generators

Over the orbit space of a finite group of unit quaternions every trajectory of a constant cylinder
function is transversely cut out: a decaying solution of the adjoint equation, read on the
three-sphere, solves the adjoint equation there, and so vanishes.  On the Poincaré sphere these
functions are therefore admissible, and they have irreducible critical points.  Over real projective
space smallness alone fails: the connection of holonomy `-1` is a second reducible critical point.

* `FurtherNotions.InstantonFloer.isRegular_sphereQuotient`: the trajectories are regular.
* `FurtherNotions.InstantonFloer.exists_isAdmissible_poincare`: the Poincaré sphere.
* `FurtherNotions.InstantonFloer.exists_not_isSmall_projective`: real projective space.
-/

open Set Filter Topology MeasureTheory Metric Manifold3 InstantonFloer.Closed
  FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder UniformSpace GaugeAnalysis
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherNotions.InstantonFloer

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} [Finite G]

/-- A 1-form on the orbit space, read on the three-sphere. -/
def liftForm (b : Form (SphereQuotient G)) : Form Manifold.RoundThree :=
  fun a x => b a (sphereCover G x)

/-- A path of pairs on the orbit space, read on the three-sphere. -/
def liftPath (u : PairPath (SphereQuotient G)) : PairPath Manifold.RoundThree :=
  fun t => (fun x => (u t).1 (sphereCover G x), liftForm (u t).2)

variable {e : OrientedFrame (SphereQuotient.orientation G)}
  (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
    e.toFun a (sphereCover G x))

include he in
/-- Iterated derivatives along the descended frame are those along the frame of the sphere. -/
theorem iteratedDeriv_comp_sphereCover (w : List (Fin 3)) {f : SphereQuotient G → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (x : Manifold.RoundThree) :
    sphereModel.iteratedDeriv w (fun z => f (sphereCover G z)) x =
      e.iteratedDeriv w f (sphereCover G x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i v ih =>
    change sphereModel.deriv i (sphereModel.iteratedDeriv v _) x = e.deriv i (e.iteratedDeriv v f) _
    rw [funext ih]
    exact deriv_comp_sphereCover he i x ((e.contMDiff_iteratedDeriv v hf _).mdifferentiableAt
      (by simp))

include he in
/-- The structure functions of the two frames agree. -/
theorem structureFunction_sphereCover (i j k : Fin 3) (x : Manifold.RoundThree) :
    Manifold.structureFunction sphereModel.isFrame i j k x =
      Manifold.structureFunction e.isFrame i j k (sphereCover G x) := by
  obtain ⟨Φ, hx, heq, hΦ⟩ := exists_isFrameIdentification he x
  rw [heq hx]
  exact hΦ.structureFunction_eq hx i j k

include he in
/-- The covariant curl may be taken on the sphere. -/
theorem starCovCurl_liftForm {A b : Form (SphereQuotient G)} (hb : IsConnection b) (a : Fin 3)
    (x : Manifold.RoundThree) : starCovCurl sphereModel (liftForm A) (liftForm b) a x =
      starCovCurl e A b a (sphereCover G x) := by
  have hd (i k) : sphereModel.deriv i (liftForm b k) x = e.deriv i (b k) (sphereCover G x) :=
    deriv_comp_sphereCover he i x (((hb k).1 _).mdifferentiableAt (by simp))
  simp only [starCovCurl, hd, structureFunction_sphereCover he, liftForm]

include he in
/-- The curvature may be taken on the sphere. -/
theorem starCurvature_liftForm {A : Form (SphereQuotient G)} (hA : IsConnection A) (a : Fin 3)
    (x : Manifold.RoundThree) : starCurvature sphereModel (liftForm A) a x =
      starCurvature e A a (sphereCover G x) := by
  have hd (i k) : sphereModel.deriv i (liftForm A k) x = e.deriv i (A k) (sphereCover G x) :=
    deriv_comp_sphereCover he i x (((hA k).1 _).mdifferentiableAt (by simp))
  simp only [starCurvature, hd, structureFunction_sphereCover he, liftForm]

include he in
/-- The adjoint of the covariant derivative may be taken on the sphere. -/
theorem covAdjoint_liftForm {A b : Form (SphereQuotient G)} (hb : IsConnection b)
    (x : Manifold.RoundThree) : covAdjoint sphereModel (liftForm A) (liftForm b) x =
      covAdjoint e A b (sphereCover G x) := by
  have hd (i k) : sphereModel.deriv i (liftForm b k) x = e.deriv i (b k) (sphereCover G x) :=
    deriv_comp_sphereCover he i x (((hb k).1 _).mdifferentiableAt (by simp))
  simp only [covAdjoint, Manifold.frameDivergence, hd, structureFunction_sphereCover he, liftForm]

/-- A connection on the orbit space is one on the sphere. -/
theorem isConnection_liftForm {A : Form (SphereQuotient G)} (hA : IsConnection A) :
    IsConnection (liftForm A) := fun a =>
  ⟨(hA a).1.comp (isLocalDiffeomorph_sphereCover G).contMDiff, fun _ => (hA a).2 _⟩

/-- A smooth family of functions on the orbit space is smooth on the sphere. -/
theorem contMDiff_prod_comp_sphereCover {F : ℝ → SphereQuotient G → ℍ[ℝ]}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × SphereQuotient G => F p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Manifold.RoundThree => F p.1 (sphereCover G p.2) :=
  hF.comp (contMDiff_fst.prodMk
    ((isLocalDiffeomorph_sphereCover G).contMDiff.comp contMDiff_snd))

/-- A smooth path of pairs on the orbit space is one on the sphere. -/
theorem liftPath_mem_smoothPaths {u : PairPath (SphereQuotient G)}
    (hu : u ∈ smoothPaths (SphereQuotient G)) : liftPath u ∈ smoothPaths Manifold.RoundThree :=
  ⟨⟨contMDiff_prod_comp_sphereCover (F := fun t => (u t).1) hu.1.1, fun a =>
    contMDiff_prod_comp_sphereCover (F := fun t => (u t).2 a) (hu.1.2 a)⟩, fun t _ => hu.2 t _⟩

omit [Finite G] in
/-- Derivatives in time may be taken on the sphere. -/
theorem iterate_timeDeriv_liftPath (u : PairPath (SphereQuotient G)) (j : ℕ) :
    timeDeriv^[j] (liftPath u) = liftPath (timeDeriv^[j] u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => exact ih (timeDeriv u)

include he in
/-- Exponential decay may be read on the sphere. -/
theorem isExpSmall_liftPath {S : Set ℝ} {u : PairPath (SphereQuotient G)}
    (hu : IsSmoothPairPath u) (h : IsExpSmall e S u) : IsExpSmall sphereModel S (liftPath u) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := h j w
  have hs := isSmoothPairPath_iterate_timeDeriv hu j
  refine ⟨C, fun t ht x => ?_⟩
  rw [iterate_timeDeriv_liftPath]
  refine ⟨?_, fun a => ?_⟩
  · exact (congrArg norm (iteratedDeriv_comp_sphereCover he w
      (contMDiff_slice (F := fun t => (timeDeriv^[j] u t).1) hs.1 t) x)).trans_le
        (hC t ht _).1
  · exact (congrArg norm (iteratedDeriv_comp_sphereCover he w
      (contMDiff_slice (F := fun t => (timeDeriv^[j] u t).2 a) (hs.2 a) t) x)).trans_le
        ((hC t ht _).2 a)

variable [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)]
  {π : (loopFreeFamily e).Element} {α β : Form (SphereQuotient G)} {A : ℝ → Form (SphereQuotient G)}

include he in
/-- A critical connection of the orbit space is one of the sphere. -/
theorem liftForm_mem_criticalSet (hα : α ∈ criticalSet (loopFreeFamily e) π) :
    liftForm α ∈ criticalSet sphereFamily sphereFamily.zero := by
  refine ⟨isConnection_liftForm hα.1, funext fun a => funext fun x => ?_⟩
  have h := congrFun (congrFun hα.2 a) (sphereCover G x)
  simp only [vectorField, gradient_loopFreeFamily, add_zero] at h
  simp only [vectorField, gradient_sphereFamily, add_zero, starCurvature_liftForm he hα.1, h]
  rfl

omit [Finite G] [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)] in
/-- The difference of a path of forms and a form, read on the sphere. -/
theorem liftPath_sub (γ : Form (SphereQuotient G)) :
    (liftPath fun t => ((0, A t - γ) : Pair (SphereQuotient G))) =
      fun t => (0, liftForm (A t) - liftForm γ) :=
  rfl

include he in
/-- A trajectory over the orbit space is one over the sphere. -/
theorem isFlowLine_liftForm (hα : IsConnection α) (hβ : IsConnection β)
    (h : IsFlowLine (loopFreeFamily e) π α β A) :
    IsFlowLine sphereFamily sphereFamily.zero (liftForm α) (liftForm β)
      fun t => liftForm (A t) := by
  have hs {γ : Form (SphereQuotient G)} (hγ : IsConnection γ) :
      IsSmoothPairPath fun t => ((0, A t - γ) : Pair (SphereQuotient G)) :=
    ⟨contMDiff_const, fun a => (h.2.1 a).sub ((hγ a).1.comp contMDiff_snd)⟩
  have h1 : ∀ t a x, deriv (fun s => liftForm (A s) a x) t =
      vectorField sphereFamily sphereFamily.zero (liftForm (A t)) a x := fun t a x => by
    refine (h.2.2.1 t a (sphereCover G x)).trans ?_
    simp only [vectorField, gradient_loopFreeFamily, gradient_sphereFamily, add_zero,
      starCurvature_liftForm he (h.1 t)]
  have h2 := isExpSmall_liftPath he (hs hα) h.2.2.2.1
  have h3 := isExpSmall_liftPath he (hs hβ) h.2.2.2.2
  rw [liftPath_sub] at h2 h3
  exact ⟨fun t => isConnection_liftForm (h.1 t), fun a =>
    contMDiff_prod_comp_sphereCover (F := fun t => A t a) (h.2.1 a), h1, h2, h3⟩

include he in
/-- The adjoint equation along a trajectory over the orbit space has no decaying solution. -/
theorem eq_zero_of_adjoint_sphereQuotient (hα : IsConnection α) (hβ : IsConnection β)
    (h : IsFlowLine (loopFreeFamily e) π α β A) {c : smoothPaths (SphereQuotient G)}
    (hc : (c : PairPath (SphereQuotient G)) ∈ InstantonFloer.Closed.sections e)
    (hc1 : ∀ t, ((c : PairPath (SphereQuotient G)) t).1 = 0)
    (hcd : ∀ t, covAdjoint e (A t) ((c : PairPath (SphereQuotient G)) t).2 = 0)
    (hcv : ∀ t a x, formVelocity (fun s => ((c : PairPath (SphereQuotient G)) s).2) t a x =
      -(starCovCurl e (A t) ((c : PairPath (SphereQuotient G)) t).2 a x +
        (loopFreeFamily e).gradientDeriv π (A t) ((c : PairPath (SphereQuotient G)) t).2 a x))
    (t : ℝ) : smoothField e c t = 0 := by
  obtain ⟨u, hu⟩ := c
  have hcc (s) : IsConnection (u s).2 := (isSmoothPair_slice hu s).2.2
  have hs := liftPath_mem_smoothPaths hu
  have k0 : liftPath u ∈ InstantonFloer.Closed.sections sphereModel :=
    ⟨hs.1.1, hs.1.2, hs.2, isExpSmall_liftPath he hu.1 hc.2.2.2⟩
  have k1 : ∀ s, (liftPath u s).1 = 0 := fun s => funext fun x => congrFun (hc1 s) _
  have k2 : ∀ s, covAdjoint sphereModel (liftForm (A s)) (liftPath u s).2 = 0 := fun s =>
    funext fun x => (covAdjoint_liftForm he (hcc s) x).trans (congrFun (hcd s) _)
  have k3 : ∀ s a x, formVelocity (fun s => (liftPath u s).2) s a x =
      -(starCovCurl sphereModel (liftForm (A s)) (liftPath u s).2 a x +
        sphereFamily.gradientDeriv sphereFamily.zero (liftForm (A s)) (liftPath u s).2 a x) :=
    fun s a x => by
      have hg : (loopFreeFamily e).gradientDeriv π (A s) (u s).2 = 0 := by
        funext a x
        simp [PerturbationFamily.gradientDeriv, gradient_loopFreeFamily]
      refine (hcv s a (sphereCover G x)).trans ?_
      rw [hg, gradientDeriv_sphereFamily]
      exact congrArg (fun q : ℍ[ℝ] => -(q + 0)) (starCovCurl_liftForm he (hcc s) a x).symm
  obtain ⟨d, hd⟩ : ∃ d : smoothPaths Manifold.RoundThree,
    (d : PairPath Manifold.RoundThree) = liftPath u := ⟨⟨_, hs⟩, rfl⟩
  rw [← hd] at k0 k1 k2 k3
  have h0 := eq_zero_of_adjoint_sphere (isFlowLine_liftForm he hα hβ h) k0 k1 k2 k3 t
  refine toPair_injective ?_
  have h1 := congrArg toPair h0
  rw [toPair_smoothField, map_zero] at h1 ⊢
  rw [hd] at h1
  refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
  · obtain ⟨x, rfl⟩ := surjective_sphereCover G y
    exact congrFun (congrArg Prod.fst h1) x
  · obtain ⟨x, rfl⟩ := surjective_sphereCover G y
    exact congrFun (congrFun (congrArg Prod.snd h1) a) x

include he in
/-- **Over a quotient of the three-sphere every trajectory is transversely cut out.** -/
theorem isRegular_sphereQuotient (hα : α ∈ criticalSet (loopFreeFamily e) π)
    (hβ : β ∈ criticalSet (loopFreeFamily e) π) (h : IsFlowLine (loopFreeFamily e) π α β A) :
    IsRegular (loopFreeFamily e) π A := by
  obtain ⟨x₀⟩ : Nonempty (SphereQuotient G) := inferInstance
  have := SphereQuotient.finite_fundamentalGroup G x₀
  have hnd : ∀ {B}, B ∈ criticalSet (loopFreeFamily e) π → IsNondegenerate (loopFreeFamily e) π B :=
    fun hB => isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hB
  obtain ⟨μ, hμ, hinjα⟩ := exists_shift_injective hα.1 (hnd hα)
  obtain ⟨ν, hν, hinjβ⟩ := exists_shift_injective hβ.1 (hnd hβ)
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ r < min (μ / 2) (ν / 2) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at hr'
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm (loopFreeFamily e) π hα.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα.1 hβ.1 hα.1) hd
    (fun j => isBddSmooth_const (0 : ℝ) j)
  have hm := hinjα (2 * r) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  have hp := hinjβ (-2 * r) (by simp [hr.ne']) (by rw [abs_of_neg (by linarith)]; linarith)
  exact (isRegular_iff_forall_exists_isWeak h hα.1 hβ.1 hB (exists_rate_tanh r) (hnd hα) (hnd hβ)
    (exists_damping_tanh hr.le) hm hp).2 fun f =>
      exists_isWeak_of_adjoint_eq_zero h hα.1 hβ.1 hB (exists_rate_tanh r) (hnd hα) (hnd hβ)
        (exists_damping_tanh hr.le) hm hp
        (fun c hc hc1 hcd hcv _ =>
          eq_zero_of_adjoint_sphereQuotient he hα.1 hβ.1 h hc hc1 hcd hcv) f

/-- **On the Poincaré sphere constant cylinder functions are admissible**, in some frame, and have
an irreducible critical point. -/
theorem exists_isAdmissible_poincare
    [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element, IsAdmissible (loopFreeFamily e) π ∧
        ∃ A ∈ criticalSet (loopFreeFamily e) π, IsIrreducible e A := by
  obtain ⟨e, he⟩ := exists_orientedFrame_sphereQuotient Quaternion.binaryIcosahedral
  obtain ⟨x₀⟩ : Nonempty (SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  have := SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
  have hM : IsIntegralHomologySphere (𝓡 3) (SphereQuotient Quaternion.binaryIcosahedral) :=
    HomologySphere.isIntegralHomologySphere_poincare
  refine ⟨e, fun π => ⟨⟨isSmall_loopFreeFamily hM π,
    fun A hA => isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hA,
    fun _ hα _ hβ _ h => isRegular_sphereQuotient he hα hβ h⟩, _,
    criticalSet_loopFreeFamily π ▸ unitForm_mem_criticalSet_zero he (loopFreeFamily e),
    (isIrreducible_unitForm_iff he).2 exists_not_commute_binaryIcosahedral⟩⟩

/-- **Over real projective space smallness alone fails**: in some frame every critical point of a
constant cylinder function is non-degenerate and every trajectory between two of them is
transversely cut out, but there are two reducible critical points. -/
theorem exists_not_isSmall_projective
    [MeasurableSpace (SphereQuotient Quaternion.signSubgroup)]
    [BorelSpace (SphereQuotient Quaternion.signSubgroup)] :
    ∃ e : OrientedFrame (SphereQuotient.orientation Quaternion.signSubgroup),
      ∀ π : (loopFreeFamily e).Element, ¬ IsSmall (loopFreeFamily e) π ∧
        (∀ A ∈ criticalSet (loopFreeFamily e) π, IsNondegenerate (loopFreeFamily e) π A) ∧
          HasRegularTrajectories (loopFreeFamily e) π (criticalSet (loopFreeFamily e) π) := by
  obtain ⟨e, he⟩ := exists_orientedFrame_sphereQuotient Quaternion.signSubgroup
  obtain ⟨x₀⟩ : Nonempty (SphereQuotient Quaternion.signSubgroup) := inferInstance
  have := SphereQuotient.finite_fundamentalGroup Quaternion.signSubgroup x₀
  have hne : Quaternion.signSubgroup ≠ ⊥ := fun h =>
    Quaternion.neg_one_ne_one_sphere
      ((Subgroup.eq_bot_iff_forall _).1 h _ (Quaternion.mem_signSubgroup_iff.2 (Or.inr rfl)))
  refine ⟨e, fun π => ⟨fun ⟨r, hr, h⟩ => ?_,
    fun A hA => isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hA,
    fun _ hα _ hβ _ h => isRegular_sphereQuotient he hα hβ h⟩⟩
  refine not_hasOnlyTrivialReducible_of_commutative he (loopFreeFamily e) hne (fun a ha b hb => ?_)
    (h _ ?_)
  · obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ((Commute.refl _).zpow_zpow m n).eq
  · refine lt_of_le_of_lt ?_ hr
    rw [show (loopFreeFamily e).norm (loopFreeFamily e).zero = 0 from
      PerturbationFamily.tsum_weight_zero _]
    exact tsum_nonneg fun i => mul_nonneg ((loopFreeFamily e).weight_pos i).le (abs_nonneg _)

end FurtherNotions.InstantonFloer

end
