/-
The tangent spaces along the orbits of two collars read in a frame of one end.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.CollarVelocity
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.TraceModel
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap

/-!
# The orbits read from one end

The differential of the foot reads the tangent spaces modulo the field in a frame of the end.  On
the first third of a whole orbit vectors of the end are pushed along the one collar, on the last
along the other after crossing.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.OrbitCollars.reading`: the reading from `M`.
-/

open Set Filter Function Topology Manifold Bundle FloerAnalysis.SpinClass
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The vector with given coordinates in a frame, as a linear map. -/
def frameInv (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (y : M) :
    ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (e 0 y : EuclideanSpace ℝ (Fin 3)) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      (e 1 y : EuclideanSpace ℝ (Fin 3)) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      (e 2 y : EuclideanSpace ℝ (Fin 3))

omit [IsManifold (𝓡 3) ∞ M] in
/-- It gives the vector of the coordinates. -/
theorem frameInv_apply (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (y : M) (p : ℝ × ℂ) :
    frameInv e y p = frameVector e y p := by
  simp [frameInv, frameVector, Fin.sum_univ_three]
  rfl

namespace OrbitCollars

variable (D : OrbitCollars X M N) [Nonempty M] [Nonempty N]

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Near a point that is seen from both ends the feet on `M` cross to those on `N`. -/
theorem foot_symm {x : X} (hl : x ∈ D.domain) (hu : x ∈ D.symm.domain) :
    D.foot x ∉ D.core ∧ D.symm.foot x = D.across (D.foot x) ∧
      D.orbitTimeAt x + D.symm.orbitTimeAt x = orbitLength (D.ratio (D.foot x)) := by
  rcases hl with ⟨⟨s, y⟩, rfl⟩ | ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩
  · have hy : y ∉ D.core := by
      rcases hu with hu | ⟨⟨s₁, y₁⟩, ⟨-, hy₁⟩, h⟩
      · exact ((D.mem_range_high_iff).1 hu).2
      · rw [show D.symm.high = D.low from rfl] at h
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (D.injective_low h)
        exact hy₁
    obtain ⟨h1, h2⟩ := D.foot_low s y
    obtain ⟨h3, h4⟩ := D.symm.foot_high s y
    rw [h1, h2]
    refine ⟨hy, h3, ?_⟩
    rw [show D.symm.orbitTimeAt (D.low (s, y)) = _ from h4]
    exact add_sub_cancel _ _
  · obtain ⟨hy, hback, hr⟩ := D.symm.across_symm hz
    obtain ⟨h1, h2⟩ := D.foot_high s' z
    obtain ⟨h3, h4⟩ := D.symm.foot_low s' z
    rw [h1, h2, show D.symm.foot (D.high (s', z)) = z from h3,
      show D.symm.orbitTimeAt (D.high (s', z)) = _ from h4,
      show D.across (D.symm.across z) = z from hback,
      show D.ratio (D.symm.across z) = D.symm.ratio z from hr]
    exact ⟨hy, rfl, sub_add_cancel _ _⟩

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A point seen from `M` is seen from `N` exactly when its foot is off the core. -/
theorem mem_symm_domain_iff {x : X} (hl : x ∈ D.domain) :
    x ∈ D.symm.domain ↔ D.foot x ∉ D.core := by
  refine ⟨fun hu => (D.foot_symm hl hu).1, fun h => ?_⟩
  by_cases hx : x ∈ range D.low
  · obtain ⟨⟨s, y⟩, rfl⟩ := hx
    rw [(D.foot_low s y).1] at h
    exact Or.inr ⟨(s, y), ⟨mem_univ _, h⟩, rfl⟩
  · obtain ⟨⟨s', z⟩, -, rfl⟩ := hl.resolve_left hx
    exact Or.inl ⟨(s', z), rfl⟩

/-- The share of the orbit behind a point, turned to zero on the first third and one on the
last. -/
def weight (x : X) : ℝ :=
  max 0 (min 1 (3 * (D.orbitTimeAt x * (orbitLength (D.ratio (D.foot x)))⁻¹) - 1))

variable (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y)

/-- Vectors of `M` pushed along the collar of `M`. -/
def lowPush (x : X) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low (D.lowInv x)).comp
    ((0 : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (frameInv e (D.lowInv x).2))

/-- Vectors of `M` crossed and pushed along the collar of `N`. -/
def highPush (x : X) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.high (D.symm.lowInv x)).comp
    ((0 : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
      ((mfderiv (𝓡 3) (𝓡 3) D.across (D.foot x)).comp (frameInv e (D.foot x))))

open Classical in
/-- Vectors of `M` pushed along the orbits. -/
def pushAlong (x : X) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  if x ∈ range D.low then
    if x ∈ range D.high then (1 - D.weight x) • D.lowPush e x + D.weight x • D.highPush e x
    else D.lowPush e x
  else D.highPush e x

variable {e} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The vectors read at the end by the differential of the foot. -/
def readAlong (x : X) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap ((frameMap he (D.foot x)).comp
    (mfderiv (𝓡∂ 4) (𝓡 3) D.foot x).toLinearMap)

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ N] in
include he in
/-- The reading of a vector. -/
theorem readAlong_apply (x : X) (w : EuclideanSpace ℝ (Fin 4)) :
    D.readAlong he x w = frameMap he (D.foot x) (mfderiv (𝓡∂ 4) (𝓡 3) D.foot x w) := rfl

/-- The differential of the foot in the collar of `M`. -/
theorem mfderiv_foot_lowVector (q : EuclideanHalfSpace 1 × M) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ 4) (𝓡 3) D.foot (D.low q) (D.lowVector q c v) = v := by
  have h := mfderiv_comp q ((D.contMDiffAt_foot (Or.inl ⟨q, rfl⟩)).mdifferentiableAt (by simp))
    (D.isLocalDiffeomorph_low.contMDiff.mdifferentiableAt (by simp))
  rw [show D.foot ∘ D.low = Prod.snd from funext fun q => (D.foot_low q.1 q.2).1] at h
  exact (congrArg (fun A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) => A (c • EuclideanSpace.single 0 1, v)) h).symm.trans
      (by rw [mfderiv_snd]; rfl)

/-- The differential of the foot in the collar of `N`. -/
theorem mfderiv_foot_highVector {q : EuclideanHalfSpace 1 × N} (hq : q.2 ∉ D.symm.core) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ 4) (𝓡 3) D.foot (D.high q) (D.symm.lowVector q c v) =
      mfderiv (𝓡 3) (𝓡 3) D.symm.across q.2 v := by
  have h := mfderiv_comp q
    ((D.contMDiffAt_foot (Or.inr ⟨q, ⟨mem_univ _, hq⟩, rfl⟩)).mdifferentiableAt (by simp))
    (D.isLocalDiffeomorph_high.contMDiff.mdifferentiableAt (by simp))
  have h' := mfderiv_comp q ((D.symm.contMDiffAt_across hq).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (x := q))
  rw [show D.foot ∘ D.high = D.symm.across ∘ Prod.snd from
    funext fun q => (D.foot_high q.1 q.2).1] at h
  refine (congrArg (fun A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) => A (c • EuclideanSpace.single 0 1, v)) (h.symm.trans h')).trans ?_
  rw [mfderiv_snd]
  rfl

/-- The differentials of the two crossings are inverse. -/
theorem mfderiv_across_symm {y : M} (hy : y ∉ D.core) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) D.symm.across (D.across y) (mfderiv (𝓡 3) (𝓡 3) D.across y v) = v := by
  have h := mfderiv_comp y ((D.symm.contMDiffAt_across (D.across_symm hy).1).mdifferentiableAt
    (by simp)) ((D.contMDiffAt_across hy).mdifferentiableAt (by simp))
  have e : D.symm.across ∘ D.across =ᶠ[𝓝 y] id := by
    filter_upwards [D.isClosed_core.isOpen_compl.mem_nhds hy] with y' hy'
    exact (D.across_symm hy').2.1
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h).symm

/-- The two pushes are seen at the foot as the vector. -/
theorem mfderiv_foot_push (x : X) (u : ℝ × ℂ) :
    (x ∈ range D.low →
      mfderiv (𝓡∂ 4) (𝓡 3) D.foot x (D.lowPush e x u) = frameVector e (D.foot x) u) ∧
    (x ∈ D.high '' (univ ×ˢ D.symm.coreᶜ) →
      mfderiv (𝓡∂ 4) (𝓡 3) D.foot x (D.highPush e x u) = frameVector e (D.foot x) u) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    rw [(D.foot_low q.1 q.2).1]
    refine Eq.trans ?_ ((D.mfderiv_foot_lowVector q 0 _).trans (frameInv_apply e q.2 u))
    refine congrArg _ ?_
    rw [lowPush, D.lowInv_low]
    exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q)
      (Prod.ext (zero_smul ℝ _).symm rfl)
  · rintro ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩
    obtain ⟨hy, hback, -⟩ := D.symm.across_symm hz
    have hinv : D.symm.lowInv (D.high (s', z)) = (s', z) := D.symm.lowInv_low _
    refine Eq.trans (congrArg _ ?_) ((D.mfderiv_foot_highVector (q := (s', z)) hz 0
      (mfderiv (𝓡 3) (𝓡 3) D.across (D.foot (D.high (s', z)))
        (frameInv e (D.foot (D.high (s', z))) u))).trans ?_)
    · rw [highPush, hinv]
      exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.high (s', z))
        (Prod.ext (zero_smul ℝ _).symm rfl)
    · have h := D.mfderiv_across_symm hy (frameInv e (D.symm.across z) u)
      rw [show D.across (D.symm.across z) = z from hback] at h
      rw [(D.foot_high s' z).1]
      exact h.trans (frameInv_apply e _ u)

include he in
/-- Reading inverts pushing. -/
theorem readAlong_pushAlong {x : X} (hx : x ∈ D.domain) (u : ℝ × ℂ) :
    D.readAlong he x (D.pushAlong e x u) = u := by
  obtain ⟨h1, h2⟩ := D.mfderiv_foot_push (e := e) x u
  have hF : frameMap he (D.foot x) (frameVector e (D.foot x) u) = u := by
    rw [frameMap_apply, frameCoord_frameVector he]
  rw [pushAlong]
  split_ifs with hl hh
  · have hh' : x ∈ D.high '' (univ ×ˢ D.symm.coreᶜ) := by
      obtain ⟨q, rfl⟩ := hh
      obtain ⟨⟨s, y⟩, h⟩ := hl
      exact ⟨q, ⟨mem_univ _, ((D.symm.mem_range_high_iff).1 ⟨(s, y), h⟩).2⟩, rfl⟩
    show D.readAlong he x ((1 - D.weight x) • D.lowPush e x u + D.weight x • D.highPush e x u) = u
    rw [map_add, map_smul, map_smul, readAlong_apply, readAlong_apply, h1 hl, h2 hh', hF]
    module
  · rw [readAlong_apply, h1 hl, hF]
  · rw [readAlong_apply, h2 (hx.resolve_left hl), hF]

include he in
/-- The field reads as zero. -/
theorem readAlong_velocity {x : X} (hx : x ∈ D.domain) :
    D.readAlong he x (D.velocity x) = 0 := by
  rw [readAlong_apply]
  rcases hx with ⟨q, rfl⟩ | ⟨q, ⟨-, hq⟩, rfl⟩
  · rw [velocity_low, D.mfderiv_foot_lowVector]
    exact map_zero _
  · rw [D.velocity_eq_neg_symm fun h => D.centre_notMem.2 ⟨q, h⟩,
      show D.symm.velocity (D.high q) = _ from D.symm.velocity_low q]
    refine (congrArg _ (ContinuousLinearMap.map_neg _ _)).trans ?_
    refine (congrArg (fun v => frameMap he _ (-v)) ((D.mfderiv_foot_highVector hq _ 0).trans
      (map_zero _))).trans ?_
    exact (congrArg _ neg_zero).trans (map_zero _)

include he in
/-- Nothing else does. -/
theorem exists_eq_pushAlong_add {x : X} (hx : x ∈ D.domain) (w : EuclideanSpace ℝ (Fin 4)) :
    ∃ c : ℝ, w = D.pushAlong e x (D.readAlong he x w) + c • D.velocity x := by
  set w' := w - D.pushAlong e x (D.readAlong he x w) with hw'
  suffices h : ∃ c : ℝ, w' = c • D.velocity x by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← hc, hw', add_sub_cancel]⟩
  have h0 : mfderiv (𝓡∂ 4) (𝓡 3) D.foot x w' = 0 := by
    refine injective_frameMap he _ ?_
    rw [← readAlong_apply, hw', map_sub, D.readAlong_pushAlong he hx, sub_self, map_zero]
  clear_value w'
  -- a vector of a product collar killed by the projection is a multiple of the first component
  have hker : ∀ (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) (c : ℝ), c ≠ 0 →
      v.2 = 0 → v = (v.1 0 / c) • (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin 3))) := fun v c hc hv => by
    refine Prod.ext ?_ (by simp [hv])
    ext i
    rw [Subsingleton.elim i 0]
    simp [div_mul_cancel₀ _ hc]
  rcases hx with ⟨q, rfl⟩ | ⟨q, ⟨-, hq⟩, rfl⟩
  · obtain ⟨⟨a, v⟩, rfl⟩ := (D.bijective_mfderiv_low q).2 w'
    have hc := (orbitSpeed_pos (D.ratio_nonneg q.2) (halfLineCoord_nonneg q.1)).ne'
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (a, v) = (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), v) :=
      ⟨a 0, Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) rfl⟩
    have hv : v = 0 := by
      rw [ht] at h0
      exact (D.mfderiv_foot_lowVector q t v).symm.trans h0
    refine ⟨a 0 / orbitSpeed (D.ratio q.2) (halfLineCoord q.1),
      (congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low q) (hker (a, v) _ hc hv)).trans ?_⟩
    rw [velocity_low]
    exact ContinuousLinearMap.map_smul _ _ _
  · obtain ⟨⟨a, v⟩, rfl⟩ := (D.symm.bijective_mfderiv_low q).2 w'
    have hc := (neg_ne_zero.2
      (orbitSpeed_pos (D.symm.ratio_nonneg q.2) (halfLineCoord_nonneg q.1)).ne')
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (a, v) = (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), v) :=
      ⟨a 0, Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) rfl⟩
    have hv : v = 0 := by
      rw [ht] at h0
      have h1 : mfderiv (𝓡 3) (𝓡 3) D.symm.across q.2 v = 0 :=
        (D.mfderiv_foot_highVector hq t v).symm.trans h0
      have h2 := D.symm.mfderiv_across_symm hq v
      rw [h1, map_zero] at h2
      exact h2.symm
    refine ⟨a 0 / -orbitSpeed (D.symm.ratio q.2) (halfLineCoord q.1),
      (congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.high q) (hker (a, v) _ hc hv)).trans ?_⟩
    rw [D.velocity_eq_neg_symm fun h => D.centre_notMem.2 ⟨q, h⟩,
      show D.symm.velocity (D.high q) = _ from D.symm.velocity_low q]
    refine (ContinuousLinearMap.map_smul _ _ _).trans (congrArg _ ?_)
    have en : ∀ k : ℝ, ((-k) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin 3))) = -(k • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          (0 : EuclideanSpace ℝ (Fin 3))) := fun k => Prod.ext (neg_smul _ _) neg_zero.symm
    exact (congrArg _ (en _)).trans (ContinuousLinearMap.map_neg _ _)

include he in
/-- Reading is continuous. -/
theorem continuousOn_readAlong :
    ContinuousOn (fun w : TangentBundle (𝓡∂ 4) X => D.readAlong he w.1 w.2)
      (Bundle.TotalSpace.proj ⁻¹' D.domain) := by
  have h : ContinuousOn (tangentMapWithin (𝓡∂ 4) (𝓡 3) D.foot D.domain)
      (Bundle.TotalSpace.proj ⁻¹' D.domain) :=
    ContMDiffOn.continuousOn_tangentMapWithin
      (fun x hx => (D.contMDiffAt_foot hx).contMDiffWithinAt.of_le (by simp)) le_rfl
      D.isOpen_domain.uniqueMDiffOn
  refine ((continuous_frameMap he).comp_continuousOn h).congr fun w hw => ?_
  show D.readAlong he w.1 w.2 = frameMap he (D.foot w.1)
    (mfderivWithin (𝓡∂ 4) (𝓡 3) D.foot D.domain w.1 w.2)
  rw [mfderivWithin_of_isOpen D.isOpen_domain hw]
  rfl

omit [Nonempty M] in
include he in
/-- The crossing moves vectors of the frame continuously. -/
theorem continuousAt_mfderiv_across {Z : Type*} [TopologicalSpace Z] {b : Z → M} {u : Z → ℝ × ℂ}
    {z : Z} (hb : ContinuousAt b z) (hu : ContinuousAt u z) (hz : b z ∉ D.core) :
    ContinuousAt (fun z => (⟨D.across (b z),
      mfderiv (𝓡 3) (𝓡 3) D.across (b z) (frameVector e (b z) (u z))⟩ :
        TangentBundle (𝓡 3) N)) z := by
  have ho := D.isClosed_core.isOpen_compl
  have h : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) D.across D.coreᶜ)
      (Bundle.TotalSpace.proj ⁻¹' D.coreᶜ) :=
    ContMDiffOn.continuousOn_tangentMapWithin
      (fun y hy => (D.contMDiffAt_across hy).contMDiffWithinAt.of_le (by simp)) le_rfl
      ho.uniqueMDiffOn
  have hv : ContinuousAt (fun p : M × ℝ × ℂ => (⟨p.1, frameVector e p.1 p.2⟩ :
      TangentBundle (𝓡 3) M)) (b z, u z) :=
    (continuousOn_frameVector he continuousOn_fst continuousOn_snd).continuousAt univ_mem
  have hpre : IsOpen (Bundle.TotalSpace.proj ⁻¹' D.coreᶜ : Set (TangentBundle (𝓡 3) M)) :=
    ho.preimage (FiberBundle.continuous_proj _ _)
  have hp : ContinuousAt (fun z => (⟨b z, frameVector e (b z) (u z)⟩ : TangentBundle (𝓡 3) M)) z :=
    ContinuousAt.comp (f := fun z => (b z, u z)) hv (hb.prodMk hu)
  refine (ContinuousAt.comp (g := tangentMapWithin (𝓡 3) (𝓡 3) D.across D.coreᶜ)
    (f := fun z => (⟨b z, frameVector e (b z) (u z)⟩ : TangentBundle (𝓡 3) M))
    (h.continuousAt (hpre.mem_nhds hz)) hp).congr ?_
  filter_upwards [hb.preimage_mem_nhds (ho.mem_nhds hz)] with z' hz'
  exact congrArg (TotalSpace.mk (D.across (b z')))
    (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A _)
      (mfderivWithin_of_isOpen ho hz'))

variable [CompactSpace M] [CompactSpace N] [T2Space X]

/-- The share of the time is continuous. -/
theorem continuousAt_share {x : X} (hx : x ∈ D.domain) :
    ContinuousAt (fun x => D.orbitTimeAt x * (orbitLength (D.ratio (D.foot x)))⁻¹) x := by
  refine (D.continuousOn_orbitTimeAt.continuousAt (D.isOpen_domain.mem_nhds hx)).mul ?_
  have hu : ContinuousAt (fun x => D.ratio (D.foot x)) x :=
    D.continuous_ratio.continuousAt.comp (D.contMDiffAt_foot hx).continuousAt
  rcases (D.ratio_nonneg (D.foot x)).lt_or_eq with h | h
  · exact (continuousAt_orbitLength_comp hu h).inv₀ (orbitLength_pos h).ne'
  · show Tendsto _ _ (𝓝 (orbitLength (D.ratio (D.foot x)))⁻¹)
    rw [← h, show (orbitLength 0)⁻¹ = (0 : ℝ) by simp [orbitLength]]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h0 : Tendsto (fun x => D.ratio (D.foot x)) (𝓝 x) (𝓝 0) := h ▸ hu.tendsto
    filter_upwards [h0.eventually (eventually_lt_orbitLength ε⁻¹)] with x' hx'
    rw [dist_zero_right]
    rcases (D.ratio_nonneg (D.foot x')).lt_or_eq with h' | h'
    · rw [Real.norm_of_nonneg (inv_nonneg.2 (orbitLength_pos h').le)]
      exact inv_lt_of_inv_lt₀ hε (hx' h')
    · simpa [← h', orbitLength] using hε

include he in
/-- Pushing is continuous. -/
theorem continuousOn_pushAlong :
    ContinuousOn (fun q : X × ℝ × ℂ =>
      (⟨q.1, (D.pushAlong e q.1 q.2 : TangentSpace (𝓡∂ 4) q.1)⟩ : TangentBundle (𝓡∂ 4) X))
      (D.domain ×ˢ univ) := by
  rintro ⟨x, u⟩ ⟨hx, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hfoot : ContinuousAt (fun q : X × ℝ × ℂ => D.foot q.1) (x, u) :=
    ContinuousAt.comp (g := D.foot) (f := Prod.fst) (D.contMDiffAt_foot hx).continuousAt
      continuous_fst.continuousAt
  -- the push along the first collar
  have hL : x ∈ range D.low → ContinuousAt (fun q : X × ℝ × ℂ =>
      (⟨q.1, (D.lowPush e q.1 q.2 : TangentSpace (𝓡∂ 4) q.1)⟩ : TangentBundle (𝓡∂ 4) X))
        (x, u) := fun hl => by
    have hi : ContinuousAt (fun q : X × ℝ × ℂ => D.lowInv q.1) (x, u) :=
      ContinuousAt.comp (g := D.lowInv) (f := Prod.fst) (D.contMDiffAt_lowInv hl).continuousAt
        continuous_fst.continuousAt
    have hv : ContinuousAt (fun q : X × ℝ × ℂ => (⟨(D.lowInv q.1).2,
        frameInv e (D.lowInv q.1).2 q.2⟩ : TangentBundle (𝓡 3) M)) (x, u) := by
      refine (ContinuousAt.comp (g := fun p : M × ℝ × ℂ =>
        (⟨p.1, frameVector e p.1 p.2⟩ : TangentBundle (𝓡 3) M))
        (f := fun q : X × ℝ × ℂ => ((D.lowInv q.1).2, q.2))
        ((continuousOn_frameVector he continuousOn_fst continuousOn_snd).continuousAt univ_mem)
        ((continuous_snd.continuousAt.comp hi).prodMk continuous_snd.continuousAt)).congr ?_
      exact Eventually.of_forall fun q => congrArg (TotalSpace.mk (D.lowInv q.1).2)
        (frameInv_apply e _ _).symm
    refine (D.continuousAt_lowVector (c := fun _ => 0) hi continuousAt_const hv).congr ?_
    filter_upwards [(continuous_fst.continuousAt (x := (x, u))).preimage_mem_nhds
      (D.isOpen_range_low.mem_nhds hl)] with q hq
    obtain ⟨p, hp⟩ := hq
    rw [← hp, lowInv_low]
    refine congrArg (TotalSpace.mk (D.low p)) ?_
    rw [lowPush, lowInv_low]
    exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.low p) (Prod.ext (zero_smul ℝ _) rfl)
  -- the push along the second
  have hH : x ∈ range D.high → D.foot x ∉ D.core → ContinuousAt (fun q : X × ℝ × ℂ =>
      (⟨q.1, (D.highPush e q.1 q.2 : TangentSpace (𝓡∂ 4) q.1)⟩ : TangentBundle (𝓡∂ 4) X))
        (x, u) := fun hh hc => by
    have hi : ContinuousAt (fun q : X × ℝ × ℂ => D.symm.lowInv q.1) (x, u) :=
      ContinuousAt.comp (g := D.symm.lowInv) (f := Prod.fst)
        (D.symm.contMDiffAt_lowInv hh).continuousAt continuous_fst.continuousAt
    have hd := D.continuousAt_mfderiv_across he hfoot continuous_snd.continuousAt hc
    have hev : ∀ᶠ q : X × ℝ × ℂ in 𝓝 (x, u), q.1 ∈ range D.symm.low ∧
        (D.symm.lowInv q.1).2 = D.across (D.foot q.1) := by
      filter_upwards [(continuous_fst.continuousAt (x := (x, u))).preimage_mem_nhds
        ((D.isOpen_range_high.inter D.isOpen_domain).mem_nhds ⟨hh, hx⟩)] with q hq
      obtain ⟨⟨p, hp⟩, hqd⟩ := hq
      refine ⟨⟨p, hp⟩, ?_⟩
      rw [← (D.foot_symm hqd (Or.inl ⟨p, hp⟩)).2.1, ← hp, show D.high = D.symm.low from rfl,
        lowInv_low, (D.symm.foot_low p.1 p.2).1]
    have hv : ContinuousAt (fun q : X × ℝ × ℂ => (⟨(D.symm.lowInv q.1).2,
        mfderiv (𝓡 3) (𝓡 3) D.across (D.foot q.1) (frameInv e (D.foot q.1) q.2)⟩ :
          TangentBundle (𝓡 3) N)) (x, u) := by
      refine hd.congr (hev.mono fun q hq => ?_)
      show (⟨D.across (D.foot q.1), _⟩ : TangentBundle (𝓡 3) N) = ⟨(D.symm.lowInv q.1).2, _⟩
      rw [← hq.2]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (⟨(D.symm.lowInv q.1).2,
        mfderiv (𝓡 3) (𝓡 3) D.across (D.foot q.1) v⟩ : TangentBundle (𝓡 3) N))
          (frameInv_apply e _ _).symm
    refine (D.symm.continuousAt_lowVector (c := fun _ => 0) hi continuousAt_const hv).congr ?_
    filter_upwards [hev] with q hq
    obtain ⟨p, hp⟩ := hq.1
    rw [← hp, lowInv_low]
    refine congrArg (TotalSpace.mk (D.high p)) ?_
    rw [highPush, show D.symm.lowInv (D.symm.low p) = p from D.symm.lowInv_low p]
    exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) D.high p) (Prod.ext (zero_smul ℝ _) rfl)
  have hshare := ContinuousAt.comp
    (g := fun x => D.orbitTimeAt x * (orbitLength (D.ratio (D.foot x)))⁻¹) (f := Prod.fst)
    (x := (x, u)) (D.continuousAt_share hx) continuous_fst.continuousAt
  have hw : ContinuousAt (fun q : X × ℝ × ℂ => D.weight q.1) (x, u) :=
    continuousAt_const.max (continuousAt_const.min
      ((continuousAt_const.mul hshare).sub continuousAt_const))
  by_cases hl : x ∈ range D.low
  · by_cases hh : x ∈ range D.high
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      have hc : D.foot (D.low (s, y)) ∉ D.core := by
        rw [(D.foot_low s y).1]
        exact (D.mem_range_high_iff.1 hh).2
      refine ((Manifold.continuousWithinAt_tangent_smul_add_smul
        (hL ⟨_, rfl⟩).continuousWithinAt (hH hh hc).continuousWithinAt
        (continuousAt_const.sub hw : ContinuousAt
          (fun q : X × ℝ × ℂ => (1 : ℝ) - D.weight q.1) _).continuousWithinAt
        hw.continuousWithinAt).continuousAt
          univ_mem).congr ?_
      filter_upwards [(continuous_fst.continuousAt (x := (D.low (s, y), u))).preimage_mem_nhds
        ((D.isOpen_range_low.inter D.isOpen_range_high).mem_nhds ⟨⟨_, rfl⟩, hh⟩)] with q hq
      refine congrArg (TotalSpace.mk q.1) ?_
      show _ = D.pushAlong e q.1 q.2
      rw [pushAlong, if_pos (show q.1 ∈ range D.low from hq.1),
        if_pos (show q.1 ∈ range D.high from hq.2)]
      rfl
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      have h0 : D.orbitTimeAt (D.low (s, y)) *
          (orbitLength (D.ratio (D.foot (D.low (s, y)))))⁻¹ < 1 / 3 := by
        rw [(D.foot_low s y).1, (D.foot_low s y).2]
        rcases (halfLineCoord_nonneg s).lt_or_eq with h | h
        · rw [D.ratio_eq_zero.2 (not_not.1 fun hc => hh (D.mem_range_high_iff.2 ⟨h, hc⟩))]
          norm_num [orbitLength]
        · norm_num [← h]
      refine (hL ⟨_, rfl⟩).congr ?_
      filter_upwards [hshare.eventually (eventually_lt_nhds h0),
        (continuous_fst.continuousAt (x := (D.low (s, y), u))).preimage_mem_nhds
          (D.isOpen_range_low.mem_nhds ⟨_, rfl⟩)] with q hq hql
      have hw0 : D.weight q.1 = 0 := max_eq_left ((min_le_right _ _).trans (by
        simp only [Function.comp_apply] at hq
        linarith))
      refine congrArg (TotalSpace.mk q.1) ?_
      show D.lowPush e q.1 q.2 = D.pushAlong e q.1 q.2
      rw [pushAlong, if_pos (show q.1 ∈ range D.low from hql)]
      split_ifs
      · simp [hw0]
      · rfl
  · obtain ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩ := hx.resolve_left hl
    have hs : halfLineCoord s' = 0 := le_antisymm (not_lt.1 fun h =>
      hl ((D.symm.mem_range_high_iff (s := s') (y := z)).2 ⟨h, hz⟩)) (halfLineCoord_nonneg s')
    obtain ⟨hy, hback, hr⟩ := D.symm.across_symm hz
    obtain ⟨h1, h2⟩ := D.foot_high s' z
    have h1' : (2 : ℝ) / 3 < D.orbitTimeAt (D.high (s', z)) *
        (orbitLength (D.ratio (D.foot (D.high (s', z)))))⁻¹ := by
      rw [h1, h2, hs, orbitTime_zero, sub_zero,
        show D.ratio (D.symm.across z) = D.symm.ratio z from hr,
        mul_inv_cancel₀ (orbitLength_pos (D.symm.ratio_pos hz)).ne']
      norm_num
    refine (hH ⟨_, rfl⟩ (h1 ▸ hy)).congr ?_
    filter_upwards [hshare.eventually (eventually_gt_nhds h1'),
      (continuous_fst.continuousAt (x := (D.high (s', z), u))).preimage_mem_nhds
        (D.isOpen_range_high.mem_nhds ⟨_, rfl⟩)] with q hq hqh
    refine congrArg (TotalSpace.mk q.1) ?_
    show D.highPush e q.1 q.2 = D.pushAlong e q.1 q.2
    rw [pushAlong]
    split_ifs
    · have hw1 : D.weight q.1 = 1 := by
        simp only [Function.comp_apply] at hq
        rw [weight, min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [hw1]
    · exact absurd hqh ‹_›
    · rfl

/-- **The reading from `M`.** -/
def reading : OrbitReading X M (fun x => (D.velocity x : TangentSpace (𝓡∂ 4) x)) where
  domain := D.domain
  isOpen_domain := D.isOpen_domain
  base := D.foot
  time := D.orbitTimeAt
  continuousOn_base x hx := (D.contMDiffAt_foot hx).continuousAt.continuousWithinAt
  continuousOn_time := D.continuousOn_orbitTimeAt
  time_nonneg _ hx := (D.admissible_orbitTimeAt hx).1
  point := D.orbitPointAt
  continuousOn_point := D.continuousOn_orbitPointAt.mono fun q ⟨x, hx, hb, ht⟩ => by
    obtain ⟨-, h2⟩ := D.admissible_orbitTimeAt hx
    rw [hb] at h2
    exact ⟨ht.1, fun hu => ht.2.trans (h2 hu)⟩
  point_time _ hx := D.orbitPointAt_orbitTimeAt hx
  point_mem _ hx _ ht := by
    obtain ⟨-, h2⟩ := D.admissible_orbitTimeAt hx
    exact D.orbitPointAt_spec ⟨ht.1, fun hu => ht.2.trans (h2 hu)⟩
  exists_foot y := ⟨D.low (halfLineMk 0, y), Or.inl ⟨_, rfl⟩, (D.foot_low _ y).1⟩
  push := D.pushAlong e
  read := D.readAlong he
  continuousOn_push := D.continuousOn_pushAlong he
  continuousOn_read := D.continuousOn_readAlong he
  read_push _ hx := D.readAlong_pushAlong he hx
  read_T _ hx := D.readAlong_velocity he hx
  exists_eq_add _ hx := D.exists_eq_pushAlong_add he hx

end OrbitCollars

end FloerTheory.NegativeDefinite.SpinC

end
