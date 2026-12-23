/-
The linearised equation of a disc of the suspension covers that of its part in the planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.FrameFields
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.RestingDiscs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.SecondFactor
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Subsets
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred

/-!
# The part of a disc of the suspension in the planes

A disc of the suspension has a part in the two planes, a pair of discs with an operator that is
onto.  The projection to the planes carries the linearised equation of the disc to that operator.
Sections of the planes lift to sections along the disc: near the first edge the vectors of the
planes move with the motion, so that the lift is tangent to the moving subset there.

## Main definitions and results

* `SeidelSmith.planeLift`: the lift of the vectors of the planes, in frames.
* `SeidelSmith.IsSuspension.exists_planeRep`: the part in the planes has an operator that is onto.
* `SeidelSmith.IsSuspension.exists_isFibred`: the linearised equation covers that operator.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Discs of one plane are cut out. -/
theorem exists_isCutOutWithIndex_plane {x y : puncturedPlane}
    {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (h : IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane) x y v) :
    ∃ k, IsCutOutWithIndex (d := 1) (complexStructurePath puncturedPlane)
      (Quot.mk _ ⟨v, h.isWhitneyDisk⟩ : WhitneyClass realLine unitCircle x y) v k := by
  obtain ⟨hx, hy, hw, hv⟩ := h
  obtain ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ := strips_plane hx hy hw hv
  · exact ⟨0, isCutOutWithIndex_corner hx _ h ⟨_, rfl⟩⟩
  · exact ⟨1, isCutOutWithIndex_planeBigon h hw⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ : Set M}

/-- The velocity of the motion over a tangent vector of the planes. -/
def motionLift (F F' : ℝ → M → M) (p : M × PlanePair) : (Fin (1 + 1) → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (motionDerivative F (bend p.2) (F' (bend p.2) p.1)).comp
    ((ContinuousLinearMap.inl ℝ ℝ (Fin d → ℂ)).comp
      (derivAt (E := Fin (1 + 1) → ℂ) bend p.2 : (Fin (1 + 1) → ℂ) →L[ℝ] ℝ))

/-- Tangent vectors of the axes are tangent to the resting subset. -/
theorem join_zero_mem_tangentVectors {p : M × PlanePair} (hp : p ∈ restingSet L₀)
    {t : Fin (1 + 1) → ℂ} (ht : t ∈ tangentVectors (realLine ×ˢ realLine) p.2) :
    joinEquiv d (1 + 1) (0, t) ∈ tangentVectors (restingSet L₀) p := by
  have h : (0 : Fin d → ℂ) ∈ tangentVectors L₀ p.1 :=
    ⟨fun _ => p.1, contMDiff_const, by rintro _ ⟨_, rfl⟩; exact hp.1, rfl,
      congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) (hasMFDerivAt_const p.1 (0 : ℝ)).mfderiv⟩
  exact (tangentVectors_prod (d := d) (n := 1 + 1) L₀ (realLine ×ˢ realLine) p).symm ▸
    mem_image_of_mem _ ⟨h, ht⟩

/-- Tangent vectors of the circles, with the velocity of the motion over them, are tangent to the
moving subset. -/
theorem join_motionLift_mem_tangentVectors (hF : IsExactMotion (d := d) ι F F' L₁)
    {p : M × PlanePair} (hp : p ∈ movingSet F L₁) {t : Fin (1 + 1) → ℂ}
    (ht : t ∈ tangentVectors (unitCircle ×ˢ unitCircle) p.2) :
    joinEquiv d (1 + 1) (motionLift F F' p t, t) ∈ tangentVectors (movingSet F L₁) p := by
  obtain ⟨p, ζ⟩ := p
  obtain ⟨b, hb, hbT, rfl, rfl⟩ := ht
  rw [movingSet_eq_preimage hF] at hp
  set m := F' (bend (b 0)) p with hm
  have hm1 : m ∈ L₁ := hp.1
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun τ => bend (b τ) := contMDiff_bend.comp hb
  refine mem_tangentVectors_iff.2 ⟨fun τ => F (bend (b τ)) m, b,
    hF.contMDiff.comp (hr.prodMk contMDiff_const), hb, fun τ => ⟨(hbT ⟨τ, rfl⟩).1, (hbT ⟨τ, rfl⟩).2,
      mem_image_of_mem _ hm1⟩, Prod.ext (hF.rightInverse _ _) rfl, ?_⟩
  refine congrArg (fun v => joinEquiv d (1 + 1) (v, velocity b)) ?_
  have h1 := ((hF.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    (x := (bend (b 0), m))).comp (0 : ℝ)
      (((contMDiff_bend.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
        (hb.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk (hasMFDerivAt_const m (0 : ℝ)))
  exact (congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) h1.mfderiv).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {Tα Tβ : Set (M × PlanePair)} {x y : M × PlanePair}
  {φ : WhitneyClass Tα Tβ x y} {Tα' Tβ' : Set PlanePair} {x' y' : PlanePair}
  {φ' : WhitneyClass Tα' Tβ' x' y'} {r : StripRep (d + (1 + 1)) (M × PlanePair)}
  {r' : StripRep (1 + 1) PlanePair}

/-- The velocities of the motion along a strip depend smoothly on the point. -/
theorem contMDiffOn_motionLift (hF : IsExactMotion (d := d) ι F F' L₁) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = (r.map q).2)
    {t : ℝ × ℝ → Fin (1 + 1) → ℂ} (ht : ContDiff ℝ ∞ t) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ).tangent ∞
      (fun q => (⟨r.map q, joinEquiv d (1 + 1) (motionLift F F' (r.map q) (r'.frame q (t q)), 0)⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))) HeegaardFloer.strip := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- the vectors of the planes and their times
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (1 + 1) → ℂ).tangent ∞
      (fun q => (⟨r'.map q, r'.frame q (t q)⟩ : TangentBundle 𝓘(ℝ, Fin (1 + 1) → ℂ) PlanePair))
      HeegaardFloer.strip :=
    hr'.2.2.1.comp (contDiff_id.prodMk ht).contMDiff.contMDiffOn fun q hq => ⟨hq, mem_univ _⟩
  have h2 := (contMDiff_bend.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn h1
  -- the points that move
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞ r.map HeegaardFloer.strip := by
    have h := (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ))).comp_contMDiffOn
      (hr.2.2.1.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun q hq => ⟨hq, mem_univ (0 : Fin (d + (1 + 1)) → ℂ)⟩)
    exact h
  have h4 := contMDiff_ofJoined.comp_contMDiffOn h3
  have h5 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q => F' (bend (r.map q).2) (r.map q).1)
      HeegaardFloer.strip :=
    hF.contMDiff_inv.comp_contMDiffOn
      ((contMDiff_bend.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn h4)).prodMk
        (contMDiff_fst.comp_contMDiffOn h4))
  have hz : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun m : M => (⟨m, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) : M → Type _)
  have hz' : ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ).tangent ∞
      fun ζ : PlanePair => (⟨ζ, 0⟩ : TangentBundle 𝓘(ℝ, Fin (1 + 1) → ℂ) PlanePair) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin (1 + 1) → ℂ) : PlanePair → Type _)
  have h6 := hz.comp_contMDiffOn h5
  have h7 := (hF.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
    (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (h2.prodMk h6))
  have h8 := hz'.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn h4)
  refine (contMDiff_joinTangent.comp_contMDiffOn (h7.prodMk h8)).congr fun q hq => ?_
  show _ = (⟨(F (bend (r'.map q)) (F' (bend (r.map q).2) (r.map q).1), (r.map q).2),
    joinEquiv d (1 + 1) (motionDerivative F (bend (r'.map q)) (F' (bend (r.map q).2) (r.map q).1)
      (derivAt (E := Fin (1 + 1) → ℂ) bend (r'.map q) (r'.frame q (t q)), 0), 0)⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))
  rw [hm q hq]
  exact congrArg (fun m : M => (⟨(m, (r.map q).2),
    joinEquiv d (1 + 1) (motionLift F F' (r.map q) (r'.frame q (t q)), 0)⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))) (hF.rightInverse _ _).symm

/-- The lift of the vectors of the planes along a strip, in frames: near the first edge they move
with the motion. -/
def planeLift (F F' : ℝ → M → M) (r : StripRep (d + (1 + 1)) (M × PlanePair))
    (r' : StripRep (1 + 1) PlanePair) (q : ℝ × ℝ) :
    (Fin (1 + 1) → ℂ) →L[ℝ] (Fin (d + (1 + 1)) → ℂ) :=
  frameIncl r r' q + (r.coframe q).comp
    (((joinEquiv d (1 + 1) : (Fin d → ℂ) × (Fin (1 + 1) → ℂ) →L[ℝ] Fin (d + (1 + 1)) → ℂ).comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin (1 + 1) → ℂ))).comp
        ((motionLift F F' (r.map q)).comp ((1 - q.1) • r'.frame q)))

/-- The lift has bounded derivatives. -/
theorem hasBoundedDeriv_planeLift (hF : IsExactMotion (d := d) ι F F' L₁) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = (r.map q).2)
    (hx : x' = x.2) (hy : y' = y.2) (hx' : ∀ᶠ ζ in 𝓝 x', bend ζ = bend x')
    (hy' : ∀ᶠ ζ in 𝓝 y', bend ζ = bend y') :
    HasBoundedDeriv (planeLift F F' r r') HeegaardFloer.strip := by
  refine (hasBoundedDeriv_frameProj hr hr' hm hx hy).2.add ?_ uniqueDiffOn_strip
  have hend : ∀ (z : PlanePair) (σ : ℤˣ), r'.HasEnd z σ → (∀ᶠ ζ in 𝓝 z, bend ζ = bend z) →
      EndLimit (fun q => (r.coframe q).comp (((joinEquiv d (1 + 1) :
        (Fin d → ℂ) × (Fin (1 + 1) → ℂ) →L[ℝ] Fin (d + (1 + 1)) → ℂ).comp
          (ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin (1 + 1) → ℂ))).comp
            ((motionLift F F' (r.map q)).comp ((1 - q.1) • r'.frame q)))) (fun _ => 0) σ := by
    intro z σ he hz
    obtain ⟨R, hR⟩ := exists_mem_of_hasEnd hr' he (eventually_eventually_nhds.2 hz)
    refine (EndLimit.const 0 σ).congr (T₀ := R) fun q hq ht => ?_
    have h1 : bend =ᶠ[𝓝 (r.map q).2] fun _ => bend z := hm q hq ▸ hR q hq ht
    have h2 : (derivAt (E := Fin (1 + 1) → ℂ) bend (r.map q).2 : (Fin (1 + 1) → ℂ) →L[ℝ] ℝ) = 0 :=
      ((hasMFDerivAt_const (bend z) (r.map q).2).congr_of_eventuallyEq h1).mfderiv
    have h3 : ∀ v, motionLift (d := d) F F' (r.map q) v = 0 := fun v =>
      (congrArg (fun L : (Fin (1 + 1) → ℂ) →L[ℝ] ℝ => motionDerivative F (bend (r.map q).2)
        (F' (bend (r.map q).2) (r.map q).1) (L v, 0)) h2).trans (map_zero _)
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (fun w => r.coframe q (joinEquiv d (1 + 1) (w, 0))) (h3 _)).trans ?_
    exact (congrArg (r.coframe q) (map_zero (joinEquiv d (1 + 1)))).trans (map_zero _)
  refine hasBoundedDeriv_of_endLimits (contDiffOn_clm_apply.2 fun t => ?_)
    (hend y' 1 hr'.2.2.2.2.2.2 hy') (hend x' (-1) hr'.2.2.2.2.2.1 hx')
  refine (contDiffOn_coframe hr (contMDiffOn_motionLift hF hr hr' hm
    (t := fun q => (1 - q.1) • t) (by fun_prop))).congr fun q hq => ?_
  exact congrArg (fun w => r.coframe q (joinEquiv d (1 + 1) (motionLift F F' (r.map q) w, 0)))
    (by simp)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The values of the lift. -/
theorem planeLift_apply (q : ℝ × ℝ) (v : Fin (1 + 1) → ℂ) :
    planeLift F F' r r' q v = r.coframe q (joinEquiv d (1 + 1)
      (motionLift F F' (r.map q) ((1 - q.1) • r'.frame q v), r'.frame q v)) := by
  refine (map_add (r.coframe q) _ _).symm.trans (congrArg _ ((map_add (joinEquiv d (1 + 1))
    (0, r'.frame q v) (_, 0)).symm.trans (congrArg _ (Prod.ext (zero_add _) (add_zero _)))))

/-- The lift is a right inverse of the projection. -/
theorem snd_frame_planeLift (hr : r.IsOver φ) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (v : Fin (1 + 1) → ℂ) :
    ((joinEquiv d (1 + 1)).symm (r.frame q (planeLift F F' r r' q v))).2 = r'.frame q v := by
  rw [planeLift_apply]
  refine (congrArg (fun w => ((joinEquiv d (1 + 1)).symm w).2)
    (DFunLike.congr_fun (hr.2.1 q hq).1 _)).trans ?_
  exact congrArg Prod.snd ((joinEquiv d (1 + 1)).symm_apply_apply _)

/-- The lifts of sections along a strip in the planes are sections. -/
theorem planeLift_mem_stripSections {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) x y}
    {φ' : WhitneyClass (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle) x' y'}
    (hF : IsExactMotion (d := d) ι F F' L₁) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = (r.map q).2)
    (hE : HasBoundedDeriv (planeLift F F' r r') HeegaardFloer.strip) {η : ℝ × ℝ → Fin (1 + 1) → ℂ}
    (hη : η ∈ stripSections (1 + 1)) :
    (fun q => planeLift F F' r r' q (η q)) ∈ stripSections (d + (1 + 1)) := by
  refine ⟨field_apply_mem_stripTargets hE hη.1, fun t => ⟨?_, ?_⟩⟩
  · have hq : ((0 : ℝ), t) ∈ HeegaardFloer.strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
    have h1 := mem_image_of_mem (r'.frame (0, t)) (hη.2 t).1
    rw [(hr'.2.2.2.2.1 t).2, hm _ hq] at h1
    have h2 := join_motionLift_mem_tangentVectors hF
      (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).2) h1
    have h3 := coframe_mem_realVectors (hr.2.1 _ hq).2 (hr.2.2.2.2.1 t).2 h2
    show planeLift F F' r r' (0, t) (η (0, t)) ∈ _
    rw [planeLift_apply, sub_zero, one_smul]
    exact h3
  · have hq : ((1 : ℝ), t) ∈ HeegaardFloer.strip := ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
    have h1 := mem_image_of_mem (r'.frame (1, t)) (hη.2 t).2
    rw [(hr'.2.2.2.2.1 t).1, hm _ hq] at h1
    have h2 := join_zero_mem_tangentVectors (d := d)
      (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).1) h1
    have h3 := coframe_mem_realVectors (hr.2.1 _ hq).2 (hr.2.2.2.2.1 t).1 h2
    show planeLift F F' r r' (1, t) (η (1, t)) ∈ _
    rw [planeLift_apply, sub_self, zero_smul, map_zero]
    exact h3

variable {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
  {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}

/-- The part of a disc in the planes has a frame with an operator that is onto. -/
theorem IsSuspension.exists_planeRep (hA : IsSuspension J O A)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u) :
    ∃ (φ' : WhitneyClass (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle) x.2 y.2)
      (r' : StripRep (1 + 1) PlanePair), r'.IsOver φ' ∧
      (∀ q ∈ HeegaardFloer.strip, r'.map q = (diskExtension u (HeegaardFloer.stripPoint q)).2) ∧
      r'.IsLinearization (complexStructurePath PlanePair) ∧
      SurjOn (r'.operator (complexStructurePath PlanePair)) (stripSections (1 + 1))
        (stripTargets (1 + 1)) := by
  obtain ⟨x, ζ⟩ := x
  obtain ⟨y, ζ'⟩ := y
  obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
  obtain ⟨k₀, hk₀⟩ := exists_isCutOutWithIndex_plane h₀
  obtain ⟨k₁, hk₁⟩ := exists_isCutOutWithIndex_plane h₁
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) puncturedPlane) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hw : IsWhitneyDisk (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle) (ζ.1, ζ.2) (ζ'.1, ζ'.2)
      (v₀.prodMk v₁) := isWhitneyDisk_prodMk_iff.2 ⟨h₀.isWhitneyDisk, h₁.isWhitneyDisk⟩
  obtain ⟨r', ⟨m, n, ψ, Q, C⟩, hr', hm', hl', hm, -, hb⟩ :=
    isCutOutWithIndex_prodMk hI hI hk₀ hk₁ hw
  obtain rfl : m = 0 := hm
  rw [← complexStructurePath_prod] at hl' hb
  refine ⟨_, r', hr', fun q hq => ?_, hl', fun g hg => ?_⟩
  · rw [hm' q hq, diskExtension_prodMk w]
  · obtain ⟨ξ, ⟨hξ, hξg, -⟩, -⟩ := (isFraming_zero_iff.1 hb).2.2.2 g hg 0
    exact ⟨ξ, hξ, hξg⟩

/-- **The linearised equation of the suspension covers that of the planes**, which is onto. -/
theorem IsSuspension.exists_isFibred {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (hA : IsSuspension J O A)
    (hF : IsExactMotion (d := d) ι F F' L₁)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) x y}
    {r : StripRep (d + (1 + 1)) (M × PlanePair)} (hr : r.IsOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q))
    (hl : r.IsLinearization A) :
    ∃ (Q : ℝ × ℝ → (Fin (d + (1 + 1)) → ℂ) →L[ℝ] (Fin (1 + 1) → ℂ))
      (E : ℝ × ℝ → (Fin (1 + 1) → ℂ) →L[ℝ] (Fin (d + (1 + 1)) → ℂ)),
      IsFibred p (r.operator A) Q E ∧ ∀ q ∈ HeegaardFloer.strip, ∀ v,
        Q q v = 0 ↔ ((joinEquiv d (1 + 1)).symm (r.frame q v)).2 = 0 := by
  obtain ⟨φ', r', hr', hm', hl', hs⟩ := hA.exists_planeRep hu
  have hm'' : ∀ q ∈ HeegaardFloer.strip, r'.map q = (r.map q).2 := fun q hq => by
    rw [hm' q hq, hm q hq]
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin (1 + 1) → ℂ)
      (complexStructurePath (d := 1 + 1) PlanePair) :=
    complexStructurePath_prod (d := 1) (n := 1) (M := puncturedPlane) (B := puncturedPlane) ▸
      isAlmostComplexPath_prodPath ComplexStructurePath.isAlmostComplexPath_smul_I
        ComplexStructurePath.isAlmostComplexPath_smul_I
  have hAJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M × PlanePair) (v : Fin (d + (1 + 1)) → ℂ),
      ((joinEquiv d (1 + 1)).symm (A s p v)).2 =
        complexStructurePath (d := 1 + 1) PlanePair s p.2 ((joinEquiv d (1 + 1)).symm v).2 := by
    intro s hs p v
    obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective v
    rw [hb]
    refine (congrArg (fun w => ((joinEquiv d (1 + 1)).symm w).2)
      (shearedMap_joinEquiv _ b a t)).trans ?_
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hcorner : ∀ z ∈ restingSet L₀ ∩ movingSet F L₁, ∀ᶠ ζ in 𝓝 z.2, bend ζ = bend z.2 := by
    intro z hz
    obtain ⟨b, hb, -⟩ := restingSet_inter_movingSet (M := M) ▸ hz
    rw [hb, bend_corners]
    exact eventually_bend_eq b
  have hE := hasBoundedDeriv_planeLift hF hr hr' hm'' rfl rfl (hcorner x hu.left_mem)
    (hcorner y hu.right_mem)
  have hc : ∀ q ∈ HeegaardFloer.strip, ∀ v, r'.coframe q (r'.frame q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr'.2.1 q hq).2 v
  have hc' : ∀ q ∈ HeegaardFloer.strip, ∀ v, r'.frame q (r'.coframe q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr'.2.1 q hq).1 v
  have hQ : ∀ q ∈ HeegaardFloer.strip, ∀ v, frameProj r r' q v = 0 ↔
      ((joinEquiv d (1 + 1)).symm (r.frame q v)).2 = 0 := fun q hq v =>
    ⟨fun h => (hc' q hq _).symm.trans ((congrArg (r'.frame q) h).trans (map_zero _)),
      fun h => (congrArg (r'.coframe q) h).trans (map_zero _)⟩
  refine ⟨frameProj r r', planeLift F F' r r', isFibred_of_exists_section hp'
    (hasBoundedDeriv_frameProj hr hr' hm'' rfl rfl).1 hE (fun q hq v => ?_)
    (fun ξ hξ h q hq => ?_) fun g hg => ?_, hQ⟩
  · exact (congrArg (r'.coframe q) (snd_frame_planeLift hr hq v)).trans (hc q hq v)
  · have h1 := snd_operator hA.isAlmostComplexPath hI hAJ hr hm'' hl hl' hξ
      (sectionSubmodule (1 + 1)).zero_mem (fun q hq =>
        (map_zero _).trans ((hQ q hq _).1 (h q hq)).symm) hq
    have h2 : r'.operator (complexStructurePath PlanePair) 0 = 0 :=
      (isLinearMap_operator r' (complexStructurePath PlanePair)).map_zero
    exact (hQ q (TR.openStrip_subset_strip hq) _).2
      (h1.trans ((congrArg (r'.frame q) (congrFun h2 q)).trans (map_zero _)))
  · obtain ⟨η, hη, rfl⟩ := hs hg
    refine ⟨_, planeLift_mem_stripSections hF hr hr' hm'' hE hη, fun q hq => ?_⟩
    have h1 := snd_operator hA.isAlmostComplexPath hI hAJ hr hm'' hl hl'
      (planeLift_mem_stripSections hF hr hr' hm'' hE hη) hη
      (fun q hq => (snd_frame_planeLift hr hq _).symm) hq
    exact (congrArg (r'.coframe q) h1).trans (hc q (TR.openStrip_subset_strip hq) _)

end SeidelSmith
