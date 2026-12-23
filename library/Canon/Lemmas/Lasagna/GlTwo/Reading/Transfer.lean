/-
Readings of lasagna diagrams moved along diffeomorphisms and along maps of parameters.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Transfer of readings

A positive diffeomorphism of `ℝ⁴` that carries a diagram to another one turns readings of the
second into readings of the first with the same coned surface, co-orientation included.  Both
diffeomorphisms of diagrams and isotopies rel boundary are of this kind.  A smooth map of
parameters pulls readings back.

## Main definitions and results

* `Lasagna.GlTwo.Carries f e g g₀ D D'`: the diffeomorphisms in question.
* `Lasagna.GlTwo.Carries.of_isCarriedTo`, `Lasagna.GlTwo.exists_carries_of_isIsotopicRel`.
* `Lasagna.GlTwo.Carries.isSurfaceEquation`: equations are carried.
* `Reading.transfer`, `Reading.toConed_transfer_carrier`, `Reading.isEquation_transfer`,
  `Reading.pairDet_transfer_pos`: the transferred reading and its coned surface.
* `Reading.comap`: the reading pulled back along a map of parameters.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The determinant of a frame is the determinant in the standard basis. -/
theorem frameDet_spaceTime (u w a b : E4) :
    frameDet (spaceTime u) (spaceTime w) (spaceTime a) (spaceTime b) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![u, w, a, b] := by
  rw [frameDet_eq_det, Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases j <;> simp [Basis.toMatrix_apply, stCoord_spaceTime]

/-- A linear map multiplies the determinants of frames by its determinant. -/
theorem frameDet_spaceTime_map (A : E4 →L[ℝ] E4) (u w a b : E4) :
    frameDet (spaceTime (A u)) (spaceTime (A w)) (spaceTime (A a)) (spaceTime (A b)) =
      LinearMap.det (A : E4 →ₗ[ℝ] E4) *
        frameDet (spaceTime u) (spaceTime w) (spaceTime a) (spaceTime b) := by
  rw [frameDet_spaceTime, frameDet_spaceTime, ← Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A map of four-space that keeps the standard orientation at a point has positive Jacobian. -/
theorem det_fderiv_pos_of_euclidean_preservesAt {f : E4 → E4} {x : E4}
    (h : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) f x) :
    0 < LinearMap.det (fderiv ℝ f x : E4 →ₗ[ℝ] E4) := by
  obtain ⟨T, hT, hTo⟩ := h
  let B : E4 ≃ₗ[ℝ] E4 := T
  have hB : (B : E4 →ₗ[ℝ] E4) = (fderiv ℝ f x).toLinearMap := by
    ext v : 1
    exact (hT v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)) v :)
  rw [← hB]
  exact (_root_.Orientation.map_eq_iff_det_pos _ B (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hTo)

/-- The two vectors of a frame are based at one point. -/
theorem proj_eq_of_mem_frames (S : Surface (𝓡 4) E4)
    {p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hp : p ∈ S.frames) :
    p.2.proj = p.1.proj := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, -, -, -, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hp
  obtain ⟨s, b, -, rfl⟩ := hp
  rfl

variable {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink}

/-- A positive diffeomorphism of `ℝ⁴` that carries the diagram `D` to `D'`, framings left aside:
the `i`-th sphere to the `e i`-th by `g i` and the unit sphere to itself by `g₀`. -/
structure Carries (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (e : ι ≃ ι') (g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (D : Lasagna.Diagram L T) (D' : Lasagna.Diagram L' T') :
    Prop where
  /-- It goes onto the surface. -/
  image_carrier : f '' D.surface.carrier = D'.surface.carrier
  /-- It keeps the orientations of the surfaces. -/
  image_frames : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) ''
    D.surface.frames = D'.surface.frames
  /-- It keeps the orientation of space. -/
  det_pos : ∀ x, 0 < LinearMap.det (fderiv ℝ f x : E4 →ₗ[ℝ] E4)
  /-- It keeps the closed unit ball. -/
  image_closedBall : f '' closedBall 0 1 = closedBall 0 1
  /-- It carries open balls to open balls. -/
  image_ball : ∀ i, f '' ((D.ball i).toFun '' Metric.ball 0 1) =
    (D'.ball (e i)).toFun '' Metric.ball 0 1
  /-- It acts on the inner spheres by `g`. -/
  sphereMap : ∀ i p, f ((D.ball i).sphereMap p) = (D'.ball (e i)).sphereMap (g i p)
  /-- These maps keep the orientation. -/
  preserves : ∀ i,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i)
  /-- They carry the links to the links. -/
  mapped : ∀ i, g i '' (L i).carrier = (L' (e i)).carrier
  /-- It acts on the unit sphere by `g₀`. -/
  outer : ∀ p : S3, f p = g₀ p
  /-- This map keeps the orientation. -/
  outer_preserves : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀
  /-- It carries the outer link to the outer link. -/
  outer_mapped : g₀ '' T.carrier = T'.carrier

/-- A map of links maps their points. -/
theorem image_carrier_of_isMappedTo {g : S3 → S3} {K K' : SphereLink} (h : K.IsMappedTo g K') :
    g '' K.carrier = K'.carrier := by
  rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← h.1, image_image, image_image]
  rfl

/-- The open inner ball is the closed one without the sphere. -/
theorem image_ball_eq_diff (b : Ball (Manifold.Orientation.euclidean 4)) :
    b.toFun '' Metric.ball 0 1 = b.image \ range b.sphereMap := by
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := b.exists_open'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, ball_subset_closedBall hx, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have e := hinj (hUc (sphere_subset_closedBall q.2)) (hUc (ball_subset_closedBall hx)) hq
    rw [← e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 q.2] at hx
    exact lt_irrefl _ hx
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun h => hn ?_), rfl⟩
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

/-- **A diffeomorphism of diagrams carries them.** -/
theorem Carries.of_isCarriedTo {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}
    {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'} {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hB : f '' closedBall 0 1 = closedBall 0 1) (h₀ : ∀ p : S3, f p = g₀ p)
    (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hT : T.IsMappedTo g₀ T') : Carries f e g g₀ D D' := by
  obtain ⟨hS, hF, -, hI, hg, hgo, hL⟩ := hG
  refine ⟨hS, hF, fun x => det_fderiv_pos_of_euclidean_preservesAt (hf x), hB, fun i => ?_, hg,
    hgo, fun i => image_carrier_of_isMappedTo (hL i), h₀, hg₀, image_carrier_of_isMappedTo hT⟩
  rw [image_ball_eq_diff, image_ball_eq_diff, Set.image_sdiff (f := f) f.injective, hI i]
  congr 1
  rw [← range_comp, show (f : E4 → E4) ∘ (D.ball i).sphereMap =
    (D'.ball (e i)).sphereMap ∘ g i from funext (hg i), range_comp,
    (show Surjective (g i) from (g i).surjective).range_eq, image_univ]

/-- A moving point that never meets the boundary of an open set stays on its side. -/
theorem mem_iff_of_forall_notMem {γ : ℝ → E4} (hγ : Continuous γ) {B K : Set E4} (hB : IsOpen B)
    (hK : IsClosed K) (hBK : B ⊆ K) (h : ∀ t, γ t ∈ K → γ t ∈ B) (t : ℝ) :
    γ t ∈ B ↔ γ 0 ∈ B := by
  have hcl : IsClopen (γ ⁻¹' B) := ⟨by
    rw [show γ ⁻¹' B = γ ⁻¹' K from Subset.antisymm (preimage_mono hBK) h]
    exact hK.preimage hγ, hB.preimage hγ⟩
  rcases isClopen_iff.1 hcl with h' | h'
  · exact iff_of_false (fun ht => eq_empty_iff_forall_notMem.1 h' t ht)
      (fun ht => eq_empty_iff_forall_notMem.1 h' 0 ht)
  · exact iff_of_true (eq_univ_iff_forall.1 h' t) (eq_univ_iff_forall.1 h' 0)

/-- A stage of a motion of `ℝ⁴` that fixes the boundary of an open set keeps the set. -/
theorem image_eq_of_fixed {F : ℝ → E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    (hF : ContDiff ℝ ∞ fun x : ℝ × E4 => F x.1 x.2) (h0 : ∀ x, F 0 x = x) {B K : Set E4}
    (hB : IsOpen B) (hK : IsClosed K) (hBK : B ⊆ K) (hfix : ∀ t, ∀ y ∈ K \ B, F t y = y) (t : ℝ) :
    F t '' B = B := by
  have key : ∀ x, F t x ∈ B ↔ x ∈ B := fun x => by
    by_cases hx : x ∈ K \ B
    · rw [hfix t x hx]
    · refine (mem_iff_of_forall_notMem (γ := fun s => F s x)
        (hF.continuous.comp (continuous_id.prodMk continuous_const)) hB hK hBK
        (fun s hs => by_contra fun hn => hx ?_) t).trans (by simp only [h0])
      rw [← (F s).injective (hfix s _ ⟨hs, hn⟩)]
      exact ⟨hs, hn⟩
  ext y
  refine ⟨?_, fun hy => ⟨(F t).symm y, (key _).1 ?_, (F t).apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · rwa [(F t).apply_symm_apply]

/-- The stages of a motion of `ℝ⁴` have positive Jacobian. -/
theorem det_fderiv_pos_of_motion {F : ℝ → E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    (hF : ContDiff ℝ ∞ fun x : ℝ × E4 => F x.1 x.2) (h0 : ∀ x, F 0 x = x) (t : ℝ) (x : E4) :
    0 < LinearMap.det (fderiv ℝ (F t) x : E4 →ₗ[ℝ] E4) := by
  have hd : ∀ (u : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) y, DifferentiableAt ℝ u y := fun u y =>
    (contMDiff_iff_contDiff.1 u.contMDiff).differentiable (by simp) y
  have hne : ∀ s, (fderiv ℝ (F s) x).det ≠ 0 := fun s => by
    have hid : (fderiv ℝ (F s).symm (F s x)).comp (fderiv ℝ (F s) x) =
        ContinuousLinearMap.id ℝ E4 := by
      rw [← fderiv_comp x (hd _ _) (hd _ _),
        show ((F s).symm : E4 → E4) ∘ F s = id from funext (F s).symm_apply_apply, fderiv_id]
    intro h
    have := congrArg ContinuousLinearMap.det hid
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    simp only [ContinuousLinearMap.det] at h
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hcd : ContDiff ℝ 0 fun s => fderiv ℝ (F s) x :=
    ContDiff.fderiv (f := fun s y => F s y) (g := fun _ : ℝ => x) (n := 0) (m := 1)
      (hF.of_le (by simp)) contDiff_const (by norm_num)
  have hc : Continuous fun s => (fderiv ℝ (F s) x).det :=
    ContinuousLinearMap.continuous_det.comp hcd.continuous
  have h1 : (fderiv ℝ (F 0) x).det = 1 := by
    rw [show (F 0 : E4 → E4) = id from funext h0, fderiv_id]
    simp [ContinuousLinearMap.det]
  show 0 < (fderiv ℝ (F t) x).det
  by_contra hle
  obtain ⟨s, hs⟩ := intermediate_value_univ₂ (a := t) (b := 0) hc continuous_const
    (not_lt.1 hle) (h1 ▸ zero_le_one)
  exact hne s hs

/-- **Diagrams isotopic rel boundary are carried.** -/
theorem exists_carries_of_isIsotopicRel {D D' : Lasagna.Diagram L T} (h : D.IsIsotopicRel D') :
    ∃ f, Carries f (Equiv.refl ι) (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
      (Diffeomorph.refl (𝓡 3) S3 ∞) D D' := by
  obtain ⟨hb, F, -, hF, h0, hfix, hS, hFr, -⟩ := h
  have himg : ∀ i, (D.ball i).toFun '' Metric.ball 0 1 = (D'.ball i).toFun '' Metric.ball 0 1 :=
    fun i => image_congr fun p hp => hb i p (ball_subset_closedBall hp)
  refine ⟨F 1, hS, hFr, det_fderiv_pos_of_motion hF h0 1, ?_, fun i => ?_, fun i p => ?_,
    fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => image_id _,
    fun p => (hfix 1 p).1, Manifold.Orientation.preserves_diffeomorph_refl _, image_id _⟩
  · have hfixS : ∀ t, ∀ y ∈ closedBall (0 : E4) 1 \ Metric.ball 0 1, F t y = y := fun t y hy =>
      (hfix t ⟨y, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hy.1)
        (not_lt.1 fun h => hy.2 (mem_ball_zero_iff.2 h)))⟩).1
    have hB := image_eq_of_fixed hF h0 Metric.isOpen_ball isClosed_closedBall
      ball_subset_closedBall hfixS 1
    rw [← closure_ball (0 : E4) one_ne_zero]
    exact ((F 1).toHomeomorph.image_closure _).trans (congrArg closure hB)
  · have hcl : IsClosed (D.ball i).image := by
      obtain ⟨U, -, hUc, hb, -, -, -⟩ := (D.ball i).exists_open'
      exact ((isCompact_closedBall 0 1).image_of_continuousOn (hb.continuousOn.mono hUc)).isClosed
    rw [Equiv.refl_apply, ← himg i]
    refine image_eq_of_fixed hF h0 (D.ball i).isOpen_image_ball hcl
      (image_mono ball_subset_closedBall) (fun t y hy => ?_) 1
    rw [image_ball_eq_diff, Set.sdiff_sdiff_right_self] at hy
    obtain ⟨q, rfl⟩ := hy.2
    exact (hfix t q).2 i
  · show F 1 ((D.ball i).sphereMap p) = (D'.ball i).toFun p
    rw [(hfix 1 p).2 i]
    exact hb i p (sphere_subset_closedBall p.2)

namespace Carries

variable {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'} {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}

/-- It carries the region onto the region. -/
theorem image_region (h : Carries f e g g₀ D D') : f '' diagramRegion D = diagramRegion D' := by
  rw [diagramRegion, diagramRegion, Set.image_sdiff (f := f) f.injective, h.image_closedBall,
    image_iUnion]
  simp only [h.image_ball]
  rw [e.surjective.iUnion_comp fun i => (D'.ball i).toFun '' Metric.ball 0 1]

/-- The inverse takes the region back. -/
theorem symm_mem_region (h : Carries f e g g₀ D D') {y : E4} (hy : y ∈ diagramRegion D') :
    f.symm y ∈ diagramRegion D := by
  rw [← h.image_region] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [f.symm_apply_apply]

/-- Membership of the surface after the inverse. -/
theorem symm_mem_carrier_iff (h : Carries f e g g₀ D D') (y : E4) :
    f.symm y ∈ D.surface.carrier ↔ y ∈ D'.surface.carrier := by
  rw [← h.image_carrier]
  exact ⟨fun hy => ⟨_, hy, f.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ => hxy ▸ (f.symm_apply_apply x).symm ▸ hx⟩

/-- The differential of the inverse is the inverse of the differential. -/
theorem fderiv_symm_apply_fderiv (x v : E4) : fderiv ℝ f.symm (f x) (fderiv ℝ f x v) = v := by
  have hd : ∀ (u : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) y, DifferentiableAt ℝ u y := fun u y =>
    (contMDiff_iff_contDiff.1 u.contMDiff).differentiable (by simp) y
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x (hd _ _) (hd _ _),
    show (f.symm : E4 → E4) ∘ f = id from funext f.symm_apply_apply, fderiv_id]
  rfl

/-- **Equations are carried to equations.** -/
theorem isSurfaceEquation (h : Carries f e g g₀ D D') {U : Set E4} {q : E4 → ℝ × ℝ}
    (hq : IsSurfaceEquation D.surface (diagramRegion D) U q) :
    IsSurfaceEquation D'.surface (diagramRegion D') (f.symm ⁻¹' U) (q ∘ f.symm) := by
  have hs : ContDiff ℝ ∞ f.symm := contMDiff_iff_contDiff.1 f.symm.contMDiff
  have hd : ∀ x, f x ∈ f.symm ⁻¹' U → ∀ v,
      fderiv ℝ (q ∘ f.symm) (f x) (fderiv ℝ f x v) = fderiv ℝ q x v := fun x hx v => by
    rw [mem_preimage, f.symm_apply_apply] at hx
    rw [fderiv_comp (f x) (f := f.symm) (by
        rw [f.symm_apply_apply]
        exact (hq.contDiffOn.contDiffAt (hq.isOpen.mem_nhds hx)).differentiableAt (by simp))
      (hs.differentiable (by simp) _), ContinuousLinearMap.comp_apply, fderiv_symm_apply_fderiv,
      f.symm_apply_apply]
  have hvec : ∀ v : TangentBundle (𝓡 4) E4,
      vec (tangentMap (𝓡 4) (𝓡 4) f v) = fderiv ℝ f v.proj (vec v) := fun v => by
    show mfderiv (𝓡 4) (𝓡 4) f v.proj v.2 = _
    rw [mfderiv_eq_fderiv]
    rfl
  refine ⟨hq.isOpen.preimage hs.continuous, hq.contDiffOn.comp hs.contDiffOn fun _ hy => hy,
    fun y hy => ?_, fun y hy hyS w => ?_, fun p hp hpU => ?_, fun p hp hpU a b ha hb => ?_⟩
  · rw [← h.symm_mem_carrier_iff]
    exact hq.mem_iff _ ⟨hy.1, h.symm_mem_region hy.2⟩
  · obtain ⟨v, hv⟩ := hq.surjective _ hy ((h.symm_mem_carrier_iff y).2 hyS) w
    refine ⟨fderiv ℝ f (f.symm y) v, ?_⟩
    have e' := hd (f.symm y) (by rwa [f.apply_symm_apply]) v
    rw [f.apply_symm_apply] at e'
    rw [e', hv]
  · rw [← h.image_frames] at hp
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := hp
    have e' : w.proj = v.proj := proj_eq_of_mem_frames _ hvw
    have hvU : v.proj ∈ U := by simpa [tangentMap] using hpU
    show fderiv ℝ (q ∘ f.symm) (f v.proj) (vec (tangentMap (𝓡 4) (𝓡 4) f v)) = 0 ∧
      fderiv ℝ (q ∘ f.symm) (f v.proj) (vec (tangentMap (𝓡 4) (𝓡 4) f w)) = 0
    rw [hvec, hvec, e', hd _ hpU, hd _ hpU]
    exact hq.tangent _ hvw hvU
  · rw [← h.image_frames] at hp
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := hp
    have e' : w.proj = v.proj := proj_eq_of_mem_frames _ hvw
    have hvU : v.proj ∈ U := by simpa [tangentMap] using hpU
    obtain ⟨a₀, rfl⟩ : ∃ a₀, fderiv ℝ f v.proj a₀ = a := by
      refine ⟨fderiv ℝ f.symm (f v.proj) a, ?_⟩
      have e := fderiv_symm_apply_fderiv (f := f.symm) (f v.proj) a
      rw [f.symm_apply_apply] at e
      exact e
    obtain ⟨b₀, rfl⟩ : ∃ b₀, fderiv ℝ f v.proj b₀ = b := by
      refine ⟨fderiv ℝ f.symm (f v.proj) b, ?_⟩
      have e := fderiv_symm_apply_fderiv (f := f.symm) (f v.proj) b
      rw [f.symm_apply_apply] at e
      exact e
    have ha' : fderiv ℝ q v.proj a₀ = (1, 0) := (hd _ hpU a₀).symm.trans ha
    have hb' : fderiv ℝ q v.proj b₀ = (0, 1) := (hd _ hpU b₀).symm.trans hb
    simp only [Prod.map_fst, Prod.map_snd, hvec, e', frameDet_spaceTime_map]
    exact mul_pos (h.det_pos _) (hq.positive _ hvw hvU a₀ b₀ ha' hb')

end Carries

namespace Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'} {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}

/-- **The reading of `D` made from one of `D'`**, with the same domain and cone points. -/
def transfer (Ψ : Reading P D') (h : Carries f e g g₀ D D') : Reading P D where
  dom := Ψ.dom
  isOpen_dom' := Ψ.isOpen_dom'
  toFun q := f.symm (Ψ.toFun q)
  contDiffOn' := (contMDiff_iff_contDiff.1 f.symm.contMDiff).comp_contDiffOn Ψ.contDiffOn'
  mem_region' q hq := h.symm_mem_region (Ψ.mem_region' q hq)
  transversal' q hq hS U k hk hU y := by
    have hs : ContDiff ℝ ∞ f.symm := contMDiff_iff_contDiff.1 f.symm.contMDiff
    obtain ⟨v, hv⟩ := Ψ.transversal' q hq ((h.symm_mem_carrier_iff _).1 hS) _ _
      (h.isSurfaceEquation hk) hU y
    refine ⟨v, ?_⟩
    show fderiv ℝ k _ (fderiv ℝ (f.symm ∘ Ψ.toFun) q (0, v)) = y
    rw [fderiv_comp q (hs.differentiable (by simp) _)
      ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq)).differentiableAt (by simp))]
    rw [fderiv_comp (Ψ.toFun q) (f := f.symm)
      ((hk.contDiffOn.contDiffAt (hk.isOpen.mem_nhds hU)).differentiableAt (by simp))
      (hs.differentiable (by simp) _)] at hv
    exact hv
  centre i := Ψ.centre (e i)
  centre_contDiff' i := Ψ.centre_contDiff' (e i)
  eta := Ψ.eta
  eta_continuous' := Ψ.eta_continuous'
  eta_pos' := Ψ.eta_pos'
  separated' p i j hij := Ψ.separated' p _ _ (e.injective.ne hij)
  centre_add_neg' p i := Ψ.centre_add_neg' p (e i)
  tilt := Ψ.tilt
  tilt_contDiff' := Ψ.tilt_contDiff'
  tilt_pos' := Ψ.tilt_pos'
  ne_centre' q hq hS i := Ψ.ne_centre' q hq ((h.symm_mem_carrier_iff _).1 hS) (e i)
  isClosed' := by
    convert Ψ.isClosed' using 2
    · ext q
      exact and_congr_right' (h.symm_mem_carrier_iff _)
    · ext q
      exact e.exists_congr_left.trans (by simp)
  bounded' p₀ := by
    obtain ⟨U, hU, ⟨t₀, h1⟩, h2⟩ := Ψ.bounded' p₀
    exact ⟨U, hU,
      ⟨t₀, fun p hp t ht x hd hS => h1 p hp t ht x hd ((h.symm_mem_carrier_iff _).1 hS)⟩,
      fun R' => (h2 R').imp fun R hR p hp t ht x hd hS =>
        hR p hp t ht x hd ((h.symm_mem_carrier_iff _).1 hS)⟩
  above' p i z hd hS := Ψ.above' p (e i) z hd ((h.symm_mem_carrier_iff _).1 hS)
  input i p := (Ψ.input (e i) p).trans (g i).symm
  input_preserves' i p :=
    (Ψ.input_preserves' (e i) p).diffeomorph_trans (h.preserves i).diffeomorph_symm
  input_contMDiff' i := (g i).symm.contMDiff.comp (Ψ.input_contMDiff' (e i))
  input_symm_contMDiff' i :=
    (Ψ.input_symm_contMDiff' (e i)).comp (contMDiff_fst.prodMk ((g i).contMDiff.comp contMDiff_snd))
  mem_germ' p i z hz := by
    rw [h.symm_mem_carrier_iff, Ψ.mem_germ' p (e i) z hz, ← h.mapped i]
    refine and_congr_right fun _ => ?_
    show _ ↔ (g i).symm (Ψ.input (e i) p (skyPoint (slopeFrom (Ψ.centre (e i) p) z))) ∈ _
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ ((g i).symm_apply_apply x).symm ▸ hx,
      fun hx => ⟨_, hx, (g i).apply_symm_apply _⟩⟩
  germ' p i z hz hd hS := by
    filter_upwards [Ψ.germ' p (e i) z hz hd ((h.symm_mem_carrier_iff _).1 hS)] with q hq
    show f.symm (Ψ.toFun q) = (D.ball i).sphereMap
      ((g i).symm (Ψ.input (e i) q.1 (skyPoint (slopeFrom (Ψ.centre (e i) q.1) q.2))))
    rw [hq]
    refine f.injective ?_
    show f _ = f _
    rw [f.apply_symm_apply, h.sphereMap, (g i).apply_symm_apply]
  output p := (Ψ.output p).trans g₀.symm
  output_preserves' p :=
    (Ψ.output_preserves' p).diffeomorph_trans h.outer_preserves.diffeomorph_symm
  output_contMDiff' := g₀.symm.contMDiff.comp Ψ.output_contMDiff'
  output_symm_contMDiff' :=
    Ψ.output_symm_contMDiff'.comp (contMDiff_fst.prodMk (g₀.contMDiff.comp contMDiff_snd))
  mem_top' p z hz := by
    rw [h.symm_mem_carrier_iff, Ψ.mem_top' p z hz, ← h.outer_mapped]
    show _ ↔ g₀.symm (Ψ.output p (skyPoint z.1)) ∈ _
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (g₀.symm_apply_apply x).symm ▸ hx,
      fun hx => ⟨_, hx, g₀.apply_symm_apply _⟩⟩
  top' p z hz hd hS := by
    filter_upwards [Ψ.top' p z hz hd ((h.symm_mem_carrier_iff _).1 hS)] with q hq
    show f.symm (Ψ.toFun q) = ((g₀.symm (Ψ.output q.1 (skyPoint q.2.1)) : S3) : E4)
    rw [hq]
    refine f.injective ?_
    show f _ = f _
    rw [f.apply_symm_apply, h.outer, g₀.apply_symm_apply]
    rfl

/-- The transferred reading has the same coned surface. -/
theorem toConed_transfer_carrier (Ψ : Reading P D') (h : Carries f e g g₀ D D') :
    (Ψ.transfer h).toConed.carrier = Ψ.toConed.carrier := by
  ext q
  exact and_congr_right' (h.symm_mem_carrier_iff _)

/-- Its equations are equations of the coned surface of the first reading. -/
theorem isEquation_transfer (Ψ : Reading P D') (h : Carries f e g g₀ D D')
    {U : Set ((P × ℝ) × R3)} {k : (P × ℝ) × R3 → ℝ × ℝ}
    (hk : (Ψ.transfer h).toConed.IsEquation U k) : Ψ.toConed.IsEquation U k := by
  obtain ⟨V, q, hq, rfl, rfl⟩ := hk
  exact ⟨_, _, h.isSurfaceEquation hq, rfl, rfl⟩

/-- **The co-orientations of the two coned surfaces agree.** -/
theorem pairDet_transfer_pos (Ψ : Reading P D') (h : Carries f e g g₀ D D')
    {U U' : Set ((P × ℝ) × R3)} {k k' : (P × ℝ) × R3 → ℝ × ℝ}
    (hk : (Ψ.transfer h).toConed.IsEquation U k) (hk' : Ψ.toConed.IsEquation U' k')
    {q : (P × ℝ) × R3} (hq : q ∈ Ψ.toConed.carrier) (hU : q ∈ U) (hU' : q ∈ U')
    {a b : (P × ℝ) × R3} (ha : fderiv ℝ k q a = (1, 0)) (hb : fderiv ℝ k q b = (0, 1)) :
    0 < pairDet (fderiv ℝ k' q a) (fderiv ℝ k' q b) :=
  Ψ.toConed.compatible' _ _ _ _ (Ψ.isEquation_transfer h hk) hk' q hq hU hU' a b ha hb

variable {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {φ : P' → P}

/-- The map of space-times over a map of parameters. -/
def overMap (φ : P' → P) (q : P' × (R3 × ℝ)) : P × (R3 × ℝ) := (φ q.1, q.2)

/-- It is smooth with the map of parameters. -/
theorem contDiff_overMap (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (overMap φ) :=
  (hφ.comp contDiff_fst).prodMk contDiff_snd

/-- **The reading pulled back along a smooth map of parameters.** -/
def comap (Ψ : Reading P D) (hφ : ContDiff ℝ ∞ φ) : Reading P' D where
  dom := overMap φ ⁻¹' Ψ.dom
  isOpen_dom' := Ψ.isOpen_dom'.preimage (contDiff_overMap hφ).continuous
  toFun := Ψ.toFun ∘ overMap φ
  contDiffOn' := Ψ.contDiffOn'.comp (contDiff_overMap hφ).contDiffOn fun _ hq => hq
  mem_region' q hq := Ψ.mem_region' _ hq
  transversal' q hq hS U k hk hU y := by
    obtain ⟨v, hv⟩ := Ψ.transversal' _ hq hS U k hk hU y
    refine ⟨v, ?_⟩
    have h1 : HasFDerivAt (fun z : R3 × ℝ => (q.1, z)) (ContinuousLinearMap.inr ℝ P' (R3 × ℝ))
        q.2 := hasFDerivAt_prodMk_right q.1 q.2
    have h2 : HasFDerivAt (fun z : R3 × ℝ => (φ q.1, z)) (ContinuousLinearMap.inr ℝ P (R3 × ℝ))
        q.2 := hasFDerivAt_prodMk_right (φ q.1) q.2
    have h3 : HasFDerivAt Ψ.toFun (fderiv ℝ Ψ.toFun (overMap φ q)) (φ q.1, q.2) :=
      ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (Ψ.toFun ∘ overMap φ) (fderiv ℝ (Ψ.toFun ∘ overMap φ) q)
        (q.1, q.2) :=
      (((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq)).comp q
        (contDiff_overMap hφ).contDiffAt).differentiableAt (by simp)).hasFDerivAt
    have e' := DFunLike.congr_fun ((h4.comp q.2 h1).unique (h3.comp q.2 h2)) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at e'
    show fderiv ℝ k _ (fderiv ℝ (Ψ.toFun ∘ overMap φ) q (0, v)) = y
    rw [e']
    exact hv
  centre i p := Ψ.centre i (φ p)
  centre_contDiff' i := (Ψ.centre_contDiff' i).comp hφ
  eta p := Ψ.eta (φ p)
  eta_continuous' := Ψ.eta_continuous'.comp hφ.continuous
  eta_pos' p := Ψ.eta_pos' (φ p)
  separated' p := Ψ.separated' (φ p)
  centre_add_neg' p := Ψ.centre_add_neg' (φ p)
  tilt p := Ψ.tilt (φ p)
  tilt_contDiff' := Ψ.tilt_contDiff'.comp hφ
  tilt_pos' p := Ψ.tilt_pos' (φ p)
  ne_centre' q hq := Ψ.ne_centre' _ hq
  isClosed' := Ψ.isClosed'.preimage (contDiff_overMap hφ).continuous
  bounded' p₀ := by
    obtain ⟨U, hU, ⟨t₀, h1⟩, h2⟩ := Ψ.bounded' (φ p₀)
    exact ⟨φ ⁻¹' U, hφ.continuous.continuousAt hU, ⟨t₀, fun p hp => h1 (φ p) hp⟩,
      fun R' => (h2 R').imp fun R hR p hp => hR (φ p) hp⟩
  above' p := Ψ.above' (φ p)
  input i p := Ψ.input i (φ p)
  input_preserves' i p := Ψ.input_preserves' i (φ p)
  input_contMDiff' i := (Ψ.input_contMDiff' i).comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  input_symm_contMDiff' i := (Ψ.input_symm_contMDiff' i).comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  mem_germ' p := Ψ.mem_germ' (φ p)
  germ' p i z hz hd hS := ((contDiff_overMap hφ).continuous.tendsto (p, z)).eventually
    (Ψ.germ' (φ p) i z hz hd hS)
  output p := Ψ.output (φ p)
  output_preserves' p := Ψ.output_preserves' (φ p)
  output_contMDiff' := Ψ.output_contMDiff'.comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  output_symm_contMDiff' := Ψ.output_symm_contMDiff'.comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  mem_top' p := Ψ.mem_top' (φ p)
  top' p z hz hd hS := ((contDiff_overMap hφ).continuous.tendsto (p, z)).eventually
    (Ψ.top' (φ p) z hz hd hS)

end Reading

end Lasagna.GlTwo

end
