/-
Pushing a piece of the boundary of a surface into its interior.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.RibbonGraph.Surface.LevelMap
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Embedding
import Canon.Lemmas.RibbonGraph.Surface.Pullback

/-!
# Pushing the boundary of a surface into its interior

Near a point of its boundary a surface is the image of the half-plane `0 ≤ x` under an embedding
of the plane. A displacement of the plane in the direction of `x`, cut off far away, pushes the
edge of the half-plane into its interior near the origin, and the embedding carries it to an
isotopy of the surface.

## Main statements

* `FurtherNotions.BorderedSurface.exists_planePush`: the displacement of the plane.
* `FurtherNotions.BorderedSurface.isEmbeddingIsotopy_carry`: an isotopy of the plane with compact
  support, carried to a surface by an embedding.
* `FurtherNotions.BorderedSurface.IsHalfPlane.exists_push`: the isotopy of the surface.
-/

open Set Function TopologicalSpace Manifold RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.BorderedSurface

/-! ### The plane -/

/-- An isotopy of the plane with compact support that moves points to the right or not at all, and
moves the origin. -/
theorem exists_planePush : ∃ φ : ℝ → ℝ × ℝ → ℝ × ℝ,
    CompactFamily.IsIsotopy (Metric.closedBall 0 2) φ ∧
      (∀ t p, φ t p = p ∨ p.1 < (φ t p).1) ∧ 0 < (φ 1 0).1 := by
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (β p, 0) with hg
  have hgs : ContDiff ℝ ∞ g := β.contDiff.prodMk contDiff_const
  have hg0 : ∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 2 → g p = 0 := fun p hp => by
    have h : β p = 0 := β.zero_of_le_dist (not_le.1 hp).le
    simp [hg, h]
  obtain ⟨K, hK⟩ := hgs.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 2) hg0) (by simp)
  set ε : ℝ := 1 / ((K : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * K < 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  set Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => p + (t * ε) • g p with hΦ
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c : NNReal, c < 1 ∧ LipschitzWith c fun p => (t * ε) • g p := by
    intro t ht
    have h0 : 0 ≤ t * ε := mul_nonneg ht.1 hε0.le
    refine ⟨⟨t * ε, h0⟩ * K, ?_, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    · refine NNReal.coe_lt_coe.1 ?_
      show t * ε * K < 1
      calc t * ε * K = t * (ε * K) := mul_assoc _ _ _
        _ ≤ 1 * (ε * K) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hε0.le K.2)
        _ < 1 := by rwa [one_mul]
    · rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg h0]
      show t * ε * dist (g p) (g q) ≤ t * ε * K * dist p q
      rw [mul_assoc (t * ε)]
      exact mul_le_mul_of_nonneg_left (hK.dist_le_mul p q) h0
  obtain ⟨hI, -⟩ := CompactFamily.exists_isIsotopy (Φ := Φ)
    (C := Metric.closedBall (0 : ℝ × ℝ) 2)
    (contDiff_snd.add ((contDiff_fst.mul contDiff_const).smul (hgs.comp contDiff_snd)))
    (fun p => by simp [hΦ]) (isCompact_closedBall _ _) (fun t p hp => by simp [hΦ, hg0 p hp])
    fun t ht => by
      obtain ⟨c, hc, hc'⟩ := hL t ht
      have hd : Differentiable ℝ fun p => (t * ε) • g p :=
        fun p => (hgs.differentiable (by simp) p).const_smul (t * ε)
      exact ⟨(LipschitzPerturbation.homeomorph _ hc' hc).bijective,
        LipschitzPerturbation.det_fderiv_homeomorph_pos hc' hc hd⟩
  refine ⟨_, hI, fun t p => ?_, ?_⟩
  · have h0 : 0 ≤ Real.smoothTransition t * ε * β p :=
      mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg t) hε0.le) β.nonneg
    rcases h0.eq_or_lt with h | h
    · exact Or.inl (Prod.ext (by simp [hΦ, hg, ← h]) (by simp [hΦ, hg]))
    · exact Or.inr (by simpa [hΦ, hg] using h)
  · have h1 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simpa [hΦ, hg, h1, Real.smoothTransition.one_of_one_le le_rfl] using hε0

/-- An isotopy with compact support, run backwards from its end. -/
theorem isIsotopy_reverse {K : Set (ℝ × ℝ)} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hφ : CompactFamily.IsIsotopy K φ) :
    CompactFamily.IsIsotopy K fun t p => φ (1 - t) (invFun (φ 1) p) := by
  have hi := hφ.inverse
  refine ⟨hφ.contDiff.comp ((contDiff_const.sub contDiff_fst).prodMk
    ((hi.contDiff_apply 1).comp contDiff_snd)), fun p => ?_, hφ.isCompact, fun t p hp => ?_,
    fun t => (hφ.bijective _).comp (hi.bijective 1), fun t p => ?_⟩
  · rw [sub_zero]
    exact rightInverse_invFun (hφ.bijective 1).2 p
  · rw [hi.eq_self 1 p hp, hφ.eq_self _ p hp]
  · rw [show (fun p => φ (1 - t) (invFun (φ 1) p)) = φ (1 - t) ∘ invFun (φ 1) from rfl,
      fderiv_comp p ((hφ.contDiff_apply _).differentiable (by simp) _)
      ((hi.contDiff_apply 1).differentiable (by simp) _), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hφ.det_pos _ _) (hi.det_pos 1 p)

/-! ### The surface -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M]

/-- A self-map of the plane, carried to the surface by an embedding. -/
abbrev carry (χ : PlaneEmbedding M) (h : ℝ × ℝ → ℝ × ℝ) : M → M :=
  implant χ.toFun (invFun χ.toFun) h

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M] in
/-- On the image of the embedding, the carried map is the given map of the plane. -/
theorem carry_apply (χ : PlaneEmbedding M) (h : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    carry χ h (χ.toFun q) = χ.toFun (h q) :=
  implant_apply (leftInverse_invFun χ.injective) h q

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M] in
/-- Away from the image of the embedding, the carried map is the identity. -/
theorem carry_of_notMem (χ : PlaneEmbedding M) (h : ℝ × ℝ → ℝ × ℝ) {p : M}
    (hp : p ∉ range χ.toFun) : carry χ h p = p :=
  implant_of_notMem h hp

/-- An isotopy of the plane with compact support, carried to the surface by an embedding. -/
theorem isEmbeddingIsotopy_carry (χ : PlaneEmbedding M) {K : Set (ℝ × ℝ)}
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : CompactFamily.IsIsotopy K φ) :
    IsEmbeddingIsotopy (fun t => carry χ (φ t)) (⊤ : Opens M) (⊤ : Opens M) := by
  have hinv := leftInverse_invFun χ.injective
  have hsm := contMDiff_implant (I := 𝓘(ℝ, ℝ × ℝ)) (V := ℝ) χ.contMDiff χ.isOpen_range hinv
    (fun x hx => (contMDiffOn_invFun χ.contMDiff χ.injective χ.det_pos).contMDiffAt
      (χ.isOpen_range.mem_nhds hx)) hφ.isCompact hφ.contDiff hφ.eq_self
  have hat : ∀ t, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (carry χ (φ t)) := fun t =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hsm, fun _ _ _ _ => trivial, fun t _ p _ q _ h => ?_, fun t _ p _ => ?_⟩
  · have h1 := implant_implant hinv (h := φ t) (h' := invFun (φ t))
      (leftInverse_invFun (hφ.bijective t).1)
    rw [← h1 p, ← h1 q]
    exact congrArg _ h
  · by_cases hp : p ∈ range χ.toFun
    · obtain ⟨q, rfl⟩ := hp
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ t) q :=
        ((hφ.contDiff_apply t).differentiable (by simp) q).mdifferentiableAt
      have h1 := det_mfderiv_comp (g := carry χ (φ t)) (f := χ.toFun) (p := q)
        ((hat t).mdifferentiableAt (by simp)) (χ.contMDiff.mdifferentiableAt (by simp))
      have h2 := det_mfderiv_comp (g := χ.toFun) (f := φ t) (p := q)
        (χ.contMDiff.mdifferentiableAt (by simp)) hd
      rw [show carry χ (φ t) ∘ χ.toFun = χ.toFun ∘ φ t from
        funext fun x => carry_apply χ (φ t) x, h2] at h1
      refine pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos (χ.det_pos (φ t q)) ?_) h1)
        (χ.det_pos q).le
      rw [mfderiv_eq_fderiv]
      exact hφ.det_pos t q
    · have hK : IsClosed (χ.toFun '' K) :=
        (hφ.isCompact.image χ.contMDiff.continuous).isClosed
      have he : carry χ (φ t) =ᶠ[𝓝 p] id := by
        filter_upwards [hK.isOpen_compl.mem_nhds fun h => hp (image_subset_range _ _ h)] with x hx
        exact implant_of_notMem_image hinv (hφ.eq_self t) hx
      rw [he.mfderiv_eq, mfderiv_id]
      exact one_pos.trans_eq (LinearMap.det_id (M := ℝ × ℝ) (A := ℝ)).symm

/-! ### Isotopies of a surface with boundary -/

/-- The maps `f t` form an isotopy of the surface `M` from the identity which moves the points of
the set `S` inside one disc only: over the disc, `S` times the heights in `[0, 1]` lies in a
3-ball. -/
structure IsBallIsotopy (S : Set M) (f : ℝ → M → M) : Prop where
  isotopy : IsEmbeddingIsotopy f (⊤ : Opens M) (⊤ : Opens M)
  zero : ∀ p, f 0 p = p
  ball : ∃ (B : Set (M × ℝ)) (D : Set M),
    Nonempty (B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      B ⊆ closure S ×ˢ Icc (0 : ℝ) 1 ∧ IsOpen D ∧
      D ×ˢ Ioo (0 : ℝ) 1 ∩ closure S ×ˢ (univ : Set ℝ) ⊆ B ∧ ∀ t, ∀ p ∉ D, f t p = p

/-- The embedding carries the half-plane `0 ≤ x`, and no other point, into the set `S`. -/
def IsHalfPlane (S : Set M) (χ : PlaneEmbedding M) : Prop :=
  ∀ q, χ.toFun q ∈ S ↔ 0 ≤ q.1

variable {S : Set M} {χ : PlaneEmbedding M}

omit [T2Space M] in
/-- The image of an open set of the plane is open. -/
theorem isOpen_image (χ : PlaneEmbedding M) {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    IsOpen (χ.toFun '' O) :=
  (isLocalDiffeomorph_of_det_pos χ.contMDiff χ.det_pos).isOpenMap _ hO

omit [T2Space M] in
/-- The points of the open half-plane are the inner points of the surface. -/
theorem IsHalfPlane.mem_interior_iff (h : IsHalfPlane S χ) {q : ℝ × ℝ} :
    χ.toFun q ∈ interior S ↔ 0 < q.1 := by
  constructor
  · intro hq
    have hO : IsOpen (χ.toFun ⁻¹' interior S) := isOpen_interior.preimage χ.contMDiff.continuous
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO q hq
    have h1 : (q.1 - ε / 2, q.2) ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hε), hε]
    have h2 := (h _).1 (interior_subset (hb h1))
    simp only at h2
    linarith
  · intro hq
    refine interior_maximal ?_ (isOpen_image χ (isOpen_lt continuous_const continuous_fst))
      (mem_image_of_mem _ hq)
    rintro _ ⟨x, hx, rfl⟩
    exact (h x).2 (le_of_lt hx)

omit [T2Space M] in
/-- The points of the half-plane are the limits of points of the surface. -/
theorem IsHalfPlane.mem_closure (h : IsHalfPlane S χ) {q : ℝ × ℝ}
    (hq : χ.toFun q ∈ closure S) : 0 ≤ q.1 := by
  by_contra hn
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := mem_closure_iff.1 hq _
    (isOpen_image χ (isOpen_lt continuous_fst continuous_const))
    (mem_image_of_mem _ (not_le.1 hn))
  exact absurd ((h y).1 hx) (not_le.2 hy)

/-- An isotopy of the plane near the origin, carried to a half-plane of the surface. -/
theorem IsHalfPlane.isBallIsotopy (h : IsHalfPlane S χ) {φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hφ : CompactFamily.IsIsotopy (Metric.closedBall 0 2) φ) :
    IsBallIsotopy S fun t => carry χ (φ t) := by
  refine ⟨isEmbeddingIsotopy_carry χ hφ, fun p => ?_, ?_⟩
  · by_cases hp : p ∈ range χ.toFun
    · obtain ⟨q, rfl⟩ := hp
      rw [carry_apply, hφ.zero]
    · exact carry_of_notMem χ _ hp
  set Q : Set ((ℝ × ℝ) × ℝ) :=
    (Metric.closedBall (0 : ℝ × ℝ) 3 ∩ {q | 0 ≤ q.1}) ×ˢ Icc (0 : ℝ) 1 with hQ
  have hQc : IsCompact Q := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst)).prod isCompact_Icc
  set E : (ℝ × ℝ) × ℝ → M × ℝ := fun z => (χ.toFun z.1, z.2) with hE
  have hEc : Continuous E :=
    (χ.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd
  have hEi : Injective E := fun z z' hz =>
    Prod.ext (χ.injective (congrArg Prod.fst hz :)) (congrArg Prod.snd hz :)
  set ψ : ((ℝ × ℝ) × ℝ) ≃ₜ ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).toHomeomorph with hψ
  obtain ⟨b⟩ : IsThreeBall (ψ '' Q) := by
    refine isThreeBall_of_convex (Convex.linear_image (f :=
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).toLinearEquiv.toLinearMap) ?_)
      (hQc.image ψ.continuous) ?_
    · exact ((convex_closedBall _ _).inter
        (convex_halfSpace_ge (f := Prod.fst) (IsLinearMap.mk (by simp) (by simp)) 0)).prod
        (convex_Icc _ _)
    · rw [← ψ.image_interior]
      refine ⟨_, mem_image_of_mem _ (interior_maximal (t :=
        (Metric.ball (0 : ℝ × ℝ) 3 ∩ {q | 0 < q.1}) ×ˢ Ioo (0 : ℝ) 1) ?_ ?_
        (show ((1, 0), 1 / 2) ∈ _ from ⟨⟨?_, ?_⟩, ?_⟩))⟩
      · exact prod_mono (inter_subset_inter Metric.ball_subset_closedBall fun q hq =>
          le_of_lt (show 0 < q.1 from hq)) Ioo_subset_Icc_self
      · exact (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)).prod
          isOpen_Ioo
      · rw [mem_ball_zero_iff, Prod.norm_def]
        norm_num
      · show (0 : ℝ) < 1
        exact one_pos
      · norm_num
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
  have e' : Q ≃ₜ E '' Q := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn _ _ hEi.injOn) (hEc.continuousOn.domRestrict.subtype_mk _)
  refine ⟨E '' Q, χ.toFun '' Metric.ball 0 3, ⟨e'.symm.trans ((ψ.image Q).trans b)⟩, ?_,
    isOpen_image χ Metric.isOpen_ball, ?_, fun t p hp => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨subset_closure ((h _).2 hz.1.2), hz.2⟩
  · rintro ⟨_, s⟩ ⟨⟨⟨q, hq, rfl⟩, hs⟩, hcl, -⟩
    exact ⟨(q, s), ⟨⟨Metric.ball_subset_closedBall hq, h.mem_closure hcl⟩,
      Ioo_subset_Icc_self hs⟩, rfl⟩
  · refine implant_of_notMem_image (leftInverse_invFun χ.injective) (hφ.eq_self t) fun hp' => hp ?_
    exact image_mono (Metric.closedBall_subset_ball (by norm_num)) hp'

/-- **Pushing the boundary inside.** Around an edge point of a half-plane of the surface there is an
isotopy that moves the points of the surface into its interior or not at all, and moves the edge
point. It can be run backwards from its end. -/
theorem IsHalfPlane.exists_push (h : IsHalfPlane S χ) : ∃ f g : ℝ → M → M,
    IsBallIsotopy S f ∧ IsBallIsotopy S g ∧ (∀ t p, g t (f 1 p) = f (1 - t) p) ∧
      (∀ t, ∀ p ∈ S, f t p = p ∨ f t p ∈ interior S) ∧ f 1 (χ.toFun 0) ∈ interior S := by
  obtain ⟨φ, hφ, hr, h0⟩ := exists_planePush
  refine ⟨_, _, h.isBallIsotopy hφ, h.isBallIsotopy (isIsotopy_reverse hφ), fun t p => ?_,
    fun t p hp => ?_, ?_⟩
  · by_cases hp : p ∈ range χ.toFun
    · obtain ⟨q, rfl⟩ := hp
      rw [carry_apply, carry_apply, carry_apply, leftInverse_invFun (hφ.bijective 1).1]
    · simp only [carry_of_notMem χ _ hp]
  · by_cases hp' : p ∈ range χ.toFun
    · obtain ⟨q, rfl⟩ := hp'
      rw [carry_apply, h.mem_interior_iff]
      exact (hr t q).imp (congrArg _) fun hq => ((h q).1 hp).trans_lt hq
    · exact Or.inl (carry_of_notMem χ _ hp')
  · rw [carry_apply, h.mem_interior_iff]
    exact h0

end FurtherNotions.BorderedSurface

end
