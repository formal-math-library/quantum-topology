/-
The collar of a planar handlebody over its banded points, seen in the surface.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollarStrip
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CommonEnd
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# The collar over the banded points in the surface

A planar handlebody is the product of a surface and an interval.  Its collar runs at level zero over
the banded points, so there it is a system of rectangles of the surface, and these run alike.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_isGraphRegion`: the surface.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_collars`: the rectangles.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

section Shadow

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {κ : X → F × ℝ} {A : ℝ × ℝ → X}

omit [IsManifold (𝓡 2) ∞ F] in
/-- **The shadow of a flat rectangle** of a thickened surface is a rectangle of the surface. -/
theorem immersed_shadow (hκ : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ)
    (hd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A bandRect)
    (hAd : ∀ q ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) A bandRect q))
    (h0 : ∀ q ∈ bandRect, (κ (A q)).2 = 0) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => (κ (A q)).1) bandRect ∧ ∀ q ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (κ (A q)).1) bandRect q) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (κ ∘ A) bandRect :=
    hκ.comp_contMDiffOn hA
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => (κ (A q)).1) bandRect :=
    contMDiff_fst.comp_contMDiffOn h1
  refine ⟨h2, fun q hq => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect q :=
    (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt
  have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (κ ∘ A) bandRect q =
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ (A q)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) A bandRect q) :=
    mfderiv_comp_mfderivWithin q (hκ.mdifferentiableAt (by simp))
      ((hA q hq).mdifferentiableWithinAt (by simp)) hu
  have h4 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (κ ∘ A) bandRect q =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => (κ (A q)).1) bandRect q).prod
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (κ (A q)).2) bandRect q) :=
    mfderivWithin_prodMk ((h2 q hq).mdifferentiableWithinAt (by simp))
      (((contMDiff_snd.comp_contMDiffOn h1) q hq).mdifferentiableWithinAt (by simp)) hu
  have h5 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (κ (A q)).2) bandRect q = 0 :=
    (mfderivWithin_congr h0 (h0 q hq)).trans mfderivWithin_const
  have h6 : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (κ ∘ A) bandRect q) := by
    rw [h3]
    exact (hd _).comp (hAd q hq)
  rw [h4, h5] at h6
  exact fun v w hvw => h6 (Prod.ext hvw rfl)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- The boundary points at level zero of a rounded product are over the frontier of the surface. -/
theorem eq_zero_of_mem_boundary {ρ : F → ℝ} (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {y : X}
    (hy : y ∈ (𝓡∂ (2 + 1)).boundary X) (h0 : (κ y).2 = 0) : ρ (κ y).1 = 0 := by
  have h1 := mt (hint y).2 ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hy)
  have h2 : (κ y).2 ^ 2 ≤ ρ (κ y).1 := hr.subset (mem_range_self y)
  rw [h0, zero_pow two_ne_zero] at h1 h2
  exact le_antisymm (not_lt.1 h1) h2

end Shadow

/-- A sign maps the interval to itself. -/
theorem sign_mul_mem {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ε * t ∈ Icc (-1 : ℝ) 1 := by
  rcases hε with rfl | rfl
  exacts [by simpa using ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]

variable [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {S E : ExtendedSurface}
  {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

omit [T2Space F] in
/-- The embedding of a planar handlebody is a local diffeomorphism to first order. -/
theorem IsFlatPresentation.bijective_mfderiv (hκ : IsFlatPresentation G o point P H κ)
    (y : H.toBordismB.carrier) :
    Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := by
  obtain ⟨A, hA, -⟩ := hκ.preserves y
  rw [show (⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)) = A from
    funext fun v => (hA v).symm]
  exact A.bijective

/-- **The surface of a planar handlebody** is a region of its graph. -/
theorem IsFlatPresentation.exists_isGraphRegion (hκ : IsFlatPresentation G o point P H κ) :
    ∃ ρ : F → ℝ, IsGraphRegion G ρ ∧ range κ = {q | q.2 ^ 2 ≤ ρ q.1} ∧
      ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1 := by
  obtain ⟨ρ, hρ, hr, -, h0⟩ := hκ.range_eq
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  refine ⟨ρ, ⟨hρ, fun x hx => h0 x hx.le, fun x hx => ?_, fun h hh t ht => ?_⟩, hr, hint⟩
  · obtain ⟨y, hy, hyb⟩ := hκ.inside x hx
    by_cases hyi : (𝓡∂ (2 + 1)).IsInteriorPoint y
    · exact Or.inl (by simpa [hy] using (hint y).1 hyi)
    · obtain ⟨i, t, ht, rfl⟩ := hyb
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hyi)
      obtain ⟨h, hh, -, ε, hε, heq⟩ := hκ.ends i
      exact Or.inr ⟨h, hh, ε * t, sign_mul_mem hε ht, congrArg Prod.fst ((heq t ht).symm.trans hy)⟩
  · obtain ⟨i, -, ε, hε, hi⟩ := hκ.exists_interval_eq hh
    have h2 := hi _ (sign_mul_mem hε ht)
    rw [← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul] at h2
    have h3 := eq_zero_of_mem_boundary hr hint
      ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff
        (Manifold.halfLineMk 0, P.interval i (ε * t))).2
          (Manifold.halfLineCoord_mk_of_nonneg le_rfl)) (congrArg Prod.snd h2)
    rwa [h2] at h3

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A rectangle which runs into a region, with its parameters changed by an involution. -/
theorem RunsInto.comp_involutive {ρ : F → ℝ} {R : ℝ × ℝ → F} (hR : RunsInto ρ R)
    {r : ℝ × ℝ → ℝ × ℝ} (hr : ContDiff ℝ ∞ r) (hrr : Involutive r)
    (hm : MapsTo r bandRect bandRect)
    (hm' : MapsTo r (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, ρ (R (r (0, t))) = 0) : RunsInto ρ (R ∘ r) where
  contMDiffOn := hR.contMDiffOn.comp hr.contMDiff.contMDiffOn hm
  immersed q hq := by
    refine KRel.injective_mfderivWithin_comp hR.contMDiffOn uniqueDiffOn_bandRect hm hq
      (hr.differentiable (by simp) q) ?_ (hR.immersed _ (hm hq))
    have h1 := (hr.differentiable (by simp) (r q)).hasFDerivAt.comp q
      (hr.differentiable (by simp) q).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq (Eventually.of_forall hrr))
    exact LeftInverse.injective (g := fderiv ℝ r (r q)) fun v => DFunLike.congr_fun h2 v
  injOn := hR.injOn.comp hrr.injective.injOn hm
  eq_zero := h0
  pos q hq := hR.pos _ (hm' hq)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A rectangle which runs into a region, with the direction of its end reversed. -/
theorem RunsInto.flip {ρ : F → ℝ} {R : ℝ × ℝ → F} (hR : RunsInto ρ R) :
    RunsInto ρ fun p => R (p.1, -p.2) :=
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun _ ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  hR.comp_involutive (r := fun p => (p.1, -p.2)) (by fun_prop) (fun p => by simp)
    (fun q hq => ⟨hq.1, hneg _ hq.2⟩) (fun q hq => ⟨hq.1, neg_lt_neg hq.2.2, neg_lt.1 hq.2.1⟩)
    fun t ht => hR.eq_zero _ (hneg t ht)

omit [T2Space F] in
/-- A flat rectangle of a planar handlebody which starts on the boundary and goes on inside. -/
theorem IsFlatPresentation.runsInto_shadow (hκ : IsFlatPresentation G o point P H κ) {ρ : F → ℝ}
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1)
    {A : ℝ × ℝ → H.toBordismB.carrier}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A bandRect)
    (hAd : ∀ q ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) A bandRect q))
    (hAi : InjOn A bandRect) (h0 : ∀ q ∈ bandRect, (κ (A q)).2 = 0)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, A (0, t) ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)
    (hi : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      A q ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier) :
    RunsInto ρ fun q => (κ (A q)).1 := by
  obtain ⟨h1, h2⟩ := immersed_shadow hκ.contMDiff (fun y => (hκ.bijective_mfderiv y).1) hA hAd h0
  refine ⟨h1, h2, fun q hq q' hq' he => hAi hq hq' (hκ.injective (Prod.ext he ?_)),
    fun t ht => eq_zero_of_mem_boundary hr hint (hb t ht) (h0 _ ⟨by simp, ht⟩), fun q hq => ?_⟩
  · rw [h0 q hq, h0 q' hq']
  · have h3 := (hint _).1 ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 (hi q hq))
    rwa [h0 q (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq), zero_pow two_ne_zero] at h3

omit [T2Space F] in
/-- **Two banded points are joined by a flat band** which runs through the one against its direction
and through the other along it. -/
theorem IsFlatPresentation.exists_flatBand (hκ : IsFlatPresentation G o point P H κ) {ρ : F → ℝ}
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {i j : Fin P.count}
    (hij : i ≠ j) : ∃ R : ℝ × ℝ → F, RunsInto ρ R ∧ RunsInto ρ (fun q => R (1 - q.1, -q.2)) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        R (0, t) = (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i (-t)))).1 ∧
        R (1, t) = (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval j t))).1 := by
  obtain ⟨L, hL, -, n, m, b, a, ⟨-, -, ha, had, hai, -, haN, hends, hall⟩, rfl⟩ :=
    hκ.directed i j hij
  obtain ⟨l, -⟩ := hall 0
  obtain ⟨u, v, huv⟩ := hends l
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hne : u ≠ v := by
    rintro rfl
    have h1 := huv 0 h0I
    rw [neg_zero] at h1
    have h2 := (hai l l (0, 0) (by norm_num) (1, 0) (by norm_num) (h1.1.trans h1.2.symm)).2
    simp at h2
  have hflat : ∀ q ∈ bandRect, (κ (a l q)).2 = 0 := fun q hq =>
    (hL ⟨_, Or.inr ⟨l, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩, rfl⟩).2
  have hbd : ∀ q ∈ bandRect, a l q ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      q.1 = 0 ∨ q.1 = 1 := fun q hq => by
    rw [← regionBoundary_univ_eq_boundary]
    exact (haN l q hq).2
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ bandRect :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hR := hκ.runsInto_shadow hr hint (ha l) (had l)
    (fun q hq q' hq' he => (hai l l q hq q' hq' he).2) hflat
    (fun t ht => (hbd _ ⟨by simp, ht⟩).2 (Or.inl rfl)) fun q hq => by
      rw [hbd q (hsub hq), not_or]
      exact ⟨hq.1.1.ne', hq.1.2.ne⟩
  let r : ℝ × ℝ → ℝ × ℝ := fun q => (1 - q.1, -q.2)
  have hrr : Involutive r := fun q => by simp [r]
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have hR' := hR.comp_involutive (r := r) (by fun_prop) hrr
    (fun q hq => ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hneg _ hq.2⟩)
    (fun q hq => ⟨⟨sub_pos.2 hq.1.2, sub_lt_self _ hq.1.1⟩, neg_lt_neg hq.2.2, neg_lt.1 hq.2.1⟩)
    fun t ht => eq_zero_of_mem_boundary hr hint
      ((hbd _ ⟨by simp [r], hneg _ ht⟩).2 (Or.inr (sub_zero _)))
      (hflat _ ⟨by simp [r], hneg _ ht⟩)
  have h2 : ∀ u v : Fin 2, u ≠ v → u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 := by decide
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h2 u v hne
  · exact ⟨_, hR, hR', fun t ht => ⟨congrArg (fun y => (κ y).1) (huv t ht).1,
      congrArg (fun y => (κ y).1) (huv t ht).2⟩⟩
  · refine ⟨_, hR', ?_, fun t ht => ⟨?_, ?_⟩⟩
    · convert hR using 1
      funext q
      exact congrArg (fun q => (κ (a l q)).1) (hrr q)
    · show (κ (a l (1 - 0, -t))).1 = _
      rw [sub_zero, (huv _ (hneg t ht)).2]
      rfl
    · show (κ (a l (1 - 1, -t))).1 = _
      rw [sub_self, (huv _ (hneg t ht)).1, neg_neg]
      rfl

/-- **The collars over the banded points run alike.** -/
theorem IsFlatPresentation.exists_orientation (hκ : IsFlatPresentation G o point P H κ) {ρ : F → ℝ}
    (hρ : IsGraphRegion G ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1)
    {K : Fin P.count → ℝ × ℝ → F} (hK : ∀ i, RunsInto ρ (K i))
    (hK0 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      K i (0, t) = (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t))).1) :
    ∃ o' : Manifold.Orientation (𝓡 2) F, ∀ i, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      stdPlane.PreservesAt o' (fun p => K i (p.1, -p.2)) q := by
  rcases isEmpty_or_nonempty (Fin P.count) with hP | ⟨⟨i₀⟩⟩
  · exact ⟨o, isEmptyElim⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have hK' := fun i => (hK i).flip
  have hz : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 2) F,
      stdPlane.PreservesAt o' (fun p => K i₀ (p.1, -p.2)) (1 / 2, 0) :=
    (Manifold.Orientation.preservesAt_or_neg stdPlane o ((hK' i₀).bijective_mfderiv hz)).elim
      (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  refine ⟨o', fun i q hq => ?_⟩
  rcases eq_or_ne i₀ i with rfl | hi
  · exact (hK' i₀).preservesAt hz ho' hq
  obtain ⟨R, hR, hR', hR0⟩ := hκ.exists_flatBand hr hint hi
  have h1 : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, stdPlane.PreservesAt o' R q := fun q hq =>
    (hK' i₀).preservesAt_of_common_end hR hρ.contMDiff hρ.regular
      (fun t ht => (hR0 t ht).1.trans (hK0 i₀ _ (hneg t ht)).symm)
      (fun q hq => (hK' i₀).preservesAt hz ho' hq) hq
  refine hR'.preservesAt_of_common_end (hK' i) hρ.contMDiff hρ.regular (fun t ht => ?_)
    (fun q hq => ?_) hq
  · simp only [sub_zero]
    exact (hK0 i _ (hneg t ht)).trans (hR0 _ (hneg t ht)).2.symm
  · have hq' : (1 - q.1, -q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨⟨sub_pos.2 hq.1.2, sub_lt_self _ hq.1.1⟩, neg_lt_neg hq.2.2, neg_lt.1 hq.2.1⟩
    have h2 : ((1 + -1 * q.1, 0 + -1 * q.2) : ℝ × ℝ) = (1 - q.1, -q.2) := by
      simp [sub_eq_add_neg]
    refine (preservesAt_affine o' (Φ := R) (a₀ := 1) (a₁ := -1) (b₀ := 0) (b₁ := -1) (q := q)
      (by rw [h2]; exact h1 _ hq')
      (by rw [h2]; exact (hR.contMDiffAt hq').mdifferentiableAt (by simp))
      (by norm_num)).congr_of_eventuallyEq (Eventually.of_forall fun p => congrArg R ?_)
    simp [sub_eq_add_neg]

/-- The centres of the strands of a cable are symmetric. -/
theorem exists_sign_mul_cableCentre {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {n m : ℕ} (h : n = m)
    (k : Fin n) : ∃ l : Fin m, ε * cableCentre n k = cableCentre m l := by
  subst h
  rcases hε with rfl | rfl
  · exact ⟨k, one_mul _⟩
  · refine ⟨k.rev, ?_⟩
    have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
    have h1 : ((k.rev : ℕ) : ℝ) = n - (k + 1) := by
      rw [Fin.val_rev, Nat.cast_sub k.2]
      push_cast
      ring
    rw [cableCentre, cableCentre, h1]
    field_simp
    ring

/-- **The states of the graph of a planar handlebody have flat bands** which follow the collar over
the cables. -/
theorem IsFlatPresentation.exists_isTangleState (hκ : IsFlatPresentation G o point P H κ)
    {ρ : F → ℝ} (hρ : IsGraphRegion G ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {colour : Fin nE → ℕ}
    (hpoint : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) :
    ∃ (C : Set F) (l : ℝ), 0 < l ∧ (∀ j, ∀ q ∈ bandRect,
        (κ (productEnd H.toBordismB.outCollar (P.cable j) l q)).2 = 0) ∧
      G.IsTangleState colour D C ∧ HasCollaredBands {x | 0 ≤ ρ x} C
        fun j q => (κ (productEnd H.toBordismB.outCollar (P.cable j) l q)).1 := by
  obtain ⟨δ, hδ, hlevel⟩ := hκ.level
  have hc := H.toBordismB.isCollarMap_outCollar
  have hl : 0 < δ / 2 := half_pos hδ
  have hflat : ∀ i, ∀ q ∈ bandRect,
      (κ (productEnd H.toBordismB.outCollar (P.interval i) (δ / 2) q)).2 = 0 := fun i q hq =>
    hlevel i _ ⟨mul_nonneg hl.le hq.1.1, (mul_le_of_le_one_right hl.le hq.1.2).trans_lt
      (half_lt_self hδ)⟩ _ hq.2
  have hcable : ∀ j, ∀ q ∈ bandRect,
      (κ (productEnd H.toBordismB.outCollar (P.cable j) (δ / 2) q)).2 = 0 := fun j q hq =>
    hflat _ (q.1, cableStrand _ _ q.2) ⟨hq.1, cableStrand_mem_Icc _ hq.2⟩
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ bandRect :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- the whole intervals
  have hK : ∀ i, RunsInto ρ fun q =>
      (κ (productEnd H.toBordismB.outCollar (P.interval i) (δ / 2) q)).1 := fun i =>
    hκ.runsInto_shadow hr hint (hc.contMDiffOn_productEnd (P.contMDiffOn_interval i) hl.le)
      (fun q hq => hc.injective_mfderivWithin_productEnd (P.contMDiffOn_interval i)
        (P.mfderivWithin_interval_ne_zero i) hl hq)
      (hc.injOn_productEnd (fun t ht t' ht' h => (P.interval_injective i i t ht t' ht' h).2) hl)
      (hflat i) (fun t ht => (hc.productEnd_mem_boundary_iff _ hl ⟨by simp, ht⟩).2 rfl)
      fun q hq => by
        rw [hc.productEnd_mem_boundary_iff _ hl (hsub hq)]
        exact hq.1.1.ne'
  obtain ⟨o', ho'⟩ := hκ.exists_orientation hρ hr hint hK fun i t _ => by
    rw [productEnd_zero]
  -- the strands
  have himm := fun j => immersed_shadow hκ.contMDiff (fun y => (hκ.bijective_mfderiv y).1)
    (hc.contMDiffOn_productEnd (P.contMDiffOn_cable j) hl.le)
    (fun q hq => hc.injective_mfderivWithin_productEnd (P.contMDiffOn_cable j)
      (P.mfderivWithin_cable_ne_zero j) hl hq) (hcable j)
  have hcentre : ∀ i (k : Fin (P.colour i)), ∃ j, ∀ t,
      P.cable j t = P.interval i (cableStrand _ k t) := fun i k =>
    ⟨finSigmaFinEquiv ⟨i, k⟩, fun t => congrArg (fun x : Σ i, Fin (P.colour i) =>
      P.interval x.1 (cableStrand _ x.2 t)) (finSigmaFinEquiv.symm_apply_apply _)⟩
  refine Exists.imp (fun C hC => ⟨δ / 2, hl, hcable, hC⟩) (hρ.exists_isTangleState o' heven hadm D
    (fun j => (himm j).1) (fun j => (himm j).2) (fun j j' q hq q' hq' he => ?_) (fun j q hq => ?_)
    (fun j q hq h0 => ?_) (fun j => ?_) fun h hh k => ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (hκ.injective
      (Prod.ext he ((hcable j q hq).trans (hcable j' q' hq').symm))))
    obtain ⟨rfl, h3⟩ := BandedPoints.cable_eq_cable hq.2 hq'.2 h2
    have h4 := congrArg Manifold.halfLineCoord h1
    rw [halfLineCoord_productHeight hl.le hq.1.1, halfLineCoord_productHeight hl.le hq'.1.1] at h4
    exact ⟨rfl, Prod.ext (mul_left_cancel₀ hl.ne' h4) h3⟩
  · obtain ⟨x, hx⟩ : ∃ x, x = finSigmaFinEquiv.symm j := ⟨_, rfl⟩
    have hm := centre_add_mem x.2 (x := -(q.2 / (2 * P.colour x.1))) (by
      rw [abs_neg, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * P.colour x.1)]
      exact div_le_div_of_nonneg_right (abs_le.2 (Ioo_subset_Icc_self hq.2)) (by positivity))
    have hn : (0 : ℝ) < P.colour x.1 := by exact_mod_cast x.2.pos
    have hm' : (0 + 1 * q.1, -cableCentre _ x.2 + 1 / (2 * P.colour x.1) * q.2) ∈
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
      refine ⟨by simpa using hq.1, ?_⟩
      have h1 : -cableCentre _ x.2 + 1 / (2 * P.colour x.1) * q.2 =
          -(cableCentre _ x.2 + -(q.2 / (2 * P.colour x.1))) := by ring
      show -cableCentre _ x.2 + 1 / (2 * P.colour x.1) * q.2 ∈ Ioo (-1 : ℝ) 1
      rw [h1]
      exact ⟨neg_lt_neg hm.2, neg_lt.1 hm.1⟩
    refine (preservesAt_affine o' (ho' x.1 _ hm')
      (((hK x.1).flip.contMDiffAt hm').mdifferentiableAt (by simp))
        (by positivity)).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    have h1 : -(-cableCentre _ x.2 + 1 / (2 * P.colour x.1) * p.2) =
        cableStrand _ x.2 (-p.2) := by rw [cableStrand]; ring
    simp only [productEnd, h1, zero_add, one_mul]
    subst hx
    rfl
  · have h1 := (hint _).1 ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
      (mt (hc.productEnd_mem_boundary_iff (P.cable j) hl hq).1 h0.ne'))
    rwa [hcable j q hq, zero_pow two_ne_zero] at h1
  · obtain ⟨x, hx⟩ : ∃ x, x = finSigmaFinEquiv.symm j := ⟨_, rfl⟩
    obtain ⟨h, hh, hcol, ε, hε, heq⟩ := hκ.ends x.1
    obtain ⟨k, hk⟩ := exists_sign_mul_cableCentre hε (hcol.symm.trans (hpoint h hh).symm) x.2
    refine ⟨h, hh, k, ε / (2 * colour h.1), ?_, fun t ht => ?_⟩
    · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * colour h.1)]
      rcases hε with rfl | rfl <;> simp
    · rw [productEnd_zero]
      have h1 := heq _ (cableStrand_mem_Icc x.2 ht)
      subst hx
      refine (congrArg Prod.fst h1).trans
        (congrArg (fun y => G.strip h.1 (if h.2 then 1 else 0, y)) ?_)
      rw [← hk, cableStrand, (hpoint h hh).trans hcol]
      ring
  · obtain ⟨i, hi, ε, hε, heq⟩ := hκ.exists_interval_eq hh
    obtain ⟨k', hk'⟩ := exists_sign_mul_cableCentre hε ((hpoint h hh).trans hi) k
    obtain ⟨j, hj⟩ := hcentre i k'
    refine ⟨j, ?_⟩
    have h1 := heq _ (cableStrand_mem_Icc k' (t := 0) (by norm_num))
    rw [productEnd_zero, hj, h1]
    refine congrArg (fun y => G.strip h.1 (if h.2 then 1 else 0, y)) ?_
    rw [cableStrand, zero_div, add_zero, ← hk', ← mul_assoc]
    rcases hε with rfl | rfl <;> simp

end FurtherTheorems.GraphLikeBasis
