/-
The sutures of a filling and the map on the edge of the piece.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FillingParts

/-!
# The sutures of a filling of one suture

The sutures of a filling are those of the piece that are not filled.  So a map on the filling that
turns along the sutures, or has one curve in each part of the edge, gives one on the edge of the
piece, if it is minus one on the two discs.

## Main results

* `FurtherTheorems.ZeroSurgery.isTurningOnSutures_edgeMap`
* `FurtherTheorems.ZeroSurgery.turning_edgeMap`
* `FurtherTheorems.ZeroSurgery.hasOneCurve_edgeMap`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {α : M → ℂ}

namespace IsOneCap

/-- The sutures that are not filled are those in the core. -/
theorem sutures_diff_filled (hc : IsOneCap ι P Q c f) :
    P.sutures \ P.filled = {y ∈ coreEdge P c | P.sign y = 0} := by
  rw [← hc.zero]
  ext y
  refine ⟨fun ⟨hy, hyf⟩ => ⟨(mem_coreEdge_or hy.1).resolve_right ?_, hy.2⟩,
    fun ⟨hy, hy0⟩ => ⟨⟨hy.1, hy0⟩, ?_⟩⟩
  · rintro ⟨z, t, ht, rfl⟩
    refine hyf ⟨(z, t), ⟨trivial, ?_⟩, rfl⟩
    exact (hc.sign z t (by constructor <;> linarith [ht.1, ht.2])).2.1 hy.2
  · rintro ⟨⟨z, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
    exact hy.2 ⟨(z, 0), ⟨trivial, by norm_num⟩, rfl⟩

/-- They are moved to the sutures of the filling. -/
theorem image_sutures_diff_filled (hc : IsOneCap ι P Q c f) (hQ : IsFilling ι γ P Q) :
    ι '' (P.sutures \ P.filled) = Q.sutures := by
  rw [hc.sutures_diff_filled]
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    have h := (hc.core y hy).1
    exact ⟨h, (hQ.sign y hy.1 h).2.1 hy0⟩
  · intro hx
    rcases hc.cover x hx.1 with ⟨y, hy, rfl⟩ | ⟨b, w, hw, rfl⟩
    · exact ⟨y, ⟨hy, (hQ.sign y hy.1 hx.1).2.2 hx.2⟩, rfl⟩
    · exact absurd hx.2 (hc.sign_cap_ne_zero hQ b (ball_subset_closedBall hw)).2

/-- The filled suture is a circle. -/
theorem exists_filled_homeomorph [T2Space N] (hc : IsOneCap ι P Q c f) :
    Nonempty (P.filled ≃ₜ Circle) := by
  have h0 (z : Circle) : ((z, 0) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2 :=
    ⟨trivial, by norm_num⟩
  have h : IsClosedEmbedding fun z : Circle => c (z, 0) :=
    (hc.continuousOn.comp_continuous (by fun_prop) h0).isClosedEmbedding fun z w hzw =>
      congrArg Prod.fst (hc.injOn (h0 z) (h0 w) hzw)
  refine ⟨(h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)).symm⟩
  rw [← hc.zero]
  ext y
  exact ⟨fun ⟨z, hz⟩ => ⟨(z, 0), ⟨trivial, rfl⟩, hz⟩,
    fun ⟨⟨z, t⟩, ⟨_, (ht : t = 0)⟩, hz⟩ => ⟨z, ht ▸ hz⟩⟩

end IsOneCap

/-- The component of a suture that is not filled is moved to one of the filling. -/
theorem exists_suture_homeomorph [T2Space N] [T2Space M] (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) {x : N} (hx : x ∈ P.sutures \ P.filled) :
    ι x ∈ Q.sutures ∧ connectedComponentIn P.sutures x ⊆ coreEdge P c ∧
      ∃ e : connectedComponentIn P.sutures x ≃ₜ connectedComponentIn Q.sutures (ι x),
        ∀ y, (e y : M) = ι y := by
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  have hιx : ι x ∈ Q.sutures := (hc.image_sutures_diff_filled hQ).le (mem_image_of_mem ι hx)
  have hCP : coreEdge P c ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1
  have hK : connectedComponentIn P.sutures x ⊆ P.sutures \ P.filled := fun y hy =>
    ⟨connectedComponentIn_subset _ _ hy, fun hyf => hx.2 (P.filled_components y hyf
      (connectedComponentIn_eq hy ▸ mem_connectedComponentIn hx.1))⟩
  have hKC : connectedComponentIn P.sutures x ⊆ coreEdge P c := fun y hy =>
    (hc.sutures_diff_filled.le (hK hy)).1
  have : Nonempty N := ⟨x⟩
  set κ := invFunOn ι (coreEdge P c)
  have hκ : ContinuousOn κ (ι '' coreEdge P c) :=
    continuousOn_invFunOn hc.isCompact_coreEdge (hιc.mono hCP) (hιi.mono hCP)
  have hκι {y} (hy : y ∈ coreEdge P c) : κ (ι y) = y := (hιi.mono hCP).leftInvOn_invFunOn hy
  have hS : Q.sutures ⊆ ι '' coreEdge P c := by
    rw [← hc.image_sutures_diff_filled hQ, hc.sutures_diff_filled]
    exact image_mono (sep_subset _ _)
  have hκS (z) (hz : z ∈ Q.sutures) : κ z ∈ P.sutures ∧ ι (κ z) = z := by
    obtain ⟨y, hy, rfl⟩ := (hc.image_sutures_diff_filled hQ).ge hz
    rw [hκι (hc.sutures_diff_filled.le hy).1]
    exact ⟨hy.1, rfl⟩
  have hto : MapsTo ι (connectedComponentIn P.sutures x) (connectedComponentIn Q.sutures (ι x)) :=
    mapsTo_iff_image_subset.2 <| (isPreconnected_connectedComponentIn.image _
      (hιc.mono (hKC.trans hCP))).subset_connectedComponentIn
        (mem_image_of_mem ι (mem_connectedComponentIn hx.1)) <|
      (image_mono hK).trans (hc.image_sutures_diff_filled hQ).le
  have hinv : MapsTo κ (connectedComponentIn Q.sutures (ι x)) (connectedComponentIn P.sutures x) :=
    mapsTo_iff_image_subset.2 <| (isPreconnected_connectedComponentIn.image _
      (hκ.mono ((connectedComponentIn_subset _ _).trans hS))).subset_connectedComponentIn
        ⟨ι x, mem_connectedComponentIn hιx, hκι (hc.sutures_diff_filled.le hx).1⟩ <|
      image_subset_iff.2 fun z hz => (hκS z (connectedComponentIn_subset _ _ hz)).1
  exact ⟨hιx, hKC, ⟨⟨fun y => ⟨ι y, hto y.2⟩, fun z => ⟨κ z, hinv z.2⟩,
    fun y => Subtype.ext (hκι (hKC y.2)), fun z => Subtype.ext
      (hκS z (connectedComponentIn_subset _ _ z.2)).2⟩,
    ((hιc.mono (hKC.trans hCP)).mapsToRestrict hto).congr fun _ => rfl,
    ((hκ.mono ((connectedComponentIn_subset _ _).trans hS)).mapsToRestrict hinv).congr
      fun _ => rfl⟩, fun _ => rfl⟩

/-- A map that turns along the sutures of the filling gives one on the piece. -/
theorem isTurningOnSutures_edgeMap [T2Space N] [T2Space M] (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) (h : Q.IsTurningOnSutures α) :
    P.IsTurningOnSutures (edgeMap ι c α) := by
  intro x hx
  obtain ⟨hιx, hK, e, he⟩ := exists_suture_homeomorph hQ hc hx
  have hα (y : connectedComponentIn P.sutures x) : edgeMap ι c α y = α (e y) := by
    rw [edgeMap_of_mem (hK y.2), he]
  refine (h (ι x) ⟨hιx, hQ.filled ▸ notMem_empty _⟩).imp (fun h' y hy => ?_) ?_
  · rw [hα ⟨y, hy⟩]
    exact h' _ (e _).2
  · rintro ⟨k, θ, h1, h2, h3⟩
    have hk (t : Circle) : edgeMap ι c α ((e.trans k).symm t) = α (k.symm t) := by
      rw [hα, Homeomorph.symm_trans_apply, e.apply_symm_apply]
    exact ⟨e.trans k, θ, h1, fun t => (h2 t).trans (hk _).symm,
      fun s t hst hs => h3 s t hst ((hk _).symm.trans hs)⟩

/-- A map that turns in one direction along the sutures of the filling gives one on the piece. -/
theorem turning_edgeMap [T2Space N] [T2Space M] (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f)
    (h : ∀ x ∈ Q.sutures, ((∀ y ∈ connectedComponentIn Q.sutures x, α y ≠ 1) →
      ∀ y ∈ connectedComponentIn Q.sutures x, α y = -1) ∧
      ∃ (k : connectedComponentIn Q.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = α (k.symm (Circle.exp t))) :
    ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, edgeMap ι c α y ≠ 1) →
      ∀ y ∈ connectedComponentIn P.sutures x, edgeMap ι c α y = -1) ∧
      ∃ (k : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = edgeMap ι c α (k.symm (Circle.exp t)) := by
  intro x hx
  by_cases hxf : x ∈ P.filled
  · have hK : connectedComponentIn P.sutures x = P.filled := by
      refine (P.filled_components x hxf).antisymm
        (IsPreconnected.subset_connectedComponentIn ?_ hxf P.filled_subset)
      rw [← hc.zero]
      exact (isPreconnected_univ.prod isPreconnected_singleton).image _
        (hc.continuousOn.mono (prod_mono_right (by norm_num)))
    have h1 : ∀ y ∈ connectedComponentIn P.sutures x, edgeMap ι c α y = -1 := by
      rw [hK, ← hc.zero]
      rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact edgeMap_annulus (by norm_num)
    obtain ⟨k⟩ := hc.exists_filled_homeomorph
    refine ⟨fun _ => h1, (Homeomorph.setCongr hK).trans k, fun _ => π, continuous_const,
      monotone_const, fun t => ?_⟩
    rw [h1 _ (Subtype.coe_prop _), Circle.coe_exp, Complex.exp_pi_mul_I]
  · obtain ⟨hιx, hK, e, he⟩ := exists_suture_homeomorph hQ hc ⟨hx, hxf⟩
    have hα (y : connectedComponentIn P.sutures x) : edgeMap ι c α y = α (e y) := by
      rw [edgeMap_of_mem (hK y.2), he]
    obtain ⟨h1, k, θ, h2, h3, h4⟩ := h (ι x) hιx
    refine ⟨fun h' y hy => ?_, e.trans k, θ, h2, h3, fun t => ?_⟩
    · rw [hα ⟨y, hy⟩]
      refine h1 (fun z hz => ?_) _ (e _).2
      have h5 := h' _ (e.symm ⟨z, hz⟩).2
      rwa [hα, e.apply_symm_apply] at h5
    · rw [hα, Homeomorph.symm_trans_apply, e.apply_symm_apply, h4]

/-- A map on the filling with one curve in each part of the edge, minus one on the two discs, gives
one on the piece. -/
theorem hasOneCurve_edgeMap [T2Space N] [T2Space M] (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) (hcap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, α (f b w) = -1)
    (h : HasOneCurve Q 0 α) : HasOneCurve P 0 (edgeMap ι c α) := by
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  have hCP : coreEdge P c ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1
  have : Nonempty N := ⟨c (1, 0)⟩
  set κ := invFunOn ι (coreEdge P c)
  have hκ : ContinuousOn κ (ι '' coreEdge P c) :=
    continuousOn_invFunOn hc.isCompact_coreEdge (hιc.mono hCP) (hιi.mono hCP)
  have hκι {y} (hy : y ∈ coreEdge P c) : κ (ι y) = y := (hιi.mono hCP).leftInvOn_invFunOn hy
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨fun b => ?_, fun b => ?_⟩
  · have h1 : {x ∈ outerPart P 0 b | edgeMap ι c α x = 1} =
        κ '' {x ∈ outerPart Q 0 b | α x = 1} := by
      ext y
      constructor
      · rintro ⟨hy, hy1⟩
        have hyc : y ∈ coreEdge P c := (mem_coreEdge_or hy.1).resolve_right
          fun ⟨z, t, ht, hzt⟩ =>
            hne ((edgeMap_annulus ht).symm.trans ((congrArg (edgeMap ι c α) hzt).trans hy1))
        exact ⟨ι y, ⟨(mem_outerPart_iff hQ hy.1 (hc.core y hyc).1 b).2 hy,
          (edgeMap_of_mem hyc).symm.trans hy1⟩, hκι hyc⟩
      · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
        rcases hc.cover x hx.1 with ⟨y, hy, rfl⟩ | ⟨b', w, hw, rfl⟩
        · rw [hκι hy]
          exact ⟨(mem_outerPart_iff hQ hy.1 hx.1 b).1 hx, (edgeMap_of_mem hy).trans hx1⟩
        · exact absurd ((hcap b' w (ball_subset_closedBall hw)).symm.trans hx1) hne
    rw [h1]
    refine (h.isPreconnected b).image κ (hκ.mono fun x hx => ?_)
    rcases hc.cover x hx.1.1 with h2 | ⟨b', w, hw, rfl⟩
    · exact h2
    · exact absurd ((hcap b' w (ball_subset_closedBall hw)).symm.trans hx.2) hne
  · rintro ⟨θ, hθ, hθe⟩
    refine h.not_lift b ?_
    set s := Piece.sideSign b
    have hend (z) : α (ι (c (z, s))) = -1 := by
      obtain ⟨w, hw, hwz⟩ := (hc.rim_cap b).ge ⟨_, ⟨(z, s), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
      rw [← hwz, hcap b w (sphere_subset_closedBall hw)]
    have hcs (z) : c (z, s) ∈ coreEdge P c ∩ P.part b := by
      obtain ⟨h1, -⟩ := hc.halfAnnulus_mem b (z, 1)
      exact ⟨hc.mem_coreEdge z b, by simpa [halfAnnulus] using h1⟩
    have hP : outerPart P 0 b = P.part b := Set.ext fun x => Piece.mem_part_iff.symm
    have hQb : outerPart Q 0 b = Q.part b := Set.ext fun x => Piece.mem_part_iff.symm
    rw [hP] at hθ hθe
    have hpc : IsClosed (P.part b) := by
      cases b
      exacts [P.isCompact_rMinus.isClosed, P.isCompact_rPlus.isClosed]
    -- on the rim of the disc the angle is constant
    have hconst (z) : θ (c (z, s)) = θ (c (1, s)) := by
      have h1 : ContinuousOn (fun z : Circle => (θ (c (z, s)) - π) / (2 * π)) univ :=
        ((hθ.comp (hc.continuousOn.comp (by fun_prop) fun z _ => ⟨trivial, by
          cases b <;> norm_num [s, Piece.sideSign]⟩) fun z _ => (hcs z).2).sub
            continuousOn_const).div_const _
      have h2 := eq_of_isPreconnected_of_int isPreconnected_univ h1 (fun z _ => ?_)
        (mem_univ z) (mem_univ 1)
      · have := Real.two_pi_pos
        field_simp at h2
        linarith
      · have h3 : Circle.exp (θ (c (z, s))) = Circle.exp π := Circle.ext <| by
          rw [hθe _ (hcs z).2, edgeMap_of_mem (hcs z).1, hend, Circle.coe_exp,
            Complex.exp_pi_mul_I]
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
        refine ⟨m, ?_⟩
        rw [hm]
        field_simp
        ring
    classical
    set A := ι '' (coreEdge P c ∩ P.part b)
    have hA : IsClosed A := ((hc.isCompact_coreEdge.inter_right hpc).image_of_continuousOn
      (hιc.mono (inter_subset_left.trans hCP))).isClosed
    have hB : IsClosed (f b '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hc.continuousOn_cap b)).isClosed
    have hθA : ∀ x ∈ A, (if x ∈ A then θ (κ x) else θ (c (1, s))) = θ (κ x) := fun x hx => if_pos hx
    have hθB : ∀ x ∈ f b '' closedBall 0 1,
        (if x ∈ A then θ (κ x) else θ (c (1, s))) = θ (c (1, s)) := by
      rintro _ ⟨w, hw, rfl⟩
      split_ifs with h1
      · obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩, h2⟩ :=
          (hc.rim_cap b).le ⟨w, mem_sphere_zero_iff_norm.2 ((hc.cap_mem_iff b hw).1 h1), rfl⟩
        rw [← h2, hκι (hcs z).1, hconst]
      · rfl
    rw [hQb, hc.part_filling_eq hQ]
    refine ⟨fun x => if x ∈ A then θ (κ x) else θ (c (1, s)), ContinuousOn.union_of_isClosed
      (ContinuousOn.congr ?_ hθA) (continuousOn_const.congr hθB) hA hB, ?_⟩
    · refine hθ.comp (hκ.mono (image_mono inter_subset_left)) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [hκι hy.1]
      exact hy.2
    · rintro x (hx | hx)
      · simp only [hθA x hx]
        obtain ⟨y, hy, rfl⟩ := hx
        rw [hκι hy.1, hθe y hy.2, edgeMap_of_mem hy.1]
      · simp only [hθB x hx]
        obtain ⟨w, hw, rfl⟩ := hx
        rw [hθe _ (hcs 1).2, edgeMap_of_mem (hcs 1).1, hend, hcap b w hw]

end FurtherTheorems.ZeroSurgery
