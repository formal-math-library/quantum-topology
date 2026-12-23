/-
A piece map made the closing of the half space on a ball across the boundary of the model.
-/
import Canon.Lemmas.HandleCalculus.Corner.BentBlock
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.SurfaceRate

/-!
# The closing across the boundary

A piece map is only determined on the model.  Near a chart of the surface it may be changed off the
model so that, on a ball of the chart, it is the closing of the half space on both sides of the
boundary and is still a local diffeomorphism at the points of the model off the surface.

## Main results

* `HandleCalculus.IsPieceMap.exists_closingExtension`: the changed map.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

/-- Up to the radius the closing of the half space is the corner map, so it sees the surface. -/
theorem forall_closeBlock_mem_iff (a : ℝ) (y : E4) :
    (∀ c : Fin 3, closeBlock a y ∈ sectorBlock (c + 1)) ↔ (splitPlane y).2 = 0 := by
  refine ((Equiv.addRight (1 : Fin 3)).surjective.forall
    (p := fun c => closeBlock a y ∈ sectorBlock c)).symm.trans ?_
  rw [forall_mem_sectorBlock_iff, closeBlock, ContinuousLinearEquiv.apply_symm_apply,
    ← norm_eq_zero, AngleFamily.norm_bendPlane, norm_eq_zero]

/-- A blend of the identity with a local diffeomorphism resting on the half space is one at the
points of the half space. -/
theorem isLocalDiffeomorphAt_blend {b : E4 → ℝ} (hb : ContDiff ℝ ∞ b) {F : E4 → E4} {y : E4}
    (hF : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ F y) (h3 : 0 ≤ y 3)
    (hrest : F =ᶠ[𝓝[{x : E4 | 0 ≤ x 3}] y] id) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (fun z => b z • z + (1 - b z) • F z) y := by
  obtain ⟨P, hyP, hP⟩ := hF
  set Q : E4 → E4 := fun z => b z • z + (1 - b z) • F z
  have hQs : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 4) (𝓡 4) ∞ Q z := by
    filter_upwards [P.open_source.mem_nhds hyP] with z hz
    exact ((hb.smul contDiff_id).contDiffAt.add ((contDiff_const.sub hb).contDiffAt.smul
      (contMDiffAt_iff_contDiffAt.1 ((P.contMDiffOn_toFun.congr fun w hw => hP hw).contMDiffAt
        (P.open_source.mem_nhds hz))))).contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := y)) hQs ?_
  have hd : HasFDerivAt Q (fderiv ℝ Q y) y :=
    ((contMDiffAt_iff_contDiffAt.1 hQs.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have hnear : Q =ᶠ[𝓝[{x : E4 | 0 ≤ x 3}] y] id := hrest.mono fun z hz => by
    simp only [Q, hz, id]
    module
  have hconv : Convex ℝ {x : E4 | 0 ≤ x 3} :=
    convex_halfSpace_ge (f := fun x : E4 => x 3) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hint : (interior {x : E4 | 0 ≤ x 3}).Nonempty :=
    ⟨EuclideanSpace.single 3 1, interior_maximal (t := {x : E4 | 0 < x 3})
      (fun x (hx : 0 < x 3) => (show 0 ≤ x 3 from hx.le))
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 3)) (by simp)⟩
  have hid := (uniqueDiffWithinAt_convex hconv hint (subset_closure h3)).eq
    hd.hasFDerivWithinAt ((hasFDerivWithinAt_id y _).congr_of_eventuallyEq hnear
      (hnear.eq_of_nhdsWithin h3))
  rw [mfderiv_eq_fderiv, hid]
  exact bijective_id

/-- A map read back through an open embedding is a local diffeomorphism where the map is one. -/
theorem isLocalDiffeomorphAt_invFun_comp {φ g : E4 → M} (hφ : IsOpenEmbedding φ)
    (hφl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) {y : E4}
    (hg : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g y) (hy : g y ∈ range φ) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (invFun φ ∘ g) y :=
  Manifold.isLocalDiffeomorphAt_of_comp_left hφ.injective (hφl _)
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hg
      ((hg.contMDiffAt.continuousAt.eventually (hφ.isOpen_range.eventually_mem hy)).mono
        fun _ hz => (invFun_eq hz).symm))

/-- **The closing across the boundary.** -/
theorem IsPieceMap.exists_closingExtension {T : Fin 3 → Set M} {c : Fin 3} {k : ℕ}
    {f : E4 → M} (hf : IsPieceMap T c k f) {a : E4 → E4} (ha : IsOpenEmbedding a)
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hapre : a ⁻¹' Trisection.model k = {x : E4 | 0 ≤ x 3}) {φ : E4 → M} (hφ : IsOpenEmbedding φ)
    (hφl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) (hφT : ∀ d, φ ⁻¹' T d = sectorBlock (d + 1))
    (hfa : ∀ x : E4, 0 ≤ x 3 → f (a x) = φ (cornerMap 2 x)) {A R : ℝ} (hR : 0 < R)
    (hA : R + 1 ≤ Real.exp A) :
    ∃ f₁ : E4 → M, IsPieceMap T c k f₁ ∧ EqOn f₁ f (Trisection.model k) ∧
      ∀ y, ‖y‖ ≤ R → f₁ (a y) = φ (closeBlock A y) := by
  classical
  -- the closing as a homeomorphism, and `f` read through it
  set q : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => q 2
  set δ := Real.exp (A + 1)
  have hband := isBand_translation δ
  have hrest : ∀ w, δ ≤ ‖w‖ → (closeFamily A).bendPlane w = w := fun w hw =>
    bendPlane_closeFamily_eq_self A hw
  set κ := hband.bandHomeomorph hrest
  have hκ : ∀ y, κ y = closeBlock A y := fun y => by rw [closeBlock_eq_bandMap]; rfl
  set Rm : E4 → E4 := fun y => κ.symm (invFun φ (f (a y))) with hRm
  have hmem : ∀ y : E4, a y ∈ Trisection.model k ↔ 0 ≤ y 3 := fun y => Set.ext_iff.1 hapre y
  have hclose : ∀ y : E4, 0 ≤ y 3 → ‖y‖ ≤ R + 1 → f (a y) = φ (closeBlock A y) :=
    fun y h3 hy => by rw [hfa y h3, closeBlock_eq_cornerMap (hy.trans hA) h3]
  have hRmid : ∀ y : E4, 0 ≤ y 3 → ‖y‖ ≤ R + 1 → Rm y = y := fun y h3 hy => by
    rw [hRm]
    simp only [hclose y h3 hy, leftInverse_invFun hφ.injective _, ← hκ, κ.symm_apply_apply]
  let b : ContDiffBump (0 : E4) := ⟨R, R + 1 / 4, hR, by linarith⟩
  set Q : E4 → E4 := fun y => b y • y + (1 - b y) • Rm y with hQ
  have hQH : ∀ y : E4, 0 ≤ y 3 → ‖y‖ ≤ R + 1 → Q y = y := fun y h3 hy => by
    simp only [hQ, hRmid y h3 hy]
    module
  set K := a '' closedBall (0 : E4) (R + 1 / 2) with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image ha.continuous).isClosed
  set f₁ : E4 → M := fun x => if x ∈ K then φ (closeBlock A (Q (invFun a x))) else f x with hf₁
  have hon : ∀ y : E4, ‖y‖ ≤ R + 1 / 2 → f₁ (a y) = φ (closeBlock A (Q y)) := fun y hy => by
    have : a y ∈ K := mem_image_of_mem a (mem_closedBall_zero_iff.2 hy)
    simp only [hf₁, this, if_true, leftInverse_invFun ha.injective y]
  have heq : EqOn f₁ f (Trisection.model k) := fun x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hxK
      rw [mem_closedBall_zero_iff] at hy
      have h3 := (hmem y).1 hx
      rw [hon y hy, hQH y h3 (by linarith), hclose y h3 (by linarith)]
    · simp [hf₁, hxK]
  have hpre : ∀ x ∈ Trisection.model k, (f₁ x ∈ ⋂ d, T d ↔ f x ∈ ⋂ d, T d) := fun x hx => by
    rw [heq hx]
  refine ⟨f₁, ⟨hf.continuousOn.congr heq, hf.injOn.congr heq.symm, ?_, ?_, fun x hx hfx => ?_⟩,
    heq, fun y hy => ?_⟩
  · rw [image_congr heq, hf.image_eq]
  · rintro ⟨x, hx, hxs⟩
    have hxs' : f x ∉ ⋂ d, T d := fun h => hxs ((hpre x hx).2 h)
    have hfd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f x := hf.isLocalDiffeomorphOn ⟨x, hx, hxs'⟩
    by_cases hxK : x ∈ K
    swap
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hfd
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds hxK) fun z hz => (if_neg hz).symm)
    obtain ⟨y, hy, rfl⟩ := hxK
    rw [mem_closedBall_zero_iff] at hy
    have h3 := (hmem y).1 hx
    have hy1 : ‖y‖ ≤ R + 1 := by linarith
    have hcore : (splitPlane y).2 ≠ 0 := fun h0 => hxs' <| by
      rw [hclose y h3 hy1, mem_iInter]
      intro d
      rw [← mem_preimage, hφT]
      exact (forall_closeBlock_mem_iff A y).2 h0 d
    have hrange : ∀ᶠ z in 𝓝 y, f (a z) ∈ range φ :=
      (hfd.contMDiffAt.continuousAt.comp ha.continuous.continuousAt).eventually
        (hφ.isOpen_range.eventually_mem ⟨_, (hclose y h3 hy1).symm⟩)
    have hfix : ∀ᶠ z in 𝓝 y, φ (closeBlock A (Rm z)) = f (a z) := hrange.mono fun z hz => by
      rw [hRm, ← hκ, κ.apply_symm_apply, invFun_eq hz]
    rcases lt_or_eq_of_le hy with hlt | he
    swap
    · -- on the sphere nothing changes
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hfd ?_
      rw [EventuallyEq, ← ha.isOpenMap.map_nhds_eq ha.continuous.continuousAt, eventually_map]
      filter_upwards [hfix, (continuous_norm.tendsto y).eventually
        (eventually_gt_nhds (show R + 1 / 4 < ‖y‖ by linarith))] with z hz hzn
      by_cases hzK : a z ∈ K
      swap
      · exact (if_neg hzK).symm
      obtain ⟨z', hz', e⟩ := hzK
      cases ha.injective e
      rw [mem_closedBall_zero_iff] at hz'
      rw [hon z hz', hQ]
      simp only [b.zero_of_le_dist (show R + 1 / 4 ≤ dist z 0 by rw [dist_zero_right]; linarith),
        zero_smul, zero_add, sub_zero, one_smul, hz]
    -- inside it is a diffeomorphism fixing the half space
    have hQl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Q y := by
      refine isLocalDiffeomorphAt_blend b.contDiff ?_ h3 ?_
      · refine IsLocalDiffeomorphAt.comp (𝓡 4) E4 (isLocalDiffeomorphAt_invFun_comp hφ hφl
          (IsLocalDiffeomorphAt.comp (𝓡 4) M (hal y) hfd) ⟨_, (hclose y h3 hy1).symm⟩)
          (g := κ.symm) (hband.isLocalDiffeomorphAt_bandMap
            (fun w hw => IsBand.bendPlane_symm_eq_self (hrest w hw)) ?_)
        show levelCoord q (invFun φ (f (a y))) ≠ 0
        rw [hclose y h3 hy1, leftInverse_invFun hφ.injective _, closeBlock_eq_bandMap,
          hband.levelCoord_bandMap hrest, ← norm_ne_zero_iff, AngleFamily.norm_bendPlane,
          norm_ne_zero_iff]
        exact hcore
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_norm.tendsto
          y).eventually (eventually_le_nhds (show ‖y‖ < R + 1 by linarith)))] with z hz hzn
        exact hRmid z hz hzn
    have hcl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (closeBlock A) (Q y) := by
      rw [hQH y h3 hy1, closeBlock_eq_bandMap]
      exact hband.isLocalDiffeomorphAt_bandMap hrest hcore
    show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f₁ (a y)
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hal y)
      (IsLocalDiffeomorphAt.comp (𝓡 4) M hQl (IsLocalDiffeomorphAt.comp (𝓡 4) M hcl (hφl _))) ?_
    filter_upwards [(continuous_norm.tendsto y).eventually (eventually_le_nhds hlt)] with z hz
    exact hon z hz
  · obtain ⟨a', φ', h1, h2, h3, h4, h5, h6⟩ := hf.corner x hx ((hpre x hx).1 hfx)
    exact ⟨a', φ', h1, h2, h3, h4, h5, fun z hz =>
      (heq ((Set.ext_iff.1 h4 z).2 hz)).trans (h6 z hz)⟩
  · rw [hon y (by linarith), hQ]
    simp only [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), sub_self, one_smul,
      zero_smul, add_zero]

end HandleCalculus

end
