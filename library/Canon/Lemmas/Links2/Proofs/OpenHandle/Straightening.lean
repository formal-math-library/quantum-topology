import Canon.Lemmas.Links2.OpenHandle.Alexander
import Canon.Lemmas.Links2.OpenHandle.Problem
import Canon.Lemmas.Links2.OpenHandle.Squeeze
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Published2.OpenHandle

/-!
# Straightening of handles in space

The proofs write an open `k`-handle of dimension three as `ℝ³`, the core being the plane of the
first `k` coordinates; officially it is the product `ℝᵏ × ℝⁿ` with `k + n = 3`.  In these
coordinates the two cores agree.  A handle embedded in space is officially a handle problem when it
satisfies the condition of the proofs at its end over every bounded part of the factor `ℝⁿ`, up to
the size of the handle; the proofs ask this for the whole factor at once, which is no loss, since
the factor can be squeezed into a ball.  The handle can be straightened officially when it can be
straightened in the sense of the proofs.

## Main results

* `Published2.Links.OpenHandle.handleCore_eq_preimage`: the cores agree.
* `Published2.Links.OpenHandle.isProblem_iff`: the conditions at the end of a handle agree.
* `Published2.Links.OpenHandle.isStraightenable_iff`: straightening a handle is the same.
* `Published2.Links.OpenHandle.handleStraightens_iff`: so the straightening properties agree.
-/

noncomputable section

open Canon.Smoothing Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.OpenHandle

variable {k n : ℕ}

/-- Space as the product of its first `k` and its last `n` coordinates. -/
def splitSpace (h : k + n = 3) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h.symm)).toContinuousLinearEquiv.trans
    EuclideanSpace.finAddEquivProd

/-- The first factor has the first `k` coordinates. -/
@[simp] theorem splitSpace_fst (h : k + n = 3) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin k) :
    (splitSpace h x).1 i = x ⟨i, by omega⟩ := rfl

/-- The second factor has the last `n` coordinates. -/
@[simp] theorem splitSpace_snd (h : k + n = 3) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    (splitSpace h x).2 i = x ⟨k + i, by omega⟩ := rfl

/-- **The cores agree**: the core of an open `k`-handle in space, `k ≤ 3`, as the proofs have it, is
the official core in the coordinates of the handle. -/
theorem handleCore_eq_preimage (h : k + n = 3) :
    handleCore k = splitSpace h ⁻¹' OpenHandle.core k n := by
  ext x
  refine ⟨fun hx => PiLp.ext fun i => hx _ (by simp), fun hx i hi => ?_⟩
  have := congrArg (· ⟨i - k, by omega⟩) (show (splitSpace h x).2 = 0 from hx)
  simpa [Nat.add_sub_cancel' hi] using this

/-- A handle in space can be straightened exactly when, in linear coordinates of space in which the
cores agree, another embedding with the same image, which agrees with it outside a compact set, is a
local diffeomorphism along the core. -/
theorem isStraightenable_iff_exists
    (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
    (he : handleCore k = e ⁻¹' OpenHandle.core k n)
    {f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsOpenEmbedding f) :
    OpenHandle.IsStraightenable (𝓡 3) f ↔
      ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding g ∧
        range g = range (f ∘ e) ∧ (∃ K, IsCompact K ∧ EqOn g (f ∘ e) Kᶜ) ∧
          handleCore k ⊆ regularSet g := by
  have hs : ∀ g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3),
      IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (𝓡 3) ∞ g
        (OpenHandle.core k n) ↔ handleCore k ⊆ regularSet (g ∘ e) := fun g => by
    rw [he]
    exact (Subtype.forall.trans e.surjective.forall).trans <| forall₂_congr fun x _ =>
      e.toDiffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff.symm
  constructor
  · rintro ⟨K, hK, φ, -, hc⟩
    refine ⟨f ∘ φ.1 ∘ e, hf.comp (φ.1.isOpenEmbedding.comp e.toHomeomorph.isOpenEmbedding), ?_,
      ⟨e ⁻¹' K, e.toHomeomorph.isCompact_preimage.2 hK, fun x hx => congrArg f (φ.2 _ hx)⟩,
      (hs _).1 hc⟩
    rw [(φ.1.surjective.comp e.surjective).range_comp, e.surjective.range_comp]
  · rintro ⟨g, hg, hr, ⟨K, hK, hKg⟩, hc⟩
    rw [e.surjective.range_comp] at hr
    obtain ⟨R, hR0, hR⟩ := (hK.image e.continuous).isBounded.subset_closedBall_lt 0 0
    let φ := ((e.symm.toHomeomorph.trans hg.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hr)).trans hf.isEmbedding.toHomeomorph.symm
    have hφ : f ∘ φ = g ∘ e.symm := funext fun x =>
      congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply _)
    refine ⟨_, isCompact_closedBall 0 R, ⟨φ, fun x hx => hf.injective ?_⟩,
      OpenHandle.mem_isotopicToOne_of_fixes_compl_closedBall hR0.le _, (hs _).2 ?_⟩
    · have hxK : e.symm x ∉ K := fun h => hx (hR ⟨_, h, e.apply_symm_apply x⟩)
      simpa using (congrFun hφ x).trans (hKg hxK)
    · rwa [hφ, Function.comp_assoc, e.symm_comp_self]

/-- Space as the product of its first `k` and its last `n` coordinates, multiplied by `c`. -/
def scaledSpace (h : k + n = 3) {c : ℝ} (hc : 0 < c) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
  (splitSpace h).trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))

private theorem norm_scaledSpace (h : k + n = 3) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖(scaledSpace h hc x).1‖ = c * ‖(splitSpace h x).1‖ :=
  norm_smul_of_nonneg hc.le _

/-- **Handle problems.**  An open embedding of a handle in space is officially a handle problem
exactly when it satisfies the condition of the proofs at the end of the handle, for every bounded
part of the second factor in its own coordinates, the standard ones up to a factor. -/
theorem isProblem_iff (h : k + n = 3)
    {f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsOpenEmbedding f) : OpenHandle.IsProblem (𝓡 3) f ↔
      ∀ R : ℝ, ∃ (c : ℝ) (hc : 0 < c),
        handleEnd k ∩ {x | ‖(scaledSpace h hc x).2‖ ≤ R} ⊆ regularSet (f ∘ scaledSpace h hc) := by
  constructor
  · intro hp R
    obtain ⟨r, hr⟩ := hp.exists_isLocalDiffeomorphAt R
    have hc : 0 < max r 0 + 1 := by positivity
    refine ⟨_, hc, ?_⟩
    rintro x ⟨⟨i, hi, hx⟩, hxR⟩
    refine (scaledSpace h hc).toDiffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff.2
      (hr (scaledSpace h hc x) ?_ hxR)
    have h1 : 1 ≤ ‖(splitSpace h x).1‖ := hx.trans (PiLp.norm_apply_le (splitSpace h x).1 ⟨i, hi⟩)
    calc r < max r 0 + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      _ ≤ (max r 0 + 1) * ‖(splitSpace h x).1‖ := le_mul_of_one_le_right hc.le h1
      _ = ‖(scaledSpace h hc x).1‖ := (norm_scaledSpace h hc x).symm
  · refine fun H => ⟨hf, fun y => ?_⟩
    obtain ⟨c, hc, hend⟩ := H (‖y‖ + 1)
    have h1 : ∀ᶠ z in 𝓝 y, ‖z‖ < ‖y‖ + 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [(tendsto_norm_cocompact_atTop.eventually_gt_atTop (c * √k)).prod_mk h1]
      with z hz
    obtain ⟨x, rfl⟩ := (scaledSpace h hc).surjective z
    refine (scaledSpace h hc).toDiffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff.1
      (hend ⟨?_, hz.2.le⟩)
    by_contra hne
    simp only [handleEnd, mem_ofPred_eq, not_exists, not_and, not_le] at hne
    refine not_le_of_gt hz.1 ?_
    rw [norm_scaledSpace, EuclideanSpace.norm_eq]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))) hc.le
    exact pow_le_one₀ (norm_nonneg _) (hne ⟨i, by omega⟩ i.2).le

/-- **Straightening a handle.**  In all these coordinates the handle can be straightened officially
exactly when it can be straightened in the sense of the proofs. -/
theorem isStraightenable_iff (h : k + n = 3) {c : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsOpenEmbedding f) : OpenHandle.IsStraightenable (𝓡 3) f ↔
      ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding g ∧
        range g = range (f ∘ scaledSpace h hc) ∧
          (∃ K, IsCompact K ∧ EqOn g (f ∘ scaledSpace h hc) Kᶜ) ∧ handleCore k ⊆ regularSet g := by
  refine isStraightenable_iff_exists _ ?_ hf
  rw [handleCore_eq_preimage h]
  ext x
  exact (smul_eq_zero_iff_right hc.ne').symm

/-- So for every index `k ≤ 3` the open `k`-handles in space straighten in the sense of the proofs
exactly when every handle problem of index `k` in space can be straightened officially. -/
theorem handleStraightens_iff (h : k + n = 3) :
    HandleStraightens k ↔
      ∀ f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3),
        OpenHandle.IsProblem (𝓡 3) f → OpenHandle.IsStraightenable (𝓡 3) f := by
  constructor
  · intro H f hf
    obtain ⟨c, hc, hend⟩ := (isProblem_iff h hf.isOpenEmbedding).1 hf 1
    let e := scaledSpace h hc
    have hfe : IsOpenEmbedding (f ∘ e) := hf.isOpenEmbedding.comp e.toHomeomorph.isOpenEmbedding
    -- the second factor is squeezed into its unit ball
    let i : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      e.symm ∘ Prod.map id OpenPartialHomeomorph.univUnitBall ∘ e
    have hi : IsOpenEmbedding i := e.symm.toHomeomorph.isOpenEmbedding.comp
      ((IsOpenEmbedding.id.prodMap (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl)).comp
        e.toHomeomorph.isOpenEmbedding)
    have hil : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun x =>
      e.symm.toDiffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff.2
        (e.toDiffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff.2
          (OpenHandle.isLocalDiffeomorph_prodMap_univUnitBall _))
    have hei : ∀ x, e (i x) = ((e x).1, OpenPartialHomeomorph.univUnitBall (e x).2) := fun x =>
      e.apply_symm_apply _
    have hend' : handleEnd k ⊆ regularSet ((f ∘ e) ∘ i) := fun x ⟨j, hj, hx⟩ => by
      have h1 : c * i x j = c * x j := congrArg (fun z => z.1 ⟨j, hj⟩) (hei x)
      refine IsLocalDiffeomorphAt.comp _ _ (hil x)
        (hend ⟨⟨j, hj, (mul_left_cancel₀ hc.ne' h1).symm ▸ hx⟩, ?_⟩)
      change ‖(e (i x)).2‖ ≤ 1
      rw [hei]
      exact (mem_ball_zero_iff.1
        (OpenPartialHomeomorph.univUnitBall.map_source (x := (e x).2) trivial)).le
    obtain ⟨g, hg, hgr, ⟨K, hK, hKg⟩, hgc⟩ := H _ (hfe.comp hi) hend'
    obtain ⟨F, hF, hFr, hFK, rfl⟩ :=
      OpenHandle.exists_isOpenEmbedding_comp_eq hfe hi hg hgr hK hKg
    refine (isStraightenable_iff h hc hf.isOpenEmbedding).2
      ⟨F, hF, hFr, ⟨_, hK.image hi.continuous, hFK⟩, fun x hx => ?_⟩
    have hix : i x = x := e.injective <| by
      have h1 : (e x).2 = 0 := by
        rw [handleCore_eq_preimage h] at hx
        exact (smul_eq_zero_iff_right hc.ne').2 hx
      rw [hei]
      exact Prod.ext rfl (by rw [h1, OpenPartialHomeomorph.univUnitBall_apply_zero])
    have h1 := Manifold.isLocalDiffeomorphAt_of_comp_right (hil x) (hgc hx)
    rwa [hix] at h1
  · intro H g hg hend
    let e := scaledSpace h one_pos
    have hg' : IsOpenEmbedding (g ∘ e.symm) := hg.comp e.symm.toHomeomorph.isOpenEmbedding
    have he : (g ∘ e.symm) ∘ e = g := by
      rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    have h1 := (isStraightenable_iff h one_pos hg').1 (H _ ((isProblem_iff h hg').2 fun _ =>
      ⟨1, one_pos, inter_subset_left.trans (he.symm ▸ hend)⟩))
    rwa [he] at h1

end Published2.Links.OpenHandle
