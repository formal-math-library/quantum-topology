/-
A manifold bounded by a surface can be cut along a properly embedded disc.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.DiscCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.OrientedBoundary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The cut along a disc exists

A surface is cut along the core of an annulus, and a manifold bounded by it along the middle of a
thick disc over the annulus.  The new surface does not depend on the manifold.

## Main results

* `UniversalPairing.IsBand.exists_isCapped`: the new surface.
* `UniversalPairing.IsThickDisc.exists_isDiscCut`: the new manifold.
-/

open Set Filter Function Topology Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

section Maps

variable {E E' H H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] {M₀ N₀ : Type*} [TopologicalSpace M₀]
  [ChartedSpace H M₀] [TopologicalSpace N₀] [ChartedSpace H' N₀]

/-- A map which is in local coordinates smooth with injective differential is so. -/
theorem contMDiffAt_injective_of_comp {j : M → N} {a : M₀ → M} {c : N₀ → N} {g : M₀ → N₀} {y : M₀}
    (ha : IsLocalDiffeomorphAt I I ∞ a y) (hc : IsLocalDiffeomorphAt J J ∞ c (g y))
    (hg : ContMDiffAt I J ∞ g y) (hgi : Injective (mfderiv I J g y)) (h : j ∘ a =ᶠ[𝓝 y] c ∘ g) :
    ContMDiffAt I J ∞ j (a y) ∧ Injective (mfderiv I J j (a y)) := by
  have hj : ContMDiffAt I J ∞ j (a y) :=
    ha.contMDiffAt_comp_iff.1 ((hc.contMDiffAt.comp y hg).congr_of_eventuallyEq h)
  refine ⟨hj, ?_⟩
  have h1 : (mfderiv I J j (a y)).comp (mfderiv I I a y) =
      (mfderiv J J c (g y)).comp (mfderiv I J g y) := by
    rw [← mfderiv_comp y (hj.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
      ← mfderiv_comp y (hc.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact h.mfderiv_eq
  have h2 : Injective ((mfderiv I J j (a y)).comp (mfderiv I I a y)) := by
    rw [h1]
    exact (hc.mfderivToContinuousLinearEquiv (by simp)).injective.comp hgi
  intro v w hvw
  obtain ⟨v', rfl⟩ := (ha.mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨w', rfl⟩ := (ha.mfderivToContinuousLinearEquiv (by simp)).surjective w
  exact congrArg _ (h2 hvw)

end Maps

theorem contMDiff_floor : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ floor := by
  have h1 : ContMDiff (𝓡 2) (𝓡 3) ∞ ((𝓡∂ 3) ∘ floor) := by
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h2 := ((𝓡∂ 3).contMDiffOn_symm (n := ∞)).comp_contMDiff h1 fun v => ⟨floor v, rfl⟩
  exact h2.congr fun v => ((𝓡∂ 3).left_inv (floor v)).symm

theorem injective_mfderiv_floor (v : EuclideanSpace ℝ (Fin 2)) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 3) floor v) := by
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x 1, x 2]
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hG : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ (g ∘ (𝓡∂ 3)) := hg.contMDiff.comp (𝓡∂ 3).contMDiff
  have hc : (g ∘ (𝓡∂ 3)) ∘ floor = id := by
    ext v i
    fin_cases i <;> rfl
  have h := mfderiv_comp v (hG.mdifferentiableAt (by simp))
    (contMDiff_floor.mdifferentiableAt (by simp))
  rw [hc, mfderiv_id] at h
  exact LeftInverse.injective (g := mfderiv (𝓡∂ 3) (𝓡 2) (g ∘ (𝓡∂ 3)) (floor v)) fun w =>
    (DFunLike.congr_fun h w).symm

theorem isPreconnected_compl_zero_plane :
    IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0).isPreconnected

theorem isPreconnected_compl_zero_halfSpace :
    IsPreconnected ({0}ᶜ : Set (EuclideanHalfSpace 3)) := by
  let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have h : StarConvex ℝ c {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0 ∧ x ≠ 0} := by
    intro x hx a b ha hb hab
    have h0 : (a • c + b • x) 0 = a + b * x 0 := by simp [c]
    have hbx := mul_nonneg hb hx.1
    refine ⟨h0 ▸ add_nonneg ha hbx, fun h => ?_⟩
    have h1 : a + b * x 0 = 0 := by rw [← h0, h]; rfl
    obtain rfl : a = 0 := by linarith
    obtain rfl : b = 1 := by linarith
    rw [zero_smul, one_smul, zero_add] at h
    exact hx.2 h
  have hi : IsInducing (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
    IsInducing.subtypeVal
  rw [← hi.isPreconnected_image]
  convert (h.isPathConnected ⟨by simp [c], by simp [c]⟩).isConnected.isPreconnected
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun h => hy (Subtype.ext h)⟩
  · exact fun hx => ⟨⟨x, hx.1⟩, fun h => hx.2 (congrArg Subtype.val h), rfl⟩

variable {S S' : ClosedOrientedManifold 2} {k : Circle × ℝ → S.carrier}

/-- **A surface can be cut along the core of an annulus.** -/
theorem IsBand.exists_isCapped (hk : IsBand k) :
    ∃ (S' : ClosedOrientedManifold 2)
      (i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier)
      (e : S.carrier → S'.carrier),
      IsCapped (𝓡 2) (k '' {q | q.2 = 0}) (centres 0) (bandEnds planePolar k) i e ∧
        ∀ p ∉ k '' {q | q.2 = 0}, S.orientation.PreservesAt S'.orientation e p := by
  obtain ⟨Q, _, _, _, i, e, oQ, _, _, h, ho⟩ := isPolar_planePolar.exists_isCapped_band
    hk.isOpenEmbedding hk.isLocalDiffeomorphAt isPreconnected_compl_zero_plane S.orientation
  exact ⟨{ carrier := Q, orientation := oQ }, i, e, h, ho⟩

private theorem isBoundaryPoint_iff_apply_zero {x : EuclideanHalfSpace 3} :
    (𝓡∂ 3).IsBoundaryPoint x ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- A side of two copies, embedded by a map of both. -/
private theorem isLocalDiffeomorphAt_comp_onSide {E H Q : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] {j : H ⊕ H → Q} (hj : IsLocalDiffeomorph I I ∞ j) (b : Bool) (x : H) :
    IsLocalDiffeomorphAt I I ∞ (fun y => j (onSide b y)) x := by
  cases b
  · exact isLocalDiffeomorphAt_comp_inr_iff.2 (hj _)
  · exact isLocalDiffeomorphAt_comp_inl_iff.2 (hj _)

/-- **A manifold bounded by a surface can be cut along a thick disc.** -/
theorem IsThickDisc.exists_isDiscCut {A : SigmaManifold S} {d : Disc × ℝ → A.carrier}
    (hd : IsThickDisc A k d) (hk : IsBand k)
    {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
    {e : S.carrier → S'.carrier}
    (he : IsCapped (𝓡 2) (k '' {q | q.2 = 0}) (centres 0) (bandEnds planePolar k) i e)
    (heo : ∀ p ∉ k '' {q | q.2 = 0}, S.orientation.PreservesAt S'.orientation e p) :
    ∃ (A' : SigmaManifold S') (j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier)
      (f : A.carrier → A'.carrier), IsDiscCut A A' k d i e j f := by
  have : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  obtain ⟨Q, _, _, _, j, f, oQ, _, _, hf, hfo⟩ := isPolar_halfPolar.exists_isCapped_band
    hd.isOpenEmbedding hd.isLocalDiffeomorphAt isPreconnected_compl_zero_halfSpace A.orientation
  set L := k '' {q | q.2 = 0} with hL
  set K := d '' {q | q.2 = 0} with hK
  have hbi : Injective A.boundaryMap := A.isBoundary_boundaryMap.2.1.injective
  have hLK : ∀ p, A.boundaryMap p ∈ K ↔ p ∈ L := hd.boundaryMap_mem_iff
  have hfloor : ∀ b {v : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 →
      d (halfPolar b (floor v)) = A.boundaryMap (k (planePolar b v)) := fun b v hv => by
    rw [halfPolar_floor b hv, hd.apply_rimPoint]
  have hfloor0 : ∀ {v : EuclideanSpace ℝ (Fin 2)}, floor v = 0 ↔ v = 0 := fun {v} => by
    have h0 : floor 0 = 0 := Subtype.ext (by ext i; fin_cases i <;> rfl)
    rw [← h0, floor_injective.eq_iff]
  obtain ⟨u, hui, hue⟩ := he.exists_map (Sum.elim (fun v => j (onSide true (floor v)))
    fun v => j (onSide false (floor v))) (fun p => f (A.boundaryMap p)) fun z hz => by
      obtain ⟨b, v, rfl⟩ := exists_onSide z
      have hv : v ≠ 0 := fun h => hz (onSide_mem_centres_iff.2 h)
      have h := hf.apply_eq (onSide b (floor v)) fun h =>
        hv (hfloor0.1 (onSide_mem_centres_iff.1 h))
      rw [bandEnds_onSide, hfloor b hv] at h
      rw [bandEnds_onSide, h]
      cases b <;> rfl
  replace hui : ∀ b v, u (i (onSide b v)) = j (onSide b (floor v)) := fun b v => by
    rw [hui]
    cases b <;> rfl
  -- every point of the new surface is in a cap or comes from the old surface
  have hcases : ∀ y : S'.carrier, (∃ b v, i (onSide b v) = y) ∨ ∃ p ∉ L, e p = y := fun y =>
    (he.exists_eq y).imp (fun ⟨z, _, hz⟩ => by
      obtain ⟨b, v, rfl⟩ := exists_onSide z
      exact ⟨b, v, hz⟩) id
  have hmix : ∀ {p b v}, p ∉ L → f (A.boundaryMap p) = j (onSide b (floor v)) →
      e p = i (onSide b v) := by
    intro p b v hp h
    obtain ⟨hz, hz'⟩ := hf.eq_of_apply_eq (fun h' => hp ((hLK p).1 h')) h
    have hv : v ≠ 0 := fun h => hz (onSide_mem_centres_iff.2 (hfloor0.2 h))
    rw [bandEnds_onSide, hfloor b hv] at hz'
    rw [← hbi hz', ← bandEnds_onSide planePolar k, he.apply_eq _ fun h =>
      hv (onSide_mem_centres_iff.1 h)]
  have hu : Injective u := by
    intro y y' h
    rcases hcases y with ⟨b, v, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      rcases hcases y' with ⟨b', v', rfl⟩ | ⟨p', hp', rfl⟩
    · rw [hui, hui] at h
      obtain ⟨rfl, h'⟩ := onSide_injective (hf.injective h)
      rw [floor_injective h']
    · rw [hui, hue p' hp'] at h
      exact (hmix hp' h.symm).symm
    · rw [hui, hue p hp] at h
      exact hmix hp h
    · rw [hue p hp, hue p' hp'] at h
      rw [hbi (hf.injOn (fun h => hp ((hLK p).1 h)) (fun h => hp' ((hLK p').1 h)) h)]
  have heq : ∀ p ∉ L, f ∘ A.boundaryMap =ᶠ[𝓝 p] u ∘ e := fun p hp => by
    filter_upwards [hk.isClosed_core.isOpen_compl.mem_nhds hp] with p' hp' using (hue p' hp').symm
  have hsm : ∀ y, ContMDiffAt (𝓡 2) (𝓡∂ 3) ∞ u y ∧ Injective (mfderiv (𝓡 2) (𝓡∂ 3) u y) := by
    intro y
    rcases hcases y with ⟨b, v, rfl⟩ | ⟨p, hp, rfl⟩
    · exact contMDiffAt_injective_of_comp (g := floor)
        (isLocalDiffeomorphAt_comp_onSide he.isLocalDiffeomorph b v)
        (isLocalDiffeomorphAt_comp_onSide hf.isLocalDiffeomorph b (floor v))
        contMDiff_floor.contMDiffAt (injective_mfderiv_floor v)
        (Eventually.of_forall fun v => hui b v)
    · exact contMDiffAt_injective_of_comp (he.isLocalDiffeomorphAt p hp)
        (hf.isLocalDiffeomorphAt _ fun h => hp ((hLK p).1 h)) A.contMDiff_boundaryMap.contMDiffAt
        (A.isBoundary_boundaryMap.2.2.2.1 p) (heq p hp).symm
  have hus : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ u := fun y => (hsm y).1
  have hrange : range u = (𝓡∂ 3).boundary Q := by
    ext y
    constructor
    · rintro ⟨y, rfl⟩
      rcases hcases y with ⟨b, v, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hui]
        exact ((isLocalDiffeomorphAt_comp_onSide hf.isLocalDiffeomorph b _).isBoundaryPoint_iff
          (by simp)).1 (isBoundaryPoint_iff_apply_zero.2 rfl)
      · rw [hue p hp]
        refine ((hf.isLocalDiffeomorphAt _ fun h => hp ((hLK p).1 h)).isBoundaryPoint_iff
          (by simp)).1 ?_
        exact A.isBoundary_boundaryMap.2.2.1.subset ⟨p, rfl⟩
    · intro hy
      rcases hf.exists_eq y with ⟨z, -, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨b, x, rfl⟩ := exists_onSide z
        obtain ⟨v, rfl⟩ := exists_floor_eq (isBoundaryPoint_iff_apply_zero.1
          (((isLocalDiffeomorphAt_comp_onSide hf.isLocalDiffeomorph b x).isBoundaryPoint_iff
            (by simp)).2 hy))
        exact ⟨i (onSide b v), hui b v⟩
      · obtain ⟨p, rfl⟩ : x ∈ range A.boundaryMap := by
          rw [A.isBoundary_boundaryMap.2.2.1]
          exact ((hf.isLocalDiffeomorphAt x hx).isBoundaryPoint_iff (by simp)).2 hy
        exact ⟨e p, hue p fun h => hx ((hLK p).2 h)⟩
  have hb : S'.orientation.IsBoundary u oQ := by
    refine isBoundary_of_forall_exists A.isBoundary_boundaryMap hus
      (hus.continuous.isClosedEmbedding hu).isEmbedding hrange (fun y => (hsm y).2)
      (e := e) (f := f) fun y => ?_
    have key : ∀ {p U}, p ∉ L → IsPreconnected U → y ∈ U → e p ∈ U → ∃ (U : Set S'.carrier)
        (p : S.carrier), IsPreconnected U ∧ y ∈ U ∧ e p ∈ U ∧
        f ∘ A.boundaryMap =ᶠ[𝓝 p] u ∘ e ∧ MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) f (A.boundaryMap p) ∧
        A.orientation.PreservesAt oQ f (A.boundaryMap p) ∧ MDifferentiableAt (𝓡 2) (𝓡 2) e p ∧
        S.orientation.PreservesAt S'.orientation e p := fun {p U} hp h1 h2 h3 =>
      have hpK : A.boundaryMap p ∉ K := fun h => hp ((hLK p).1 h)
      ⟨U, p, h1, h2, h3, heq p hp, (hf.isLocalDiffeomorphAt _ hpK).mdifferentiableAt (by simp),
        hfo _ hpK, (he.isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp), heo p hp⟩
    rcases hcases y with ⟨b, v, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
      have hwc : onSide b w ∉ centres 0 := fun h => hw (onSide_mem_centres_iff.1 h)
      have h := he.apply_eq _ hwc
      have hwL := he.notMem _ hwc
      rw [bandEnds_onSide] at h hwL
      exact key hwL (isPreconnected_range (continuous_iff_continuousAt.2 fun x =>
        (isLocalDiffeomorphAt_comp_onSide he.isLocalDiffeomorph b x).contMDiffAt.continuousAt))
        ⟨v, rfl⟩ ⟨w, h.symm⟩
    · exact key hp isPreconnected_singleton rfl rfl
  let A' : SigmaManifold S' :=
    { carrier := Q
      orientation := oQ
      boundaryMap := u
      contMDiff_boundaryMap := hus
      isBoundary_boundaryMap := hb }
  exact ⟨A', j, f, hk, hd, he, hf, hui, fun p hp => (hue p hp).symm, hfo⟩

end UniversalPairing
