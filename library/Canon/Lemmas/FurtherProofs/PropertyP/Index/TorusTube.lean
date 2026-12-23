import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndTube
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap

/-!
# Torus ends as one product end

The coordinates of several torus ends together are the coordinates of one product end over the
disjoint union of their tori.

## Main results

* `TorusSlices.isCylinderMap`: the ends are a half cylinder over the tori.
* `TorusSlices.exists_isProductEnd`: the ends are one product end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {κ : Type}
  {Φ : κ → TorusEnd e G}

namespace TorusSlices

/-- The coordinates of all ends. -/
def tube (Φ : κ → TorusEnd e G) (p : ℝ × TorusSlices Φ) : M :=
  (Φ p.2.index).toFun (p.1, WithLp.ofLp (FlatTorus.lift p.2.proj))

/-- The ends in the coordinates of the tori. -/
theorem tube_point {t : ℝ} (ht : 0 < t) (k : κ) (x : Fin 3 → ℝ) :
    tube Φ (t, point Φ k x) = (Φ k).toFun (t, x) := by
  refine ((Φ k).toFun_eq_iff t t _ _ ht ht).2 ⟨rfl, ?_⟩
  have h : point Φ k (WithLp.ofLp (FlatTorus.lift (point Φ k x).proj)) = point Φ k x :=
    congrArg (Sheets.mk k) (FlatTorus.proj_lift (FlatTorus.proj (WithLp.toLp 2 x)))
  exact (point_eq_iff.1 h).2

/-- The coordinates of the product of the line with a torus. -/
def cover (Φ : κ → TorusEnd e G) (k : κ) (p : ℝ × (Fin 3 → ℝ)) : ℝ × TorusSlices Φ :=
  (p.1, point Φ k p.2)

/-- Every point has coordinates. -/
theorem exists_cover_eq (p : ℝ × TorusSlices Φ) : ∃ k z, cover Φ k z = p := by
  obtain ⟨k, x, h⟩ := exists_point_eq p.2
  exact ⟨k, (p.1, x), Prod.ext rfl h⟩

/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorph_cover (k : κ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cover Φ k) := fun p => by
  have h := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorph_point (Φ := Φ) k p.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- The frame in the coordinates. -/
theorem mfderiv_cover (k : κ) (p : ℝ × (Fin 3 → ℝ)) (i : Fin 4) :
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cover Φ k) p (endBasis i) =
      (Fin.cons 1 (Φ k).length : Fin 4 → ℝ) i •
        InstantonFloer.cylinderFrame (frame Φ) i (cover Φ k p) := by
  let D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (point Φ k) p.2
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cover Φ k) p
      ((ContinuousLinearMap.id ℝ ℝ).prodMap D) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have h1 := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMap
      ((isLocalDiffeomorph_point (Φ := Φ) k p.2).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [mfderiv_id] at h1
    exact h1
  rw [h.mfderiv]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (mul_one (1 : ℝ)).symm ((map_zero D).trans (smul_zero (1 : ℝ)).symm)
  · exact Prod.ext (mul_zero ((Φ k).length i)).symm (mfderiv_point k p.2 i)

/-- In the coordinates the ends are the given ones. -/
theorem tube_comp_cover (k : κ) {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) :
    tube Φ ∘ cover Φ k =ᶠ[𝓝 p] (Φ k).toFun := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with z hz
  exact tube_point hz k z.2

/-- The ends are smooth. -/
theorem contMDiffAt_tube {p : ℝ × TorusSlices Φ} (hp : 0 < p.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ (tube Φ) p := by
  obtain ⟨k, z, rfl⟩ := exists_cover_eq p
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ (tube Φ ∘ cover Φ k) z :=
    ((Φ k).contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      hp)).congr_of_eventuallyEq (tube_comp_cover k hp)
  have h2 := isLocalDiffeomorph_cover (Φ := Φ) k z
  have h3 : h2.localInverse (cover Φ k z) = z := h2.localInverse_left_inv
    h2.localInverse_mem_target
  have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ ((tube Φ ∘ cover Φ k) ∘ h2.localInverse)
      (cover Φ k z) := ContMDiffAt.comp _ (by rw [h3]; exact h1) h2.localInverse_contMDiffAt
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h2.localInverse_eventuallyEq_right] with y hy
  exact congrArg (tube Φ) (show cover Φ k (h2.localInverse y) = y from hy).symm

/-- The derivative of the ends in the coordinates. -/
theorem mfderiv_tube_comp (k : κ) {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) (v : ℝ × (Fin 3 → ℝ)) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I (tube Φ) (cover Φ k p)
      (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cover Φ k) p v) =
        (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I (Φ k).toFun p v : E) := by
  have h1 := ((contMDiffAt_tube (Φ := Φ) (p := cover Φ k p) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p
      ((isLocalDiffeomorph_cover (Φ := Φ) k p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← (tube_comp_cover k hp).mfderiv_eq, h1.mfderiv]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {τ : M → ℝ}

/-- The ends are a half cylinder over the tori. -/
theorem isCylinderMap (he : IsLocalFrameOn I E ∞ e univ) (h : IsTorusTime τ Φ) :
    IsCylinderMap I (𝓡 3) G (Ioi 0) (tube Φ) where
  contMDiffOn p hp := (contMDiffAt_tube hp).contMDiffWithinAt
  bijective_mfderiv p hp := by
    obtain ⟨k, z, rfl⟩ := exists_cover_eq p
    have h1 := ((isLocalDiffeomorph_cover (Φ := Φ) k z).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have h2 := (((Φ k).isLocalDiffeomorphAt he (p := z) hp).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have h3 : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I (tube Φ) (cover Φ k z) : ℝ × _ → E) ∘
        mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cover Φ k) z =
          mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I (Φ k).toFun z :=
      funext fun v => mfderiv_tube_comp (Φ := Φ) k (p := z) hp v
    exact (Function.Bijective.of_comp_iff _ h1).1 ((congrArg Function.Bijective h3).mpr h2)
  injOn p hp p' hp' hpp' := by
    obtain ⟨k, z, rfl⟩ := exists_cover_eq p
    obtain ⟨l, z', rfl⟩ := exists_cover_eq p'
    have hz : 0 < z.1 := hp
    have hz' : 0 < z'.1 := hp'
    have h1 : (Φ k).toFun z = (Φ l).toFun z' :=
      (tube_point hz k z.2).symm.trans (hpp'.trans (tube_point hz' l z'.2))
    have h2 : z.1 = z'.1 := by
      rw [← h.height k z.1 z.2 hz, ← h.height l z'.1 z'.2 hz']
      exact congrArg τ h1
    have h3 : k = l := h.disjoint k l z.1 z.2 z'.2 hz (h1.trans (by rw [h2]))
    subst h3
    exact Prod.ext h2 (point_eq_iff.2 ⟨rfl, (((Φ k).toFun_eq_iff z.1 z'.1 z.2 z'.2 hz hz').1 h1).2⟩)
  smul g t y ht := by
    obtain ⟨k, x, rfl⟩ := exists_point_eq y
    rw [smul_point, tube_point ht, tube_point ht, (Φ k).smul_toFun g t x ht]

/-- The frame of the product in the frame of the manifold. -/
def turn (Φ : κ → TorusEnd e G) (y : TorusSlices Φ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Φ y.index).turn (WithLp.ofLp (FlatTorus.lift y.proj))

omit [FiniteDimensional ℝ E] in
/-- The frame of the product in the coordinates. -/
theorem turn_point (he : IsLocalFrameOn I E ∞ e univ) (k : κ) (x : Fin 3 → ℝ) :
    turn Φ (point Φ k x) = (Φ k).turn x :=
  (Φ k).turn_eq he one_pos one_pos (tube_point one_pos k x)

/-- **The torus ends are one product end** over all tori. -/
theorem exists_isProductEnd [Nonempty κ] (he : IsLocalFrameOn I E ∞ e univ)
    (h : IsTorusTime τ Φ) : ∃ j : OpenPartialHomeomorph (ℝ × TorusSlices Φ) M,
      IsProductEnd G (frame Φ) e τ (turn Φ) j ∧ ∀ p, j p = tube Φ p := by
  have : Nonempty (TorusSlices Φ) := ⟨point Φ (Classical.arbitrary κ) 0⟩
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := (isCylinderMap he h).exists_chart isOpen_Ioi
  refine ⟨j, ⟨hj1, ?_, hj4, hj5, fun i k y => ?_, fun y => (Φ y.index).turn_mem _,
    fun p i hp => ?_, fun p hp => ?_, fun g t y ht => ?_⟩, hj3⟩
  · rw [hj2]
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, z, rfl⟩ := exists_cover_eq p
      have h1 : τ (tube Φ (cover Φ k z)) = z.1 :=
        (congrArg τ (tube_point hp k z.2)).trans (h.height k z.1 z.2 hp)
      exact lt_of_lt_of_eq hp h1.symm
    · obtain ⟨k, y, hy⟩ := h.exists_eq x hx
      exact ⟨(τ x, point Φ k y), hx, (tube_point hx k y).trans hy⟩
  · obtain ⟨l, x, rfl⟩ := exists_point_eq y
    refine (isLocalDiffeomorph_point l x).contMDiffAt_comp_iff.1 ?_
    have h1 : (fun y => turn Φ y i k) ∘ point Φ l = fun x => (Φ l).turn x i k :=
      funext fun x => by rw [Function.comp_apply, turn_point he]
    rw [h1]
    exact ((Φ l).contDiff_turn i k).contMDiff x
  · obtain ⟨k, z, rfl⟩ := exists_cover_eq p
    rw [show (j : ℝ × TorusSlices Φ → M) = tube Φ from funext hj3]
    have h1 := mfderiv_tube_comp (Φ := Φ) k (p := z) hp (endBasis i)
    have h2 : (Fin.cons 1 (Φ k).length : Fin 4 → ℝ) i ≠ 0 :=
      Fin.cases one_ne_zero (fun i => ((Φ k).length_pos i).ne') i
    rw [mfderiv_cover, map_smul] at h1
    refine smul_right_injective E h2 (h1.trans (((Φ k).mfderiv_toFun z.1 z.2 i hp).trans ?_))
    refine congrArg ((Fin.cons 1 (Φ k).length : Fin 4 → ℝ) i • ·) ?_
    have h3 : tube Φ (cover Φ k z) = (Φ k).toFun z := tube_point hp k z.2
    have h4 : turn Φ (cover Φ k z).2 = (Φ k).turn z.2 := turn_point he k z.2
    rw [h4]
    exact congrArg (fun m => (∑ j, (Φ k).turn z.2 i j • e j m : E)) h3.symm
  · obtain ⟨k, z, rfl⟩ := exists_cover_eq p
    rw [hj3]
    exact (congrArg τ (tube_point hp k z.2)).trans (h.height k z.1 z.2 hp)
  · rw [hj3, hj3]
    exact (isCylinderMap he h).smul g t y ht

end TorusSlices

end FurtherProofs.PropertyP
