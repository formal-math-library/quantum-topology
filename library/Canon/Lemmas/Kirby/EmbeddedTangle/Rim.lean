/-
The boundary circle of an embedded disk.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The rim of a disk

The boundary circle of a smoothly embedded closed disk is determined by the disk as a set.  So the
dotted unknots of a Kirby tangle are determined by the disks that they span.

## Main definitions

* `Kirby.rim Δ`: the boundary circle of the disk `Δ`.

## Main results

* `Kirby.rim_image_closedBall`: the rim does not depend on the parametrisation of the disk.
* `Kirby.CubeTangle.dotted_eq`: the dotted unknots are the rims of the disks.
* `Kirby.CubeTangle.dotted_eq_image`, `Kirby.CubeTangle.dotted_eq_union`: dotted unknots that are
  carried by maps of space.
-/

open Set Function Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace Kirby

/-- The map `f` embeds the closed unit disk smoothly. -/
structure IsDiskEmbedding (f : ℂ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  injOn : InjOn f (closedBall 0 1)
  injective_fderiv : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ f w)

/-- The boundary circle of an embedded disk. -/
def rim (Δ : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ f, IsDiskEmbedding f ∧ f '' closedBall 0 1 = Δ ∧ p ∈ f '' sphere 0 1}

variable {f g : ℂ → ℝ × ℝ × ℝ} {Δ : Set (ℝ × ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Near an interior point of one parametrisation of a disk, it is obtained from another one by a
change of parameters. -/
theorem IsDiskEmbedding.exists_reparametrization (hf : IsDiskEmbedding f) (hg : IsDiskEmbedding g)
    (h : g '' closedBall 0 1 ⊆ f '' closedBall 0 1) {w w' : ℂ} (hw : ‖w‖ < 1)
    (hw' : w' ∈ closedBall (0 : ℂ) 1) (e : g w = f w') :
    ∃ (k : ℂ → ℂ) (k' : ℂ →L[ℝ] ℂ), k w = w' ∧ HasStrictFDerivAt k k' w ∧
      (∀ᶠ v in 𝓝 w, k v ∈ closedBall (0 : ℂ) 1) ∧ fderiv ℝ g w = (fderiv ℝ f w').comp k' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the disk projects to the plane
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ f w').toLinearMap (LinearMap.ker_eq_bot.2 (hf.injective_fderiv w' hw'))
  set L : ℝ × ℝ × ℝ →L[ℝ] ℂ := L₀.toContinuousLinearMap with hL
  have hLf : L.comp (fderiv ℝ f w') = ContinuousLinearMap.id ℝ ℂ := by
    ext v
    exact DFunLike.congr_fun hL₀ v
  have hF : HasStrictFDerivAt (L ∘ f) (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) w' := by
    have h1 := L.hasStrictFDerivAt.comp w' (hf.contDiff.contDiffAt.hasStrictFDerivAt hn)
    rwa [hLf] at h1
  set ψ := hF.toOpenPartialHomeomorph (L ∘ f) with hψ
  have hsrc : w' ∈ ψ.source := hF.mem_toOpenPartialHomeomorph_source
  let k : ℂ → ℂ := fun v => ψ.symm (L (g v))
  -- near `w` the map `k` is the change of parameters
  have hk : ∀ᶠ v in 𝓝 w, k v ∈ closedBall (0 : ℂ) 1 ∧ f (k v) = g v := by
    have hc : IsCompact (f '' (closedBall 0 1 \ ψ.source)) :=
      ((isCompact_closedBall 0 1).diff ψ.open_source).image hf.contDiff.continuous
    have hp : g w ∉ f '' (closedBall 0 1 \ ψ.source) := by
      rintro ⟨u, hu, hu'⟩
      exact hu.2 (hf.injOn hu.1 hw' (hu'.trans e) ▸ hsrc)
    have h1 : ∀ᶠ v in 𝓝 w, g v ∉ f '' (closedBall 0 1 \ ψ.source) :=
      hg.contDiff.continuous.continuousAt.eventually (hc.isClosed.isOpen_compl.mem_nhds hp)
    have h2 : ∀ᶠ v in 𝓝 w, v ∈ closedBall (0 : ℂ) 1 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)) ball_subset_closedBall
    filter_upwards [h1, h2] with v hv hv'
    obtain ⟨u, hu, hu'⟩ := h (mem_image_of_mem g hv')
    have hus : u ∈ ψ.source := by
      by_contra hus
      exact hv ⟨u, ⟨hu, hus⟩, hu'⟩
    have hku : k v = u := by
      show ψ.symm (L (g v)) = u
      rw [← hu']
      exact ψ.left_inv hus
    rw [hku]
    exact ⟨hu, hu'⟩
  have hkw : k w = w' := by
    show ψ.symm (L (g w)) = w'
    rw [e]
    exact ψ.left_inv hsrc
  have hk' : HasStrictFDerivAt k (L.comp (fderiv ℝ g w)) w := by
    have h1 : HasStrictFDerivAt ψ.symm (ContinuousLinearMap.id ℝ ℂ) (L (g w)) := by
      rw [e]
      exact hF.to_localInverse
    exact h1.comp w (L.hasStrictFDerivAt.comp w (hg.contDiff.contDiffAt.hasStrictFDerivAt hn))
  refine ⟨k, _, hkw, hk', hk.mono fun v hv => hv.1, ?_⟩
  have h1 : HasFDerivAt (f ∘ k) ((fderiv ℝ f w').comp (L.comp (fderiv ℝ g w))) w := by
    refine HasFDerivAt.comp w ?_ hk'.hasFDerivAt
    rw [hkw]
    exact (hf.contDiff.differentiable hn w').hasFDerivAt
  have h2 : f ∘ k =ᶠ[𝓝 w] g := hk.mono fun v hv => hv.2
  exact h2.fderiv_eq.symm.trans h1.fderiv

/-- The tangent plane of a disk at an interior point does not depend on the parametrisation. -/
theorem IsDiskEmbedding.range_fderiv_subset {f g : ℂ → ℝ × ℝ × ℝ} (hf : IsDiskEmbedding f)
    (hg : IsDiskEmbedding g) (h : g '' closedBall 0 1 ⊆ f '' closedBall 0 1) {w w' : ℂ}
    (hw : ‖w‖ < 1) (hw' : w' ∈ closedBall (0 : ℂ) 1) (e : g w = f w') :
    range (fderiv ℝ g w) ⊆ range (fderiv ℝ f w') := by
  obtain ⟨k, k', -, -, -, h'⟩ := hf.exists_reparametrization hg h hw hw' e
  rw [h']
  exact range_comp_subset_range k' (fderiv ℝ f w')

/-- Near an interior point of one parametrisation of a disk, all points of the disk are interior
points of the other one. -/
theorem IsDiskEmbedding.norm_lt_one (hf : IsDiskEmbedding f) (hg : IsDiskEmbedding g)
    (h : g '' closedBall 0 1 ⊆ f '' closedBall 0 1) {w w' : ℂ} (hw : ‖w‖ < 1)
    (hw' : w' ∈ closedBall (0 : ℂ) 1) (e : g w = f w') : ‖w'‖ < 1 := by
  obtain ⟨k, k', hkw, hk', hk, hfg⟩ := hf.exists_reparametrization hg h hw hw' e
  have hinj : Injective k' := by
    have h1 := hg.injective_fderiv w (mem_closedBall_zero_iff.2 hw.le)
    rw [hfg] at h1
    exact Injective.of_comp (f := fderiv ℝ f w') h1
  have hsurj : Surjective k'.toLinearMap := LinearMap.injective_iff_surjective.1 hinj
  have hmap := hk'.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
  have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 w' := by
    rw [← hkw, ← hmap]
    exact hk
  have := mem_interior_iff_mem_nhds.2 hball
  rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this

/-- **The rim of a disk** does not depend on the parametrisation of the disk. -/
theorem rim_image_closedBall (hf : IsDiskEmbedding f) :
    rim (f '' closedBall 0 1) = f '' sphere 0 1 := by
  refine Subset.antisymm ?_ fun p hp => ⟨f, hf, rfl, hp⟩
  rintro _ ⟨g, hg, h, w, hw, rfl⟩
  obtain ⟨w', hw', e⟩ := h ▸ mem_image_of_mem g (sphere_subset_closedBall hw)
  refine ⟨w', mem_sphere_zero_iff_norm.2 ?_, e⟩
  refine le_antisymm (mem_closedBall_zero_iff.1 hw') (not_lt.1 fun hlt => ?_)
  have := hg.norm_lt_one hf h.ge hlt (sphere_subset_closedBall hw) e
  rw [mem_sphere_zero_iff_norm.1 hw] at this
  exact lt_irrefl _ this

/-- Diffeomorphisms carry embedded disks to embedded disks. -/
theorem IsDiskEmbedding.comp (hf : IsDiskEmbedding f) (hA : ContDiff ℝ ∞ A) (hi : Injective A)
    (hd : ∀ p, Injective (fderiv ℝ A p)) : IsDiskEmbedding (A ∘ f) where
  contDiff := hA.comp hf.contDiff
  injOn := hi.injOn.comp hf.injOn (mapsTo_univ _ _)
  injective_fderiv w hw := by
    rw [fderiv_comp w (hA.differentiable (by simp) _) (hf.contDiff.differentiable (by simp) _)]
    exact (hd _).comp (hf.injective_fderiv w hw)

/-- The tangent planes of a disk are carried along by maps of space. -/
theorem IsDiskEmbedding.exists_of_image_eq (hf : IsDiskEmbedding f) (hg : IsDiskEmbedding g)
    (hA : ContDiff ℝ ∞ A) (hi : Injective A) (hd : ∀ p, Injective (fderiv ℝ A p))
    (h : A '' (f '' closedBall 0 1) = g '' closedBall 0 1) {w : ℂ} (hw : ‖w‖ < 1)
    {p : ℝ × ℝ × ℝ} (e : g w = A p) :
    ∃ w' ∈ closedBall (0 : ℂ) 1, f w' = p ∧
      ∀ v, fderiv ℝ A p v ∈ range (fderiv ℝ g w) → v ∈ range (fderiv ℝ f w') := by
  obtain ⟨_, ⟨w', hw', rfl⟩, e'⟩ :=
    h.superset (mem_image_of_mem g (mem_closedBall_zero_iff.2 hw.le))
  obtain rfl := hi (e'.trans e)
  refine ⟨w', hw', rfl, fun v hv => ?_⟩
  obtain ⟨u, hu⟩ := (hf.comp hA hi hd).range_fderiv_subset hg
    (by rw [image_comp]; exact h.superset) hw hw' e hv
  rw [fderiv_comp _ (hA.differentiable (by simp) _) (hf.contDiff.differentiable (by simp) _)] at hu
  exact ⟨u, hd _ hu⟩

namespace CubeTangle

variable {X Y X₁ Y₁ X₂ Y₂ : Finset ℝ} {K : CubeTangle X Y} {K₁ : CubeTangle X₁ Y₁}
  {K₂ : CubeTangle X₂ Y₂} {A₁ A₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem isDiskEmbedding (K : CubeTangle X Y) (i : Fin K.dots) :
    IsDiskEmbedding (K.toKirbyTangle.disk i) := by
  obtain ⟨h1, h2, h3, -⟩ := K.toKirbyTangle.areSpanningDisks
  exact ⟨h1 i, fun w hw w' hw' e => (h2 i i w hw w' hw' e).2, fun w hw => (h3 i w hw).1⟩

/-- An interior point of a horizontal disk has horizontal tangent vectors only. -/
theorem notMem_range_fderiv_disk {i : Fin K.dots} {w : ℂ} (hw : ‖w‖ < 1) {v : ℝ × ℝ × ℝ}
    (hv : v.2.2 ≠ 0) (h : ∀ q ∈ K.toKirbyTangle.disk i '' closedBall 0 1,
      q.2.2 = (K.toKirbyTangle.disk i w).2.2) :
    v ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w) := by
  rintro ⟨u, rfl⟩
  refine hv ?_
  have h1 : HasFDerivAt (fun z => (K.toKirbyTangle.disk i z).2.2) _ w :=
    (((K.isDiskEmbedding i).contDiff.differentiable (by simp) w).hasFDerivAt).snd.snd
  have h2 : (fun z => (K.toKirbyTangle.disk i z).2.2) =ᶠ[nhds w] fun _ =>
      (K.toKirbyTangle.disk i w).2.2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with z hz
    exact h _ (mem_image_of_mem _ (ball_subset_closedBall hz))
  exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const _ w).congr_of_eventuallyEq h2)) u

/-- **The dotted unknots are the rims of the disks.** -/
theorem dotted_eq (K : CubeTangle X Y) : K.dotted = ⋃ Δ ∈ K.disks, rim Δ := by
  simp only [disks, biUnion_range, dotted, rim_image_closedBall (K.isDiskEmbedding _)]

/-- Dotted unknots whose disks are carried by a map of space are carried by it. -/
theorem dotted_eq_image (hA : ContDiff ℝ ∞ A) (hi : Injective A)
    (hd : ∀ p, Injective (fderiv ℝ A p)) (h : K.disks = (A '' ·) '' K₁.disks) :
    K.dotted = A '' K₁.dotted := by
  rw [dotted_eq, h, biUnion_image, disks, biUnion_range, dotted, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← image_comp, rim_image_closedBall ((K₁.isDiskEmbedding i).comp hA hi hd), image_comp]

/-- Dotted unknots whose disks are carried by two maps of space are carried by them. -/
theorem dotted_eq_union (hA₁ : ContDiff ℝ ∞ A₁) (hi₁ : Injective A₁)
    (hd₁ : ∀ p, Injective (fderiv ℝ A₁ p)) (hA₂ : ContDiff ℝ ∞ A₂) (hi₂ : Injective A₂)
    (hd₂ : ∀ p, Injective (fderiv ℝ A₂ p))
    (h : K.disks = (A₁ '' ·) '' K₁.disks ∪ (A₂ '' ·) '' K₂.disks) :
    K.dotted = A₁ '' K₁.dotted ∪ A₂ '' K₂.dotted := by
  have key : ∀ {X₁ Y₁ : Finset ℝ} (K₁ : CubeTangle X₁ Y₁) {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
      ContDiff ℝ ∞ A → Injective A → (∀ p, Injective (fderiv ℝ A p)) →
        ⋃ Δ ∈ (A '' ·) '' K₁.disks, rim Δ = A '' K₁.dotted := by
    intro _ _ K₁ A hA hi hd
    rw [biUnion_image, disks, biUnion_range, dotted, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← image_comp, rim_image_closedBall ((K₁.isDiskEmbedding i).comp hA hi hd), image_comp]
  rw [dotted_eq, h, biUnion_union, key K₁ hA₁ hi₁ hd₁, key K₂ hA₂ hi₂ hd₂]

end CubeTangle

end Kirby

end
