/-
Maps of 4-manifolds with 2-handles induced by maps of the 4-manifolds without them.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Attachment

/-!
# Functoriality of the attachment of 2-handles

Let `X` and `Y` arise from `B` and `C` by attaching 2-handles, and let an injective local
diffeomorphism `ι` of `B` into `C` carry half tubes to half tubes, near their cores.  Then `ι`
extends over the handles to an injective local diffeomorphism of `X` into `Y`.  So the 4-manifold
with the handles depends only on the 4-manifold without them and on the half tubes near their cores.

## Main results

* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_map`: the extension.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_diffeomorph`: it is a diffeomorphism
  when `ι` is one and all half tubes of `Y` are images.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.preserves`: it preserves orientation when `ι`
  does.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- Off the cocore a point of a handle is a point of the old manifold. -/
theorem handle_eq_of_ne_zero (hX : IsTwoHandleAttachment T f h) {a : ℂ} (ha : a ≠ 0) (i : Fin n)
    (v : Kirby.UnknotZeroTrace.Disc) :
    h i (a, v) = f (T i (Circle.exp a.arg, bowl ‖a‖ v.val)) := by
  rw [← hX.handle_eq i _ _ v (norm_pos_iff.2 ha), Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- Every point of `X` is a point of `B` off the attaching circles or lies on a cocore. -/
theorem exists_eq (hX : IsTwoHandleAttachment T f h) (x : X) :
    (∃ b ∉ attachingCircles T, f b = x) ∨ ∃ i v, h i (0, v) = x := by
  by_cases hx : x ∈ f '' (attachingCircles T)ᶜ
  · exact Or.inl hx
  · exact Or.inr (hX.compl_image.le hx)

/-- The points of `B` off the attaching circles do not lie on the cocores. -/
theorem handle_zero_ne (hX : IsTwoHandleAttachment T f h) {b : B} (hb : b ∉ attachingCircles T)
    (i : Fin n) (v : Kirby.UnknotZeroTrace.Disc) : h i (0, v) ≠ f b := fun e =>
  hX.compl_image.ge ⟨i, v, rfl⟩ ⟨b, hb, e.symm⟩

variable {C : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 4) C]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] {m : ℕ}
  {S : Fin m → Circle × EuclideanHalfSpace 3 → C} {f' : C → Y}
  {h' : Fin m → ℂ × Kirby.UnknotZeroTrace.Disc → Y}

/-- **Functoriality.**  An injective local diffeomorphism `ι` of `B` into `C` that carries the half
tubes of `X` to half tubes of `Y`, near their cores, and meets no other attaching circle extends
over the handles. -/
theorem exists_map [T2Space B] (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h)
    (hY : IsTwoHandleAttachment S f' h') {ι : B → C}
    (hι : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι) (hinj : Injective ι) {e : Fin n → Fin m}
    (he : Injective e) {ε : ℝ} (hε : 0 < ε)
    (hTS : ∀ i u w, ‖w.1‖ < ε → ι (T i (u, w)) = S (e i) (u, w))
    (hoff : ∀ b, ι b ∈ attachingCircles S → b ∈ attachingCircles T) :
    ∃ g : X → Y, IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧
      (∀ b ∉ attachingCircles T, g (f b) = f' (ι b)) ∧
      ∀ i a v, ‖a‖ < ε → g (h i (a, v)) = h' (e i) (a, v) := by
  have key : ∀ x, ∃ y, (∀ b ∉ attachingCircles T, f b = x → f' (ι b) = y) ∧
      ∀ i v, h i (0, v) = x → h' (e i) (0, v) = y := by
    intro x
    obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
    · refine ⟨f' (ι b), fun b' hb' hbb => ?_, fun i v hv => absurd hv (hX.handle_zero_ne hb i v)⟩
      rw [hX.injOn hb' hb hbb]
    · refine ⟨h' (e i) (0, v), fun b hb hbv => absurd hbv.symm (hX.handle_zero_ne hb i v),
        fun j w hjw => ?_⟩
      obtain ⟨rfl, rfl⟩ := hX.cocore_injective _ _ _ _ hjw
      rfl
  choose g hgf hgh using key
  have hgf' : ∀ b ∉ attachingCircles T, g (f b) = f' (ι b) := fun b hb => (hgf _ b hb rfl).symm
  have hgh' : ∀ i a v, ‖a‖ < ε → g (h i (a, v)) = h' (e i) (a, v) := by
    intro i a v ha
    by_cases h0 : a = 0
    · rw [h0]
      exact (hgh _ i v rfl).symm
    · have hb : ‖(bowl ‖a‖ v.val).1‖ = ‖a‖ := by rw [norm_bowl, abs_norm]
      rw [hX.handle_eq_of_ne_zero h0, hY.handle_eq_of_ne_zero h0, hgf', hTS _ _ _ (by rwa [hb])]
      rw [hT.apply_mem_attachingCircles_iff, ← norm_eq_zero, hb, norm_eq_zero]
      exact h0
  have hoff' : ∀ b ∉ attachingCircles T, ι b ∉ attachingCircles S := fun b hb h => hb (hoff b h)
  refine ⟨g, fun x => ?_, fun x y hxy => ?_, hgf', hgh'⟩
  · obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hX.isLocalDiffeomorphAt b hb)
        ((hι b).comp _ _ (hY.isLocalDiffeomorphAt _ (hoff' b hb))) ?_
      filter_upwards [hT.isClosed_attachingCircles.isOpen_compl.mem_nhds hb] with b' hb'
      exact hgf' b' hb'
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (hX.handle_isLocalDiffeomorph i (0, v)) (hY.handle_isLocalDiffeomorph (e i) (0, v)) ?_
      have : ∀ᶠ q : ℂ × Kirby.UnknotZeroTrace.Disc in 𝓝 (0, v), ‖q.1‖ < ε :=
        (continuous_fst.norm.tendsto _).eventually_lt_const (by simpa using hε)
      filter_upwards [this] with q hq
      exact hgh' i q.1 q.2 hq
  · have h0 : ‖(0 : ℂ)‖ < ε := by rwa [norm_zero]
    obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x <;>
      obtain ⟨b', hb', rfl⟩ | ⟨j, w, rfl⟩ := hX.exists_eq y
    · rw [hgf' b hb, hgf' b' hb'] at hxy
      rw [hinj (hY.injOn (hoff' b hb) (hoff' b' hb') hxy)]
    · rw [hgf' b hb, hgh' j 0 w h0] at hxy
      exact absurd hxy.symm (hY.handle_zero_ne (hoff' b hb) _ _)
    · rw [hgf' b' hb', hgh' i 0 v h0] at hxy
      exact absurd hxy (hY.handle_zero_ne (hoff' b' hb') _ _)
    · rw [hgh' i 0 v h0, hgh' j 0 w h0] at hxy
      obtain ⟨h1, rfl⟩ := hY.cocore_injective _ _ _ _ hxy
      rw [he h1]

/-- **Functoriality for diffeomorphisms.**  The 4-manifold with 2-handles depends only on the
4-manifold without them and on the half tubes near their cores. -/
theorem exists_diffeomorph [T2Space B] (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h)
    (hY : IsTwoHandleAttachment S f' h') (ι : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ C) (e : Fin n ≃ Fin m) {ε : ℝ}
    (hε : 0 < ε) (hTS : ∀ i u w, ‖w.1‖ < ε → ι (T i (u, w)) = S (e i) (u, w)) :
    ∃ Φ : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y, (∀ b ∉ attachingCircles T, Φ (f b) = f' (ι b)) ∧
      ∀ i a v, ‖a‖ < ε → Φ (h i (a, v)) = h' (e i) (a, v) := by
  have h0 : ‖(⟨0, le_rfl⟩ : EuclideanHalfSpace 3).1‖ < ε := by rwa [norm_zero]
  have hmem : ∀ b, ι b ∈ attachingCircles S ↔ b ∈ attachingCircles T := by
    refine fun b => ⟨?_, ?_⟩
    · rintro ⟨j, u, hj⟩
      exact ⟨e.symm j, u, ι.injective ((hTS _ _ _ h0).trans (by rwa [e.apply_symm_apply]))⟩
    · rintro ⟨i, u, rfl⟩
      exact ⟨e i, u, (hTS i u _ h0).symm⟩
  obtain ⟨g, hg, hinj, hgf, hgh⟩ := exists_map hT hX hY ι.isLocalDiffeomorph ι.injective
    e.injective hε hTS fun b => (hmem b).1
  refine ⟨hg.diffeomorphOfBijective ⟨hinj, fun y => ?_⟩, hgf, hgh⟩
  obtain ⟨c, hc, rfl⟩ | ⟨j, v, rfl⟩ := hY.exists_eq y
  · rw [← ι.apply_symm_apply c, hmem] at hc
    exact ⟨f (ι.symm c), by rw [hgf _ hc, ι.apply_symm_apply]⟩
  · exact ⟨h (e.symm j) (0, v), by rw [hgh _ _ _ (by rwa [norm_zero]), e.apply_symm_apply]⟩

/-- The old manifold without the attaching circles is dense in the new one. -/
theorem dense_image (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h) :
    Dense (f '' (attachingCircles T)ᶜ) := by
  intro x
  obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
  · exact subset_closure ⟨b, hb, rfl⟩
  · have hc : Continuous fun a : ℂ => h i (a, v) :=
      (hX.handle_isLocalDiffeomorph i).contMDiff.continuous.comp (by fun_prop)
    refine map_mem_closure (f := fun a : ℂ => h i (a, v)) hc (dense_compl_singleton (0 : ℂ) 0)
      fun a ha => ?_
    refine ⟨_, ?_, (hX.handle_eq_of_ne_zero ha i v).symm⟩
    rw [mem_compl_iff, hT.apply_mem_attachingCircles_iff, ← norm_eq_zero, norm_bowl, abs_norm,
      norm_eq_zero]
    exact ha

/-- The extension over the handles preserves orientation. -/
theorem preserves [T2Space B] [IsManifold (𝓡∂ 4) 1 B] [IsManifold (𝓡∂ 4) 1 X]
    [IsManifold (𝓡∂ 4) 1 C] [IsManifold (𝓡∂ 4) 1 Y] {o : Manifold.Orientation (𝓡∂ 4) B}
    {oX : Manifold.Orientation (𝓡∂ 4) X} {o' : Manifold.Orientation (𝓡∂ 4) C}
    {oY : Manifold.Orientation (𝓡∂ 4) Y} (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) (hY : IsTwoHandleAttachment S f' h')
    (ho : ∀ b ∉ attachingCircles T, o.PreservesAt oX f b)
    (ho' : ∀ c ∉ attachingCircles S, o'.PreservesAt oY f' c) {ι : B → C}
    (hι : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι) (hιo : o.Preserves o' ι)
    (hoff : ∀ b, ι b ∈ attachingCircles S → b ∈ attachingCircles T) {g : X → Y}
    (hg : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g)
    (hgf : ∀ b ∉ attachingCircles T, g (f b) = f' (ι b)) : oX.Preserves oY g := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  intro x
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hg x)
    (closure_mono ?_ (hX.dense_image hT x))
  rintro _ ⟨b, hb, rfl⟩
  have hb' : ι b ∉ attachingCircles S := fun h => hb (hoff b h)
  have hf := (hX.isLocalDiffeomorphAt b hb).mdifferentiableAt hn
  have hf' := (hY.isLocalDiffeomorphAt _ hb').mdifferentiableAt hn
  refine (ho b hb).of_comp_right (((ho' _ hb').comp (hιo b) hf' ((hι b).mdifferentiableAt
    hn)).congr_of_eventuallyEq ?_) ((hg _).mdifferentiableAt hn) hf
  filter_upwards [hT.isClosed_attachingCircles.isOpen_compl.mem_nhds hb] with b' hb'
  exact (hgf b' hb').symm

end FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment

end
