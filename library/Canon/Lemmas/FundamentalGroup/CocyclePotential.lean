/-
Cocycles that are trivial along a map.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Potentials of cocycles along maps

A cocycle on the paths of a space may become the increment of a function along a map to this space.
This is so if it is trivial on the images of the loops.

## Main definition

* `VanKampen.IsPotentialAlong Φ f t`: along the map `f` the cocycle `Φ` is the increment of `t`.

## Main results

* `VanKampen.IsCocycleOn.exists_isPotentialAlong`: the potential of a cocycle that is trivial on
  loops.
* `VanKampen.IsPotentialAlong.of_homotopy`: potentials along homotopic maps.
* `VanKampen.IsCocycleOn.isPotentialAlong_of_cover`,
  `VanKampen.IsCocycleOn.exists_isPotentialAlong_of_isEmbedding`: potentials may be checked locally
  and glued.
-/

open Set Topology unitInterval

namespace VanKampen

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {H : Type*} [Group H]
  {Φ : ∀ a b : X, Path a b → H} {f g : C(Y, X)} {t : Y → H}

/-- Along the map `f` the cocycle `Φ` is the increment of the function `t`. -/
def IsPotentialAlong (Φ : ∀ a b : X, Path a b → H) (f : C(Y, X)) (t : Y → H) : Prop :=
  ∀ {a b : Y} (p : Path a b), Φ _ _ (p.map f.continuous) = (t a)⁻¹ * t b

/-- A cocycle with a potential is trivial on loops. -/
theorem IsPotentialAlong.circleLoop_eq_one (h : IsPotentialAlong Φ f t) (c : C(Circle, Y)) :
    Φ _ _ (FundamentalGroup.circleLoop (f.comp c)) = 1 :=
  (h (FundamentalGroup.circleLoop c)).trans (inv_mul_cancel _)

/-- The potential along a composition. -/
theorem IsPotentialAlong.comp (h : IsPotentialAlong Φ f t) {Z : Type*} [TopologicalSpace Z]
    (k : C(Z, Y)) : IsPotentialAlong Φ (f.comp k) (t ∘ k) :=
  fun p => h (p.map k.continuous)

/-- A cocycle has the same value on homotopic paths. -/
theorem IsCocycleOn.eq_of_homotopic (hΦ : IsCocycleOn univ Φ) {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : Φ _ _ p = Φ _ _ q :=
  hΦ.2 p q (fun _ => mem_univ _) (fun _ => mem_univ _)
    (h.map ⟨fun x => (⟨x, mem_univ x⟩ : (univ : Set X)), by fun_prop⟩)

/-- **Potentials along homotopic maps.** -/
theorem IsPotentialAlong.of_homotopy (hΦ : IsCocycleOn univ Φ) (h : IsPotentialAlong Φ f t)
    (F : f.Homotopy g) : IsPotentialAlong Φ g fun y => t y * Φ _ _ (F.evalAt y) := by
  intro a b p
  have h1 := hΦ.eq_of_homotopic (Path.Homotopic.map_trans_evalAt F p)
  rw [hΦ.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _),
    hΦ.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _), h] at h1
  rw [← inv_mul_eq_iff_eq_mul.2 h1]
  group

/-- **A cocycle that is trivial on loops has a potential.** -/
theorem IsCocycleOn.exists_isPotentialAlong (hΦ : IsCocycleOn univ Φ)
    (h : ∀ c : C(Circle, Y), Φ _ _ (FundamentalGroup.circleLoop (f.comp c)) = 1) :
    ∃ t, IsPotentialAlong Φ f t := by
  obtain ⟨t, ht⟩ := (hΦ.comap f.continuous).exists_potential_of_loops fun p _ => by
    obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap p
    rw [← h c]
    exact congr_of_forall_eq Φ _ _ fun t => congrArg f (hc t).symm
  exact ⟨t, fun p => ht p fun _ => mem_univ _⟩

/-- **Potentials may be checked locally.** -/
theorem IsCocycleOn.isPotentialAlong_of_cover (hΦ : IsCocycleOn univ Φ) {ι : Type*}
    {W : ι → Set Y} (hW : ∀ i, IsOpen (W i)) (hWu : ∀ y, ∃ i, y ∈ W i)
    (h : ∀ i {a b : Y} (p : Path a b), (∀ τ, p τ ∈ W i) →
      Φ _ _ (p.map f.continuous) = (t a)⁻¹ * t b) : IsPotentialAlong Φ f t := fun p =>
  IsCocycleOn.eq_of_forall_mem hW (hΦ.comap f.continuous) (isCocycleOn_increment univ t)
    (fun y _ => mem_iUnion.2 (hWu y)) (fun i _ _ p _ hp => h i p hp) p fun _ => mem_univ _

/-- **Potentials may be glued**: from a potential along the restriction of the map to an embedded
space `Z` and one on the paths inside an open set `W`, if each point off `W` is inside of `Z`. -/
theorem IsCocycleOn.exists_isPotentialAlong_of_isEmbedding (hΦ : IsCocycleOn univ Φ) {Z : Type*}
    [TopologicalSpace Z] {m : C(Z, Y)} (hm : IsEmbedding m) {W : Set Y} (hW : IsOpen W)
    (hWm : ∀ y ∉ W, range m ∈ 𝓝 y) {t₁ : Y → H} {t₂ : Z → H}
    (h₁ : ∀ {a b : Y} (p : Path a b), (∀ τ, p τ ∈ W) →
      Φ _ _ (p.map f.continuous) = (t₁ a)⁻¹ * t₁ b) (h₂ : IsPotentialAlong Φ (f.comp m) t₂)
    (h : ∀ z, m z ∈ W → t₁ (m z) = t₂ z) : ∃ t, IsPotentialAlong Φ f t := by
  have ht₁ : ∀ y ∈ W, Function.extend m t₂ t₁ y = t₁ y := fun y hy => by
    by_cases hy' : ∃ z, m z = y
    · obtain ⟨z, rfl⟩ := hy'
      rw [hm.injective.extend_apply, h z hy]
    · exact Function.extend_apply' _ _ _ hy'
  refine ⟨Function.extend m t₂ t₁, hΦ.isPotentialAlong_of_cover (ι := Bool)
    (W := fun b => if b then W else interior (range m)) (fun b => ?_) (fun y => ?_)
    fun b a a' p hp => ?_⟩
  · cases b
    exacts [isOpen_interior, hW]
  · by_cases hy : y ∈ W
    exacts [⟨true, hy⟩, ⟨false, mem_interior_iff_mem_nhds.2 (hWm y hy)⟩]
  · cases b
    · -- a path in the embedded space
      have hp' (τ) : p τ ∈ range m := interior_subset (hp τ)
      have he (y : range m) : m (hm.toHomeomorph.symm y) = y :=
        congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply y)
      have h3 (y : range m) : Function.extend m t₂ t₁ y = t₂ (hm.toHomeomorph.symm y) := by
        conv_lhs => rw [← he y, hm.injective.extend_apply]
      refine (congr_of_forall_eq Φ _ _ fun τ => ?_).trans ((h₂ ((p.subtypeMk hp').map
        hm.toHomeomorph.symm.continuous)).trans (congrArg₂ (fun x y => x⁻¹ * y) (h3 _) (h3 _)).symm)
      exact congrArg f (he ⟨p τ, hp' τ⟩).symm
    · rw [h₁ p hp, ht₁ a (by simpa using hp 0), ht₁ a' (by simpa using hp 1)]

end VanKampen
