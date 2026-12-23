import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.MullerPosition.ShadowPosition
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Generic shadows of a tangle and generic immersions

The cores of a tangle over a surface `S` are `n` closed curves and `m` arcs, parametrised by the
line and by `[0, 1]`.  `Skein.KRel.IsGenericShadows` asks their shadows on `S` to be immersed, to
meet at inner parameters only transversally, and to have no triple point there.  The inner
parameters form a one-dimensional manifold `M` without boundary, the disjoint union of `n` circles
and `m` open intervals, and their shadows define a map of `M` into a surface `T` without boundary,
an open piece of `S`.  The shadows are generic exactly when this map is a generic immersion in the
official sense `IsGenericImmersion` and the arcs do not stand still at their ends.

## Main results

* `Published2.Links.GenericShadows.isGenericShadows_iff`
* `Published2.Links.GenericShadows.isGenericShadows_closed_iff`: one closed curve.
-/

open Set Function Filter Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.GenericShadows

/-- In the plane two vectors are independent exactly when their lines span. -/
theorem linearIndependent_pair_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![u, v] ↔ Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v} = ⊤ := by
  have h : Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v} =
      Submodule.span ℝ (range ![u, v]) := by
    rw [← Submodule.span_union, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      union_empty]
  rw [h]
  exact ⟨fun hl => hl.span_eq_top_of_card_eq_finrank (by simp),
    fun ht => linearIndependent_of_top_le_span_of_card_eq_finrank ht.ge (by simp)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]

/-- A map into an open piece of a surface is smooth where its composites with a parameter of the
source and with the inclusion are. -/
theorem contMDiffAt_of_comp {ι : T → S} (hι : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ι)
    (hinj : Injective ι) {f : M → T} {q : ℝ → M} {g : ℝ → S} {s : ℝ}
    (hq : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡 1) ∞ q s) (hg : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ g s)
    (hf : ∀ᶠ t in 𝓝 s, ι (f (q t)) = g t) : ContMDiffAt (𝓡 1) (𝓡 2) ∞ f (q s) := by
  have hs : hq.localInverse (q s) = s := hq.localInverse_left_inv hq.localInverse_mem_target
  have hι' := hι (f (q s))
  have hfs : ι (f (q s)) = g s := hf.self_of_nhds
  have h1 : ContMDiffAt (𝓡 1) (𝓡∂ 2) ∞ (g ∘ hq.localInverse) (q s) :=
    ContMDiffAt.comp (q s) (by rwa [hs]) hq.localInverse_contMDiffAt
  have h2 : ContMDiffAt (𝓡 1) (𝓡 2) ∞ (hι'.localInverse ∘ g ∘ hq.localInverse) (q s) := by
    refine ContMDiffAt.comp (q s) ?_ h1
    rw [comp_apply, hs, ← hfs]
    exact hι'.localInverse_contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  have h3 : Tendsto hq.localInverse (𝓝 (q s)) (𝓝 s) := by
    have := hq.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [hs] at this
  have h4 : Tendsto (g ∘ hq.localInverse) (𝓝 (q s)) (𝓝 (ι (f (q s)))) := by
    have := h1.continuousAt.tendsto
    rwa [comp_apply, hs, ← hfs] at this
  filter_upwards [h3.eventually hf, hq.localInverse_eventuallyEq_right,
    h4.eventually (hι'.localInverse_open_source.mem_nhds hι'.localInverse_mem_source)]
    with y hy hy' hyg
  have hqy : q (hq.localInverse y) = y := hy'
  rw [hqy] at hy
  apply hinj
  rw [hy]
  exact (hι'.localInverse_right_inv hyg).symm

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Generic shadows are generic immersions.**  Let the shadows of the cores `c`, `a` be smooth,
let `M` be the manifold of their inner parameters, where the parameters `s` and `s + 1` of a closed
core are one point, and let `f` be the map of `M` that the shadows define, into an open piece `T` of
the surface that is a surface without boundary.  Then the shadows are generic exactly when `f` is
a generic immersion and the arcs are immersed at their ends. -/
theorem isGenericShadows_iff {ι : T → S} (hι : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ι)
    (hinj : Injective ι)
    (hca : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (coreShadow c a k) (coreDom (n := n) (m := m) k))
    {q : Fin n ⊕ Fin m → ℝ → M}
    (hq : ∀ k, ∀ s ∈ innerDom k, IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡 1) ∞ (q k) s)
    (hcover : ∀ x, ∃ k, ∃ s ∈ innerDom k, q k s = x)
    (hsep : ∀ k k', ∀ s ∈ innerDom k, ∀ s' ∈ innerDom k', q k s = q k' s' ↔ SameParam k k' s s')
    {f : M → T} (hf : ∀ k, ∀ s ∈ innerDom k, ι (f (q k s)) = coreShadow c a k s) :
    IsGenericShadows c a ↔ IsGenericImmersion f ∧
      ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), shadowDeriv c a (Sum.inr j) t ≠ 0 := by
  -- the map is smooth
  have hgs : ∀ k, ∀ s ∈ innerDom k, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (coreShadow c a k) s :=
    fun k s hs => (hca k s (innerDom_subset k hs)).contMDiffAt
      (mem_of_superset ((isOpen_innerDom k).mem_nhds hs) (innerDom_subset k))
  have hev : ∀ k, ∀ s ∈ innerDom k, ∀ᶠ t in 𝓝 s, ι (f (q k t)) = coreShadow c a k t :=
    fun k s hs => mem_of_superset ((isOpen_innerDom k).mem_nhds hs) fun t ht => hf k t ht
  have hfs : ∀ k, ∀ s ∈ innerDom k, ContMDiffAt (𝓡 1) (𝓡 2) ∞ f (q k s) := fun k s hs =>
    contMDiffAt_of_comp hι hinj (hq k s hs) (hgs k s hs) (hev k s hs)
  -- the velocity of a parameter, of its image and of its shadow
  let L : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
    mfderiv (𝓡 2) (𝓡∂ 2) ι x
  let D : M → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
    mfderiv (𝓡 1) (𝓡 2) f x
  let v : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 1) := fun k s =>
    mfderiv 𝓘(ℝ) (𝓡 1) (q k) s (1 : ℝ)
  have hL : ∀ x, Injective (L x) := fun x =>
    (hι.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hv : ∀ k, ∀ s ∈ innerDom k, Submodule.span ℝ {v k s} = ⊤ := fun k s hs => by
    refine (finrank_eq_one_iff_of_nonzero (v k s) fun h => one_ne_zero (α := ℝ) ?_).1 (by simp)
    exact ((hq k s hs).mfderivToContinuousLinearEquiv (by simp)).injective
      (h.trans (map_zero _).symm)
  have hvel : ∀ k, ∀ s ∈ innerDom k,
      shadowDeriv c a k s = L (f (q k s)) (D (q k s) (v k s)) := fun k s hs => by
    have h1 : MDifferentiableAt (𝓡 1) (𝓡 2) f (q k s) := (hfs k s hs).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (q k) s := (hq k s hs).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) ι (f (q k s)) := (hι _).mdifferentiableAt (by simp)
    have h := (h3.hasMFDerivAt.comp s (h1.hasMFDerivAt.comp s h2.hasMFDerivAt)
      ).congr_of_eventuallyEq ((hev k s hs).mono fun t ht => ht.symm)
    rw [shadowDeriv, mfderivWithin_of_mem_nhds
      (mem_of_superset ((isOpen_innerDom k).mem_nhds hs) (innerDom_subset k)), h.mfderiv]
    rfl
  have hrange : ∀ k, ∀ s ∈ innerDom k,
      LinearMap.range (D (q k s)).toLinearMap = Submodule.span ℝ {D (q k s) (v k s)} :=
    fun k s hs => by
      rw [LinearMap.range_eq_map, ← hv k s hs, Submodule.map_span, image_singleton]
      rfl
  have hinjD : ∀ k, ∀ s ∈ innerDom k, Injective (D (q k s)) ↔ shadowDeriv c a k s ≠ 0 :=
    fun k s hs => by
      have hv0 : v k s ≠ 0 := fun h => by
        have h1 := hv k s hs
        rw [h, Submodule.span_zero_singleton] at h1
        exact bot_ne_top h1
      rw [hvel k s hs, Ne, map_eq_zero_iff _ (hL _), ← Ne]
      refine ⟨fun h => (map_ne_zero_iff _ h).2 hv0, fun h => ?_⟩
      refine (injective_iff_map_eq_zero (D (q k s))).2 fun w hw => ?_
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ((hv k s hs).ge (Submodule.mem_top (x := w)))
      rw [map_smul, smul_eq_zero] at hw
      rw [hw.resolve_right h, zero_smul]
  have hpair : ∀ k k', ∀ s ∈ innerDom k, ∀ s' ∈ innerDom k', f (q k s) = f (q k' s') →
      (LinearIndependent ℝ ![shadowDeriv c a k s, shadowDeriv c a k' s'] ↔
        LinearMap.range (D (q k s)).toLinearMap ⊔ LinearMap.range (D (q k' s')).toLinearMap = ⊤) :=
    fun k k' s hs s' hs' h => by
      have he : ![L (f (q k s)) (D (q k s) (v k s)), L (f (q k s)) (D (q k' s') (v k' s'))] =
          (L (f (q k s))).toLinearMap ∘ ![D (q k s) (v k s), D (q k' s') (v k' s')] :=
        funext fun i => by fin_cases i <;> rfl
      rw [hrange k s hs, hrange k' s' hs', ← linearIndependent_pair_iff, hvel k s hs,
        hvel k' s' hs', ← h, he, LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.2 (hL _))]
  have hshadow : ∀ k k', ∀ s ∈ innerDom k, ∀ s' ∈ innerDom k',
      coreShadow c a k s = coreShadow c a k' s' ↔ f (q k s) = f (q k' s') :=
    fun k k' s hs s' hs' => by rw [← hf k s hs, ← hf k' s' hs', hinj.eq_iff]
  constructor
  · intro h
    refine ⟨⟨fun x => ?_, fun x => ?_, fun p => ?_, fun x y hxy hxy' => ?_⟩, fun j t ht =>
      h.immersed (Sum.inr j) t (by rcases ht with rfl | rfl <;> simp)⟩
    · obtain ⟨k, s, hs, rfl⟩ := hcover x
      exact hfs k s hs
    · obtain ⟨k, s, hs, rfl⟩ := hcover x
      exact (hinjD k s hs).2 (h.immersed k s (innerDom_subset k hs))
    · by_contra! hlt
      obtain ⟨t, ht, ht3⟩ := exists_subset_encard_eq (k := 2 + 1) (Order.add_one_le_of_lt hlt)
      rw [two_add_one_eq_three] at ht3
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 ht3
      obtain ⟨k, s, hs, rfl⟩ := hcover x
      obtain ⟨k', s', hs', rfl⟩ := hcover y
      obtain ⟨k'', s'', hs'', rfl⟩ := hcover z
      have hx : f (q k s) = p := ht (by simp)
      have hy : f (q k' s') = p := ht (by simp)
      have hz : f (q k'' s'') = p := ht (by simp)
      rcases h.noTriple k k' k'' s hs s' hs' s'' hs''
        ((hshadow k k' s hs s' hs').2 (hx.trans hy.symm))
        ((hshadow k' k'' s' hs' s'' hs'').2 (hy.trans hz.symm)) with h1 | h1 | h1
      · exact hxy ((hsep k k' s hs s' hs').2 h1)
      · exact hyz ((hsep k' k'' s' hs' s'' hs'').2 h1)
      · exact hxz ((hsep k k'' s hs s'' hs'').2 h1)
    · obtain ⟨k, s, hs, rfl⟩ := hcover x
      obtain ⟨k', s', hs', rfl⟩ := hcover y
      exact (hpair k k' s hs s' hs' hxy').1 (h.transverse k k' s hs s' hs'
        ((hshadow k k' s hs s' hs').2 hxy') fun h1 => hxy ((hsep k k' s hs s' hs').2 h1))
  · rintro ⟨h, hend⟩
    refine ⟨fun k s hs => ?_, fun k k' s hs s' hs' he hne => ?_,
      fun k k' k'' s hs s' hs' s'' hs'' he he' => ?_⟩
    · rcases mem_innerDom_or_exists hs with hs' | ⟨j, b, rfl, rfl⟩
      · exact (hinjD k s hs').1 (h.injective_mfderiv _)
      · exact hend j _ (by cases b <;> simp)
    · have hff := (hshadow k k' s hs s' hs').1 he
      exact (hpair k k' s hs s' hs' hff).2 (h.transverse _ _
        (fun h1 => hne ((hsep k k' s hs s' hs').1 h1)) hff)
    · by_contra! hne
      have h1 := (hshadow k k' s hs s' hs').1 he
      have h2 := (hshadow k' k'' s' hs' s'' hs'').1 he'
      have h3 : ({q k s, q k' s', q k'' s''} : Set M).encard = 3 :=
        encard_eq_three.2 ⟨_, _, _, fun h4 => hne.1 ((hsep k k' s hs s' hs').1 h4),
          fun h4 => hne.2.2 ((hsep k k'' s hs s'' hs'').1 h4),
          fun h4 => hne.2.1 ((hsep k' k'' s' hs' s'' hs'').1 h4), rfl⟩
      have h4 : ({q k s, q k' s', q k'' s''} : Set M) ⊆ f ⁻¹' {f (q k s)} := by
        rintro x (rfl | rfl | rfl)
        exacts [rfl, h1.symm, (h1.trans h2).symm]
      have h5 := (encard_le_encard h4).trans (h.encard_fiber_le _)
      rw [h3] at h5
      exact absurd h5 (by norm_num)

/-- **The case of one closed curve.**  The shadow of a closed core is generic exactly when the map
of the circle that it defines is a generic immersion. -/
theorem isGenericShadows_closed_iff {ι : T → S} (hι : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ι)
    (hinj : Injective ι) {c : ℝ × ℝ → S × ℝ}
    (hc : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun s : ℝ => (c (s, 0)).1) {f : Circle → T}
    (hf : ∀ s : ℝ, ι (f (Circle.exp (2 * Real.pi * s))) = (c (s, 0)).1) :
    IsGenericShadows (fun _ : Fin 1 => c) (Fin.elim0 : Fin 0 → ℝ × ℝ → S × ℝ) ↔
      IsGenericImmersion f := by
  have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  rw [isGenericShadows_iff (q := fun _ s => Circle.exp (2 * Real.pi * s)) (f := f) hι hinj
    (fun k => ?_) (fun k s _ => Manifold.isLocalDiffeomorph_circleExp_mul hπ s) (fun x => ?_)
    (fun k k' s _ s' _ => ?_) fun k s _ => ?_]
  · exact and_iff_left fun j => j.elim0
  · rcases k with i | j
    · exact hc.contMDiffOn
    · exact j.elim0
  · refine ⟨Sum.inl 0, (x : ℂ).arg / (2 * Real.pi), mem_univ _, ?_⟩
    rw [mul_div_cancel₀ _ hπ, Circle.exp_arg]
  · have hk : k = k' := by
      rcases k with i | j
      · rcases k' with i' | j'
        · rw [Subsingleton.elim i i']
        · exact j'.elim0
      · exact j.elim0
    have hk' : k.isLeft := by
      rcases k with i | j
      · rfl
      · exact j.elim0
    rw [Circle.exp_eq_exp]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨hk, Or.inr ⟨hk', -z, ?_⟩⟩
      have : 2 * Real.pi * s' = 2 * Real.pi * (s + ((-z : ℤ) : ℝ)) := by push_cast; linarith
      exact mul_left_cancel₀ hπ this
    · rintro ⟨-, rfl | ⟨-, z, rfl⟩⟩
      · exact ⟨0, by simp⟩
      · exact ⟨-z, by push_cast; ring⟩
  · rcases k with i | j
    · exact hf s
    · exact j.elim0

end Published2.Links.GenericShadows
