/-
Lifts of families of shadows to families of relative links.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Heights
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# Lifts of families of shadows

Let `P` be a subset of a surface and let the smooth family of shadows in `P` begin with a flat
relative framed link of `P × [-1, 1]`: closed bands and rectangles of the surface whose cores may
cross each other and themselves, except that a closed core does not return to its base point, that
the bands are immersed at the base points and at the ends, and that no cross field vanishes on a
core.  The shadows are lifted to heights which increase along every band, each band in an interval
of heights of its own, so the lifts are germs of relative framed links at every time.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_lift`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A **family of shadows** in `P`: the closed bands `β u` and the rectangles `α u` of the surface
may cross, but a closed core does not return to its base point, the bands are immersed there and
at the ends, the cross fields have no zero on the cores, and the ends stand still. -/
structure IsShadowFamily (P : Set F) {n m : ℕ} (β : ℝ → Fin n → ℝ × ℝ → F)
    (α : ℝ → Fin m → ℝ × ℝ → F) : Prop where
  /-- The closed bands move smoothly. -/
  contMDiff_loop : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ fun q : ℝ × ℝ × ℝ => β q.1 i q.2
  /-- The rectangles move smoothly. -/
  contMDiffOn_arc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞
    (fun q : ℝ × ℝ × ℝ => α q.1 j q.2) (univ ×ˢ bandRect)
  /-- The closed bands have period one. -/
  periodic : ∀ u i s t, β u i (s + 1, t) = β u i (s, t)
  /-- The closed cores lie in the interior. -/
  loop_mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, β u i (s, 0) ∈ interior P
  /-- A closed core passes its base point once. -/
  loop_base : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, β u i (s, 0) = β u i (0, 0) → ∃ z : ℤ, s = z
  /-- The closed bands are immersed at the base points. -/
  immersed_base : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β u i) ((0, 0) : ℝ × ℝ))
  /-- The cross fields of the closed bands have no zero on the cores. -/
  loop_field : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i (s : ℝ),
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β u i) ((s, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) ≠ 0
  /-- The inner points of the arcs lie in the interior. -/
  arc_mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, α u j (s, 0) ∈ interior P
  /-- Near the ends the rectangles run into the interior. -/
  arc_mem_near : ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect,
    (0 < p.1 ∧ p.1 < η) ∨ (1 - η < p.1 ∧ p.1 < 1) → α u j p ∈ interior P
  /-- The ends stand still. -/
  arc_end : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → α u j p = α 0 j p
  /-- The rectangles are immersed at the ends. -/
  immersed_end : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α u j) bandRect p)
  /-- The cross fields of the rectangles have no zero on the cores. -/
  arc_field : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α u j) bandRect ((s, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) ≠ 0

/-- Where two continuous maps of a compact set agree is compact. -/
theorem isCompact_setOf_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [T2Space X] {K : Set X} (hK : IsCompact K) {f g : X → Y} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) : IsCompact {x ∈ K | f x = g x} :=
  hK.of_isClosed_subset ((hf.prodMk hg).preimage_isClosed_of_isClosed hK.isClosed
    isClosed_diagonal) inter_subset_left

/-- The unit rectangle is compact. -/
theorem isCompact_rect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc

/-- The unit rectangle has unique differentials. -/
theorem uniqueDiffOn_rect : UniqueDiffOn ℝ bandRect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {P : Set F} {n m k : ℕ}
  {β : ℝ → Fin n → ℝ × ℝ → F} {α : ℝ → Fin m → ℝ × ℝ → F} {ξ : Fin k → ℝ → F × ℝ}

/-- What a flat relative framed link says about the ends of its rectangles. -/
theorem end_facts {a : Fin m → ℝ × ℝ → F} {b : Fin n → ℝ × ℝ → F}
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ (fun i q => (b i q, 0))
      (fun j q => (a j q, 0))) :
    (∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a j p ∈ P ∧ a j p ∉ interior P) ∧
      ∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, a j p = a j' p' → j = j' ∧ p = p' := by
  obtain ⟨-, -, -, -, hinj, -, hbd, -, -⟩ := h
  refine ⟨fun j p hp he => ⟨(hbd j p hp).1.1, fun hi => ?_⟩,
    fun j j' p hp p' hp' he => hinj j j' p hp p' hp' (Prod.ext he rfl)⟩
  have hmem : (a j p, (0 : ℝ)) ∈ interior (P ×ˢ Icc (-1 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hi, by norm_num, by norm_num⟩
  rcases (hbd j p hp).2.2 he with h1 | h1
  · exact h1.2 hmem
  · exact (ModelWithCorners.Boundaryless.boundary_eq_empty (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := F × ℝ)).subset h1.2 |>.elim

/-- **Near the ends and the base points the shadows are embedded**, uniformly in the time. -/
theorem exists_zone (hS : IsShadowFamily P β α)
    (hend : ∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, α 0 j p = α 0 j' p' → j = j' ∧ p = p') :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, (p.1 ≤ η ∨ 1 - η ≤ p.1) → (p'.1 ≤ η ∨ 1 - η ≤ p'.1) →
        α u j p = α u j' p' → j = j' ∧ p = p') ∧
      (∀ i s s', |s| ≤ η → |s'| ≤ η → β u i (s, 0) = β u i (s', 0) → s = s') ∧
      (∀ j, ∀ p ∈ bandRect, (p.1 ≤ η ∨ 1 - η ≤ p.1) →
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α u j) bandRect p)) ∧
      ∀ i s, |s| ≤ η →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β u i) ((s, 0) : ℝ × ℝ)) := by
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ bandRect
  have hK : IsCompact K := isCompact_Icc.prod isCompact_rect
  let d : ℝ × ℝ → ℝ := fun p => min p.1 (1 - p.1)
  have hdc : Continuous d := continuous_fst.min (continuous_const.sub continuous_fst)
  have hd0 : ∀ p ∈ bandRect, 0 ≤ d p := fun p hp => le_min hp.1.1 (sub_nonneg.2 hp.1.2)
  have hde : ∀ p ∈ bandRect, d p = 0 → p.1 = 0 ∨ p.1 = 1 :=
    fun p _ (h : min p.1 (1 - p.1) = 0) => by
    rcases min_choice p.1 (1 - p.1) with e | e <;> rw [e] at h
    · exact .inl h
    · exact .inr (by linarith)
  have hdη : ∀ (p : ℝ × ℝ) (η : ℝ), p.1 ≤ η ∨ 1 - η ≤ p.1 → d p ≤ η := fun p η h =>
    h.elim (fun h => (min_le_left _ _).trans h) fun h => (min_le_right _ _).trans (by linarith)
  -- pairs of collar points
  have harc : ∀ j j', ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ p' ∈ bandRect,
      d p + d p' ≤ η → α u j p = α u j' p' → j = j' ∧ p = p' := by
    intro j j'
    let K2 : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) := Icc 0 1 ×ˢ (bandRect ×ˢ bandRect)
    have hC := isCompact_setOf_eq (K := K2) (isCompact_Icc.prod (isCompact_rect.prod isCompact_rect))
      (f := fun x => α x.1 j x.2.1) (g := fun x => α x.1 j' x.2.2)
      ((hS.contMDiffOn_arc j).continuousOn.comp
        (continuous_fst.prodMk continuous_snd.fst).continuousOn fun x hx => ⟨mem_univ _, hx.2.1⟩)
      ((hS.contMDiffOn_arc j').continuousOn.comp
        (continuous_fst.prodMk continuous_snd.snd).continuousOn fun x hx => ⟨mem_univ _, hx.2.2⟩)
    let O : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) := {x | j = j' ∧ ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧
      InjOn (fun y : ℝ × ℝ × ℝ => (y.1, α y.1 j y.2)) (U ∩ univ ×ˢ bandRect) ∧
      (x.1, x.2.1) ∈ U ∧ (x.1, x.2.2) ∈ U}
    have hO : IsOpen O := by
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨hj, U, hU, hUi, h1, h2⟩ := hx
      filter_upwards [(hU.preimage (continuous_fst.prodMk continuous_snd.fst)).mem_nhds h1,
        (hU.preimage (continuous_fst.prodMk continuous_snd.snd)).mem_nhds h2] with y hy1 hy2
      exact ⟨hj, U, hU, hUi, hy1, hy2⟩
    obtain ⟨η, hη, hηO⟩ := exists_pos_forall_mem hC hO (g := fun x => d x.2.1 + d x.2.2)
      ((hdc.comp continuous_snd.fst).add (hdc.comp continuous_snd.snd)).continuousOn
      (fun x hx => add_nonneg (hd0 _ hx.1.2.1) (hd0 _ hx.1.2.2)) (by
        rintro ⟨u, p, p'⟩ ⟨⟨hu, hp, hp'⟩, he⟩ h0
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hd0 p hp) (hd0 p' hp')).1 h0
        have e1 := hde p hp h1
        have e2 := hde p' hp' h2
        simp only at he
        rw [hS.arc_end u hu j p hp e1, hS.arc_end u hu j' p' hp' e2] at he
        obtain ⟨rfl, rfl⟩ := hend j j' p hp p' hp' he
        obtain ⟨U, hU, hUi⟩ := exists_nhds_injOn_prodMk_of_injective_mfderivWithin_slice_prod
          uniqueDiffOn_rect ((convex_Icc _ _).prod (convex_Icc _ _)) (hS.contMDiffOn_arc j)
          (x₀ := (u, p)) ⟨mem_univ _, hp⟩ (hS.immersed_end u hu j p hp e1)
        obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
        exact ⟨rfl, V, hV, hUi.mono (inter_subset_inter_left _ hVU), hxV, hxV⟩)
    refine ⟨η, hη, fun u hu p hp p' hp' hd he => ?_⟩
    obtain ⟨rfl, U, -, hUi, h1, h2⟩ := hηO (u, p, p') ⟨⟨hu, hp, hp'⟩, he⟩ hd
    exact ⟨rfl, (Prod.mk.inj (hUi ⟨h1, mem_univ _, hp⟩ ⟨h2, mem_univ _, hp'⟩
      (Prod.ext rfl he))).2⟩
  -- pairs of base zone points
  have hloop : ∀ i, ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      ∀ s' ∈ Icc (-1 / 4 : ℝ) (1 / 4), |s| + |s'| ≤ η → β u i (s, 0) = β u i (s', 0) → s = s' := by
    intro i
    let K2 : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc (-1 / 4) (1 / 4) ×ˢ Icc (-1 / 4) (1 / 4))
    have hc := (hS.contMDiff_loop i).continuous
    have hC := isCompact_setOf_eq (K := K2) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (f := fun x => β x.1 i (x.2.1, 0)) (g := fun x => β x.1 i (x.2.2, 0))
      (hc.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))).continuousOn
      (hc.comp (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_const))).continuousOn
    let O : Set (ℝ × ℝ × ℝ) := {x | ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧
      InjOn (fun y : ℝ × ℝ × ℝ => (y.1, β y.1 i y.2)) U ∧
      (x.1, x.2.1, (0 : ℝ)) ∈ U ∧ (x.1, x.2.2, (0 : ℝ)) ∈ U}
    have hO : IsOpen O := by
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨U, hU, hUi, h1, h2⟩ := hx
      filter_upwards [(hU.preimage (continuous_fst.prodMk (continuous_snd.fst.prodMk
        continuous_const))).mem_nhds h1, (hU.preimage (continuous_fst.prodMk
        (continuous_snd.snd.prodMk continuous_const))).mem_nhds h2] with y hy1 hy2
      exact ⟨U, hU, hUi, hy1, hy2⟩
    obtain ⟨η, hη, hηO⟩ := exists_pos_forall_mem hC hO (g := fun x => |x.2.1| + |x.2.2|)
      (continuous_snd.fst.abs.add continuous_snd.snd.abs).continuousOn
      (fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by
        rintro ⟨u, s, s'⟩ ⟨⟨hu, -, -⟩, -⟩ h0
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg s) (abs_nonneg s')).1 h0
        obtain rfl := abs_eq_zero.1 h1
        obtain rfl := abs_eq_zero.1 h2
        obtain ⟨U, hU, hUi⟩ := exists_nhds_injOn_prodMk_of_injective_mfderiv_slice
          (hS.contMDiff_loop i) (x₀ := (u, (0, 0))) (hS.immersed_base u hu i)
        obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
        exact ⟨V, hV, hUi.mono hVU, hxV, hxV⟩)
    refine ⟨η, hη, fun u hu s hs s' hs' hd he => ?_⟩
    obtain ⟨U, -, hUi, h1, h2⟩ := hηO (u, s, s') ⟨⟨hu, hs, hs'⟩, he⟩ hd
    exact (Prod.mk.inj (Prod.mk.inj (hUi h1 h2 (Prod.ext rfl he))).2).1
  -- immersions
  have himm : ∀ j, ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, d p ≤ η →
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α u j) bandRect p) := by
    intro j
    let T : ℝ × ℝ × ℝ → Prop := fun y => y ∈ univ ×ˢ bandRect →
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α y.1 j) bandRect y.2)
    obtain ⟨η, hη, hηO⟩ := exists_pos_forall_mem hK (O := {x | ∀ᶠ y in 𝓝 x, T y})
      isOpen_setOfPred_eventually_nhds (g := fun x => d x.2) (hdc.comp continuous_snd).continuousOn
      (fun x hx => hd0 _ hx.2) (fun x hx h0 => eventually_nhdsWithin_iff.1
        (eventually_injective_mfderivWithin_slice_prod uniqueDiffOn_rect (hS.contMDiffOn_arc j)
          (x₀ := x) ⟨mem_univ _, hx.2⟩ (hS.immersed_end x.1 hx.1 j x.2 hx.2 (hde _ hx.2 h0))))
    exact ⟨η, hη, fun u hu p hp hd =>
      (hηO (u, p) ⟨hu, hp⟩ hd).self_of_nhds ⟨mem_univ _, hp⟩⟩
  have himmb : ∀ i, ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 / 4 : ℝ) (1 / 4), |s| ≤ η →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β u i) ((s, 0) : ℝ × ℝ)) := by
    intro i
    let T : ℝ × ℝ × ℝ → Prop := fun y =>
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => β y.1 i q) y.2)
    have hO : IsOpen {x : ℝ × ℝ | ∀ᶠ y in 𝓝 (x.1, x.2, (0 : ℝ)), T y} :=
      isOpen_setOfPred_eventually_nhds.preimage
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    obtain ⟨η, hη, hηO⟩ := exists_pos_forall_mem (isCompact_Icc.prod isCompact_Icc) hO
      (C := Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 4 : ℝ) (1 / 4)) (g := fun x => |x.2|)
      continuous_snd.abs.continuousOn (fun x _ => abs_nonneg _) (by
        rintro ⟨u, s⟩ ⟨hu, -⟩ h0
        obtain rfl := abs_eq_zero.1 h0
        exact eventually_injective_mfderiv_slice (hS.contMDiff_loop i) (x₀ := (u, (0, 0)))
          (hS.immersed_base u hu i))
    exact ⟨η, hη, fun u hu s hs hsη => (hηO (u, s) ⟨hu, hs⟩ hsη).self_of_nhds⟩
  choose η₁ hη₁ h₁ using harc
  choose η₂ hη₂ h₂ using hloop
  choose η₃ hη₃ h₃ using himm
  choose η₄ hη₄ h₄ using himmb
  obtain ⟨a₁, ha₁, hle₁⟩ := NormalBand.exists_pos_forall_le
    (fun x : Fin m × Fin m => η₁ x.1 x.2) fun x => hη₁ x.1 x.2
  obtain ⟨a₂, ha₂, hle₂⟩ := NormalBand.exists_pos_forall_le η₂ hη₂
  obtain ⟨a₃, ha₃, hle₃⟩ := NormalBand.exists_pos_forall_le η₃ hη₃
  obtain ⟨a₄, ha₄, hle₄⟩ := NormalBand.exists_pos_forall_le η₄ hη₄
  set η := min (min (a₁ / 2) (a₂ / 2)) (min (min a₃ a₄) (1 / 8))
  have b₁ : η ≤ a₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have b₂ : η ≤ a₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have b₃ : η ≤ a₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have b₄ : η ≤ a₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have b₅ : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ s : ℝ, |s| ≤ η → s ∈ Icc (-1 / 4 : ℝ) (1 / 4) := fun s hs =>
    ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  refine ⟨η, by positivity, b₅, fun u hu => ⟨fun j j' p hp p' hp' hz hz' he => ?_,
    fun i s s' hs hs' he => ?_, fun j p hp hz => ?_, fun i s hs => ?_⟩⟩
  · exact h₁ j j' u hu p hp p' hp' (by linarith [hdη p η hz, hdη p' η hz', hle₁ (j, j')]) he
  · exact h₂ i u hu s (hmem s hs) s' (hmem s' hs') (by linarith [hle₂ i]) he
  · exact h₃ j u hu p hp ((hdη p η hz).trans (b₃.trans (hle₃ j)))
  · exact h₄ i u hu s (hmem s hs) (hs.trans (b₄.trans (hle₄ i)))

omit [IsManifold (𝓡 2) ∞ F] in
/-- **Only one band passes by an end or by a base point**, uniformly in the time. -/
theorem exists_separation (hS : IsShadowFamily P β α)
    (hout : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → α 0 j p ∉ interior P) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ j, ∀ p ∈ bandRect, (p.1 ≤ e ∨ 1 - e ≤ p.1) →
        (∀ j', ∀ s ∈ Icc η (1 - η), α u j p ≠ α u j' (s, 0)) ∧
        ∀ i s, α u j p ≠ β u i (s, 0)) ∧
      ∀ i s s', |s| ≤ e → s' ∈ Icc η (1 - η) → β u i (s, 0) ≠ β u i (s', 0) := by
  let d : ℝ × ℝ → ℝ := fun p => min p.1 (1 - p.1)
  have hdc : Continuous d := continuous_fst.min (continuous_const.sub continuous_fst)
  have hde : ∀ p ∈ bandRect, d p = 0 → p.1 = 0 ∨ p.1 = 1 :=
    fun p _ (h : min p.1 (1 - p.1) = 0) => by
    rcases min_choice p.1 (1 - p.1) with e | e <;> rw [e] at h
    · exact .inl h
    · exact .inr (by linarith)
  have hnot : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, d p = 0 → α u j p ∉ interior P :=
    fun u hu j p hp h0 => by
      rw [hS.arc_end u hu j p hp (hde p hp h0)]
      exact hout j p hp (hde p hp h0)
  have hd0 : ∀ p ∈ bandRect, 0 ≤ d p := fun p hp => le_min hp.1.1 (sub_nonneg.2 hp.1.2)
  have harc : ∀ j j', ∃ e > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ s ∈ Icc η (1 - η),
      d p ≤ e → α u j p ≠ α u j' (s, 0) := by
    intro j j'
    have hC := isCompact_setOf_eq
      (K := Icc (0 : ℝ) 1 ×ˢ (bandRect ×ˢ Icc η (1 - η)))
      (isCompact_Icc.prod (isCompact_rect.prod isCompact_Icc))
      (f := fun x => α x.1 j x.2.1) (g := fun x => α x.1 j' (x.2.2, 0))
      ((hS.contMDiffOn_arc j).continuousOn.comp
        (continuous_fst.prodMk continuous_snd.fst).continuousOn fun x hx => ⟨mem_univ _, hx.2.1⟩)
      ((hS.contMDiffOn_arc j').continuousOn.comp
        (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_const)).continuousOn
        fun x hx => ⟨mem_univ _, ⟨hη.le.trans hx.2.2.1, by linarith [hx.2.2.2]⟩, by norm_num⟩)
    obtain ⟨e, he, heO⟩ := exists_pos_forall_mem hC isOpen_empty (g := fun x => d x.2.1)
      (hdc.comp continuous_snd.fst).continuousOn (fun x hx => hd0 _ hx.1.2.1) (by
        rintro ⟨u, p, s⟩ ⟨⟨hu, hp, hs⟩, he⟩ h0
        exact (hnot u hu j p hp h0 (he ▸ hS.arc_mem u hu j' s
          ⟨hη.trans_le hs.1, by linarith [hs.2]⟩)).elim)
    exact ⟨e, he, fun u hu p hp s hs hd h => heO (u, p, s) ⟨⟨hu, hp, hs⟩, h⟩ hd⟩
  have hmix : ∀ j i, ∃ e > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ s ∈ Icc (0 : ℝ) 1,
      d p ≤ e → α u j p ≠ β u i (s, 0) := by
    intro j i
    have hC := isCompact_setOf_eq (K := Icc (0 : ℝ) 1 ×ˢ (bandRect ×ˢ Icc (0 : ℝ) 1))
      (isCompact_Icc.prod (isCompact_rect.prod isCompact_Icc))
      (f := fun x => α x.1 j x.2.1) (g := fun x => β x.1 i (x.2.2, 0))
      ((hS.contMDiffOn_arc j).continuousOn.comp
        (continuous_fst.prodMk continuous_snd.fst).continuousOn fun x hx => ⟨mem_univ _, hx.2.1⟩)
      ((hS.contMDiff_loop i).continuous.comp
        (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_const))).continuousOn
    obtain ⟨e, he, heO⟩ := exists_pos_forall_mem hC isOpen_empty (g := fun x => d x.2.1)
      (hdc.comp continuous_snd.fst).continuousOn (fun x hx => hd0 _ hx.1.2.1) (by
        rintro ⟨u, p, s⟩ ⟨⟨hu, hp, -⟩, he⟩ h0
        exact (hnot u hu j p hp h0 (he ▸ hS.loop_mem u hu i s)).elim)
    exact ⟨e, he, fun u hu p hp s hs hd h => heO (u, p, s) ⟨⟨hu, hp, hs⟩, h⟩ hd⟩
  have hloop : ∀ i, ∃ e > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      ∀ s' ∈ Icc η (1 - η), |s| ≤ e → β u i (s, 0) ≠ β u i (s', 0) := by
    intro i
    have hc := (hS.contMDiff_loop i).continuous
    have hC := isCompact_setOf_eq
      (K := Icc (0 : ℝ) 1 ×ˢ (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc η (1 - η)))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (f := fun x => β x.1 i (x.2.1, 0)) (g := fun x => β x.1 i (x.2.2, 0))
      (hc.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))).continuousOn
      (hc.comp (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_const))).continuousOn
    obtain ⟨e, he, heO⟩ := exists_pos_forall_mem hC isOpen_empty (g := fun x => |x.2.1|)
      continuous_snd.fst.abs.continuousOn (fun x _ => abs_nonneg _) (by
        rintro ⟨u, s, s'⟩ ⟨⟨hu, -, hs'⟩, he⟩ h0
        obtain rfl := abs_eq_zero.1 h0
        obtain ⟨z, hz⟩ := hS.loop_base u hu i s' he.symm
        have h1 : (0 : ℝ) < z := hz ▸ hη.trans_le hs'.1
        have h2 : (z : ℝ) < 1 := hz ▸ hs'.2.trans_lt (by linarith)
        norm_cast at h1 h2
        omega)
    exact ⟨e, he, fun u hu s hs s' hs' hd h => heO (u, s, s') ⟨⟨hu, hs, hs'⟩, h⟩ hd⟩
  choose e₁ he₁ h₁ using harc
  choose e₂ he₂ h₂ using hmix
  choose e₃ he₃ h₃ using hloop
  obtain ⟨a₁, ha₁, hle₁⟩ := NormalBand.exists_pos_forall_le
    (fun x : Fin m × Fin m => e₁ x.1 x.2) fun x => he₁ x.1 x.2
  obtain ⟨a₂, ha₂, hle₂⟩ := NormalBand.exists_pos_forall_le
    (fun x : Fin m × Fin n => e₂ x.1 x.2) fun x => he₂ x.1 x.2
  obtain ⟨a₃, ha₃, hle₃⟩ := NormalBand.exists_pos_forall_le e₃ he₃
  set e := min (min a₁ a₂) (min a₃ (1 / 4))
  have b₁ : e ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have b₂ : e ≤ a₂ := (min_le_left _ _).trans (min_le_right _ _)
  have b₃ : e ≤ a₃ := (min_le_right _ _).trans (min_le_left _ _)
  have b₄ : e ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, by positivity, fun u hu => ⟨fun j p hp hz => ?_, fun i s s' hs hs' => h₃ i u hu s
    ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩ s' hs'
    (hs.trans (b₃.trans (hle₃ i)))⟩⟩
  have hd : d p ≤ e :=
    hz.elim (fun h => (min_le_left _ _).trans h) fun h => (min_le_right _ _).trans (by linarith)
  refine ⟨fun j' s hs => h₁ j j' u hu p hp s hs (hd.trans (b₁.trans (hle₁ (j, j')))),
    fun i s => ?_⟩
  have := h₂ j i u hu p hp (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    (hd.trans (b₂.trans (hle₂ (j, i))))
  rwa [show β u i (s, 0) = β u i (Int.fract s, 0) by
    rw [← apply_add_int_of_periodic (hS.periodic u i) ⌊s⌋ (Int.fract s) 0, Int.fract_add_floor]]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A point of `P × [-1, 1]` over the interior at a height in `(-1, 1)` is off the boundary. -/
theorem mem_and_notMem_boundary {x : F} {h : ℝ} (hx : x ∈ interior P) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    (x, h) ∈ P ×ˢ Icc (-1 : ℝ) 1 ∧
      (x, h) ∉ regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) := by
  have hi : (x, h) ∈ interior (P ×ˢ Icc (-1 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hx, hh⟩
  refine ⟨interior_subset hi, ?_⟩
  rintro (h' | h')
  · exact h'.2 hi
  · exact ((ModelWithCorners.Boundaryless.boundary_eq_empty (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := F × ℝ)).subset h'.2).elim

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A point of a flat set over a point outside the interior is on the boundary. -/
theorem mem_boundary_of_notMem {x : F} (hx : x ∈ P) (hx' : x ∉ interior P) :
    (x, (0 : ℝ)) ∈ P ×ˢ Icc (-1 : ℝ) 1 ∧
      (x, (0 : ℝ)) ∈ regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) := by
  have h : (x, (0 : ℝ)) ∈ P ×ˢ Icc (-1 : ℝ) 1 := ⟨hx, by norm_num, by norm_num⟩
  refine ⟨h, Or.inl ⟨subset_closure h, fun h' => hx' ?_⟩⟩
  rw [interior_prod_eq] at h'
  exact h'.1

/-- Heights in intervals round the multiples of three steps agree only in one interval. -/
theorem eq_of_height {d v v' : ℝ} (hd : 0 < d) {x x' : ℕ} (hv : |v| ≤ 1) (hv' : |v'| ≤ 1)
    (h : d * (3 * (x + 1) + v) = d * (3 * (x' + 1) + v')) : x = x' ∧ v = v' := by
  have h1 : (3 : ℝ) * (x + 1) + v = 3 * (x' + 1) + v' := mul_left_cancel₀ hd.ne' h
  obtain ⟨ha, hb⟩ := abs_le.1 hv
  obtain ⟨ha', hb'⟩ := abs_le.1 hv'
  have hx : x = x' := by
    have h2 : (x : ℤ) < x' + 1 := by exact_mod_cast (by linarith : (x : ℝ) < x' + 1)
    have h3 : (x' : ℤ) < x + 1 := by exact_mod_cast (by linarith : (x' : ℝ) < x + 1)
    omega
  exact ⟨hx, by subst hx; linarith⟩

/-- **The lifts of a family of shadows are germs of relative framed links**, at every time and
every positive scale of the heights; near their ends the rectangles stay at height zero. -/
theorem exists_lift (hS : IsShadowFamily P β α)
    (h0 : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ (fun i q => (β 0 i q, 0))
      (fun j q => (α 0 j q, 0))) :
    ∃ (δ : ℝ) (z : Fin n → ℝ → ℝ) (w : Fin m → ℝ → ℝ), 0 < δ ∧ (∀ i, ContDiff ℝ ∞ (z i)) ∧
      (∀ j, ContDiff ℝ ∞ (w j)) ∧ (∀ j s, s ≤ δ / 4 ∨ 1 - δ / 4 ≤ s → w j s = 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, 0 < c → c ≤ 1 →
        IsRelLinkParamOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ δ 0
          (fun i q => (β u i q, c * z i q.1)) (fun j q => (α u j q, c * w j q.1)) := by
  obtain ⟨hends, hend⟩ := end_facts h0
  obtain ⟨η, hη, hη8, hzone⟩ := exists_zone hS hend
  obtain ⟨e₀, he₀, hsep⟩ := exists_separation hS (fun j p hp h => (hends j p hp h).2) hη
  obtain ⟨η₁, hη₁, hnear⟩ := hS.arc_mem_near
  set e := min (min e₀ η) (η₁ / 2)
  have he : 0 < e := lt_min (lt_min he₀ hη) (half_pos hη₁)
  have hee₀ : e ≤ e₀ := (min_le_left _ _).trans (min_le_left _ _)
  have heη : e ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have heη₁ : e < η₁ := (min_le_right _ _).trans_lt (half_lt_self hη₁)
  obtain ⟨g, hg, hgp, hgb, hgd, hgm⟩ := exists_loopHeight he (heη.trans hη8)
  obtain ⟨φ, hφ, hφz, hφI, hφe⟩ := exists_ramp (half_pos he)
  have hφ0 : φ 0 = 0 := hφz 0 (.inl (by positivity))
  have hφ1 : φ 1 = 0 := hφz 1 (.inr (by linarith))
  set N : ℝ := n + m + 1
  have hN : 0 < N := by positivity
  set d : ℝ := 1 / (5 * N) with hd
  have hd0 : 0 < d := by positivity
  have hwin : ∀ x : ℕ, (x : ℝ) + 1 ≤ N → ∀ v : ℝ, |v| ≤ 1 →
      0 < d * (3 * (x + 1) + v) ∧ d * (3 * (x + 1) + v) < 1 := by
    intro x hx v hv
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    refine ⟨mul_pos hd0 (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]), ?_⟩
    rw [hd, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith [(by positivity : (0 : ℝ) ≤ x)]
  let z : Fin n → ℝ → ℝ := fun i s => d * (3 * ((i : ℕ) + 1) + g s)
  let w : Fin m → ℝ → ℝ := fun j s => φ s * (d * (3 * ((n + (j : ℕ) : ℕ) + 1) + (2 * s - 1)))
  refine ⟨e, z, w, he, fun i => contDiff_const.mul (contDiff_const.add hg),
    fun j => hφ.mul (contDiff_const.mul (contDiff_const.add
      ((contDiff_const.mul contDiff_id).sub contDiff_const))), fun j s hs => ?_,
    fun u hu c hc hc1 => ?_⟩
  · simp only [w, hφz s (hs.imp (fun h => h.trans_eq (by ring)) fun h => h.trans_eq' (by ring)),
      zero_mul]
  obtain ⟨hzα, hzβ, hiα, hiβ⟩ := hzone u hu
  have hxi : ∀ i : Fin n, ((i : ℕ) : ℝ) + 1 ≤ N := fun i => by
    have := Nat.cast_lt (α := ℝ).2 i.2
    have h2 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    linarith [(by positivity : (0 : ℝ) ≤ m)]
  have hxj : ∀ j : Fin m, ((n + (j : ℕ) : ℕ) : ℝ) + 1 ≤ N := fun j => by
    have h2 : ((n + (j : ℕ) : ℕ) : ℝ) + 1 ≤ n + m := by exact_mod_cast Nat.add_lt_add_left j.2 n
    linarith
  have hzI : ∀ i s, c * z i s ∈ Ioo (-1 : ℝ) 1 := fun i s => by
    obtain ⟨h1, h2⟩ := hwin i (hxi i) (g s) (hgb s)
    exact ⟨by nlinarith, by nlinarith⟩
  have hwI : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, c * w j s ∈ Ioo (-1 : ℝ) 1 := fun j s hs => by
    obtain ⟨h1, h2⟩ := hwin _ (hxj j) (2 * s - 1)
      (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    obtain ⟨h3, h4⟩ := hφI s
    have h5 : w j s ≤ d * (3 * ((n + (j : ℕ) : ℕ) + 1) + (2 * s - 1)) :=
      mul_le_of_le_one_left h1.le h4
    have h6 : 0 ≤ w j s := mul_nonneg h3 h1.le
    exact ⟨by nlinarith, by nlinarith⟩
  have hwmid : ∀ j, ∀ s ∈ Icc e (1 - e),
      w j s = d * (3 * ((n + (j : ℕ) : ℕ) + 1) + (2 * s - 1)) := fun j s hs => by
    simp only [w, hφe s ⟨by linarith [hs.1], by linarith [hs.2]⟩, one_mul]
  have hcore : ∀ p ∈ rectNear e 0, ¬ (p.1 ≤ e ∨ 1 - e ≤ p.1) →
      p.2 = 0 ∧ p.1 ∈ Icc e (1 - e) := fun p hp h => by
    have h' := not_or.1 h
    exact ⟨abs_nonpos_iff.1 (hp.2.resolve_right h), (not_le.1 h'.1).le, (not_le.1 h'.2).le⟩
  have hfar : ∀ j j', ∀ p ∈ rectNear e 0, ∀ p' ∈ rectNear e 0, (p.1 ≤ e ∨ 1 - e ≤ p.1) →
      ¬ (p'.1 ≤ η ∨ 1 - η ≤ p'.1) → α u j p ≠ α u j' p' := fun j j' p hp p' hp' hz hz' => by
    have h2 := hcore p' hp' fun h => hz' (h.imp (·.trans heη) (le_trans (by linarith)))
    obtain ⟨h3, h4⟩ := not_or.1 hz'
    rw [show p' = (p'.1, (0 : ℝ)) from Prod.ext rfl h2.1]
    exact ((hsep u hu).1 j p hp.1 (hz.imp (·.trans hee₀) (le_trans (by linarith)))).1 j' p'.1
      ⟨(not_le.1 h3).le, (not_le.1 h4).le⟩
  have hfieldw : ∀ j, ∀ p ∈ rectNear e 0, ¬ (p.1 ≤ η ∨ 1 - η ≤ p.1) →
      deriv (fun s => c * w j s) p.1 ≠ 0 := fun j p _ h => by
    obtain ⟨h3, h4⟩ := not_or.1 h
    have hev : (fun s => c * w j s) =ᶠ[𝓝 p.1]
        fun s => c * (d * (3 * ((n + (j : ℕ) : ℕ) + 1) + (2 * s - 1))) := by
      filter_upwards [Ioo_mem_nhds (show e < p.1 by linarith) (show p.1 < 1 - e by linarith)]
        with s hs
      rw [hwmid j s ⟨hs.1.le, hs.2.le⟩]
    rw [hev.deriv_eq]
    have hder : HasDerivAt (fun s : ℝ => c * (d * (3 * ((n + (j : ℕ) : ℕ) + 1) + (2 * s - 1))))
        (c * (d * (2 * 1))) p.1 :=
      (((((hasDerivAt_id p.1).const_mul 2).sub_const 1).const_add _).const_mul d).const_mul c
    rw [hder.deriv]
    positivity
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i i' s t s' t' ht ht' he => ?_,
    fun i s t ht => ?_, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' he => ?_,
    fun i j s t ht p hp he => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · exact ((hS.contMDiff_loop i).comp
      (contDiff_const.prodMk contDiff_id).contMDiff).prodMk
      (contDiff_const.mul (contDiff_const.mul
        (contDiff_const.add (hg.comp contDiff_fst)))).contMDiff
  · simp only [z, hS.periodic, hgp]
  · obtain rfl := abs_nonpos_iff.1 ht
    have hper : ∀ s' t', (β u i (s' + 1, t'), c * z i (s' + 1)) = (β u i (s', t'), c * z i s') :=
      fun s' t' => by simp only [z, hS.periodic, hgp]
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × ℝ => (β u i q, c * z i q.1) :=
      ((hS.contMDiff_loop i).comp (contDiff_const.prodMk contDiff_id).contMDiff).prodMk
        (contDiff_const.mul (contDiff_const.mul
          (contDiff_const.add (hg.comp contDiff_fst)))).contMDiff
    obtain ⟨r, k, hr, rfl⟩ : ∃ (r : ℝ) (k : ℤ), r ∈ Icc (-η) (1 - η) ∧ s = r + k :=
      ⟨Int.fract (s + η) - η, ⌊s + η⌋, ⟨by linarith [Int.fract_nonneg (s + η)],
        by linarith [Int.fract_lt_one (s + η)]⟩, by linarith [Int.fract_add_floor (s + η)]⟩
    refine injective_mfderiv_add_int_of_periodic hsm hper k ?_
    rw [← mfderivWithin_univ]
    refine injective_mfderivWithin_lift uniqueDiffWithinAt_univ
      (((hS.contMDiff_loop i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
        (by simp) _).mdifferentiableWithinAt
      ((contDiff_const.mul (contDiff_const.mul (contDiff_const.add hg))).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) _) ?_
    rw [mfderivWithin_univ]
    by_cases h : |r| ≤ η
    · exact Or.inl (hiβ i r h)
    · have h1 : η < r := lt_of_not_ge fun h' => h (abs_le.2 ⟨hr.1, h'⟩)
      refine Or.inr ⟨?_, hS.loop_field u hu i r⟩
      rw [show deriv (fun s => c * z i s) r = c * (d * deriv g r) by
        simp [z, deriv_const_mul_field]]
      exact (mul_pos hc (mul_pos hd0 (hgd r ⟨by linarith, by linarith [hr.2]⟩))).ne'
  · obtain rfl := abs_nonpos_iff.1 ht
    obtain rfl := abs_nonpos_iff.1 ht'
    obtain ⟨hei, hez⟩ := Prod.mk.inj he
    obtain ⟨hii, hgg⟩ := eq_of_height hd0 (hgb s) (hgb s') (mul_left_cancel₀ hc.ne' hez)
    obtain rfl := Fin.ext hii
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨r, k, hr, rfl⟩ : ∃ (r : ℝ) (k : ℤ), r ∈ Ico (-η) (1 - η) ∧ s = r + k :=
      ⟨Int.fract (s + η) - η, ⌊s + η⌋, ⟨by linarith [Int.fract_nonneg (s + η)],
        by linarith [Int.fract_lt_one (s + η)]⟩, by linarith [Int.fract_add_floor (s + η)]⟩
    obtain ⟨r', k', hr', rfl⟩ : ∃ (r : ℝ) (k : ℤ), r ∈ Ico (-η) (1 - η) ∧ s' = r + k :=
      ⟨Int.fract (s' + η) - η, ⌊s' + η⌋, ⟨by linarith [Int.fract_nonneg (s' + η)],
        by linarith [Int.fract_lt_one (s' + η)]⟩, by linarith [Int.fract_add_floor (s' + η)]⟩
    refine ⟨k' - k, ?_⟩
    suffices r = r' by subst this; push_cast; ring
    rw [apply_add_int_of_periodic (hS.periodic u i), apply_add_int_of_periodic
      (hS.periodic u i)] at hei
    have hgi : ∀ (x : ℝ) (z : ℤ), g (x + z) = g x := fun x z => by
      simpa using (show Function.Periodic g 1 from hgp).int_mul z x
    rw [hgi, hgi] at hgg
    -- the short interval about the base point, and the rest
    have split : ∀ x ∈ Ico (-η) (1 - η), |x| ≤ η ∨ x ∈ Ico η (1 - η) := fun x hx =>
      (le_total x η).imp (fun h => abs_le.2 ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩
    by_cases hb : |r| ≤ η ∧ |r'| ≤ η
    · exact hzβ i r r' hb.1 hb.2 hei
    have hmid : ∀ x ∈ Ico (-η) (1 - η), ∀ y ∈ Ico η (1 - η), g x = g y →
        β u i (x, 0) = β u i (y, 0) → x ∈ Icc e (1 - e) := by
      intro x hx y hy hgxy hβxy
      rcases le_or_gt e x with h1 | h1
      · exact ⟨h1, by linarith [hx.2]⟩
      rcases le_or_gt (-e) x with h2 | h2
      · exact absurd hβxy ((hsep u hu).2 i x y ((abs_le.2 ⟨h2, h1.le⟩).trans hee₀) (Ico_subset_Icc_self hy))
      · exfalso
        have hxy : g (x + 1) = g y := by rw [hgp, hgxy]
        have := hgm.injOn ⟨by linarith [hx.1], by linarith⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy
        linarith [hy.2, hx.1]
    rcases split r hr with h1 | h1 <;> rcases split r' hr' with h2 | h2
    · exact absurd ⟨h1, h2⟩ hb
    · exact hgm.injOn (hmid r hr r' h2 hgg hei) ⟨by linarith [h2.1], by linarith [h2.2]⟩ hgg
    · exact hgm.injOn ⟨by linarith [h1.1], by linarith [h1.2]⟩
        (hmid r' hr' r h1 hgg.symm hei.symm) hgg
    · exact hgm.injOn ⟨by linarith [h1.1], by linarith [h1.2]⟩
        ⟨by linarith [h2.1], by linarith [h2.2]⟩ hgg
  · obtain rfl := abs_nonpos_iff.1 ht
    refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hS.loop_mem u hu i s, hzI i s⟩
  · exact ((hS.contMDiffOn_arc j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq⟩).prodMk (contDiff_const.mul ((hφ.comp contDiff_fst).mul
        (contDiff_const.mul (contDiff_const.add
          ((contDiff_const.mul contDiff_fst).sub contDiff_const))))).contMDiff.contMDiffOn
  · refine injective_mfderivWithin_lift (uniqueDiffOn_rect p hp.1)
      ((contMDiffOn_slice_prod (hS.contMDiffOn_arc j) u p hp.1).mdifferentiableWithinAt (by simp))
      ((contDiff_const.mul (hφ.mul (contDiff_const.mul (contDiff_const.add
        ((contDiff_const.mul contDiff_id).sub contDiff_const))))).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) _) ?_
    by_cases h : p.1 ≤ η ∨ 1 - η ≤ p.1
    · exact Or.inl (hiα j p hp.1 h)
    · refine Or.inr ⟨hfieldw j p hp h, ?_⟩
      have h2 := hcore p hp fun h' => h (h'.imp (·.trans heη) (le_trans (by linarith)))
      rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl h2.1]
      exact hS.arc_field u hu j p.1 hp.1.1
  · obtain ⟨hea, hew⟩ := Prod.mk.inj he
    by_cases hb : (p.1 ≤ η ∨ 1 - η ≤ p.1) ∧ (p'.1 ≤ η ∨ 1 - η ≤ p'.1)
    · exact hzα j j' p hp.1 p' hp'.1 hb.1 hb.2 hea
    by_cases h1 : p.1 ≤ e ∨ 1 - e ≤ p.1
    · exact absurd hea (hfar j j' p hp p' hp' h1 fun h =>
        hb ⟨h1.imp (·.trans heη) (le_trans (by linarith)), h⟩)
    by_cases h2 : p'.1 ≤ e ∨ 1 - e ≤ p'.1
    · exact absurd hea.symm (hfar j' j p' hp' p hp h2 fun h =>
        hb ⟨h, h2.imp (·.trans heη) (le_trans (by linarith))⟩)
    obtain ⟨a0, am⟩ := hcore p hp h1
    obtain ⟨b0, bm⟩ := hcore p' hp' h2
    have hew' : w j p.1 = w j' p'.1 := mul_left_cancel₀ hc.ne' hew
    rw [hwmid j _ am, hwmid j' _ bm] at hew'
    obtain ⟨hjj, hss⟩ := eq_of_height hd0
      (abs_le.2 ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩)
      (abs_le.2 ⟨by linarith [hp'.1.1.1], by linarith [hp'.1.1.2]⟩) hew'
    exact ⟨Fin.ext (by omega), Prod.ext (by linarith) (a0.trans b0.symm)⟩
  · obtain rfl := abs_nonpos_iff.1 ht
    obtain ⟨hea, hew⟩ := Prod.mk.inj he
    by_cases h1 : p.1 ≤ e ∨ 1 - e ≤ p.1
    · exact ((hsep u hu).1 j p hp.1 (h1.imp (·.trans hee₀) (le_trans (by linarith)))).2 i s hea.symm
    · have hew' : z i s = w j p.1 := mul_left_cancel₀ hc.ne' hew
      rw [hwmid j _ (hcore p hp h1).2] at hew'
      have := (eq_of_height hd0 (hgb s)
        (abs_le.2 ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩) hew').1
      have := i.2
      omega
  · by_cases h : p.1 = 0 ∨ p.1 = 1
    · obtain ⟨hP, hP'⟩ := hends j p hp.1 h
      rw [← hS.arc_end u hu j p hp.1 h] at hP hP'
      have hw0 : c * w j p.1 = 0 := by rcases h with h | h <;> simp [w, h, hφ0, hφ1]
      rw [show ((α u j p, c * w j p.1) : F × ℝ) = (α u j p, 0) by rw [hw0]]
      exact ⟨(mem_boundary_of_notMem hP hP').1,
        iff_of_true (mem_boundary_of_notMem hP hP').2 h⟩
    · obtain ⟨hne0, hne1⟩ := not_or.1 h
      have hs : p.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨hp.1.1.1.lt_of_ne (Ne.symm hne0), hp.1.1.2.lt_of_ne hne1⟩
      have hmem : α u j p ∈ interior P := by
        by_cases h1 : p.1 ≤ e ∨ 1 - e ≤ p.1
        · exact hnear u hu j p hp.1 (h1.imp (fun h => ⟨hs.1, h.trans_lt heη₁⟩)
            fun h => ⟨by linarith, hs.2⟩)
        · rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl (hcore p hp h1).1]
          exact hS.arc_mem u hu j p.1 hs
      obtain ⟨hN1, hN2⟩ := mem_and_notMem_boundary hmem (hwI j p.1 hp.1.1)
      exact ⟨hN1, iff_of_false hN2 h⟩
  · obtain ⟨i₀, i₁, hii⟩ := h0.2.2.2.2.2.2.2.1 j
    refine ⟨i₀, i₁, fun t ht => ⟨?_, ?_⟩⟩
    · rw [← (hii t ht).1, hS.arc_end u hu j (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (Or.inl rfl)]
      simp [w, hφ0]
    · rw [← (hii t ht).2, hS.arc_end u hu j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩ (Or.inr rfl)]
      simp [w, hφ1]
  · obtain ⟨j, hj⟩ := h0.2.2.2.2.2.2.2.2 i
    refine ⟨j, hj.imp (fun h => ?_) fun h => ?_⟩
    · rw [← h, hS.arc_end u hu j (0, 0) ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩ (Or.inl rfl)]
      simp [w, hφ0]
    · rw [← h, hS.arc_end u hu j (1, 0) ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩ (Or.inr rfl)]
      simp [w, hφ1]

end FurtherTheory.ColouredRelUnique
