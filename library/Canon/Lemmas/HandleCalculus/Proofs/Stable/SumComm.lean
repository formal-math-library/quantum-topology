/-
Interior sums with two closed manifolds commute.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SumPuncture
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.HandleCalculus.Proofs.Stable.Stabilisation

/-!
# Interior sums commute

The ball of a second sum may be moved off the neck of a first one; then the two sums may be formed
in either order.

## Main results

* `HandleCalculus.exists_farBall`: a second ball off the first, inside the summand.
* `HandleCalculus.interiorSum_comm`: sums commute.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open BordismB

variable {A B : ClosedOrientedManifold 3}
  {S T : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' V U : BordismB A B}

/-- A sum can be written with a ball that leaves room for a second, disjoint one. -/
theorem exists_farBall (hs : IsInteriorSum S W V) :
    ∃ i₁ i₂ j₁ j₂, IsSumData stdOrientation S W V i₁ i₂ j₁ j₂ ∧
      ∃ a, W.IsBall a ∧ ∀ v w, a v ≠ i₁ w := by
  obtain ⟨b₁, b₂, d₁, d₂, hb⟩ := hs.exists_euclidean
  obtain ⟨i₁, i₂, j₁, j₂, h, hr⟩ := hb.shrink
  obtain ⟨σ, -, hσd, hσi, -, hσr, hσo, -⟩ := Manifold.exists_neckShrink (n := 3) (by norm_num)
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 5
  have hed : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun v : EuclideanSpace ℝ (Fin 4) => e + v) :=
    (Diffeomorph.mk (Equiv.addLeft e) (contDiff_const.add contDiff_id).contMDiff
      (contDiff_const.add contDiff_id).contMDiff).isLocalDiffeomorph
  have heo : ∀ v, (Manifold.Orientation.euclidean 4).PreservesAt
      (Manifold.Orientation.euclidean 4) (fun u => e + σ u) v := fun v => by
    obtain ⟨A, hA, hAo⟩ := hσo v
    refine ⟨A, fun w => (hA w).trans ?_, hAo⟩
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_const_add]
    rfl
  refine ⟨i₁, i₂, j₁, j₂, h, fun v => b₁ (e + σ v),
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (hσd v) (hed _)) (hb.left _),
      fun v w hvw => hσi (add_left_cancel (hb.left_inj hvw)),
      fun v => Manifold.Orientation.PreservesAt.comp (hb.preserves _) (heo v)
        ((hb.left _).contMDiffAt.mdifferentiableAt (by simp))
        ((IsLocalDiffeomorphAt.comp _ _ (hσd v) (hed _)).contMDiffAt.mdifferentiableAt
          (by simp))⟩, fun v w hvw => ?_⟩
  obtain ⟨u, hu, huw⟩ := hr ⟨w, rfl⟩
  have h1 : e + σ v = u := hb.left_inj (hvw.trans huw.symm)
  have h2 : ‖σ v‖ < 2 := mem_ball_zero_iff.1 (hσr.subset ⟨v, rfl⟩)
  rw [mem_ball_zero_iff, ← h1] at hu
  have he : ‖e‖ = 5 := by simp [e]
  have h3 : ‖e‖ - ‖σ v‖ ≤ ‖e + σ v‖ := by
    simpa using norm_sub_norm_le e (-σ v)
  linarith

/-- **Two sums commute**: a sum with `S` and then one with `T` is a sum with `T` and then one
with `S`. -/
theorem interiorSum_comm [ConnectedSpace W.carrier] [ConnectedSpace S.carrier]
    [ConnectedSpace T.carrier] (hS : IsInteriorSum S W V) (hT : IsInteriorSum T V U) :
    ∃ V', IsInteriorSum T W V' ∧ IsInteriorSum S V' U := by
  have hVc := hS.connectedSpace
  obtain ⟨i₁, i₂, j₁, j₂, h, a, ha, hdisj⟩ := exists_farBall hS
  obtain ⟨c₁, c₂, k₁, k₂, hc⟩ := hT.exists_euclidean
  have ha0 : ∀ v, a v ≠ i₁ 0 := fun v => hdisj v 0
  have hja : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ (j₁ ∘ a) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (ha.1 v) (h.smooth₁ ⟨a v, ha0 v⟩)
  have hjai : Injective (j₁ ∘ a) := fun v w e => ha.2.1 (h.inj_left (ha0 v) (ha0 w) e)
  obtain ⟨V', l₁, l₂, hl⟩ := exists_isSumData (o := stdOrientation) ha.1 ha.2.1 hc.right
    hc.right_inj ha.2.2 hc.reverses
  obtain ⟨U', m₁, m₂, hm⟩ := exists_isSumData (o := stdOrientation) hja hjai hc.right hc.right_inj
    (fun v => Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ (ha0 v)) (ha.2.2 v)
      ((h.smooth₁ ⟨a v, ha0 v⟩).contMDiffAt.mdifferentiableAt (by simp))
      ((ha.1 v).contMDiffAt.mdifferentiableAt (by simp)))
    hc.reverses
  refine ⟨V', hl.isInteriorSum,
    (?_ : IsInteriorSum S V' U').of_equiv_right (interiorSum_unique hm.isInteriorSum hT)⟩
  have hiv : ∀ v, i₁ v ≠ a 0 := fun v e => hdisj 0 v e.symm
  have key : ∀ x, x ≠ a 0 → ∀ t, t ≠ c₂ 0 → l₁ x = l₂ t → m₁ (j₁ x) = m₂ t := by
    intro x hx t ht e
    obtain ⟨v, hv, rfl, rfl⟩ := hl.exists_of_eq hx ht e
    exact hm.glue v hv
  have hex : ∀ z : V'.carrier, ∃ w : U'.carrier, (∀ x, x ≠ a 0 → l₁ x = z → m₁ (j₁ x) = w) ∧
      ∀ t, t ≠ c₂ 0 → l₂ t = z → m₂ t = w := by
    intro z
    rcases hl.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨_, fun y hy e => by rw [hl.inj_left hy hx e],
        fun s hs e => (key x hx s hs e.symm).symm⟩
    · exact ⟨_, fun y hy e => key y hy t ht e,
        fun s hs e => by rw [hl.injOn₂ hs ht e]⟩
  choose n₁ hn₁ hn₁' using hex
  have hn : ∀ x, x ≠ a 0 → n₁ (l₁ x) = m₁ (j₁ x) := fun x hx => (hn₁ _ x hx rfl).symm
  have hn' : ∀ t, t ≠ c₂ 0 → n₁ (l₂ t) = m₂ t := fun t ht => (hn₁' _ t ht rfl).symm
  have hj1a : ∀ x, x ≠ a 0 → x ≠ i₁ 0 → j₁ x ≠ (j₁ ∘ a) 0 := fun x hx hx' e =>
    hx (h.inj_left hx' (ha0 0) e)
  have hj2a : ∀ y, y ≠ i₂ 0 → ∀ v, j₁ (a v) ≠ j₂ y := fun y hy v e => by
    obtain ⟨w, -, hw, -⟩ := h.exists_of_eq (ha0 v) hy e
    exact hdisj v w hw
  have hcl : ∀ x, x ≠ a 0 → l₁ x ≠ l₁ (i₁ 0) → x ≠ i₁ 0 := fun x _ hne e =>
    hne (congrArg l₁ e)
  have hct : ∀ t, t ≠ c₂ 0 → l₂ t ≠ l₁ (i₁ 0) := fun t ht e => by
    obtain ⟨v, -, hv, -⟩ := hl.exists_of_eq (hiv 0) ht e.symm
    exact hdisj v 0 hv.symm
  have hloc : ∀ z, z ≠ l₁ (i₁ 0) → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ n₁ z ∧
      V'.orientation.PreservesAt U'.orientation n₁ z := by
    intro z hz
    rcases hl.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩
    · have hx' := hcl x hx hz
      have hev : n₁ ∘ l₁ =ᶠ[𝓝 x] m₁ ∘ j₁ :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy => hn y hy
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (m₁ ∘ j₁) x :=
        IsLocalDiffeomorphAt.comp _ _ (h.smooth₁ ⟨x, hx'⟩) (hm.smooth₁ ⟨j₁ x, hj1a x hx hx'⟩)
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hl.smooth₁ ⟨x, hx⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      refine ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (hl.preserves₁ x hx)
        ((Manifold.Orientation.PreservesAt.comp (hm.preserves₁ _ (hj1a x hx hx'))
          (h.preserves₁ x hx') ((hm.smooth₁ ⟨j₁ x, hj1a x hx hx'⟩).contMDiffAt.mdifferentiableAt
            (by simp))
          ((h.smooth₁ ⟨x, hx'⟩).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
            hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((hl.smooth₁ ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have hev : n₁ ∘ l₂ =ᶠ[𝓝 t] m₂ :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds ht) fun y hy => hn' y hy
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hl.smooth₂ ⟨t, ht⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hm.smooth₂ ⟨t, ht⟩) hev.symm)
      refine ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (hl.preserves₂ t ht)
        ((hm.preserves₂ t ht).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((hl.smooth₂ ⟨t, ht⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
  refine IsSumData.isInteriorSum (o := stdOrientation) (i₁ := l₁ ∘ i₁) (i₂ := i₂) (j₁ := n₁)
    (j₂ := m₁ ∘ j₂) ?_
  exact
    { left := fun v => IsLocalDiffeomorphAt.comp _ _ (h.left v) (hl.smooth₁ ⟨i₁ v, hiv v⟩)
      left_inj := fun v w e => h.left_inj (hl.inj_left (hiv v) (hiv w) e)
      right := h.right
      right_inj := h.right_inj
      preserves := fun v => Manifold.Orientation.PreservesAt.comp (hl.preserves₁ _ (hiv v))
        (h.preserves v) ((hl.smooth₁ ⟨i₁ v, hiv v⟩).contMDiffAt.mdifferentiableAt (by simp))
        ((h.left v).contMDiffAt.mdifferentiableAt (by simp))
      reverses := h.reverses
      smooth₁ := fun z => (hloc z z.2).1
      injOn₁ := by
        intro z hz z' hz' e
        rcases hl.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩ <;>
          rcases hl.cover.symm.subset (mem_univ z') with ⟨x', hx', rfl⟩ | ⟨t', ht', rfl⟩
        · rw [hn x hx, hn x' hx'] at e
          rw [h.inj_left (hcl x hx hz) (hcl x' hx' hz')
            (hm.inj_left (hj1a x hx (hcl x hx hz)) (hj1a x' hx' (hcl x' hx' hz')) e)]
        · rw [hn x hx, hn' t' ht'] at e
          obtain ⟨v, hv, hxv, rfl⟩ := hm.exists_of_eq (hj1a x hx (hcl x hx hz)) ht' e
          rw [h.inj_left (hcl x hx hz) (ha0 v) hxv, hl.glue v hv]
        · rw [hn' t ht, hn x' hx'] at e
          obtain ⟨v, hv, hxv, rfl⟩ := hm.exists_of_eq (hj1a x' hx' (hcl x' hx' hz')) ht e.symm
          rw [h.inj_left (hcl x' hx' hz') (ha0 v) hxv, hl.glue v hv]
        · rw [hn' t ht, hn' t' ht'] at e
          rw [hm.injOn₂ ht ht' e]
      smooth₂ := fun y => IsLocalDiffeomorphAt.comp _ _ (h.smooth₂ y)
        (hm.smooth₁ ⟨j₂ y, fun e => hj2a y y.2 0 e.symm⟩)
      injOn₂ := fun y hy y' hy' e => h.injOn₂ hy hy'
        (hm.inj_left (fun e' => hj2a y hy 0 e'.symm) (fun e' => hj2a y' hy' 0 e'.symm) e)
      preserves₁ := fun z hz => (hloc z hz).2
      preserves₂ := fun y hy => Manifold.Orientation.PreservesAt.comp
        (hm.preserves₁ _ fun e => hj2a y hy 0 e.symm) (h.preserves₂ y hy)
        ((hm.smooth₁ ⟨j₂ y, fun e => hj2a y hy 0 e.symm⟩).contMDiffAt.mdifferentiableAt (by simp))
        ((h.smooth₂ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp))
      cover := by
        refine eq_univ_iff_forall.2 fun u => ?_
        rcases hm.cover.symm.subset (mem_univ u) with ⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩
        · rcases h.cover.symm.subset (mem_univ p) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
          · have hxa : x ≠ a 0 := fun e => hp (congrArg j₁ e)
            exact Or.inl ⟨l₁ x, fun e => hx (hl.inj_left hxa (hiv 0) e), hn x hxa⟩
          · exact Or.inr ⟨y, hy, rfl⟩
        · exact Or.inl ⟨l₂ t, hct t ht, hn' t ht⟩
      inter := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨z, hz, rfl⟩, ⟨y, hy, e⟩⟩
          rcases hl.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩
          · rw [hn x hx] at e
            obtain ⟨v, hv, rfl, -⟩ := h.exists_of_eq (hcl x hx hz) hy
              (hm.inj_left (hj1a x hx (hcl x hx hz)) (fun e' => hj2a y hy 0 e'.symm) e.symm)
            exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          · rw [hn' t ht] at e
            obtain ⟨v, -, hv, -⟩ := hm.exists_of_eq (fun e' => hj2a y hy 0 e'.symm) ht e
            exact absurd hv.symm (hj2a y hy v)
        · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          have hne : i₁ v ≠ i₁ 0 := fun e => hv (h.left_inj e)
          refine ⟨⟨_, fun e => hne (hl.inj_left (hiv v) (hiv 0) e), rfl⟩,
            i₂ (EuclideanGeometry.inversion 0 1 v), fun e => hv ?_, ?_⟩
          · exact (EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right_inj e)
          · show m₁ (j₂ _) = n₁ (l₁ (i₁ v))
            rw [hn _ (hiv v), h.glue v hv]
      glue := fun v hv => by
        show n₁ (l₁ (i₁ v)) = m₁ (j₂ _)
        rw [hn _ (hiv v), h.glue v hv]
      map_inEnd := fun z => by
        have hz : W.inEnd z ≠ a 0 := fun e =>
          ha.notMem_boundary 0 (e ▸ inEnd_mem_boundary W z)
        rw [← hl.map_inEnd, hn _ hz, h.map_inEnd, hm.map_inEnd]
      map_outEnd := fun z => by
        have hz : W.outEnd z ≠ a 0 := fun e =>
          ha.notMem_boundary 0 (e ▸ outEnd_mem_boundary W z)
        rw [← hl.map_outEnd, hn _ hz, h.map_outEnd, hm.map_outEnd] }

end HandleCalculus
