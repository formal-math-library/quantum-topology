/-
Births do not see pushes of a foot of the handle round a circle that bounds.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualsAlong
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FixedLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PlanePushes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TrackedDuals

/-!
# Births and pushes

Let a circle through the second new point bound in the second handlebody and meet the arc of a dual
circle only there. Then the push of this point round the circle keeps the birth along the dual
circle.

Route: some dual circle with the same birth runs along nearly the whole circle. A push takes the
given dual circle to it. The loop of that push is the circle, up to loops in a plane that contains
the given arc, and pushes along such loops do not change the arc.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.fixesLoop_of_plane`: pushes in a plane;
* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.birth_eq_of_push`: pushes round a circle.
-/

noncomputable section

open CategoryTheory Set Topology TopologicalSpace Canon
open scoped Manifold ContDiff unitInterval

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {F₀ F : BasedSurface} {K : Cut F}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

/-- **Pushes in a plane** that contains the arc of the dual circle keep the birth: some push along
the loop is at rest near the arc. -/
theorem Arrow.fixesLoop_of_plane {P : T.Pair F₀} (x : T.Arrow P K.base) (e : K.Dual)
    {D : EuclideanSpace ℝ (Fin 2) → K.base} (hD : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D)
    (hi : Function.Injective D) (hw : K.base.point ∉ range D) (he : e.arc ⊆ range D)
    {u : Path K.second K.second} (hu : ∀ t, (u t : K.base) ∈ range D) : x.FixesLoop e u := by
  obtain ⟨f, hf, -, hfe⟩ := exists_range_eq_arc (c := K.cap) e.isTransverse e.crossing
  obtain ⟨h, hh, hA⟩ := K.exists_isFootPush_of_plane hD hi hw (A := e.arc)
    ((congrArg IsCompact hfe).mp (isCompact_range hf)) he (.inl (.inl rfl)) (.inl (.inr rfl))
    (u := u.map continuous_subtype_val) fun t => ⟨hu t, fun h => (u t).2.2 h⟩
  obtain ⟨g, hg, -⟩ := K.exists_induces_of_eventually_eq h hh.eventually_eq
  exact ⟨g, h, hh, hg, Arrow.move_of_isTrivial hh.isTrivial x, e, hg.image_eq_of_arc
    ((image_congr fun z hz => (hA z hz).self_of_nhds).trans (image_id' _)), rfl⟩

/-- **A loop along another dual circle** `y` with the same birth. The loop `W` runs along the arc
`Y` of `y` between the parameters `α` and `β`. The other parts of both lie in `U`, where the loops
are known to keep the birth. Then so does the loop. -/
theorem fixesLoop_of_arc {P : T.Pair K.base} {e y : K.Dual} (hb : T.birth K e P = T.birth K y P)
    {U : Set K.base} (hU : IsOpen U) (hw : K.base.point ∉ U)
    (hR : ∀ u : Path K.second K.second, (∀ t, (u t : K.base) ∈ U) → (Arrow.refl P).FixesLoop e u)
    (he : e.arc ⊆ U) {Y : ℝ → K.base} {b₀ α β b₁ : ℝ} (h₀ : b₀ < α) (hα : 0 ≤ α) (h₁ : α ≤ β)
    (hβ : β ≤ 1) (h₂ : β < b₁) (hY : ContinuousOn Y (Icc b₀ b₁)) (hYi : InjOn Y (Icc b₀ b₁))
    (hy : y.arc = Y '' Icc b₀ b₁) (hp : Y b₀ = K.cap.disc₁ 0) (hq : Y b₁ = K.cap.disc₂ 0)
    (hYU : ∀ t ∈ Icc b₀ α ∪ Icc β b₁, Y t ∈ U) {W : C(ℝ, K.offFoot)} (hW0 : W 0 = K.second)
    (hW1 : W 1 = K.second) (hWU : ∀ t ∈ Icc 0 α ∪ Icc β 1, (W t : K.base) ∈ U)
    (hWY : ∀ t ∈ Icc α β, (W t : K.base) = Y t) {l : Path K.second K.second}
    (hl : ∀ t : I, l t = W t) : (Arrow.refl P).FixesLoop e l := by
  have hp0 : ∀ t ∈ Ioc b₀ b₁, Y t ≠ K.cap.disc₁ 0 := fun t ht h =>
    ht.1.ne' (hYi ⟨ht.1.le, ht.2⟩ ⟨le_rfl, ht.1.le.trans ht.2⟩ (h.trans hp.symm))
  have hO : U \ Y '' Icc α b₁ ∈ 𝓝 (K.cap.disc₁ 0 : K.base) := by
    refine (hU.sdiff (isCompact_Icc.image_of_continuousOn
      (hY.mono (Icc_subset_Icc_left h₀.le))).isClosed).mem_nhds ⟨he (.inl (.inl rfl)), ?_⟩
    rintro ⟨t, ht, h⟩
    exact hp0 t ⟨h₀.trans_le ht.1, ht.2⟩ h
  obtain ⟨g, h, τ, z, z', a, a', δ, H, hh, hK, hr, ha, ha', hδ, hH⟩ := e.exists_isFootPush y hO
  have hoff : ∀ {e : K.Dual} {x : K.base}, x ∈ e.arc \ {K.cap.disc₁ 0} → x ∈ K.offFoot :=
    fun {e} _ h => ⟨fun h' => e.point_notMem_arc (h' ▸ h.1), h.2⟩
  have hδU : ∀ t, δ t ∈ K.offFoot := fun t => ⟨fun h => hw (h ▸ (hδ t).1.1), (hδ t).2⟩
  have hτU : ∀ t, τ t ∈ K.offFoot := by
    obtain ⟨_, _, H', -, -, -, -, -, hH'⟩ := hh.exists_isotopy
    exact fun t => H'.apply_one t ▸ hH' (1, t)
  obtain ⟨z, rfl⟩ : ∃ x : K.offFoot, (x : K.base) = z := ⟨⟨z, a.source ▸ hoff (ha 0)⟩, rfl⟩
  obtain ⟨z', rfl⟩ : ∃ x : K.offFoot, (x : K.base) = z' := ⟨⟨z', a'.source ▸ hoff (ha' 0)⟩, rfl⟩
  obtain ⟨c, hc⟩ := exists_path_of_mem (y := K.second) fun t => hoff (ha t)
  obtain ⟨c', hc'⟩ := exists_path_of_mem (y := K.second) fun t => hoff (ha' t)
  obtain ⟨δ', hδ'⟩ := exists_path_of_mem hδU
  obtain ⟨τ', hτ'⟩ := exists_path_of_mem (x := K.second) (y := K.second) hτU
  obtain ⟨e₁, he₁⟩ := e.exists_image_of_image_curve hK.image_curve
  have hfix : (Arrow.refl P).FixesLoop e τ' := ⟨g, h,
    (Path.ext (funext hτ') : τ'.map continuous_subtype_val = τ) ▸ hh, hK,
    Arrow.move_of_isTrivial hh.isTrivial _, e₁, he₁,
    Arrow.handle_congr (hb.trans (hr _ (isInvariantRel_birth P) e₁ he₁).symm)⟩
  -- the second arc without the first new point
  have hYo : ∀ t : Ioc b₀ b₁, Y t ∈ K.offFoot := fun t =>
    hoff (e := y) ⟨hy ▸ mem_image_of_mem Y (Ioc_subset_Icc_self t.2), hp0 t t.2⟩
  let d : Ioc b₀ b₁ → K.offFoot := fun t => ⟨Y t, hYo t⟩
  have hd : IsEmbedding d := by
    have h1 : IsEmbedding ((Icc b₀ b₁).domRestrict Y) :=
      (hY.domRestrict.isClosedEmbedding hYi.injective).isEmbedding
    exact .of_comp ((hY.mono Ioc_subset_Icc_self).domRestrict.subtype_mk _) continuous_subtype_val
      (h1.comp (IsEmbedding.inclusion Ioc_subset_Icc_self))
  have hrange : ∀ t, c' t ∈ range d := fun t => by
    obtain ⟨s, hs, h⟩ := hy.subset (ha' t).1
    refine ⟨⟨s, lt_of_le_of_ne hs.1 fun h' => (ha' t).2 ?_, hs.2⟩,
      Subtype.ext (h.trans (hc' t).symm)⟩
    rw [← h, ← h', hp]
    rfl
  obtain ⟨s₀, hs₀⟩ := c'.source ▸ hrange 0
  have hs₀α : s₀ < α := not_le.1 fun h => (hδ 1).1.2 ⟨s₀, ⟨h, s₀.2.2⟩, by
    rw [δ.target]
    exact congrArg Subtype.val hs₀⟩
  have hαβ : uIcc α β = Icc α β := uIcc_of_le h₁
  refine Arrow.FixesLoop.of_curve (R := Subtype.val ⁻¹' U) hR hfix
    (homotopic_of_mem (p := c.trans τ') (p' := δ'.trans c') H hH (fun t => ?_) fun t => ?_)
    (fun t => ?_) (fun t => ?_) (convex_Ioc b₀ b₁) hd hrange hW0 hW1 (α := α) (β := β) ?_ ?_
    (s₀ := s₀) (s₁ := ⟨α, h₀, h₁.trans h₂.le⟩) (s₂ := ⟨β, h₀.trans_le h₁, h₂.le⟩)
    (s₃ := ⟨b₁, (h₀.trans_le h₁).trans h₂, le_rfl⟩) hs₀ ?_ ?_ ?_ ?_ hl
  · exact (trans_apply_of_forall (fun t => (hc t).symm) (fun t => (hτ' t).symm) t).symm
  · exact (trans_apply_of_forall (fun t => (hδ' t).symm) (fun t => (hc' t).symm) t).symm
  · exact mem_preimage.2 (mem_of_eq_of_mem (hc t) (he (ha t).1))
  · exact mem_preimage.2 (mem_of_eq_of_mem (hδ' t) (hδ t).1.1)
  · rw [uIcc_of_le hα, uIcc_of_le hβ]
    exact hWU
  · intro t ht
    rw [hαβ] at ht
    exact ⟨⟨t, h₀.trans_le ht.1, ht.2.trans h₂.le⟩, Subtype.ext (hWY t ht).symm⟩
  · exact Subtype.ext (hWY α ⟨le_rfl, h₁⟩).symm
  · exact Subtype.ext (hWY β ⟨h₁, le_rfl⟩).symm
  · exact Subtype.ext hq
  · intro t ht
    rw [uIcc_of_le hs₀α.le, uIcc_of_le h₂.le] at ht
    exact hYU t (ht.imp (fun h => ⟨s₀.2.1.le.trans h.1, h.2⟩) id)

/-- **Births do not see pushes** of the second new point round a circle that bounds in the second
handlebody and meets the arc of the dual circle only in that point. -/
theorem CommutesUpTo.birth_eq_of_push (hT : T.CommutesUpTo ε)
    {e e' : K.Dual} {ζ : SimpleClosedCurve (𝓡 2) K.base}
    {γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)} (hγ : ∀ t, γ t = ζ t)
    (hζ : ζ.range ⊆ K.offFoot) (he : e.arc ∩ ζ.range = {(K.cap.disc₂ 0 : K.base)})
    (P : T.Pair K.base) (hP : (T.upper P).Bounds ζ) {g : Diffeo F F} {h : Diffeo K.base K.base}
    (hh : K.IsFootPush γ h) (hK : K.Induces K g h)
    (h' : g '' e.curve.range = e'.curve.range) : T.birth K e P = T.birth K e' P := by
  have h0 : ζ 0 = K.cap.disc₂ 0 := (hγ 0).symm.trans γ.source
  have h1 : ζ 1 = K.cap.disc₂ 0 := (hγ 1).symm.trans γ.target
  have hw : K.base.point ∉ ζ.range := fun h => (hζ h).1 rfl
  have hζc : Continuous ζ := ζ.contMDiff_toFun.continuous
  obtain ⟨D, hD, hDi, hDw, heD⟩ := e.exists_plane (O := {K.base.point}ᶜ)
    isClosed_singleton.isOpen_compl fun x hx h => e.point_notMem_arc (h ▸ hx)
  replace heD := heD.trans (image_subset_range _ _)
  have hDo : IsOpen (range D) := hD.isLocalHomeomorph.isOpenMap.isOpen_range
  obtain ⟨r, hr, hrD⟩ := Metric.eventually_nhds_iff.1 (hζc.continuousAt.eventually_mem (x := 0)
    (hDo.mem_nhds (h0 ▸ heD (.inl (.inr rfl)))))
  set α := min (r / 2) (1 / 4) with hα
  have hα0 : 0 < α := lt_min (half_pos hr) (by norm_num)
  have hαr : α < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hα1 : α ≤ 1 / 4 := min_le_right _ _
  have hζD : ∀ t ∈ Icc 0 α ∪ Icc (1 - α) 1, ζ t ∈ range D := by
    have h2 : ∀ t, |t| ≤ α → ζ t ∈ range D := fun t ht =>
      hrD (by rw [Real.dist_0_eq_abs]; exact ht.trans_lt hαr)
    rintro t (ht | ht)
    · exact h2 t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
    · have h3 := h2 (t - 1) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rwa [← ζ.periodic (t - 1), sub_add_cancel] at h3
  have hC : IsClosed (ζ '' Icc α (1 - α)) := (isCompact_Icc.image hζc).isClosed
  have hinj : ∀ {s t}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → ζ s = ζ t → s = t :=
    fun {s t} hs ht h => by
      obtain ⟨n, rfl⟩ := ζ.injective_mod s t h
      have h2 : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
      have h3 : (-1 : ℝ) < n := by linarith [hs.2, ht.1]
      norm_cast at h2 h3
      simp [show n = 0 by omega]
  have heC : Disjoint e.arc (ζ '' Icc α (1 - α)) := disjoint_right.2 fun x hx h => by
    obtain ⟨t, ht, rfl⟩ := hx
    have h2 := hinj ⟨hα0.le.trans ht.1, by linarith [ht.2]⟩ ⟨le_rfl, one_pos⟩
      (h0 ▸ he.subset ⟨h, mem_range_self t⟩ : ζ t = ζ 0)
    linarith [ht.1]
  obtain ⟨D', hD', -, hDD', heD'⟩ := e.exists_plane (hDo.sdiff hC) fun x hx =>
    ⟨heD hx, disjoint_left.1 heC hx⟩
  obtain ⟨y, j, β, hβ, hj, hjy, hjc, hb⟩ := hT.exists_dual_along e h0 hw hP
    hD'.isLocalHomeomorph.isOpenMap.isOpen_range (isPreconnected_range hD'.contMDiff.continuous)
    (heD'.trans (image_subset_range _ _)) hα0
  have hjj : ∀ x, j.symm (j x) = x := j.toDiffeomorph.symm_apply_apply
  have hR : ∀ u : Path K.second K.second, (∀ t, (u t : K.base) ∈ range D) →
      (Arrow.refl P).FixesLoop e u := fun u hu =>
    Arrow.fixesLoop_of_plane _ e hD hDi (fun h => hDw h rfl) heD hu
  have hYD : ∀ t ∈ Icc 0 α ∪ Icc (1 - α) 1, j.symm (ζ t) ∈ range D := fun t ht => by
    by_contra h
    have h2 := hj _ fun h' => h (hDD' h').1
    rw [← h2] at h
    exact h ((j.toDiffeomorph.apply_symm_apply (ζ t)).symm ▸ hζD t ht)
  have hYζ : ∀ t ∈ Icc α (1 - α), ζ t = j.symm (ζ t) := fun t ht =>
    (Diffeo.symm_apply_eq (hj _ fun h => (hDD' h).2 ⟨t, ht, rfl⟩)).symm
  have hy : y.arc = (fun t => j.symm (ζ t)) '' Icc 0 β := by
    rw [← image_image j.symm ζ, ← hjy, image_image]
    exact ((image_congr fun x _ => hjj x).trans (image_id' _)).symm
  have hYc : Continuous fun t => j.symm (ζ t) := j.symm.toDiffeomorph.continuous.comp hζc
  let W : C(ℝ, K.offFoot) := ⟨fun t => ⟨ζ t, hζ ⟨t, rfl⟩⟩, hζc.subtype_mk _⟩
  obtain ⟨l, hl⟩ := exists_path_of_mem (x := K.second) (y := K.second) (p := γ)
    fun t => hζ ⟨t, (hγ t).symm⟩
  have hYi : InjOn (fun t => j.symm (ζ t)) (Icc 0 β) := fun s hs t ht h =>
    hinj ⟨hs.1, hs.2.trans_lt hβ.2⟩ ⟨ht.1, ht.2.trans_lt hβ.2⟩ (j.symm.toDiffeomorph.injective h)
  have hne : j (K.cap.disc₁ 0) ≠ j (K.cap.disc₂ 0) := fun h =>
    disjoint_left.1 K.cap.disjoint_discs ⟨0, rfl⟩ ⟨0, (j.toDiffeomorph.injective h).symm⟩
  have h2 : j (K.cap.disc₁ 0) ∈ ({ζ 0, ζ β} : Set K.base) := hjc ▸ mem_image_of_mem j (.inl rfl)
  have h3 : j (K.cap.disc₂ 0) ∈ ({ζ 0, ζ β} : Set K.base) := hjc ▸ mem_image_of_mem j (.inr rfl)
  have key : (Arrow.refl P).FixesLoop e l := by
    rcases h2 with h2 | (h2 : _ = _)
    · have h4 := h3.resolve_left fun h => hne (h2.trans h.symm)
      exact fixesLoop_of_arc hb hDo (fun h => hDw h rfl) hR heD (α := α) (β := 1 - α) hα0 hα0.le
        (by linarith) (by linarith) hβ.1 hYc.continuousOn hYi hy (h2 ▸ hjj _) (h4 ▸ hjj _)
        (fun t ht => hYD t (ht.imp id fun h => ⟨h.1, h.2.trans hβ.2.le⟩)) (W := W)
        (Subtype.ext h0) (Subtype.ext h1) hζD hYζ fun t => Subtype.ext ((hl t).trans (hγ t))
    · have h4 := h3.resolve_right fun h => hne (h2.trans h.symm)
      have hrev : ∀ {t}, t ∈ Icc 0 α ∪ Icc (1 - α) 1 → 1 - t ∈ Icc 0 α ∪ Icc (1 - α) 1 := by
        rintro t (ht | ht)
        · exact .inr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · exact .inl ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine l.symm_symm ▸ Arrow.FixesLoop.symm (fixesLoop_of_arc hb hDo (fun h => hDw h rfl) hR heD
        (Y := fun t => j.symm (ζ (1 - t))) (b₀ := 1 - β) (b₁ := 1) (α := α) (β := 1 - α)
        (by linarith [hβ.1]) hα0.le (by linarith) (by linarith) (by linarith)
        (hYc.comp (continuous_const.sub continuous_id)).continuousOn
        (fun s hs t ht h => sub_right_injective (hYi ⟨sub_nonneg.2 hs.2, sub_le_comm.1 hs.1⟩
          ⟨sub_nonneg.2 ht.2, sub_le_comm.1 ht.1⟩ h)) ?_ ?_ ?_
        (fun t ht => hYD _ (hrev (ht.imp (fun h => ⟨by linarith [h.1, hβ.2], h.2⟩) id)))
        (W := W.comp ⟨fun t => 1 - t, continuous_const.sub continuous_id⟩)
        (Subtype.ext ((congrArg ζ (sub_zero 1)).trans h1))
        (Subtype.ext ((congrArg ζ (sub_self 1)).trans h0)) (fun t ht => hζD _ (hrev ht))
        (fun t ht => hYζ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        fun t => Subtype.ext ((hl _).trans (hγ _)))
      · rw [hy, ← image_image (fun t => j.symm (ζ t)) (fun t => 1 - t), image_const_sub_Icc,
          sub_self, sub_sub_cancel]
      · simpa [← h2] using hjj _
      · simpa [← h4] using hjj _
  obtain ⟨g', k, hk, hx⟩ := key
  obtain ⟨e₂, he₂, hb₂⟩ := hx.exists_image
  rw [show l.map continuous_subtype_val = γ from Path.ext (funext hl)] at hk
  obtain ⟨_, h5⟩ := Arrow.exists_comp_eqToHom (hb₂.trans
    ((Arrow.isInvariantRel_handle _).of_isotopicThrough hx.induces hK hk.eventually_eq
      hh.eventually_eq (hk.isotopicThrough hh) he₂ h'))
  simpa [Arrow.handle, Arrow.refl] using h5

end BendTheory

end FurtherProofs.FloerNaturality

end
