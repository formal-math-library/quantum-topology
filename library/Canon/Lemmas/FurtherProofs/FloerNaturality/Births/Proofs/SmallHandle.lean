/-
A small handle attached to a based surface.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs

/-!
# Attaching a small handle

A closed oriented surface less the centres of two disjoint discs, glued to an annulus, is a closed
oriented surface that, cut along the core of the annulus and capped, is the old one. So every based
surface comes by surgery on a circle with a dual circle whose arc lies in a given open set.

## Main results

* `FurtherProofs.FloerNaturality.exists_cutAndCap_of_discs`: the inverse of surgery on a circle.
* `FurtherProofs.FloerNaturality.exists_smallHandle`: the handle over an open set.
-/

open Set Function Filter Topology Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- In an open set of an oriented surface there is a disc with a given orientation. -/
theorem exists_oriented_disc (F : ClosedOrientedManifold 2)
    (o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) {U : Set F.carrier}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ δ : EuclideanSpace ℝ (Fin 2) → F.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ δ ∧
      Injective δ ∧ range δ ⊆ U ∧ IsOrientationPreserving o F.orientation δ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc, hemb, hcU, -⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) hU hx
  have hall : ∀ {δ : EuclideanSpace ℝ (Fin 2) → F.carrier},
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ δ → PreservesOrientationAt o F.orientation δ 0 →
        IsOrientationPreserving o F.orientation δ := fun hδ h y =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (hδ z).contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential (hδ z) (by simp)) (mem_univ 0) h (mem_univ y)
  rcases preservesOrientationAt_or_neg (o := o) (o' := F.orientation)
    (bijective_differential (hc 0) (by simp)) with h | h
  · exact ⟨c, hc, hemb.injective, hcU, hall hc h⟩
  -- a reflection of the plane
  let K := Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
  let R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    K.reflection.toContinuousLinearEquiv
  have hR : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ R := fun v => R.toDiffeomorph.isLocalDiffeomorph v
  have hcR : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (c ∘ R) := fun v => (hR v).comp (hg := hc _)
  refine ⟨c ∘ R, hcR, hemb.injective.comp R.injective, (range_comp_subset_range _ _).trans hcU,
    hall hcR ?_⟩
  refine (preservesOrientationAt_or_neg (bijective_differential (hcR 0) (by simp))).resolve_right
    fun h' => ?_
  have h0 : PreservesOrientationAt o o R 0 := by
    refine PreservesOrientationAt.of_comp_left (g := c) (o'' := -F.orientation) ?_ h' ?_ ?_
    · rwa [map_zero]
    · exact (hc _).contMDiffAt.mdifferentiableAt (by simp)
    · exact (hR 0).contMDiffAt.mdifferentiableAt (by simp)
  unfold PreservesOrientationAt differential at h0
  rw [mfderiv_eq_fderiv, R.fderiv, map_zero, preservesOrientation_self_iff_det_pos] at h0
  have hdet : LinearMap.det K.reflection.toLinearMap = -1 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [K.det_reflection, Submodule.finrank_orthogonal_span_singleton (n := 1) (by simp), pow_one]
  linarith [hdet.symm.trans_gt h0]

/-- A local diffeomorphism of the plane that is periodic and injective modulo its period is a
band. -/
theorem isAnnularBand_of_isLocalDiffeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e) (hper : ∀ x s, e (x + 1, s) = e (x, s))
    (hinj : ∀ p q, e p = e q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m) : IsAnnularBand (𝓡 2) e :=
  ⟨he.contMDiff, hper, hinj, fun q => by
    rw [← (he q).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((he q).mfderivToContinuousLinearEquiv (by simp)).bijective⟩

/-- **The inverse of surgery on a circle**: two disjoint discs of a closed oriented surface are the
caps of a surface cut along a circle. -/
theorem exists_cutAndCap_of_discs {S F : ClosedOrientedManifold 2}
    {γ₀ : SimpleClosedCurve (𝓡 2) S.carrier} (c₀ : γ₀.CutAndCap)
    {δ₁ δ₂ : EuclideanSpace ℝ (Fin 2) → F.carrier} (h₁ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ δ₁)
    (h₂ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ δ₂) (i₁ : Injective δ₁) (i₂ : Injective δ₂)
    (hdis : Disjoint (range δ₁) (range δ₂))
    {o₁ o₂ : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (ho₁ : IsOrientationPreserving o₁ c₀.surface.orientation c₀.disc₁)
    (ho₂ : IsOrientationPreserving o₂ c₀.surface.orientation c₀.disc₂)
    (ho₁' : IsOrientationPreserving o₁ F.orientation δ₁)
    (ho₂' : IsOrientationPreserving o₂ F.orientation δ₂) :
    ∃ (G : ClosedOrientedManifold 2) (γ : SimpleClosedCurve (𝓡 2) G.carrier) (c : γ.CutAndCap)
      (h : c.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier),
      IsOrientationPreserving c.surface.orientation F.orientation h ∧
        (∀ v, h (c.disc₁ v) = δ₁ v) ∧ ∀ v, h (c.disc₂ v) = δ₂ v := by
  classical
  have he := c₀.isAnnularBand_band
  have hloc := he.isLocalDiffeomorph
  let e := c₀.band
  have hγ : ∀ q, e q ∈ γ₀.range ↔ q.2 = 0 := fun q => by
    refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨q.1, (c₀.band_core q.1).symm.trans (by rw [← h])⟩⟩
    exact (he.injective_mod (t, 0) q ((c₀.band_core t).trans ht)).1.symm
  have hne : δ₁ 0 ≠ δ₂ 0 := disjoint_iff_forall_ne.1 hdis ⟨0, rfl⟩ ⟨0, rfl⟩
  let A : TopologicalSpace.Opens F.carrier :=
    ⟨{δ₁ 0, δ₂ 0}ᶜ, (Set.toFinite _).isClosed.isOpen_compl⟩
  let B : TopologicalSpace.Opens S.carrier := ⟨range e, hloc.isOpenMap.isOpen_range⟩
  -- the map of the discs
  let T : c₀.surface.carrier → F.carrier := extend c₀.disc₁ δ₁ (extend c₀.disc₂ δ₂ fun _ => δ₁ 0)
  have hT₁ : ∀ v, T (c₀.disc₁ v) = δ₁ v := fun v => c₀.injective_disc₁.extend_apply _ _ v
  have hT₂ : ∀ v, T (c₀.disc₂ v) = δ₂ v := fun v =>
    (extend_apply' _ _ _ fun ⟨w, hw⟩ =>
      disjoint_left.1 c₀.disjoint_discs ⟨w, hw⟩ ⟨v, rfl⟩).trans
      (c₀.injective_disc₂.extend_apply _ _ v)
  -- the gluing map
  let g : S.carrier → F.carrier := T ∘ c₀.toFun
  have hg₁ : ∀ q : ℝ × ℝ, 0 < q.2 → g (e q) = δ₁ (turnPolar q) := fun q hq =>
    (congrArg T (c₀.toFun_band_pos q hq)).trans (hT₁ _)
  have hg₂ : ∀ q : ℝ × ℝ, q.2 < 0 → g (e q) = δ₂ (turnPolar (q.1, -q.2)) := fun q hq =>
    (congrArg T (c₀.toFun_band_neg q hq)).trans (hT₂ _)
  have hpol : ∀ q : ℝ × ℝ, q.2 ≠ 0 → turnPolar q ≠ 0 := fun q hq h => hq (by
    simpa [norm_turnPolar] using congrArg (‖·‖) h)
  have hcut : ∀ x ∉ γ₀.range, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c₀.toFun x := fun x hx =>
    ⟨⟨⟨c₀.toFun, c₀.invFun, γ₀.rangeᶜ, {c₀.disc₁ 0, c₀.disc₂ 0}ᶜ, c₀.mapsTo_toFun,
      c₀.mapsTo_invFun, c₀.leftInvOn, c₀.rightInvOn⟩, γ₀.isCompact_range.isClosed.isOpen_compl,
      (Set.toFinite _).isClosed.isOpen_compl, c₀.contMDiffOn_toFun, c₀.contMDiffOn_invFun⟩, hx,
      fun _ _ => rfl⟩
  have hside : ∀ q : ℝ × ℝ, q.2 ≠ 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g (e q) ∧
      PreservesOrientationAt S.orientation F.orientation g (e q) ∧ g (e q) ∈ A := fun q hq => by
    have hx : e q ∉ γ₀.range := fun h => hq ((hγ q).1 h)
    have key : ∀ {d : EuclideanSpace ℝ (Fin 2) → c₀.surface.carrier}
        {δ : EuclideanSpace ℝ (Fin 2) → F.carrier}
        {o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)},
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d → IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ δ →
        IsOrientationPreserving o c₀.surface.orientation d →
        IsOrientationPreserving o F.orientation δ → (∀ v, T (d v) = δ v) → c₀.toFun (e q) = d v →
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g (e q) ∧
          PreservesOrientationAt S.orientation F.orientation g (e q) := by
      intro d δ o v hd hδ hod hoδ hT hv
      have hTd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ T (d v) :=
        IsLocalDiffeomorphAt.of_comp_right (hd v) ((hδ v).congr_of_eventuallyEq (.of_forall hT))
      have hTo : PreservesOrientationAt c₀.surface.orientation F.orientation T (d v) :=
        PreservesOrientationAt.of_comp_right (f := d) (hod v)
          (PreservesOrientationAt.congr (hoδ v) (.of_forall hT))
          (hTd.contMDiffAt.mdifferentiableAt (by simp))
          ((hd v).contMDiffAt.mdifferentiableAt (by simp))
      rw [← hv] at hTd hTo
      exact ⟨(hcut _ hx).comp (hg := hTd), PreservesOrientationAt.comp hTo
        (c₀.preservesOrientationAt _ hx) (hTd.contMDiffAt.mdifferentiableAt (by simp))
        ((hcut _ hx).contMDiffAt.mdifferentiableAt (by simp))⟩
    rcases hq.lt_or_gt with h | h
    · obtain ⟨k₁, k₂⟩ := key c₀.isLocalDiffeomorph_disc₂ h₂ ho₂ ho₂' hT₂ (c₀.toFun_band_neg q h)
      refine ⟨k₁, k₂, ?_⟩
      rw [hg₂ q h]
      rintro (h' | h')
      · exact disjoint_left.1 hdis ⟨0, h'.symm⟩ ⟨_, rfl⟩
      · exact hpol _ (neg_ne_zero.2 hq) (i₂ h')
    · obtain ⟨k₁, k₂⟩ := key c₀.isLocalDiffeomorph_disc₁ h₁ ho₁ ho₁' hT₁ (c₀.toFun_band_pos q h)
      refine ⟨k₁, k₂, ?_⟩
      rw [hg₁ q h]
      rintro (h' | h')
      · exact hpol _ hq (i₁ h')
      · exact disjoint_left.1 hdis ⟨_, rfl⟩ ⟨0, h'.symm⟩
  have hinj : ∀ q q' : ℝ × ℝ, q.2 ≠ 0 → q'.2 ≠ 0 → g (e q) = g (e q') → e q = e q' := by
    intro q q' hq hq' h
    refine c₀.leftInvOn.injOn (fun h => hq ((hγ q).1 h)) (fun h => hq' ((hγ q').1 h)) ?_
    rcases hq.lt_or_gt with h₀ | h₀ <;> rcases hq'.lt_or_gt with h₀' | h₀'
    · rw [hg₂ q h₀, hg₂ q' h₀'] at h
      rw [c₀.toFun_band_neg q h₀, c₀.toFun_band_neg q' h₀', i₂ h]
    · rw [hg₂ q h₀, hg₁ q' h₀'] at h
      exact (disjoint_left.1 hdis ⟨_, h.symm⟩ ⟨_, rfl⟩).elim
    · rw [hg₁ q h₀, hg₂ q' h₀'] at h
      exact (disjoint_left.1 hdis ⟨_, h⟩ ⟨_, rfl⟩).elim
    · rw [hg₁ q h₀, hg₁ q' h₀'] at h
      rw [c₀.toFun_band_pos q h₀, c₀.toFun_band_pos q' h₀', i₁ h]
  let b : ℝ × ℝ → B := fun q => ⟨e q, q, rfl⟩
  have hb : ∀ x : B, ∃ q, b q = x := fun x => x.2.imp fun q hq => Subtype.ext hq
  let a₀ : A := ⟨g (e (0, 1)), (hside (0, 1) one_ne_zero).2.2⟩
  have : Nonempty B := ⟨b 0⟩
  let f : B → A := fun x => if h : g x ∈ A then ⟨g x, h⟩ else a₀
  let U : Set B := {x | (x : S.carrier) ∉ γ₀.range}
  have hU : IsOpen U := γ₀.isCompact_range.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hbU : ∀ q, b q ∈ U ↔ q.2 ≠ 0 := fun q => not_congr (hγ q)
  have hfb : ∀ q : ℝ × ℝ, q.2 ≠ 0 → (f (b q) : F.carrier) = g (e q) := fun q hq =>
    congrArg Subtype.val (dif_pos (hside q hq).2.2)
  have hev : ∀ q : ℝ × ℝ, q.2 ≠ 0 → (Subtype.val ∘ f) =ᶠ[𝓝 (b q)] g ∘ Subtype.val := fun q hq => by
    filter_upwards [hU.mem_nhds ((hbU q).2 hq)] with x hx
    obtain ⟨q', rfl⟩ := hb x
    exact hfb q' ((hbU q').1 hx)
  have hfd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x := by
    intro x hx
    obtain ⟨q, rfl⟩ := hb x
    have hq := (hbU q).1 hx
    have h := ((B.isLocalDiffeomorph_val (I := 𝓡 2) (n := ∞) (b q)).comp
      (hg := (hside q hq).1)).congr_of_eventuallyEq (hev q hq)
    exact IsLocalDiffeomorphAt.of_comp (A.isLocalDiffeomorph_val _)
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt) h
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (f := f) hfd
    (fun x hx x' hx' h => by
      obtain ⟨q, rfl⟩ := hb x
      obtain ⟨q', rfl⟩ := hb x'
      have hq := (hbU q).1 hx
      have hq' := (hbU q').1 hx'
      exact Subtype.ext (hinj q q' hq hq'
        ((hfb q hq).symm.trans ((congrArg Subtype.val h).trans (hfb q' hq'))))) hU
  have hΦo : ∀ x ∈ Φ.source, PreservesOrientationAt (S.orientation.restrict B)
      (F.orientation.restrict A) Φ x := by
    intro x hx
    rw [hΦs] at hx
    obtain ⟨q, rfl⟩ := hb x
    have hq := (hbU q).1 hx
    rw [hΦ]
    refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := F.orientation)
      (F.orientation.isOrientationPreserving_restrict A _) ?_
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((hfd _ hx).contMDiffAt.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.congr (PreservesOrientationAt.comp (hside q hq).2.1
      (S.orientation.isOrientationPreserving_restrict B _)
      ((hside q hq).1.contMDiffAt.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) (hev q hq)
  have hΦb : ∀ q : ℝ × ℝ, q.2 ≠ 0 → OpenGluing.right Φ (b q) = OpenGluing.left Φ (f (b q)) :=
    fun q hq => (OpenGluing.right_of_mem (hΦs.symm ▸ (hbU q).2 hq)).trans
      (congrArg _ (congrFun hΦ (b q)))
  -- polar coordinates
  have hexp : ∀ v : EuclideanSpace ℝ (Fin 2), ∃ s ∈ Icc (-1 : ℝ) 1, turnPolar (s, ‖v‖) = v :=
    fun v => by
      refine ⟨_, ⟨?_, ?_⟩, turnPolar_arg v⟩
      · rw [le_div_iff₀ Real.two_pi_pos]
        linarith [Complex.neg_pi_lt_arg (Complex.orthonormalBasisOneI.repr.symm v), Real.pi_pos]
      · rw [div_le_one Real.two_pi_pos]
        linarith [Complex.arg_le_pi (Complex.orthonormalBasisOneI.repr.symm v), Real.pi_pos]
  have hdisc : ∀ (a : A) (r : ℝ), (a : F.carrier) ∈ δ₁ '' closedBall 0 r ∪ δ₂ '' closedBall 0 r →
      ∃ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r, q.2 ≠ 0 ∧ f (b q) = a := by
    rintro a r (⟨v, hv, hva⟩ | ⟨v, hv, hva⟩) <;> obtain ⟨s, hs, hsv⟩ := hexp v <;>
      rw [mem_closedBall_zero_iff] at hv
    · have h0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => a.2 (.inl (hva.symm.trans (congrArg δ₁ h)))
      refine ⟨(s, ‖v‖), ⟨hs, by simp only; linarith, hv⟩, h0.ne', Subtype.ext ?_⟩
      rw [hfb _ h0.ne', hg₁ _ h0, hsv, hva]
    · have h0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => a.2 (.inr (hva.symm.trans (congrArg δ₂ h)))
      refine ⟨(s, -‖v‖), ⟨hs, by simp only; linarith, by simp only; linarith⟩,
        (neg_neg_of_pos h0).ne, Subtype.ext ?_⟩
      rw [hfb _ (neg_neg_of_pos h0).ne, hg₂ _ (neg_neg_of_pos h0), neg_neg, hsv, hva]
  have hδK : IsCompact (δ₁ '' closedBall 0 1 ∪ δ₂ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image h₁.contMDiff.continuous).union
      ((isCompact_closedBall _ _).image h₂.contMDiff.continuous)
  have hbc : Continuous b := he.contMDiff.continuous.subtype_mk _
  have : T2Space (OpenGluing Φ) := OpenGluing.t2Space fun a ha x hx => by
    refine ⟨Subtype.val ⁻¹' (δ₁ '' closedBall 0 1 ∪ δ₂ '' closedBall 0 1)ᶜ,
      (hδK.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds fun h => ha ?_,
      Subtype.val ⁻¹' (e '' strip 1), (((he.isBandOn one_pos).isOpen_image (isOpen_strip 1)
        Subset.rfl).preimage continuous_subtype_val).mem_nhds ?_, fun y hy hys hyK => hyK ?_⟩
    · obtain ⟨q, -, hq, rfl⟩ := hdisc a 1 h
      exact hΦt ▸ mem_image_of_mem f ((hbU q).2 hq)
    · obtain ⟨q, rfl⟩ := hb x
      rw [hΦs, hbU, not_not] at hx
      exact ⟨q, by simp [strip, hx], rfl⟩
    · obtain ⟨q, hq : |q.2| < 1, hqy⟩ := hy
      obtain rfl : b q = y := Subtype.ext hqy
      rw [hΦs, hbU] at hys
      rw [hΦ, hfb q hys]
      rcases hys.lt_or_gt with h | h
      · rw [hg₂ q h]
        exact .inr (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by
          rw [norm_turnPolar, abs_neg]; exact hq.le)))
      · rw [hg₁ q h]
        exact .inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by
          rw [norm_turnPolar]; exact hq.le)))
  have : CompactSpace (OpenGluing Φ) := by
    have hopen : IsOpen (δ₁ '' ball 0 1 ∪ δ₂ '' ball 0 1) :=
      (h₁.isOpenMap _ isOpen_ball).union (h₂.isOpenMap _ isOpen_ball)
    refine OpenGluing.compactSpace (K := Subtype.val ⁻¹' (δ₁ '' ball 0 1 ∪ δ₂ '' ball 0 1)ᶜ)
      (K' := b '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ?_
      ((isCompact_Icc.prod isCompact_Icc).image hbc) fun x => ?_
    · rw [Subtype.isCompact_iff]
      convert hopen.isClosed_compl.isCompact using 1
      refine Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, ?_⟩, rfl⟩
      rintro (rfl | rfl)
      · exact hy (.inl ⟨0, mem_ball_self one_pos, rfl⟩)
      · exact hy (.inr ⟨0, mem_ball_self one_pos, rfl⟩)
    obtain ⟨a, rfl⟩ | ⟨y, hy, rfl⟩ := OpenGluing.exists_left_or_right x
    · by_cases ha : (a : F.carrier) ∈ δ₁ '' ball 0 1 ∪ δ₂ '' ball 0 1
      · obtain ⟨q, hq, hq0, rfl⟩ := hdisc a 1 (union_subset_union
          (image_mono ball_subset_closedBall) (image_mono ball_subset_closedBall) ha)
        exact .inr ⟨b q, mem_image_of_mem b hq, hΦb q hq0⟩
      · exact .inl ⟨a, ha, rfl⟩
    · obtain ⟨q, rfl⟩ := hb y
      rw [hΦs, hbU, not_not] at hy
      refine .inr ⟨b q, ⟨(Int.fract q.1, q.2), ⟨⟨?_, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩, rfl⟩
      · linarith [Int.fract_nonneg q.1]
      · simp [hy]
      · refine Subtype.ext ?_
        have := apply_add_int_of_periodic he.periodic (Int.fract q.1) q.2 ⌊q.1⌋
        rw [Int.fract_add_floor] at this
        exact this.symm
  let G : ClosedOrientedManifold 2 :=
    { carrier := OpenGluing Φ, orientation := OpenGluing.orientation hΦo }
  -- the circle
  have hbd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ b := fun q =>
    IsLocalDiffeomorphAt.of_comp (B.isLocalDiffeomorph_val _) hbc.continuousAt (hloc q)
  have hband : IsAnnularBand (𝓡 2) (OpenGluing.right Φ ∘ b) :=
    isAnnularBand_of_isLocalDiffeomorph
      (fun q => (hbd q).comp (K := 𝓡 2) (P := OpenGluing Φ) (OpenGluing.isLocalDiffeomorph_right _))
      (fun x s => congrArg (OpenGluing.right Φ) (Subtype.ext (he.periodic x s)))
      fun p q h => he.injective_mod p q (congrArg Subtype.val (OpenGluing.right_injective h))
  have hrange : (hband.parallel 0).rangeᶜ = range (OpenGluing.left Φ) := by
    ext x
    obtain ⟨a, rfl⟩ | ⟨y, hy, rfl⟩ := OpenGluing.exists_left_or_right x
    · refine iff_of_true ?_ ⟨a, rfl⟩
      rintro ⟨t, ht⟩
      have := (OpenGluing.left_eq_right_iff.1 ht.symm).1
      rw [hΦs, hbU] at this
      exact this rfl
    · refine iff_of_false (not_not.2 ?_) ?_
      · obtain ⟨q, rfl⟩ := hb y
        rw [hΦs, hbU, not_not] at hy
        exact ⟨q.1, congrArg (OpenGluing.right Φ ∘ b) (Prod.ext rfl hy.symm)⟩
      · rintro ⟨a, ha⟩
        exact hy (OpenGluing.left_eq_right_iff.1 ha).1
  have hleft : ∀ x ∈ (hband.parallel 0).rangeᶜ, ∃ a, OpenGluing.left Φ a = x := fun x hx =>
    hrange.subset hx
  -- the maps of the surfaces
  let u : OpenGluing Φ → F.carrier := extend (OpenGluing.left Φ) Subtype.val fun _ => δ₁ 0
  let v : F.carrier → OpenGluing Φ := fun y =>
    if h : y ∈ A then OpenGluing.left Φ ⟨y, h⟩ else OpenGluing.right Φ (b 0)
  have hu : ∀ a, u (OpenGluing.left Φ a) = a := fun a =>
    OpenGluing.left_injective.extend_apply _ _ a
  have hv : ∀ a : A, v a = OpenGluing.left Φ a := fun a => dif_pos a.2
  have hub : ∀ q : ℝ × ℝ, q.2 ≠ 0 → u (OpenGluing.right Φ (b q)) = g (e q) := fun q hq => by
    rw [hΦb q hq, hu, hfb q hq]
  have hud : ∀ a, ContMDiffAt (𝓡 2) (𝓡 2) ∞ u (OpenGluing.left Φ a) := fun a => by
    have hl := OpenGluing.isLocalDiffeomorph_left (Φ := Φ) a
    refine (contMDiff_subtype_val.contMDiffAt.comp _
      hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
    conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact hu _
  refine ⟨G, hband.parallel 0, {
    surface := F
    band := OpenGluing.right Φ ∘ b
    isAnnularBand_band := hband
    band_core := fun _ => rfl
    toFun := u
    invFun := v
    disc₁ := δ₁
    disc₂ := δ₂
    isLocalDiffeomorph_disc₁ := h₁
    isLocalDiffeomorph_disc₂ := h₂
    injective_disc₁ := i₁
    injective_disc₂ := i₂
    disjoint_discs := hdis
    contMDiffOn_toFun := fun x hx => by
      obtain ⟨a, rfl⟩ := hleft x hx
      exact (hud a).contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => (contMDiffAt_subtype_iff.1
      (((OpenGluing.isLocalDiffeomorph_left (Φ := Φ)).contMDiff
        (⟨y, hy⟩ : A)).congr_of_eventuallyEq (.of_forall hv))).contMDiffWithinAt
    mapsTo_toFun := fun x hx => by
      obtain ⟨a, rfl⟩ := hleft x hx
      rw [hu]
      exact a.2
    mapsTo_invFun := fun y hy => by
      rw [hrange, hv ⟨y, hy⟩]
      exact mem_range_self _
    leftInvOn := fun x hx => by
      obtain ⟨a, rfl⟩ := hleft x hx
      rw [hu, hv]
    rightInvOn := fun y hy => by rw [hv ⟨y, hy⟩, hu]
    preservesOrientationAt := fun x hx => by
      obtain ⟨a, rfl⟩ := hleft x hx
      exact PreservesOrientationAt.of_comp_right (f := OpenGluing.left Φ)
        (OpenGluing.isOrientationPreserving_left hΦo a)
        (PreservesOrientationAt.congr (F.orientation.isOrientationPreserving_restrict A a)
          (.of_forall hu)) ((hud a).mdifferentiableAt (by simp))
        ((OpenGluing.isLocalDiffeomorph_left a).contMDiffAt.mdifferentiableAt (by simp))
    toFun_band_pos := fun q hq => (hub q hq.ne').trans (hg₁ q hq)
    toFun_band_neg := fun q hq => (hub q hq.ne).trans (hg₂ q hq) }, Diffeomorph.refl _ _ _,
    isOrientationPreserving_id _, fun _ => rfl, fun _ => rfl⟩

/-- **A small handle**: every based surface comes by surgery on a circle with a dual circle whose
arc lies in a given open set. -/
theorem exists_smallHandle (F : BasedSurface) {B : Set F} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ (F₂ : BasedSurface) (K : Cut F₂) (e : K.Dual) (h : K.base.Diffeo F),
      h '' e.arc ⊆ B := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  -- a disc
  obtain ⟨D, hD, hDe, hDB, hDp⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) → F,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D ∧ IsOpenEmbedding D ∧ range D ⊆ B ∧
        F.point ∉ range D := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨D₀, -, hD₀, hD₀B, -⟩ := exists_modelSpace_embedding_subset
      (E := EuclideanSpace ℝ (Fin 2)) hB hx
    obtain ⟨y, hy, hyB⟩ : ∃ y, y ≠ F.point ∧ y ∈ B := by
      by_cases h : D₀ 0 = F.point
      · refine ⟨D₀ (EuclideanSpace.single 0 1), fun h' => ?_, hD₀B (mem_range_self _)⟩
        simpa using hD₀.injective (h'.trans h.symm)
      · exact ⟨_, h, hD₀B (mem_range_self _)⟩
    obtain ⟨D, hD, hDe, hDB, -⟩ := exists_modelSpace_embedding_subset
      (E := EuclideanSpace ℝ (Fin 2)) (hB.sdiff isClosed_singleton) ⟨hyB, hy⟩
    exact ⟨D, hD, hDe, hDB.trans sdiff_subset, fun h => (hDB h).2 rfl⟩
  -- a circle that is cut and capped
  obtain ⟨γ₀, ⟨c₀⟩⟩ : ∃ γ₀ : SimpleClosedCurve (𝓡 2) F, Nonempty γ₀.CutAndCap := by
    let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hc := CircleBand.isAnnularBand_band one_lt_two
    have hb : IsAnnularBand (𝓡 2) (D ∘ L ∘ CircleBand.band 2) :=
      isAnnularBand_of_isLocalDiffeomorph
        (fun q => ((hc.isLocalDiffeomorph q).comp (hg := L.toDiffeomorph.isLocalDiffeomorph _)).comp
          (hg := hD _))
        (fun x s => congrArg (D ∘ L) (hc.periodic x s))
        fun p q h => hc.injective_mod p q (L.injective (hDe.injective h))
    exact ⟨hb.parallel 0, (hb.parallel 0).nonempty_cutAndCap⟩
  obtain ⟨o₁, ho₁⟩ : ∃ o, IsOrientationPreserving o c₀.surface.orientation c₀.disc₁ :=
    ⟨_, ManifoldOrientation.isOrientationPreserving_comap _ _
      (c₀.isLocalDiffeomorph_disc₁.contMDiff.of_le (by simp)) fun v =>
        bijective_differential (c₀.isLocalDiffeomorph_disc₁ v) (by simp)⟩
  obtain ⟨o₂, ho₂⟩ : ∃ o, IsOrientationPreserving o c₀.surface.orientation c₀.disc₂ :=
    ⟨_, ManifoldOrientation.isOrientationPreserving_comap _ _
      (c₀.isLocalDiffeomorph_disc₂.contMDiff.of_le (by simp)) fun v =>
        bijective_differential (c₀.isLocalDiffeomorph_disc₂ v) (by simp)⟩
  -- the surface with the handle
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  obtain ⟨δ₁, h₁, i₁, hδ₁, ho₁'⟩ := exists_oriented_disc F.surface o₁
    (hDe.isOpenMap _ (isOpen_ball (x := 0) (ε := 1))) ⟨_, 0, mem_ball_self one_pos, rfl⟩
  obtain ⟨δ₂, h₂, i₂, hδ₂, ho₂'⟩ := exists_oriented_disc F.surface o₂
    (hDe.isOpenMap _ (isOpen_ball (x := p) (ε := 1))) ⟨_, p, mem_ball_self one_pos, rfl⟩
  have hdis : Disjoint (range δ₁) (range δ₂) :=
    ((disjoint_image_iff hDe.injective).2 (ball_disjoint_ball (by
      rw [dist_zero_left]; simp [p]; norm_num))).mono hδ₁ hδ₂
  obtain ⟨G, γ, c, h, hh, hd₁, hd₂⟩ :=
    exists_cutAndCap_of_discs c₀ h₁ h₂ i₁ i₂ hdis ho₁ ho₂ ho₁' ho₂'
  have hD₁ : ∀ v, h (c.disc₁ v) ∈ range D := fun v =>
    image_subset_range _ _ (hδ₁ ((hd₁ v).symm ▸ mem_range_self v))
  have hD₂ : ∀ v, h (c.disc₂ v) ∈ range D := fun v =>
    image_subset_range _ _ (hδ₂ ((hd₂ v).symm ▸ mem_range_self v))
  have hw : h.symm F.point ∈ c.centresᶜ := by
    rintro (h' | h')
    · exact hDp ((h.apply_symm_apply F.point).symm.trans (congrArg h h') ▸ hD₁ 0)
    · exact hDp ((h.apply_symm_apply F.point).symm.trans (congrArg h h') ▸ hD₂ 0)
  have hbc := c.isAnnularBand_band
  have hcompl : c.invFun '' c.centresᶜ = γ.rangeᶜ :=
    Subset.antisymm (image_subset_iff.2 c.mapsTo_invFun) fun x hx =>
      ⟨c.toFun x, c.mapsTo_toFun hx, c.leftInvOn hx⟩
  have : ConnectedSpace c.surface.carrier := h.toHomeomorph.symm.surjective.connectedSpace
    h.toHomeomorph.symm.continuous
  have hγ : IsConnected γ.rangeᶜ := by
    rw [← hcompl]
    refine IsConnected.image ⟨⟨_, hw⟩, ?_⟩ _ c.contMDiffOn_invFun.continuousOn
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_finite hrank isOpen_univ isPreconnected_univ
      SimpleClosedCurve.CutAndCap.finite_centres
  have : ConnectedSpace G.carrier := by
    rw [connectedSpace_iff_univ]
    refine hγ.subset_closure (subset_univ _) fun x _ => ?_
    by_cases hx : x ∈ γ.range
    · exact closure_mono (hbc.image_prod_subset_compl c.band_core (S := Ioi 0) (by simp))
        (hbc.range_core_subset_closure c.band_core (by simp) hx)
    · exact subset_closure hx
  let F₂ : BasedSurface := { surface := G, point := c.invFun (h.symm F.point) }
  let K : Cut F₂ := ⟨γ, c.mapsTo_invFun hw, hγ, c⟩
  -- the dual circle
  let U : Set G.carrier := range c.band ∪ (γ.rangeᶜ ∩ (h ∘ c.toFun) ⁻¹' range D)
  have hUD : ∀ x ∈ U, x ∉ γ.range → h (c.toFun x) ∈ range D := by
    rintro x (⟨q, rfl⟩ | hx) hxγ
    · have hq : q.2 ≠ 0 := fun h0 => hxγ ⟨q.1, (c.band_core q.1).symm.trans (by rw [← h0])⟩
      rcases hq.lt_or_gt with h0 | h0
      · rw [c.toFun_band_neg q h0]
        exact hD₂ _
      · rw [c.toFun_band_pos q h0]
        exact hD₁ _
    · exact hx.2
  have hpre : IsPreconnected (U \ γ.range) := by
    have heq : U \ γ.range = c.invFun '' (h ⁻¹' range D \ c.centres) := by
      refine Subset.antisymm (fun x hx => ⟨c.toFun x, ⟨hUD x hx.1 hx.2, c.mapsTo_toFun hx.2⟩,
        c.leftInvOn hx.2⟩) ?_
      rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
      have hyγ := c.mapsTo_invFun hyc
      refine ⟨.inr ⟨hyγ, ?_⟩, hyγ⟩
      rwa [mem_preimage, comp_apply, c.rightInvOn hyc]
    rw [heq]
    refine IsPreconnected.image (isPreconnected_diff_finite hrank
      (hDe.isOpen_range.preimage h.continuous) ?_ SimpleClosedCurve.CutAndCap.finite_centres) _
      (c.contMDiffOn_invFun.continuousOn.mono fun y hy => hy.2)
    exact (isPreconnected_range hDe.continuous).preimage_of_isOpenMap h.injective
      h.toHomeomorph.isOpenMap fun y _ => h.surjective y
  obtain ⟨d, hdU, hdt, hdc⟩ := exists_dual G.orientation (U := U)
    (hbc.isLocalDiffeomorph.isOpenMap.isOpen_range.union
      ((h.continuous.comp_continuousOn c.contMDiffOn_toFun.continuousOn).isOpen_inter_preimage
        γ.isCompact_range.isClosed.isOpen_compl hDe.isOpen_range))
    (fun x ⟨t, ht⟩ => .inl ⟨(t, 0), (c.band_core t).trans ht⟩) hpre
  let e : K.Dual := ⟨d, fun hp => hDp (by
    simpa [F₂, c.rightInvOn hw] using hUD _ (hdU hp) (c.mapsTo_invFun hw)), hdt,
    ncard_eq_one.1 hdc⟩
  refine ⟨F₂, K, e, ⟨h, hh, ?_⟩, ?_⟩
  · exact (congrArg h (c.rightInvOn hw)).trans (h.apply_symm_apply _)
  · rintro _ ⟨y, (rfl | rfl) | ⟨x, ⟨hx, hxγ⟩, rfl⟩, rfl⟩
    exacts [hDB (hD₁ 0), hDB (hD₂ 0), hDB (hUD x (hdU hx) hxγ)]

end FurtherProofs.FloerNaturality
