/-
A null-bordant map extends over an open manifold with the manifold as its end.
-/
import Canon.Lemmas.Bordism.OpenSurgery.LevelCut
import Canon.Lemmas.CassonGordon.TracePair.NullEnd

/-!
# Null-bordant maps extend over a manifold with an end

The interior of a bordism from the empty manifold to `F`, with the collar below height one as its
end, is an open manifold with the end `ℝ × F`.  A map of the bordism, made constant along this part
of the collar, is an extension of its restriction to `F`.

## Main results

* `FurtherTheorems.StableTheory.isEndExtendable_of_isBordantMap`.
-/

open Set Function Topology
open BordismB hiding collarHeight
open Knot.CassonGordon hiding isLocalDiffeomorph_collarHeight
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The line times a manifold onto the part of a collar below height one. -/
theorem isLocalDiffeomorph_collarHeight {k : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N] :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 k)) ((𝓡∂ 1).prod (𝓡 k)) ∞
      fun p : ℝ × N => (Manifold.halfLineMk (collarHeight p.1), p.2) := fun p =>
  Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 k) (N := N)
    Manifold.isRealCoord_halfLine (U := univ) (V := Ioo 0 1) isOpen_univ isOpen_Ioo
    (φ := collarHeight) (ψ := fun u => Real.log (u⁻¹ - 1))
    ((contDiff_const.add Real.contDiff_exp).inv fun t => by positivity).contDiffOn
    (((contDiffOn_id.inv fun u hu => hu.1.ne').sub contDiffOn_const).log fun u hu =>
      (sub_pos.2 ((one_lt_inv₀ hu.1).2 hu.2)).ne')
    (fun t _ _ => ⟨collarHeight_mem t, (collarHeight_mem t).1.le⟩)
    (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun t _ _ => by simp [collarHeight])
    (fun u hu _ => by
      rw [collarHeight, Real.exp_log (sub_pos.2 ((one_lt_inv₀ hu.1).2 hu.2))]
      ring_nf
      exact inv_inv u)
    (p := p) trivial

/-- The height in the collar decreases with the time. -/
theorem hasDerivAt_collarHeight (t : ℝ) :
    HasDerivAt collarHeight (-Real.exp t / (1 + Real.exp t) ^ 2) t :=
  ((Real.hasDerivAt_exp t).const_add 1).inv (by positivity)

/-- The collar below height one, parametrised by the line, reverses the orientation. -/
theorem reverses_halfLineMk_collarHeight :
    Manifold.lineOrientation.Reverses halfLine
      fun t : ℝ => Manifold.halfLineMk (collarHeight t) := fun t => by
  have hd := hasDerivAt_collarHeight t
  exact Manifold.Orientation.PreservesAt.comp (g := Manifold.halfLineMk)
    (f := collarHeight) (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (FusionFieldTheory.preservesAt_halfLineMk (collarHeight_mem t).1))
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd
      (by have := Real.exp_pos t; rw [neg_div, neg_lt_zero]; positivity) _)
    (Manifold.hasMFDerivAt_halfLineMk (collarHeight_mem t).1).mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt

/-- **A null-bordant map extends over an open manifold with the manifold as its end.** -/
theorem isEndExtendable_of_isBordantMap {k : ℕ} {F : ClosedOrientedManifold k} {Y : Type}
    [TopologicalSpace Y] {u : C(F.carrier, Y)} (h : IsBordantMap (emptyMap Y k) u) :
    IsEndExtendable u := by
  obtain ⟨V, G, -, hG⟩ := h
  let κ : EuclideanHalfSpace 1 × F.carrier → V.carrier := V.outCollar
  have hκd := V.isLocalDiffeomorph_outCollar
  have hκ : IsOpenEmbedding κ :=
    .of_continuous_injective_isOpenMap hκd.isLocalHomeomorph.continuous V.injective_outCollar
      hκd.isLocalHomeomorph.isOpenMap
  have hbdry : ∀ x : V.carrier, x ∈ (𝓡∂ (k + 1)).boundary V.carrier →
      ∃ y, κ (Manifold.halfLineMk 0, y) = x := fun x hx => by
    rw [V.boundary_eq] at hx
    rcases hx with ⟨⟨_, e⟩, _, _⟩ | ⟨⟨s, y⟩, hs, rfl⟩
    · exact isEmptyElim e
    · exact ⟨y, congrArg (fun s => κ (s, y)) (Manifold.halfLine_ext (by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact hs.symm))⟩
  have hnot : ∀ q : EuclideanHalfSpace 1 × F.carrier, 0 < Manifold.halfLineCoord q.1 →
      κ q ∉ (𝓡∂ (k + 1)).boundary V.carrier := fun q hq hb => by
    obtain ⟨y, hy⟩ := hbdry _ hb
    rw [← hκ.injective hy, Manifold.halfLineCoord_mk_of_nonneg le_rfl] at hq
    exact lt_irrefl _ hq
  let X : TopologicalSpace.Opens V.carrier := ⟨((𝓡∂ (k + 1)).boundary V.carrier)ᶜ,
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  have : BoundarylessManifold (𝓡∂ (k + 1)) X := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  obtain ⟨W, _, _, _, oW, Φ, hΦ⟩ := Manifold.exists_euclidean_oriented (𝓡∂ (k + 1))
    finrank_euclideanSpace_fin X (V.orientation.restrictOpens X)
  have : T2Space W := Φ.symm.toHomeomorph.isEmbedding.t2Space
  let c₁ : ℝ × F.carrier → V.carrier := fun p => κ (Manifold.halfLineMk (collarHeight p.1), p.2)
  let c₀ : ℝ × F.carrier → X := fun p => ⟨c₁ p, hnot _ (by
      rw [Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le]
      exact (collarHeight_mem _).1)⟩
  have hc₁ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c₁ := fun p =>
    (isLocalDiffeomorph_collarHeight (k := k) p).comp _ _ (hκd _)
  have hc₀ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c₀ := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val X _) (hc₁ p)
      ((hc₁.contMDiff.continuous).subtype_mk
        fun _ => (c₀ _).2).continuousAt
  let c : ℝ × F.carrier → W := fun p => Φ (c₀ p)
  have hinj : Injective c := fun p q h => by
    have h' := Prod.ext_iff.1 (hκ.injective (congrArg Subtype.val (Φ.injective h)))
    refine Prod.ext (strictAnti_collarHeight.injective ?_) h'.2
    simpa [Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le] using
      congrArg Manifold.halfLineCoord h'.1
  have hcd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡 (k + 1)) ∞ c := fun p =>
    (hc₀ p).comp _ _ (Φ.isLocalDiffeomorph _)
  -- the images of the parts of the end
  have himg : ∀ (S : Set ℝ) (S' : Set ℝ), collarHeight '' S = S' ∩ Ioo 0 1 →
      c '' {p | p.1 ∈ S} = Φ '' (Subtype.val ⁻¹'
        (κ '' {q | Manifold.halfLineCoord q.1 ∈ S' ∩ Iio 1}) : Set X) := by
    intro S S' hS
    ext w
    constructor
    · rintro ⟨⟨t, y⟩, ht, rfl⟩
      have h := hS.subset ⟨t, ht, rfl⟩
      refine ⟨c₀ (t, y), ⟨(Manifold.halfLineMk (collarHeight t), y), ?_, rfl⟩, rfl⟩
      rw [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le]
      exact ⟨h.1, h.2.2⟩
    · rintro ⟨x, ⟨⟨s, y⟩, ⟨hs, hs1⟩, hx⟩, rfl⟩
      have hpos : 0 < Manifold.halfLineCoord s :=
        (Manifold.halfLineCoord_nonneg s).lt_of_ne fun h => x.2 (by
          rw [← hx, V.boundary_eq]
          exact .inr ⟨(s, y), h.symm, rfl⟩)
      obtain ⟨t, ht, hts⟩ := hS.superset (show Manifold.halfLineCoord s ∈ S' ∩ Ioo 0 1 from
        ⟨hs, hpos, hs1⟩)
      refine ⟨(t, y), ht, congrArg Φ (Subtype.ext ?_)⟩
      show κ (Manifold.halfLineMk (collarHeight t), y) = x
      rw [hts, Manifold.halfLineMk_coord, hx]
  have hIci : ∀ a, collarHeight '' Ici a = Iic (collarHeight a) ∩ Ioo 0 1 := fun a => by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨strictAnti_collarHeight.antitone ht, collarHeight_mem t⟩
    · rintro ⟨h, h0, h1⟩
      obtain ⟨t, rfl⟩ := exists_collarHeight_eq h0 h1
      exact ⟨t, strictAnti_collarHeight.le_iff_ge.1 h, rfl⟩
  have hIoi : ∀ a, collarHeight '' Ioi a = Iio (collarHeight a) ∩ Ioo 0 1 := fun a => by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨strictAnti_collarHeight ht, collarHeight_mem t⟩
    · rintro ⟨h, h0, h1⟩
      obtain ⟨t, rfl⟩ := exists_collarHeight_eq h0 h1
      exact ⟨t, strictAnti_collarHeight.lt_iff_gt.1 h, rfl⟩
  -- the map is made constant on the collar below height one
  let φ : ℝ → ℝ := fun u => min u (max 0 (2 * u - 2))
  have hφ2 : ∀ u, 2 ≤ u → φ u = u := fun u hu =>
    min_eq_left (le_max_of_le_right (by linarith))
  have hφc : Continuous fun w => Manifold.collarTwist κ φ w :=
    (Manifold.continuous_collarTwist_family (T := ℝ) hκ (φ := fun _ => φ) (by fun_prop) (R := 2)
      fun _ => hφ2).comp (Continuous.prodMk_right (0 : ℝ))
  have hsc : SigmaCompactSpace W := by
    have : SecondCountableTopology (EuclideanHalfSpace (k + 1)) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (k + 1)) // 0 ≤ x 0})
    have : SecondCountableTopology V.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (k + 1)) V.carrier
    have : SecondCountableTopology W := Φ.symm.toHomeomorph.isEmbedding.secondCountableTopology
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (k + 1))) W
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, hsc, oW, c,
    ⟨fun w => G (Manifold.collarTwist κ φ (Φ.symm w).1), G.continuous.comp (hφc.comp
      (continuous_subtype_val.comp Φ.symm.continuous))⟩, hinj, hcd, fun p => ?_, fun a => ?_, ?_,
    ?_⟩
  · -- orientation
    have hs : (Manifold.lineOrientation.prod F.orientation).PreservesAt
        (-(halfLine.prod F.orientation))
        (fun p : ℝ × F.carrier => (Manifold.halfLineMk (collarHeight p.1), p.2)) p := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.Preserves.prodMap reverses_halfLineMk_collarHeight
        (fun x => Manifold.Orientation.preservesAt_id F.orientation x)
        (fun t => MDifferentiableAt.comp (g := Manifold.halfLineMk) (f := collarHeight) t
          (Manifold.hasMFDerivAt_halfLineMk (collarHeight_mem t).1).mdifferentiableAt
          (hasDerivAt_collarHeight t).differentiableAt.mdifferentiableAt)
        (fun _ => mdifferentiableAt_id) p
    have hW : (Manifold.lineOrientation.prod F.orientation).PreservesAt V.orientation c₁ p := by
      have := ((Manifold.Orientation.preserves_neg_neg_iff.2 V.reverses_outCollar) _).comp hs
        (V.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _)
        ((isLocalDiffeomorph_collarHeight (k := k)).contMDiff.mdifferentiable (by simp) _)
      rwa [Manifold.Orientation.neg_neg] at this
    exact (hΦ _).comp (Manifold.Orientation.PreservesAt.of_comp_left
      (V.orientation.restrictOpens_preserves X _) hW
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hc₀ p).mdifferentiableAt (by simp))) (Φ.mdifferentiable (by simp) _)
      ((hc₀ p).mdifferentiableAt (by simp))
  · rw [show {p : ℝ × F.carrier | a ≤ p.1} = {p | p.1 ∈ Ici a} from rfl, himg _ _ (hIci a)]
    refine Φ.toHomeomorph.isClosedMap _ (IsClosed.preimage continuous_subtype_val ?_)
    have h := Manifold.isClosed_image_halfLineCoord_le (c := κ) hκ.continuous (collarHeight a)
    rwa [show {q : EuclideanHalfSpace 1 × F.carrier |
      Manifold.halfLineCoord q.1 ∈ Iic (collarHeight a) ∩ Iio 1} =
        {q | Manifold.halfLineCoord q.1 ≤ collarHeight a} from Set.ext fun q =>
      ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt h (collarHeight_mem a).2⟩⟩]
  · rw [show {p : ℝ × F.carrier | 0 < p.1} = {p | p.1 ∈ Ioi 0} from rfl, himg _ _ (hIoi 0),
      ← image_compl_eq (f := Φ) Φ.bijective, ← preimage_compl]
    refine IsCompact.image ?_ Φ.continuous
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      inter_eq_left.2]
    · refine (IsOpen.isClosed_compl (hκ.isOpenMap _ ?_)).isCompact
      exact IsOpen.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst)
        (isOpen_Iio.inter isOpen_Iio)
    · intro x hx
      refine ⟨⟨x, fun hb => hx ?_⟩, rfl⟩
      obtain ⟨y, rfl⟩ := hbdry x hb
      refine ⟨_, ?_, rfl⟩
      rw [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact ⟨(collarHeight_mem 0).1, show (0 : ℝ) < 1 from one_pos⟩
  · rintro ⟨t, y⟩
    show G (Manifold.collarTwist κ φ (Φ.symm (Φ (c₀ (t, y)))).1) = u y
    rw [Φ.symm_apply_apply, Manifold.collarTwist_apply hκ.injective, Manifold.halfLineMap]
    refine Eq.trans ?_ (hG y)
    rw [Manifold.halfLineCoord_mk_of_nonneg (collarHeight_mem _).1.le]
    have h := collarHeight_mem t
    rw [show φ (collarHeight t) = 0 from ?_]
    show min _ (max 0 _) = (0 : ℝ)
    rw [max_eq_left (by linarith [h.2]), min_eq_right h.1.le]

end FurtherTheorems.StableTheory
