import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.SaddleBox
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.SaddleEnd
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.SaddleTube

/-!
# The saddle flow of a trace

The flow on the interior of a trace is a saddle flow whose low feet are the points of the tube of
the surgery, its discs squeezed and scaled down.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsTraceFlow.exists_isSaddleFlow`: the
  saddle flow. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Topology Manifold

open Canon (differential IsFlowOf)

open Canon.BorromeanTubes (squeeze)

open Canon.RokhlinTrace (handleTube)

open FurtherProofs.DInvariant.HandleCalculus (orbitMap)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint sideCoord sidePoint)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

/-- An orbit map read backwards preserves orientation when the reversed one preserves it into the
reversed orientation. -/
theorem preserves_orbitPoint_of_reverse {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {oU : Manifold.Orientation (𝓡 4) U} {φ : ℝ → U → U}
    {j : Y → U}
    (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap (fun t => φ (-t)) j))
    (ho : (Manifold.lineOrientation.prod oY).Preserves (-oU) (orbitMap (fun t => φ (-t)) j)) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ j) ∧
      (Manifold.lineOrientation.prod oY).Preserves oU (orbitPoint φ j) := by
  let ν : (ℝ × Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y) :=
    { toFun := fun q => (-q.1, q.2)
      invFun := fun q => (-q.1, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := contMDiff_fst.neg.prodMk contMDiff_snd
      contMDiff_invFun := contMDiff_fst.neg.prodMk contMDiff_snd }
  have hνe : orbitPoint φ j = orbitMap (fun t => φ (-t)) j ∘ ν :=
    funext fun q => by
      show φ q.1 (j q.2) = φ (- -q.1) (j q.2)
      rw [neg_neg]
  refine ⟨hνe ▸ fun q => (ν.isLocalDiffeomorph q).comp _ _ (hd _), ?_⟩
  rintro ⟨t, z⟩
  have hs : (Manifold.lineOrientation.prod oY).PreservesAt (-(Manifold.lineOrientation.prod oY))
      (Prod.map (fun t : ℝ => -t) id) (t, z) := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
        (by norm_num) _) (Manifold.Orientation.preservesAt_id oY z)
      (differentiable_neg t).mdifferentiableAt mdifferentiableAt_id
  have hg : (-(Manifold.lineOrientation.prod oY)).PreservesAt oU
      (orbitMap (fun t => φ (-t)) j) (-t, z) := by
    rw [Manifold.Orientation.preservesAt_neg_left_iff]
    exact ho (-t, z)
  rw [hνe]
  exact Manifold.Orientation.PreservesAt.comp (g := orbitMap (fun t => φ (-t)) j) hg hs
    ((hd _).mdifferentiableAt (by simp))
    ((differentiable_neg t).mdifferentiableAt.prodMap mdifferentiableAt_id)

variable {N N' : BordismB.ClosedOrientedManifold 3} {τ : Circle × ℂ → N.carrier}
  {ψ : N.carrier → N'.carrier} {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V} {δ : ℝ}
  {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
  {e : ℂ × ℂ → V.carrier} {r : ℝ}

/-- **A saddle flow of the trace.**  Its low feet are the tube, the discs squeezed and scaled. -/
theorem IsTraceFlow.exists_isSaddleFlow [Nonempty N.carrier] [Nonempty N'.carrier]
    (h : IsTraceFlow τ ψ V F δ Z L e r) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) U) (_ : IsManifold (𝓡 4) ∞ U)
      (ι : U → V.carrier) (φ : ℝ → U → U) (X : U → EuclideanSpace ℝ (Fin 4))
      (b : ℂ × ℂ → U) (p : U) (κ : N.carrier → U) (κ' : N'.carrier → U)
      (oU : Manifold.Orientation (𝓡 4) U)
      (C : EuclideanHalfSpace 1 × N.carrier → V.carrier)
      (C' : EuclideanHalfSpace 1 × N'.carrier → V.carrier) (ε : ℝ),
      IsSaddleFlow V ι φ X b p κ κ' oU C C' ∧ 0 < ε ∧
        ∀ q : Circle × ℂ, lowFoot φ κ b q = τ (q.1, ε • squeeze 1 q.2) := by
  obtain ⟨U, _, _, _, _, _, ι, oU, X, φ, hU⟩ := h.exists_isSaddleField
  obtain ⟨b, p, η, hη, hp, hb, hιb⟩ := hU.exists_box h
  have : Nonempty U := ⟨p⟩
  have hδ := h.height.pos
  have hδ8 := h.height.le_eighth
  have hmem : ∀ u, F.toFun (ι u) ∈ Ioo (0 : ℝ) 1 := fun u =>
    apply_mem_Ioo_of_isInteriorPoint (hU.range_incl.le (mem_range_self u))
  have hbin : ∀ y, (𝓡∂ 4).IsBoundaryPoint (V.inCollar (halfLineMk 0, y)) := fun y => by
    show _ ∈ (𝓡∂ (3 + 1)).boundary V.carrier
    rw [V.boundary_eq]
    exact .inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hbout : ∀ y, (𝓡∂ 4).IsBoundaryPoint (V.outCollar (halfLineMk 0, y)) := fun y => by
    show _ ∈ (𝓡∂ (3 + 1)).boundary V.carrier
    rw [V.boundary_eq]
    exact .inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  obtain ⟨κ, C, hκd, hκi, hκo, hκlow, hκr, hCd, hCi, hC0, hCp⟩ := exists_orbitCollar
    V.isLocalDiffeomorph_inCollar hbin V.injective_inCollar hU.isLocalDiffeomorph_incl
    hU.isOpenEmbedding_incl hU.range_incl V.preserves_inCollar hU.preserves_incl hδ
    (G := F.toFun) (fun u => (hmem u).1) h.height.inCollar (fun x hx => h.exists_inCollar hx)
    hU.contMDiff_field hU.isFlow fun u q hq hqu => by
      rw [hU.differential_field u, ← hqu, h.height.inCollar q hq,
        saddleSpeed_low (hq.le.trans hδ8), h.field_inCollar q hq]
  obtain ⟨κ', C', hκ'd, hκ'i, hκ'o, -, hκ'r, hC'd, hC'i, hC'0, hC'p⟩ := exists_orbitCollar
    (oA := -V.orientation) (oU := -oU) V.isLocalDiffeomorph_outCollar hbout V.injective_outCollar
    hU.isLocalDiffeomorph_incl hU.isOpenEmbedding_incl hU.range_incl V.reverses_outCollar
    (fun u => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hU.preserves_incl u)) hδ
    (G := fun x => 1 - F.toFun x) (fun u => sub_pos.2 (hmem u).2)
    (fun q hq => show 1 - F.toFun (V.outCollar q) = _ by rw [h.height.outCollar q hq]; ring)
    (fun x hx => h.exists_outCollar (show 1 - δ < F.toFun x by
      linarith [show 1 - F.toFun x < δ from hx]))
    hU.contMDiff_field.neg_section hU.isFlow.reverse fun u q hq hqu => by
      have hsp : saddleSpeed (F.toFun (ι u)) = q.1.1 0 := by
        rw [← hqu, h.height.outCollar q hq, saddleSpeed_high (by linarith)]
        ring
      refine ((differential (𝓡 4) (𝓡∂ 4) ι u).map_neg (X u)).trans ?_
      rw [hU.differential_field u, hsp, ← hqu, h.field_outCollar q hq, smul_neg, neg_neg]
  obtain ⟨hhd, hho⟩ := preserves_orbitPoint_of_reverse hκ'd hκ'o
  have hrev : ∀ q : ℝ × N'.carrier,
      orbitPoint φ κ' q = orbitMap (fun t => φ (-t)) κ' (-q.1, q.2) := fun q => by
    simp [orbitPoint, orbitMap]
  have hhi : Injective (orbitPoint φ κ') := fun q q' e' => by
    rw [hrev, hrev] at e'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hκ'i e')
    exact Prod.ext (neg_injective h1) h2
  have hf := hU.contMDiff_height.continuous
  have hmono : ∀ x, Monotone fun t => F.toFun (ι (φ t x)) := fun x =>
    (hU.isPseudoGradient h).monotone_height hU.isFlow hU.contMDiff_height x
  have hlow : ∀ x, x ∈ range (orbitPoint φ κ) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p) := fun x => by
    refine ⟨fun hx hlim => ?_, fun hx => (hκr x).2 (by_contra fun hno => hx
      (hU.tendsto_atBot h hp fun t => le_of_not_gt fun ht => hno ⟨t, ht⟩))⟩
    obtain ⟨t, ht⟩ := (hκr x).1 hx
    have hle : F.toFun (ι p) ≤ F.toFun (ι (φ t x)) := le_of_tendsto ((hf.tendsto p).comp hlim) <| by
      filter_upwards [eventually_le_atBot t] with s hs using hmono x hs
    rw [hp, h.height_center] at hle
    linarith
  have hhigh : ∀ x, x ∈ range (orbitPoint φ κ') ↔ ¬Tendsto (fun t => φ t x) atTop (𝓝 p) :=
      fun x => by
    have hr : x ∈ range (orbitPoint φ κ') ↔ ∃ t, 1 - F.toFun (ι (φ t x)) < δ := by
      refine Iff.trans ⟨?_, ?_⟩ ((hκ'r x).trans
        ⟨fun ⟨t, ht⟩ => ⟨-t, ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simpa using ht⟩⟩)
      · rintro ⟨q, rfl⟩
        exact ⟨_, (hrev q).symm⟩
      · rintro ⟨⟨t, y⟩, rfl⟩
        exact ⟨(-t, y), by simp [orbitPoint, orbitMap]⟩
    rw [hr]
    refine ⟨fun ⟨t, ht⟩ hlim => ?_, fun hx => by_contra fun hno => hx
      (hU.tendsto_atTop h hp fun t => le_of_not_gt fun ht => hno ⟨t, by linarith⟩)⟩
    have hle : F.toFun (ι (φ t x)) ≤ F.toFun (ι p) := ge_of_tendsto ((hf.tendsto p).comp hlim) <| by
      filter_upwards [eventually_ge_atTop t] with s hs using hmono x hs
    rw [hp, h.height_center] at hle
    linarith
  refine ⟨U, _, inferInstance, _, inferInstance, ι, φ, X, b, p, κ, κ', oU, C, C', η ^ 2,
    { isLocalDiffeomorph_incl := hU.isLocalDiffeomorph_incl
      isOpenEmbedding_incl := hU.isOpenEmbedding_incl
      range_incl := hU.range_incl
      preserves_incl := hU.preserves_incl
      isFlow := hU.isFlow
      isNarrowBox := hb
      isLocalDiffeomorph_low := hκd
      injective_low := hκi
      preserves_low := hκo
      isLocalDiffeomorph_high := hhd
      injective_high := hhi
      preserves_high := hho
      mem_range_low := hlow
      mem_range_high := hhigh
      isLocalDiffeomorph_inCollar := hCd
      injective_inCollar := hCi
      inCollar_zero := hC0
      inCollar_pos := hCp
      isLocalDiffeomorph_outCollar := hC'd
      injective_outCollar := hC'i
      outCollar_zero := hC'0
      outCollar_pos := fun q hq => (hC'p q hq).trans
        (congrArg ι (by simp [orbitPoint, orbitMap])) },
    pow_pos hη 2, fun q => ?_⟩
  -- the low feet
  obtain ⟨hball, hιq⟩ := hιb _ (BordismPresentation.Signature.sidePoint_mem q)
  obtain ⟨hn1, hn2⟩ := BordismPresentation.Signature.norm_sidePoint q
  set P : ℂ × ℂ := η • sidePoint q with hP
  have hP1 : ‖P.1‖ = η := by
    rw [hP, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hη.le, hn1, mul_one]
  have hP0 : P.1 ≠ 0 := norm_ne_zero_iff.1 (hP1.trans_ne hη.ne')
  have hP2 : ‖P.2‖ < η := by
    rw [hP, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_lt_of_lt_one_right hη hn2
  have htube : (handleTube P).1 = (q.1, η ^ 2 • squeeze 1 q.2) := by
    refine Prod.ext ?_ ?_
    · show Canon.circleDir P.1 = q.1
      rw [hP, Prod.smul_fst, Complex.real_smul]
      exact Canon.circleDir_mul hη q.1
    · show (‖P.1‖ : ℂ) * P.2 = η ^ 2 • squeeze 1 q.2
      rw [hP1, hP, Prod.smul_snd, Complex.real_smul, Complex.real_smul]
      push_cast
      rw [show (sidePoint q).2 = squeeze 1 q.2 from rfl]
      ring
  set s := 1 / 2 - ‖P.1‖ ^ 2 + ‖P.2‖ ^ 2
  have hs : s < 1 / 2 := by
    have := mul_self_lt_mul_self (norm_nonneg P.2) hP2
    simp only [s, hP1]
    nlinarith
  have hF : F.toFun (ι (b (sidePoint q))) = s := by rw [hιq, h.height_coord P hball]
  obtain ⟨t, ht⟩ := hU.exists_flow_eq_of_line h hp hκlow hκr hs
    (y := τ (handleTube P).1) (hιq.trans (h.coord_eq_line P hball hP0))
    ⟨hF ▸ F.mem_Icc _, .inl hs⟩
  show (invFun (orbitPoint φ κ) (b (sidePoint q))).2 = _
  rw [ht, ← htube]
  exact congrArg Prod.snd (leftInverse_invFun (f := orbitPoint φ κ) hκi (t, τ (handleTube P).1))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
