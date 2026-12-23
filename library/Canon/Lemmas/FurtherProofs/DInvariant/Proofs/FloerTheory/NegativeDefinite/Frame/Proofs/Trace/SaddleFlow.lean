import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.BandFoot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.EndChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.EndCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Limits
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.FieldNodes.Box

/-!
# The flow of one two-handle

The interior of a piece with a single critical point, of index two, has a flow with a narrow box
at the critical point whose other orbits come from the incoming and go to the outgoing end, and
these orbits are the lines of two collars.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow`: such a flow.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Piece.HasIndices.exists_isSaddleFlow`: it exists.
-/

open Set Filter Function Topology Manifold Canon

open FurtherProofs.DInvariant.HandleCalculus (endCoord orbitMap)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]

/-- The flow `φ` of the interior `ι : U → W` of a bordism has a narrow saddle box `b` at `p`, the
orbit maps of `κ` and `κ'` parametrise the orbits which come from the incoming, respectively go
to the outgoing end, and timed by the exponential of the time, respectively of its negative,
they are the lines of the collars `C` and `C'`. -/
structure IsSaddleFlow (W : BordismB M N) (ι : U → W.carrier) (φ : ℝ → U → U)
    (X : U → EuclideanSpace ℝ (Fin 4)) (b : ℂ × ℂ → U) (p : U) (κ : M.carrier → U)
    (κ' : N.carrier → U) (oU : Manifold.Orientation (𝓡 4) U)
    (C : EuclideanHalfSpace 1 × M.carrier → W.carrier)
    (C' : EuclideanHalfSpace 1 × N.carrier → W.carrier) : Prop where
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι
  isOpenEmbedding_incl : IsOpenEmbedding ι
  range_incl : range ι = (𝓡∂ 4).interior W.carrier
  preserves_incl : oU.Preserves W.orientation ι
  isFlow : IsFlowOf φ X
  isNarrowBox : HandleCalculus.IsNarrowBox φ b p
  isLocalDiffeomorph_low : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ)
  injective_low : Injective (orbitPoint φ κ)
  preserves_low :
    (Manifold.lineOrientation.prod M.orientation).Preserves oU (orbitPoint φ κ)
  isLocalDiffeomorph_high : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ')
  injective_high : Injective (orbitPoint φ κ')
  preserves_high :
    (Manifold.lineOrientation.prod N.orientation).Preserves oU (orbitPoint φ κ')
  mem_range_low : ∀ x, x ∈ range (orbitPoint φ κ) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p)
  mem_range_high : ∀ x, x ∈ range (orbitPoint φ κ') ↔ ¬Tendsto (fun t => φ t x) atTop (𝓝 p)
  isLocalDiffeomorph_inCollar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C
  injective_inCollar : Injective C
  inCollar_zero : ∀ y, C (halfLineMk 0, y) = W.inEnd y
  inCollar_pos : ∀ q : EuclideanHalfSpace 1 × M.carrier, 0 < halfLineCoord q.1 →
    C q = ι (orbitPoint φ κ (Real.log (halfLineCoord q.1), q.2))
  isLocalDiffeomorph_outCollar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C'
  injective_outCollar : Injective C'
  outCollar_zero : ∀ y, C' (halfLineMk 0, y) = W.outEnd y
  outCollar_pos : ∀ q : EuclideanHalfSpace 1 × N.carrier, 0 < halfLineCoord q.1 →
    C' q = ι (orbitPoint φ κ' (-Real.log (halfLineCoord q.1), q.2))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

namespace FurtherProofs.DInvariant.FloerAnalysis.Piece

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

open FloerTheory.NegativeDefinite

variable {X X' : BasedThreeManifold} {P : Piece X X'}

/-- **The flow of one two-handle.**  A piece whose height has a single critical point, of index
two, has a saddle flow. -/
theorem HasIndices.exists_isSaddleFlow (hP : P.HasIndices {2}) {p₀ : P.cob.bordism.carrier}
    (hp₀ : Manifold.IsCriticalPoint (𝓡∂ 4) P.fn p₀)
    (huniq : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → x = p₀) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) U) (_ : IsManifold (𝓡 4) ∞ U)
      (ι : U → P.cob.bordism.carrier) (φ : ℝ → U → U) (Z : U → EuclideanSpace ℝ (Fin 4))
      (b : ℂ × ℂ → U) (p : U) (κ : X.carrier → U) (κ' : X'.carrier → U)
      (oU : Manifold.Orientation (𝓡 4) U)
      (C : EuclideanHalfSpace 1 × X.carrier → P.cob.bordism.carrier)
      (C' : EuclideanHalfSpace 1 × X'.carrier → P.cob.bordism.carrier),
      IsSaddleFlow P.cob.bordism ι φ Z b p κ κ' oU C C' := by
  obtain ⟨hH, hidx⟩ := hP
  have : Nonempty X.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.carrier := ⟨X'.basepoint⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := P.cob.bordism.exists_interior
  set oU := P.cob.bordism.orientation.comap ι (hι.contMDiff.of_le (by simp)) fun u =>
    ((hι u).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoU : oU.Preserves P.cob.bordism.orientation ι :=
    Manifold.Orientation.preserves_comap _ _ _ _
  set f : U → ℝ := fun u => endCoord (P.fn (ι u))
  have hmem : ∀ u, P.fn (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => hH.apply_mem_Ioo hι u
  obtain ⟨p, hp⟩ : p₀ ∈ range ι := by rw [hr]; exact hH.isInteriorPoint _ hp₀
  have hin : ∀ y, (𝓡∂ 4).IsBoundaryPoint (P.cob.bordism.inCollar (halfLineMk 0, y)) := fun y => by
    show _ ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier
    rw [P.cob.bordism.boundary_eq]
    exact .inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hout : ∀ y, (𝓡∂ 4).IsBoundaryPoint (P.cob.bordism.outCollar (halfLineMk 0, y)) := fun y => by
    show _ ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier
    rw [P.cob.bordism.boundary_eq]
    exact .inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hreg : ∀ {x}, (𝓡∂ 4).IsBoundaryPoint x → ¬Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x :=
    fun hb hc => ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hH.isInteriorPoint _ hc) hb
  -- the coordinates at the ends
  obtain ⟨θ₁, ρ₁, P₁, hρ₁, hPρ₁, hρP₁, hQ₁⟩ := exists_endChart (m := 3) (g := P.fn)
    P.cob.bordism.isLocalDiffeomorph_inCollar P.cob.bordism.injective_inCollar hin hH.contMDiff
    (fun x => (hH.mem_Icc x).1) (fun y => (hH.eq_zero_iff _).2 ⟨y, rfl⟩)
    (fun x hx => (hH.eq_zero_iff x).1 hx) (fun y => hreg (hin y)) hι he hr hmem
  obtain ⟨θ₂, ρ₂, P₂, hρ₂, hPρ₂, hρP₂, hQ₂⟩ := exists_endChart (m := 3) (g := fun x => 1 - P.fn x)
    P.cob.bordism.isLocalDiffeomorph_outCollar P.cob.bordism.injective_outCollar hout
    (contMDiff_const.sub hH.contMDiff) (fun x => sub_nonneg.2 (hH.mem_Icc x).2)
    (fun y => sub_eq_zero.2 ((hH.eq_one_iff _).2 ⟨y, rfl⟩).symm)
    (fun x hx => (hH.eq_one_iff x).1 (sub_eq_zero.1 hx).symm)
    (fun y hc => hreg (hout y) ((Manifold.isCriticalPoint_const_sub_iff 1).1 hc))
    hι he hr (fun u => ⟨sub_pos.2 (hmem u).2, sub_lt_self 1 (hmem u).1⟩)
  have hρ₂' : ∀ u, (ρ₂ u).1 = -f u := fun u => (hρ₂ u).trans (BordismB.endCoord_one_sub _)
  set t₁ := min θ₁ (-|f p| - 1)
  set t₂ := min θ₂ (-|f p| - 1)
  have ht₁ : t₁ ≤ -1 := (min_le_right _ _).trans (by linarith [abs_nonneg (f p)])
  have ht₂ : t₂ ≤ -1 := (min_le_right _ _).trans (by linarith [abs_nonneg (f p)])
  -- the standard field
  set O₁ : Set U := {u | f u < t₁}
  set O₂ : Set U := {u | -f u < t₂}
  obtain ⟨hmorse, -⟩ := hH.endCoord_comp hι
  have hf : Continuous f := hmorse.1.continuous
  set Y : U → EuclideanSpace ℝ (Fin 4) := fun u => if f u < 0 then
      VectorField.mpullback (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ρ₁
        (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))) u else
      -VectorField.mpullback (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ρ₂
        (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))) u
  have hY₁ : ∀ u ∈ O₁, ∀ᶠ v in 𝓝 u, Y v = VectorField.mpullback (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ρ₁
      (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))) v := fun u hu => by
    filter_upwards [(isOpen_lt hf continuous_const).mem_nhds hu] with v hv
    exact if_pos (hv.trans_le (by linarith))
  have hY₂ : ∀ u ∈ O₂, ∀ᶠ v in 𝓝 u, Y v = -VectorField.mpullback (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ρ₂
      (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))) v := fun u hu => by
    filter_upwards [(isOpen_lt hf.neg continuous_const).mem_nhds hu] with v hv
    exact if_neg (not_lt.2 (by linarith [show -f v < t₂ from hv]))
  have hd₁ : ∀ u ∈ O₁, IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ∞ ρ₁ u ∧
      f =ᶠ[𝓝 u] fun v => (ρ₁ v).1 := fun u hu =>
    ⟨(hPρ₁ u ((hρ₁ u).trans_lt (lt_of_lt_of_le hu (min_le_left _ _)))).1,
      Eventually.of_forall fun v => (hρ₁ v).symm⟩
  have hd₂ : ∀ u ∈ O₂, IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ∞ ρ₂ u ∧
      (fun v => -f v) =ᶠ[𝓝 u] fun v => (ρ₂ v).1 := fun u hu =>
    ⟨(hPρ₂ u ((hρ₂' u).trans_lt (lt_of_lt_of_le hu (min_le_left _ _)))).1,
      Eventually.of_forall fun v => (hρ₂' v).symm⟩
  obtain ⟨E₀, hE₀, -⟩ := hH.exists_ends hι he hr
  have hprop : Tendsto (fun u => |f u|) (cocompact U) atTop := by
    have h := E₀.tendsto_abs
    rwa [hE₀] at h
  obtain ⟨E, hE, hEY⟩ := HandleCalculus.exists_ends_of_height hmorse.1 hprop
    (O := O₁ ∪ O₂) ((isOpen_lt hf continuous_const).union (isOpen_lt hf.neg continuous_const))
    (by
      filter_upwards [hprop.eventually_gt_atTop (max (-t₁) (-t₂))] with u hu
      rcases le_total 0 (f u) with h0 | h0
      · rw [abs_of_nonneg h0] at hu
        exact .inr (show -f u < t₂ by linarith [le_max_right (-t₁) (-t₂)])
      · rw [abs_of_nonpos h0] at hu
        exact .inl (show f u < t₁ by linarith [le_max_left (-t₁) (-t₂)]))
    (Y := Y)
    (fun u hu => by
      rcases hu with hu | hu
      · exact ((BordismB.mpullback_lineField (hd₁ u hu).1 (hd₁ u hu).2).1.congr_of_eventuallyEq
          ((hY₁ u hu).mono fun v hv => by simp only [hv])).contMDiffWithinAt
      · exact (((BordismB.mpullback_lineField (hd₂ u hu).1 (hd₂ u hu).2).1.neg_section
          ).congr_of_eventuallyEq ((hY₂ u hu).mono fun v hv => by simp only [hv]; rfl)
          ).contMDiffWithinAt)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(hY₁ u hu).self_of_nhds]
        exact (BordismB.mpullback_lineField (hd₁ u hu).1 (hd₁ u hu).2).2.2
      · rw [(hY₂ u hu).self_of_nhds]
        have h := (BordismB.mpullback_lineField (hd₂ u hu).1 (hd₂ u hu).2).2.2
        rw [differential, show (fun v => -f v) = -f from rfl, mfderiv_neg] at h
        exact ((differential (𝓡 4) 𝓘(ℝ, ℝ) f u).map_neg _).trans h)
  have hEm : E.IsMorse f := ⟨hmorse, by
    have h := E.isTame_height
    rwa [hE] at h⟩
  obtain ⟨Z, φ, hZ, hφ, hlin, hind⟩ := hH.exists_gradient hι hEm
  -- the field is the coordinate field near the ends
  obtain ⟨K, hK, hKY⟩ := mem_cocompact.1 (hEY.and hZ.std)
  obtain ⟨B, hB⟩ := (hK.image hf.abs).bddAbove
  set s₁ := min t₁ (-|B| - 1)
  set s₂ := min t₂ (-|B| - 1)
  have hnK : ∀ u, |B| < |f u| → Z u = Y u := fun u hu => by
    obtain ⟨h1, h2⟩ := hKY fun hk =>
      ((hB ⟨u, hk, rfl⟩).trans (le_abs_self B)).not_gt hu
    exact h2.trans h1
  have hpar₁ : ∀ u, (ρ₁ u).1 < s₁ → mfderiv (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ρ₁ u (Z u) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := fun u hu => by
    rw [hρ₁] at hu
    have hu' : u ∈ O₁ := lt_of_lt_of_le hu (min_le_left _ _)
    rw [hnK u (lt_of_lt_of_le (by linarith [min_le_right t₁ (-|B| - 1)]) (neg_le_abs (f u))),
      (hY₁ u hu').self_of_nhds]
    exact (BordismB.mpullback_lineField (hd₁ u hu').1 (hd₁ u hu').2).2.1
  have hpar₂ : ∀ u, (ρ₂ u).1 < s₂ → mfderiv (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ρ₂ u (-Z u) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := fun u hu => by
    rw [hρ₂'] at hu
    have hu' : u ∈ O₂ := lt_of_lt_of_le hu (min_le_left _ _)
    rw [hnK u (lt_of_lt_of_le (by linarith [min_le_right t₂ (-|B| - 1)]) (le_abs_self (f u))),
      (hY₂ u hu').self_of_nhds]
    refine (congrArg _ (neg_neg _)).trans ?_
    exact (BordismB.mpullback_lineField (hd₂ u hu').1 (hd₂ u hu').2).2.1
  obtain ⟨κ, C, hκd, hκi, hκo, hκρ, hκr, hCd, hCi, hC0, hCp⟩ := exists_endCollar (m := 3)
    (θ := s₁) P.cob.bordism.isLocalDiffeomorph_inCollar hin P.cob.bordism.injective_inCollar hι he
    hr P.cob.bordism.preserves_inCollar hoU
    (fun u hu => hPρ₁ u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    (fun q hq => hρP₁ q (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))) hQ₁
    hZ.pseudo.contMDiff_field hφ hpar₁
  obtain ⟨κ', C', hκ'd, hκ'i, hκ'o, hκ'ρ, hκ'r, hC'd, hC'i, hC'0, hC'p⟩ :=
    exists_endCollar (m := 3) (θ := s₂) (oA := -P.cob.bordism.orientation) (oU := -oU)
      P.cob.bordism.isLocalDiffeomorph_outCollar hout P.cob.bordism.injective_outCollar hι he hr
      P.cob.bordism.reverses_outCollar
      (fun u => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hoU u))
      (fun u hu => hPρ₂ u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      (fun q hq => hρP₂ q (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))) hQ₂
      hZ.pseudo.contMDiff_field.neg_section hφ.reverse hpar₂
  have hzero : ∀ q, Z q = 0 → q = p := fun q hq => by
    obtain ⟨i, hi⟩ := hlin q hq
    exact he.injective ((huniq _ (hind q i hi).1).trans hp.symm)
  have hfp₁ : s₁ < f p := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by linarith [neg_abs_le (f p)])
  have hfp₂ : s₂ < -f p := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by linarith [le_abs_self (f p)])
  have hlow : ∀ x, x ∈ range (orbitPoint φ κ) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p) := fun x => by
    constructor
    · rintro ⟨⟨t, y⟩, rfl⟩ hx
      have h1 : Tendsto (fun s => f (φ s (orbitMap φ κ (t, y)))) atBot (𝓝 (f p)) :=
        (hf.tendsto p).comp hx
      have h2 : ∀ᶠ s in atBot, f (φ s (orbitMap φ κ (t, y))) = s + t := by
        filter_upwards [eventually_lt_atBot (s₁ - t)] with s hs
        have hs' : s + t < s₁ := by linarith
        rw [show φ s (orbitMap φ κ (t, y)) = orbitMap φ κ (s + t, y) from
          (hφ.map_add s t (κ y)).symm]
        exact (hρ₁ _).symm.trans (congrArg Prod.fst (hκρ (s + t) y hs'))
      obtain ⟨s, hs, hs'⟩ := ((h1.eventually_const_lt hfp₁).and
        (h2.and (eventually_lt_atBot (s₁ - t)))).exists
      rw [hs'.1] at hs
      linarith [hs'.2]
    · intro hx
      refine (hκr x).2 ?_
      rcases hZ.backward_limit hEm hφ x with ⟨a, ha, hta⟩ | htb
      · exact absurd (hzero a ha ▸ hta) hx
      · obtain ⟨t, ht⟩ := ((hEm.isTame.tendsto_bot.comp htb).eventually_lt_atBot s₁).exists
        exact ⟨t, (hρ₁ _).trans_lt ht⟩
  have hrev : ∀ q : ℝ × X'.carrier,
      orbitPoint φ κ' q = orbitMap (fun t => φ (-t)) κ' (-q.1, q.2) := fun q => by
    simp [orbitPoint, orbitMap]
  have hhigh : ∀ x, x ∈ range (orbitPoint φ κ') ↔ ¬Tendsto (fun t => φ t x) atTop (𝓝 p) :=
      fun x => by
    have hmem' : x ∈ range (orbitPoint φ κ') ↔ x ∈ range (orbitMap (fun t => φ (-t)) κ') := by
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, (hrev q).symm⟩
      · rintro ⟨⟨t, y⟩, rfl⟩
        exact ⟨(-t, y), by simp [orbitPoint, orbitMap]⟩
    rw [hmem']
    constructor
    · rintro ⟨⟨t, y⟩, rfl⟩ hx
      have h1 : Tendsto (fun s => -f (φ (-s) (orbitMap (fun t => φ (-t)) κ' (t, y)))) atBot
          (𝓝 (-f p)) := ((hf.tendsto p).comp (hx.comp tendsto_neg_atBot_atTop)).neg
      have h2 : ∀ᶠ s in atBot,
          -f (φ (-s) (orbitMap (fun t => φ (-t)) κ' (t, y))) = s + t := by
        filter_upwards [eventually_lt_atBot (s₂ - t)] with s hs
        have hs' : s + t < s₂ := by linarith
        rw [show φ (-s) (orbitMap (fun t => φ (-t)) κ' (t, y)) =
          orbitMap (fun t => φ (-t)) κ' (s + t, y) from (hφ.reverse.map_add s t (κ' y)).symm]
        exact (hρ₂' _).symm.trans (congrArg Prod.fst (hκ'ρ (s + t) y hs'))
      obtain ⟨s, hs, hs'⟩ := ((h1.eventually_const_lt hfp₂).and
        (h2.and (eventually_lt_atBot (s₂ - t)))).exists
      rw [hs'.1] at hs
      linarith [hs'.2]
    · intro hx
      refine (hκ'r x).2 ?_
      rcases hZ.forward_limit hEm hφ x with ⟨a, ha, hta⟩ | htb
      · exact absurd (hzero a ha ▸ hta) hx
      · obtain ⟨t, ht⟩ := ((hEm.isTame.tendsto_top.comp htb).eventually_gt_atTop (-s₂)).exists
        exact ⟨-t, (hρ₂' _).trans_lt (by rw [neg_neg]; linarith [show -s₂ < f (φ t x) from ht])⟩
  -- the forward orbit map of the high section
  let ν : (ℝ × X'.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X'.carrier) :=
    { toFun := fun q => (-q.1, q.2)
      invFun := fun q => (-q.1, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := contMDiff_fst.neg.prodMk contMDiff_snd
      contMDiff_invFun := contMDiff_fst.neg.prodMk contMDiff_snd }
  have hνe : orbitPoint φ κ' = orbitMap (fun t => φ (-t)) κ' ∘ ν := funext hrev
  have hho : (Manifold.lineOrientation.prod X'.orientation).Preserves oU (orbitPoint φ κ') := by
    rintro ⟨t, z⟩
    have hs : (Manifold.lineOrientation.prod X'.orientation).PreservesAt
        (-(Manifold.lineOrientation.prod X'.orientation)) (Prod.map (fun t : ℝ => -t) id)
          (t, z) := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
          (by norm_num) _) (Manifold.Orientation.preservesAt_id X'.orientation z)
        (differentiable_neg t).mdifferentiableAt mdifferentiableAt_id
    have hg : (-(Manifold.lineOrientation.prod X'.orientation)).PreservesAt oU
        (orbitMap (fun t => φ (-t)) κ') (-t, z) := by
      rw [Manifold.Orientation.preservesAt_neg_left_iff]
      exact hκ'o (-t, z)
    rw [hνe]
    exact Manifold.Orientation.PreservesAt.comp (g := orbitMap (fun t => φ (-t)) κ') hg hs
      ((hκ'd _).mdifferentiableAt (by simp))
      ((differentiable_neg t).mdifferentiableAt.prodMap mdifferentiableAt_id)
  -- the box
  have hpZ : Z p = 0 := by
    refine hZ.pseudo.eq_zero p ⟨hmorse.1.mdifferentiableAt (by simp), ?_⟩
    have h0 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (P.fn ∘ ι) p = 0 := by
      rw [mfderiv_comp p (hH.contMDiff.mdifferentiableAt (by simp))
        ((hι p).mdifferentiableAt (by simp)), hp, hp₀.2]
      rfl
    rw [show (fun u => endCoord (P.fn (ι u))) = endCoord ∘ (P.fn ∘ ι) from rfl, mfderiv_comp p
      ((HandleCalculus.contDiffOn_endCoord.contDiffAt
        (isOpen_Ioo.mem_nhds (hmem p))).differentiableAt (by simp)).mdifferentiableAt
      (((hH.contMDiff.comp hι.contMDiff) p).mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _
  obtain ⟨i, hi⟩ := hlin p hpZ
  obtain rfl : i = 2 := (hind p i hi).2 ▸ mem_singleton_iff.1 (hidx _ (hind p i hi).1)
  obtain ⟨e, hec⟩ := hi.exists_chart
  obtain ⟨b₀, hb₀, hb₀p⟩ := HandleCalculus.exists_isFlowBox_chart hZ.pseudo.contMDiff_field hφ hec
    HandleCalculus.Cerf.boxCoords fun t q => SmallFacts.linFlow_saddleEquiv _ t q
  obtain ⟨s, -, hb⟩ := HandleCalculus.exists_narrowBox hZ.pseudo hmorse.1 hφ hb₀ hb₀p
  exact ⟨U, _, inferInstance, _, inferInstance, ι, φ, Z, _, p, κ, κ', oU, C, C',
    { isLocalDiffeomorph_incl := hι
      isOpenEmbedding_incl := he
      range_incl := hr
      preserves_incl := hoU
      isFlow := hφ
      isNarrowBox := hb
      isLocalDiffeomorph_low := hκd
      injective_low := hκi
      preserves_low := hκo
      isLocalDiffeomorph_high := hνe ▸ fun q => (ν.isLocalDiffeomorph q).comp _ _ (hκ'd _)
      injective_high := hνe ▸ hκ'i.comp ν.injective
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
        (congrArg ι (by simp [orbitPoint, orbitMap])) }⟩

end FurtherProofs.DInvariant.FloerAnalysis.Piece

end
