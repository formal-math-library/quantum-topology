import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Height
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Stability
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.Rechart.LinearIndex
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.MorsePostcomp

/-!
# The interior of a piece

In the coordinate `log s - log (1 - s)` a height is a proper Morse function on the interior of the
four-manifold, and the interior has standard ends for which it is tame.  It has a standard
pseudo-gradient all of whose zeros are linear, and the index of such a zero is the index of the
height there.

## Main results

* `FurtherProofs.DInvariant.Manifold.morseIndexB_eq_of_chartHessian`: the index read from a
  diagonal form of the Hessian;
* `FurtherProofs.DInvariant.FloerAnalysis.Piece.IsHeight.exists_ends`: the standard ends of the
  interior;
* `FurtherProofs.DInvariant.FloerAnalysis.Piece.IsHeight.exists_gradient`: the pseudo-gradient. -/

noncomputable section

open Set Filter Function Topology

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

/-- A Hessian which is twice the standard form of index `k` in linear coordinates has index
`k`. -/
theorem morseIndexB_eq_of_chartHessian {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M → ℝ} {x : M} {k : ℕ} (hk : k ≤ n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ v, Canon.chartHessian (𝓡 n) f x v v = 2 * Canon.morseForm k (A v)) :
    morseIndexB (𝓡 n) f x = k := by
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (chartHessianB (𝓡 n) f x).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ fun l : Fin n => 2 * Canon.morseSign k l) := by
    refine ⟨⟨A.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)), fun v => ?_⟩⟩
    have h := hA v
    rw [← Export.Manifold3.chartHessianB_eq_chartHessian] at h
    simp [QuadraticMap.weightedSumSquares_apply, h, Canon.morseForm, Finset.mul_sum, sq,
      mul_assoc]
  rw [morseIndex_eq_sigNeg f BoundarylessManifold.isInteriorPoint,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  have : {l : Fin n | 2 * Canon.morseSign k l < 0} = range (Fin.castLE hk) := by
    rw [Fin.range_castLE]
    ext l
    by_cases hl : (l : ℕ) < k <;> simp [Canon.morseSign, hl]
  rw [this, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hk), ncard_univ,
    Nat.card_fin]

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant.FloerAnalysis.Piece

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

open _root_.HandleCalculus FurtherProofs.DInvariant.HandleCalculus Canon

variable {X X' : BasedThreeManifold} {P : Piece X X'} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
  {ι : U → P.cob.bordism.carrier}

/-- A height is strictly between zero and one at interior points. -/
theorem IsHeight.mem_Ioo_of_isInteriorPoint (hP : P.IsHeight) {x : P.cob.bordism.carrier}
    (hx : (𝓡∂ 4).IsInteriorPoint x) : P.fn x ∈ Ioo (0 : ℝ) 1 := by
  have hb : x ∉ (𝓡∂ 4).boundary P.cob.bordism.carrier :=
    disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary hx
  rw [P.cob.bordism.boundary_eq] at hb
  refine ⟨(hP.mem_Icc x).1.lt_of_ne' fun h => ?_, (hP.mem_Icc x).2.lt_of_ne fun h => ?_⟩
  · obtain ⟨y, rfl⟩ := (hP.eq_zero_iff x).1 h
    exact hb (.inl ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  · obtain ⟨y, rfl⟩ := (hP.eq_one_iff x).1 h
    exact hb (.inr ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

/-- Strictly between zero and one the points are interior. -/
theorem IsHeight.isInteriorPoint_of_mem_Ioo (hP : P.IsHeight) {x : P.cob.bordism.carrier}
    (hx : P.fn x ∈ Ioo (0 : ℝ) 1) : (𝓡∂ 4).IsInteriorPoint x := by
  refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
  have hb' : x ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier := hb
  rw [P.cob.bordism.boundary_eq] at hb'
  rcases hb' with ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩ <;>
    obtain rfl : t = Manifold.halfLineMk 0 :=
      (Manifold.halfLineMk_coord t).symm.trans (congrArg _ ht)
  · exact hx.1.ne' ((hP.eq_zero_iff _).2 ⟨y, rfl⟩)
  · exact hx.2.ne ((hP.eq_one_iff _).2 ⟨y, rfl⟩)

variable (hι : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι)

include hι

omit [IsManifold (𝓡 4) ∞ U] in
/-- The points of the interior have values strictly between zero and one. -/
theorem IsHeight.apply_mem_Ioo (hP : P.IsHeight) (u : U) : P.fn (ι u) ∈ Ioo (0 : ℝ) 1 :=
  hP.mem_Ioo_of_isInteriorPoint
    (((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)

/-- The height read in the interior, in the coordinate of the interval, is smooth, its critical
points are those of the height, non-degenerate and of the same index. -/
theorem IsHeight.endCoord_comp (hP : P.IsHeight) :
    Canon.IsMorseFunction (𝓡 4) (fun u => endCoord (P.fn (ι u))) ∧
      ∀ u, Canon.IsCriticalPoint (𝓡 4) (fun u => endCoord (P.fn (ι u))) u →
        Manifold.IsCriticalPoint (𝓡∂ 4) P.fn (ι u) ∧
          Manifold.morseIndexB (𝓡 4) (fun u => endCoord (P.fn (ι u))) u =
            Manifold.morseIndexB (𝓡∂ 4) P.fn (ι u) := by
  have hmem : ∀ u, P.fn (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => hP.apply_mem_Ioo hι u
  have hg : ∀ u, ContDiffAt ℝ ∞ endCoord (P.fn (ι u)) := fun u =>
    contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds (hmem u))
  have hg2 : ∀ u, ContDiffAt ℝ 2 endCoord (P.fn (ι u)) := fun u =>
    (hg u).of_le (WithTop.coe_le_coe.2 le_top)
  have hfι : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (P.fn ∘ ι) := hP.contMDiff.comp hι.contMDiff
  have h2 : ∀ u, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 (P.fn ∘ ι) u := fun u =>
    (hfι u).of_le (WithTop.coe_le_coe.2 le_top)
  have hpos : ∀ u, 0 < deriv endCoord (P.fn (ι u)) := fun u => by
    have h : HasDerivAt endCoord ((P.fn (ι u))⁻¹ + (1 - P.fn (ι u))⁻¹) (P.fn (ι u)) := by
      refine ((Real.hasDerivAt_log (hmem u).1.ne').sub (((hasDerivAt_id _).const_sub 1).log
        (sub_pos.2 (hmem u).2).ne')).congr_deriv ?_
      simp only [neg_div, sub_neg_eq_add, one_div]
    rw [h.deriv]
    exact add_pos (inv_pos.2 (hmem u).1) (inv_pos.2 (sub_pos.2 (hmem u).2))
  have hint : ∀ u, (𝓡∂ 4).IsInteriorPoint (ι u) := fun u =>
    ((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hcrit : ∀ u, Canon.IsCriticalPoint (𝓡 4) (fun u => endCoord (P.fn (ι u))) u →
      Manifold.IsCriticalPoint (𝓡 4) (P.fn ∘ ι) u ∧
        Manifold.IsCriticalPoint (𝓡∂ 4) P.fn (ι u) := fun u hu => by
    have h := (Manifold.isCriticalPoint_postcomp_iff (g := endCoord)
      ((h2 u).mdifferentiableAt (by norm_num)) ((hg2 u).differentiableAt (by norm_num))
      (hpos u).ne').1 hu
    exact ⟨h, (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hι u)
      (hP.contMDiff.mdifferentiable (by simp) _)).1 h⟩
  refine ⟨⟨fun u => (hg u).contMDiffAt.comp u (hfι u), fun u hu => ?_⟩, fun u hu => ?_⟩
  · have h : Manifold.IsNondegenerateCriticalPointB (𝓡 4) (endCoord ∘ P.fn ∘ ι) u :=
      (Manifold.isNondegenerateCriticalPointB_postcomp_iff (h2 u) (hg2 u) (hpos u).ne').2
        ((Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hι u)
          (Eventually.of_forall fun y => hP.contMDiff y) BoundarylessManifold.isInteriorPoint
          (hint u)).2 (hP.nondegenerate _ (hcrit u hu).2))
    obtain ⟨hi, hc, hn⟩ := h
    refine ⟨hi, (hg2 u).contMDiffAt.comp u (h2 u), hu, fun v hv => by_contra fun hne => ?_⟩
    obtain ⟨w, hw⟩ := hn v hne
    rw [Export.Manifold3.chartHessianB_eq_chartHessian] at hw
    exact hw (hv w)
  · obtain ⟨hc, hcW⟩ := hcrit u hu
    refine ⟨hcW, ?_⟩
    rw [show (fun u => endCoord (P.fn (ι u))) = endCoord ∘ P.fn ∘ ι from rfl,
      Manifold.morseIndexB_postcomp (h2 u) (hg2 u) (hpos u) hc,
      Manifold.morseIndex_comp_of_isLocalDiffeomorphAt (hι u) (hP.contMDiff _) hcW
        BoundarylessManifold.isInteriorPoint (hint u)]

variable [T2Space U] [SigmaCompactSpace U]

/-- **The interior with standard ends.**  For some standard ends of the interior the height, in
the coordinate of the interval, is a tame Morse function and the height of the ends. -/
theorem IsHeight.exists_ends (hP : P.IsHeight) (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ 4).interior P.cob.bordism.carrier) :
    ∃ E : Ends 4 U, (E.height = fun u => endCoord (P.fn (ι u))) ∧
      E.IsMorse fun u => endCoord (P.fn (ι u)) := by
  set g : U → ℝ := fun u => endCoord (P.fn (ι u)) with hgdef
  obtain ⟨hmorse, hcrit⟩ := hP.endCoord_comp hι
  have hmem : ∀ u, P.fn (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => hP.apply_mem_Ioo hι u
  have hcpt : ∀ a b : ℝ, IsCompact {u | g u ∈ Icc a b} := fun a b => by
    have hK : IsCompact (P.fn ⁻¹' Icc (Real.sigmoid a) (Real.sigmoid b)) :=
      (isClosed_Icc.preimage hP.contMDiff.continuous).isCompact
    refine (he.toIsEmbedding.isInducing.isCompact_preimage' hK fun x hx => ?_).of_isClosed_subset
      (isClosed_Icc.preimage hmorse.1.continuous) fun u hu => ?_
    · rw [hr]
      exact hP.isInteriorPoint_of_mem_Ioo
        ⟨(Real.sigmoid_pos a).trans_le hx.1, hx.2.trans_lt (Real.sigmoid_lt_one b)⟩
    · show P.fn (ι u) ∈ Icc _ _
      rw [← BordismB.sigmoid_endCoord (hmem u)]
      exact ⟨Real.sigmoid_monotone hu.1, Real.sigmoid_monotone hu.2⟩
  have hprop : Tendsto (fun u => |g u|) (cocompact U) atTop := tendsto_atTop.2 fun c => by
    filter_upwards [(hcpt (-c) c).compl_mem_cocompact] with u hu
    exact le_of_not_gt fun h => hu ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  -- the critical values are bounded
  obtain ⟨b, hb⟩ : ∃ b, ∀ u, Canon.IsCriticalPoint (𝓡 4) g u → |g u| < b := by
    have hC : IsCompact {x | Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x} :=
      (Manifold.isClosed_setOf_isCriticalPoint
        (hP.contMDiff.of_le (WithTop.coe_le_coe.2 le_top))).isCompact
    obtain ⟨b, hb⟩ := ((he.toIsEmbedding.isInducing.isCompact_preimage' hC fun x hx => by
      rw [hr]
      exact hP.isInteriorPoint x hx).image hmorse.1.continuous.abs).bddAbove
    exact ⟨b + 1, fun u hu =>
      (hb ⟨u, (hcrit u hu).1, rfl⟩).trans_lt (lt_add_one b)⟩
  let t : (u : U) → Set (TangentSpace (𝓡 4) u) := fun u =>
    {v | b ≤ |g u| → differential (𝓡 4) 𝓘(ℝ, ℝ) g u v = 1}
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4) (n := ⊤)
    (TangentSpace (𝓡 4) : U → Type _) t
    (fun u v hv w hw a c _ _ hac hbu => by
      refine ((differential (𝓡 4) 𝓘(ℝ, ℝ) g u).map_add (a • v) (c • w)).trans ?_
      erw [map_smul, map_smul, hv hbu, hw hbu]
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, hac])
    fun u₀ => by
      by_cases hu₀ : Canon.IsCriticalPoint (𝓡 4) g u₀
      · exact ⟨{u | |g u| < b}, (isOpen_lt hmorse.1.continuous.abs continuous_const).mem_nhds
          (hb u₀ hu₀), fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (F := EuclideanSpace ℝ (Fin 4)) (IB := 𝓡 4) (n := ∞)
            (TangentSpace (𝓡 4) : U → Type _)).contMDiffOn,
          fun u hu h => absurd h (not_le.2 hu)⟩
      · obtain ⟨W, hW, V, hV, hp⟩ := exists_local_field_pos hmorse.1 hu₀
        have hd : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
            (fun u => differential (𝓡 4) 𝓘(ℝ, ℝ) g u (V u)) W :=
          (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).comp_contMDiffOn
            ((hmorse.1.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn hV)
        refine ⟨W, hW, fun u => (differential (𝓡 4) 𝓘(ℝ, ℝ) g u (V u))⁻¹ • V u,
          (hd.inv₀ fun u hu => (hp u hu).ne').smul_section hV, fun u hu _ => ?_⟩
        exact ((differential (𝓡 4) 𝓘(ℝ, ℝ) g u).map_smul _ (V u)).trans
          (inv_mul_cancel₀ (hp u hu).ne')
  have hO : IsOpen {u | b < |g u|} := isOpen_lt continuous_const hmorse.1.continuous.abs
  obtain ⟨E, hE, -⟩ := exists_ends_of_height hmorse.1 hprop hO (hprop.eventually_gt_atTop b)
    (Y := fun u => Y u) Y.contMDiff.contMDiffOn fun u hu => hY u (le_of_lt hu)
  have hT := E.isTame_height
  rw [hE] at hT
  exact ⟨E, hE, hmorse, hT⟩

/-- **The pseudo-gradient.**  A tame height has a standard pseudo-gradient with a flow and linear
zeros, and the index of such a zero is the index of the height there. -/
theorem IsHeight.exists_gradient (hP : P.IsHeight) {E : Ends 4 U}
    (hE : E.IsMorse fun u => endCoord (P.fn (ι u))) :
    ∃ (Z : U → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → U → U),
      E.IsGradient (fun u => endCoord (P.fn (ι u))) Z ∧ IsFlowOf φ Z ∧
      (∀ p, Z p = 0 → ∃ i, Canon.IsLinearZero Z p i) ∧
      ∀ p i, Canon.IsLinearZero Z p i → Manifold.IsCriticalPoint (𝓡∂ 4) P.fn (ι p) ∧
        Manifold.morseIndexB (𝓡∂ 4) P.fn (ι p) = i := by
  obtain ⟨Z₀, hZ₀⟩ := hE.exists_isGradient
  obtain ⟨Z, hZ, -, -, hlin, -⟩ := hZ₀.exists_generic_adapted hE isClosed_empty fun _ _ => id
  obtain ⟨φ, hφ⟩ := hZ.std.exists_isFlowOf hZ.pseudo.contMDiff_field
  refine ⟨Z, φ, hZ, hφ, hlin, fun p i hp => ?_⟩
  obtain ⟨hc, he⟩ := (hP.endCoord_comp hι).2 p
    (isCriticalPoint_of_field_eq_zero hZ.pseudo hp.field_eq_zero)
  obtain ⟨k, A, hk, rfl, hA⟩ := exists_index_eq hE.isMorse hZ.pseudo hp
  exact ⟨hc, he ▸ Manifold.morseIndexB_eq_of_chartHessian hk A hA⟩

end FurtherProofs.DInvariant.FloerAnalysis.Piece

end
