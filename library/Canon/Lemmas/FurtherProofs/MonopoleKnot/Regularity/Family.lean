/-
Regularity of solutions of the equations of a family of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Equation

/-!
# Regularity for a family of metrics and perturbations

The Riemannian metrics of a family are those of the necks where the perturbations of the slices act.
So these perturbations act on pairs in the frames of each of the metrics, and the solutions of class
`L²_1` of the equations with gauge fixing are smooth for all parameters.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_stretch`: necks for another metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isJet_of_tendsto`: regularity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **Perturbations on a neck for another metric** which is the same where they act. -/
theorem NeckTerm.exists_stretch (N : S.NeckTerm) {G : T.Stretch}
    (hG : ∀ x ∈ N.support, ∀ᶠ y in 𝓝 x, G.toFun y = 1) : ∃ N' : (S.stretch G).NeckTerm,
      ∀ v, N'.term N'.weight (stretchPair G v) = N.term N.weight v := by
  set K : Set M := (interior {y | G.toFun y = 1})ᶜ
  have hK : IsClosed K := isOpen_interior.isClosed_compl
  have h1 (x) (hx : x ∉ K) : G.toFun x = 1 :=
    interior_subset (s := {y | G.toFun y = 1}) (not_not.1 hx)
  let W : Set (ℝ × N.datum.Slice) := N.map.source ∩ N.map ⁻¹' Kᶜ
  have hW : IsOpen W := N.map.isOpen_inter_preimage hK.isOpen_compl
  let J : Set ℝ := {t | ∀ y, (t, y) ∈ W}
  have hJ : IsOpen J := by
    have h2 : J = (Prod.fst '' Wᶜ)ᶜ := by
      ext t
      simp [J]
    exact h2 ▸ (isClosedMap_fst_of_compactSpace _ hW.isClosed_compl).isOpen_compl
  have hJN (t) (ht : t ∈ tsupport N.weight) : t ∈ J := fun y =>
    ⟨N.source_map ▸ ⟨N.tsupport_weight_subset ht, mem_univ y⟩,
      not_not.2 (mem_interior_iff_mem_nhds.2 (hG _ ⟨(t, y), ⟨ht, mem_univ y⟩, rfl⟩))⟩
  have h2 := (S.isFamilyEquiv_plus (MetricFrame.isSmoothFamily_const G)
    fun _ => h1).isIdentification (0 : ℝ) hK
  let N' : (S.stretch G).NeckTerm :=
    { datum := N.datum
      times := J
      map := (N.map.trans (.ofSet Kᶜ hK.isOpen_compl)).restrOpen (J ×ˢ univ) (hJ.prod isOpen_univ)
      source_map := inter_eq_right.2 fun p hp => hp.1 p.2
      isIdentification_plus := (N.isIdentification_plus.trans h2).restrOpen _
      isIdentification_minus :=
        (N.isIdentification_minus.trans (S.isIdentification_minus hK h1)).restrOpen _
      weight := N.weight
      contDiff_weight := N.contDiff_weight
      tsupport_weight_subset := hJN
      isClosed_image := N.isClosed_image }
  refine ⟨N', fun v => funext fun x => ?_⟩
  by_cases hx : x ∈ N.support
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
    have h3 : p ∈ N.map.source := (hJN _ hp p.2).1
    have h4 : p ∈ N'.map.source := N'.source_map ▸ ⟨hJN _ hp, mem_univ p.2⟩
    have h5 : N'.slice (stretchPair G v) p.1 = N.slice v p.1 := SliceDatum.slices_congr fun y => by
      show stretchPair G v (N.map (p.1, y)) = _
      rw [← matrixMap_apply, h1 _ (hJN _ hp y).2, matrixMap_one]
      rfl
    have h6 (v : M → PairSpace) : N'.term N'.weight v (N'.map p) = N'.weight p.1 •
        N'.datum.pathEquiv (0, fun t => N'.datum.perturbation (N'.slice v t)) p := by
      rw [Neck.term, if_pos (N'.map.map_source h4), N'.map.left_inv h4]
    refine (h6 _).trans ?_
    rw [Neck.term, if_pos (N.map.map_source h3), N.map.left_inv h3]
    exact congrArg (N.weight p.1 • ·)
      (N.datum.pathEquiv_congr rfl (congrArg N.datum.perturbation h5))
  · rw [N.term_eq_zero v hx]
    exact N'.term_eq_zero _ hx

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {u : M → PairSpace} {w : ℕ → M → PairSpace}

/-- **Solutions of class `L²_1` are smooth**, for each metric of a family. -/
theorem Family.exists_isJet_of_tendsto (P : S.Family Λ) (l : Λ) (hu : S.pairs.IsSmooth u)
    {K : ℕ → S.pairs.jets} {J : S.pairs.jets} (hK : ∀ k, S.pairs.IsJet (K k).1 (w k))
    (hJ : Tendsto K atTop (𝓝 J))
    (h0 : ConvergesInMean 2 T.volume (fun k x => S.theory.equation (P.metric l) (u + w k) x +
      P.term l (u + w k) x + S.theory.fixing (P.metric l) u (w k) x) 0) :
    ∃ v, S.pairs.IsJet J.1 v := by
  set G := P.metric l
  have hG (x) (hx : x ∉ P.core) : G.toFun x = 1 := P.metric_eq_one l hx
  have hC := S.isChange_stretch P.isCompact_core hG
  obtain ⟨C, hY⟩ := hC.exists_isJetField
  obtain ⟨C', hZ⟩ := hC.exists_isJetField_symm
  obtain ⟨Φ, -, -, hΦ, -, hΦ'⟩ := hY.exists_jetEquiv hZ hC.left_inv hC.right_inv
  simp only [matrixMap_apply] at hΦ
  let ι := {m : P.Index // P.coefficient m l ≠ 0}
  classical
  have hN (m : ι) : ∃ N' : (S.stretch G).NeckTerm, ∀ v, N'.term N'.weight (stretchPair G v) =
      (P.neckTerm m).term (P.neckTerm m).weight v := by
    refine (P.neckTerm m).exists_stretch fun x hx => ?_
    rcases P.isSeparated l x with h | h
    · exact (Continuous.prodMk_right l).continuousAt.eventually h
    · exact ((h.self_of_nhds m).elim m.2 fun h => h hx).elim
  choose N' hN' using hN
  have hs {v : M → PairSpace} (hv : S.pairs.IsSmooth v) :
      (S.stretch G).pairs.IsSmooth (stretchPair G v) := by
    simpa only [matrixMap_apply] using hY.isSmooth hv
  have hη : (S.stretch G).targets.IsSmooth (P.form l) := fun k =>
    (P.contMDiffOn_form k).comp (f := fun x => (l, x))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨mem_univ l, hx⟩
  have h1 : ConvergesInMean 2 (T.stretch G).volume (fun k x => (S.stretch G).equation
      (fun y => stretchPair G u y + stretchPair G (w k) y) x + (P.form l x + ∑ m : ι,
        P.coefficient m l • (N' m).term (N' m).weight
          (fun y => stretchPair G u y + stretchPair G (w k) y) x) +
            fixing (T.stretch G) (stretchPair G u) (stretchPair G (w k)) x) 0 := by
    have h2 (k : ℕ) : (fun y => stretchPair G u y + stretchPair G (w k) y) =
        stretchPair G (u + w k) := funext fun x => by
      simp only [← matrixMap_apply, Pi.add_apply, map_add]
    have h3 (v : M → PairSpace) (x : M) : P.form l x + ∑ m : ι, P.coefficient m l •
        (N' m).term (N' m).weight (stretchPair G v) x = P.term l v x := by
      simp only [hN']
      exact congrArg (P.form l x + ·) ((Finset.sum_subtype
        (Finset.univ.filter fun m => P.coefficient m l ≠ 0) (by simp) fun m =>
          P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight v x).symm.trans
            (Finset.sum_filter_of_ne fun m _ h h' => h (by rw [h', zero_smul])))
    simp only [h2, h3]
    refine ⟨fun k => (h0.1 k).of_measure_le_smul ENNReal.coe_ne_top hY.volume_le, .zero, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul h0.2.2 (.inr ENNReal.coe_ne_top)) (fun _ => zero_le)
        fun k => PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _
  obtain ⟨v, hv, hJv⟩ := exists_isSmooth_of_tendsto N' (fun m => P.coefficient m l) (hs hu) hη
    (fun L hL => MetricBundle.tendstoJet_of_isJet (fun k => hΦ _ _ (hK k))
      ((Φ.continuous.tendsto J).comp hJ) hL) h1.convergesLocally
  refine ⟨_, MetricBundle.IsSmooth.isJet (hZ.isSmooth hv) (J := J) ?_⟩
  filter_upwards [hZ.absolutelyContinuous.ae_le (hΦ' J), hZ.absolutelyContinuous.ae_le hJv]
    with x h1 h2
  rw [← h2, h1, hC.left_inv]

end FurtherProofs.MonopoleKnot.SpincBundle
