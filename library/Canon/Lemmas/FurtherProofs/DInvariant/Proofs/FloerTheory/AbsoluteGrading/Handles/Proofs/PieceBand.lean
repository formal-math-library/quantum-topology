import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.PointedHandle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateNormalForm
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.PieceSides

/-!
# The band of the new circles of a one-handle sum

The function between the new circles of a sum with `S¹ × S²` vanishes off the piece, jumps by one
across each of them and takes both signs at their crossings, so they are a core and its wave in a
band that misses the basepoint and all other circles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isTranslateBand`: the band of a
  one-handle sum. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsBand bandDeriv)

open FloerAnalysis.AnalyticBridge (pointed)

open HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **The band of a one-handle sum.**  The new circles of a sum with `S¹ × S²` are the core and
the wave of a band that misses the basepoint and all other circles. -/
theorem exists_isTranslateBand {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} {a b : Fin (D'.genus + 1 - 1)}
    (hsum : IsOneHandleSum D D' f a b) (hd : 0 < D'.genus + 1 - 1) :
    ∃ G, IsTranslateBand (pointed D' hd) a b G := by
  obtain ⟨p, q, K, h⟩ := exists_isHandlePiece hsum
  obtain ⟨hgen, htwo, -, ⟨p', q', K', -, -, -, -, hK', -, -, htgt⟩, -⟩ := hsum
  have hK : IsPreconnected K := by
    rw [← compl_compl K, ← h.isCarrier.target_eq, htgt, compl_compl]
    exact hK'.isPreconnected
  have := (isOfType_surface D').compactSpace
  have hl := isPointedSystem_lower D'
  have hu := isPointedSystem_upper D'
  obtain ⟨N, hN, hKN, hzN, hfN, hP⟩ := h.exists_pieceFunction hgen hK
  have hband : ∀ {c : Circle → D'.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      range c ⊆ K → ∃ G : ℝ × ℝ → D'.Surface, IsBand G ∧ (∀ s, G (s, 0) = c (Circle.exp s)) ∧
        G '' {z | |z.2| < 1} ⊆ N := by
    intro c hc hcK
    have hcf : IsCurveFamily fun _ : Fin 1 => c :=
      Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc)
        fun i j hij => absurd (Subsingleton.elim i j) hij
    obtain ⟨G, hG, hG0, hGN, -⟩ := Isotopy.exists_isBand (n := Unit)
      (γ := fun _ θ => c (Circle.exp θ))
      (fun _ => hc.contMDiff.comp contMDiff_circleExp)
      (fun _ θ => congrArg c (Circle.periodic_exp θ))
      (fun _ s => by
        rw [RegionIndex.curveVelocity_comp_exp (hcf.contMDiff 0)]
        exact hcf.velocity_ne_zero 0 _)
      (fun _ s t e => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective e)
        exact ⟨m, by linarith⟩)
      (fun x y e => absurd (Subsingleton.elim x y) e) hN.isClosed_compl
      (fun _ => disjoint_compl_right.mono_left ((range_comp_subset_range _ c).trans
        (hcK.trans hKN)))
    exact ⟨G (), hG (), hG0 (), image_subset_iff.2 fun z hz => not_not.1 (hGN () z hz)⟩
  obtain ⟨G, hG, hG0, hGN⟩ := hband (hl.isSmoothEmbedding a) h.lower_subset
  obtain ⟨H, hH, hH0, hHN⟩ := hband (hu.isSmoothEmbedding b) h.upper_subset
  have hGa : (range fun s => G (s, 0)) = range (D'.lower a) := by
    simp only [hG0]
    exact Circle.exp_surjective.range_comp (D'.lower a)
  have hHb : (range fun s => H (s, 0)) = range (D'.upper b) := by
    simp only [hH0]
    exact Circle.exp_surjective.range_comp (D'.upper b)
  obtain ⟨g, hgs, hg⟩ := exists_height hG
  obtain ⟨k, hks, hk⟩ := exists_height hH
  obtain ⟨P, hPl, hP0, hjG, hjH, hpm⟩ := hP hG hH hGa hHb hGN hHN hg hk hks
  have hfam : ∀ {c : Circle → D'.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ∀ {K : ℝ × ℝ → D'.Surface}, IsBand K → (∀ s, K (s, 0) = c (Circle.exp s)) →
      ∀ s, bandDeriv K (s, 0) (1, 0) = velocity c (Circle.exp s) := fun {c} hc K hK hK0 s => by
    rw [← RegionIndex.curveVelocity_comp_exp ((Diag.isCurveFamily_of_isSmoothEmbedding
      (fun _ : Fin 1 => hc) fun i j hij => absurd (Subsingleton.elim i j) hij).contMDiff 0) s]
    exact (hK.curveVelocity_eq (q := fun u => (u, (0 : ℝ)))
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
      (Eventually.of_forall fun u => (hK0 u).symm)).symm
  have hx : ∀ s r, H (r, 0) = G (s, 0) →
      signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (r, 0) (1, 0)) ≠ 0 := fun s r e => by
    rw [hfam (hl.isSmoothEmbedding a) hG hG0, hfam (hu.isSmoothEmbedding b) hH hH0,
      show ∀ u v : ℂ, signedArea u v = (starRingEnd ℂ u * v).im from fun u v => by
        simp [signedArea]; ring]
    rw [hG0, hH0] at e
    exact GradingAgreement.im_ne_zero_of_crossingSign (IsHandlePiece.crossingSign_ne_zero e.symm)
  have hothers : ∀ {c : Fin (D'.genus + 1 - 1) → Circle → D'.Surface} {e : Fin (D'.genus + 1 - 1)}
      {C : Set D.Surface}, (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Manifold3.circleSet c = f '' C ∪ range (c e) →
      C ⊆ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      ∀ j, j ≠ e → range (c j) ⊆ Nᶜ := fun {c e C} hc heq hC j hj x hx => by
    rcases heq.subset (mem_iUnion.2 ⟨j, hx⟩) with hm | hm
    · exact disjoint_right.1 hfN (image_mono hC hm)
    · exact absurd hm (disjoint_left.1 (hc hj) hx)
  have hlo := hothers hl.disjoint h.circleSet_lower subset_union_left
  have hup := hothers hu.disjoint h.circleSet_upper subset_union_right
  rw [← hGa, ← hHb] at hPl hjG hjH hpm
  have hMT : MeetTwice (range (D'.lower a)) (range (D'.upper b)) := htwo
  have hGH : Disjoint Nᶜ ((range fun s => G (s, 0)) ∪ range fun r => H (r, 0)) :=
    disjoint_compl_left.mono_right (union_subset (hGa.subset.trans (h.lower_subset.trans hKN))
      (hHb.subset.trans (h.upper_subset.trans hKN)))
  rw [← hGa, ← hHb] at hMT
  obtain ⟨_, ⟨s, rfl⟩, r, hr⟩ : ((range fun s => G (s, 0)) ∩ range fun r => H (r, 0)).Nonempty :=
    nonempty_of_ncard_ne_zero (hMT.trans_ne (by norm_num))
  obtain ⟨G', hG', hW', hcore, hwave⟩ := exists_band_wave_of_unitJump hl.isOfType (i := a)
    ⟨hl.isSmoothEmbedding, hl.disjoint, fun i => disjoint_empty _,
      hl.isConnected_compl.isPreconnected⟩ hG hH hGa hN.isClosed_compl hlo
    (disjoint_compl_right.mono_left hGN) hGH hg hgs hk hks hx hMT hPl
    (fun x hx => hP0 x fun hK' => hx (hKN hK')) hjG hjH
    ⟨_, ⟨⟨s, rfl⟩, r, hr⟩, hpm s r hr.symm (hx s r hr)⟩
  refine ⟨G', hG', fun z _ hz => hW' z ?_, (hcore.trans hGa).symm, (hwave.trans hHb).symm⟩
  rcases hz with ⟨m, hm⟩ | hz
  · exact fun hzG => hzN (hm.symm ▸ hzG :)
  simp only [otherCircles, empty_union, mem_union, mem_iUnion] at hz
  rcases hz with ⟨j, hj, hm⟩ | ⟨j, hj, hm⟩
  exacts [hlo j hj hm, hup j hj hm]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
