/-
The first Chern class of a field read in the factor of its lifts over the two bodies.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.TransitionTwist
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.SpinPairing.PairingLifts
import Canon.Lemmas.FloerAnalysis.SpinPairing.SmoothField
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleBands
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.SlabDegree

/-!
# The pairing from the factor of two lifts

A field without zeros lifts to spinors over the two bodies of a Heegaard diagram.  The first Chern
class of the field pairs with a periodic domain to twice the sum of the jumps across the lower
circles times the turns of the factor of the two lifts along them, up to a sign that depends on the
diagram only.

## Main results

* `FurtherProofs.ContactClass.exists_factor_pairing`: the lifts and the pairing.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.SpinPairing HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.IsGeneratorSpinClass FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **The pairing from the factor of two lifts.** -/
theorem exists_factor_pairing (D : AnalyticDiagram o)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ (u : ∀ x : Y, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ∃ s₁ s₂ : Y → ℂ × ℂ, ContinuousOn s₁ D.lowerBody ∧
        (∀ q ∈ D.lowerBody, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0) ∧
        ContinuousOn s₂ D.upperBody ∧
        (∀ q ∈ D.upperBody, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0) ∧
        ∀ (P : D.Surface → ℤ) (A A' m : Fin (D.genus + 1 - 1) → ℤ),
          Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
            {D.basepoint} P →
          (∀ i θ, (∀ j, D.lower i (Circle.exp θ) ∉ range (D.upper j)) →
            HasJump P (D.lower i) θ (A i)) →
          (∀ j θ, (∀ i, D.upper j (Circle.exp θ) ∉ range (D.lower i)) →
            HasJump P (D.upper j) θ (A' j)) →
          (∀ i, Winds (fun θ => spinorFactor (s₂ (D.inclusion (D.lower i (Circle.exp θ))))
            (s₁ (D.inclusion (D.lower i (Circle.exp θ))))) (m i)) →
          HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
            (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0)
            (Manifold.VectorFieldClass.mk u hu) (-2 * τ * ∑ i, A i * m i) := by
  classical
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact R3 Y
  have hι := D.isDiagram.complexStructure
  have hemb := hι.isEmbedding
  have hS := FloerTheory.AbsoluteGrading.isOfType_surface D
  have : ConnectedSpace D.Surface := hS.connectedSpace
  have : CompactSpace D.Surface := hS.compactSpace
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨w, hw⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isCompatibleField D
  have hH := hsp.union_eq_univ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hιl : range D.inclusion = F.level := hι.range_eq.trans hFl.symm
  have hlevel : ∀ p, D.inclusion p ∈ F.level := fun p => hιl.le (mem_range_self p)
  -- the maps of the frame
  set L := frameMap he
  have hLi : ∀ q, Injective (L q) := injective_frameMap he
  have hLc := continuous_frameMap he
  have hLi₂ : ∀ q, Injective (-L q) := fun q => neg_injective.comp (hLi q)
  have : Nonempty D.Surface := ⟨D.basepoint⟩
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι.contMDiff hι.injective_mfderiv hLc hLi F.f_smooth
    (fun p => show D.inclusion p ∈ F.level from hlevel p)
    (V := w) (continuous_frame hLc hw.1.continuous)
    fun p => (F.increasing _ (F.ne_zero_of_level (hlevel p))).ne'
  have hsign₂ : ∀ p₀ : D.Surface, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple D.inclusion (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u :=
    fun p₀ u hu => by
    refine (hsign p₀ u hu).trans_eq (congrArg _ ?_)
    have hneg : ∀ c : ℂ, chartVel D.inclusion (fun q => -L q) (chartAt ℂ p₀) u c =
        -chartVel D.inclusion L (chartAt ℂ p₀) u c := fun c => rfl
    simp only [surfaceTriple, hneg, LinearMap.neg_apply, map_neg, neg_neg]
    simp [triple]
    ring
  -- the circles and their bands
  have hFc' : ∀ i, range (fun s => D.inclusion (D.lower i s)) = F.circle i := fun i => (hFc i).symm
  have hGc' : ∀ j, range (fun s => D.inclusion (D.upper j s)) = G.circle j := fun j => (hGc j).symm
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc' j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd' : Pairwise fun i j => Disjoint (G.circle i) (G.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2))
  obtain ⟨V, hV, hCV, -, hVd⟩ := exists_pairwise_separated hC isCompact_empty hcd
    fun i => disjoint_empty _
  obtain ⟨B, -⟩ := F.exists_bands (L := L) hLc hLi hC (fun i => hFc' i ▸ range_nonempty _)
    hV hCV hVd
  obtain ⟨V', hV', hCV', -, hVd'⟩ := exists_pairwise_separated hC' isCompact_empty hcd'
    fun j => disjoint_empty _
  obtain ⟨B', -⟩ := G.exists_bands (L := fun q => -L q) hLc.neg hLi₂ hC'
    (fun j => hGc' j ▸ range_nonempty _) hV' hCV' hVd'
  have hBl : ∀ i, B.band i ⊆ F.level := fun i => (B.band_spec i (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1
  have hBl' : ∀ j, B'.band j ⊆ F.level := fun j => hlev ▸ (B'.band_spec j (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1
  have habove : ∀ q, F.c ≤ F.f q → q ∈ G.below := fun q hq => by
    rw [hGb]
    by_cases hqb : q ∈ F.below
    · exact (hFl.le (le_antisymm hqb hq : q ∈ F.level)).2
    · exact ((hH.ge (mem_univ q)).resolve_left (hFb ▸ hqb))
  have hmono : ∀ q, F.f q ≤ F.f (F.Θ 3 q) := fun q => by
    by_cases hw0 : w q = 0
    · rw [F.flow_of_zero hw0]
    · simpa [F.flow_zero] using (F.strictMono_flow hw0).monotone (show (0 : ℝ) ≤ 3 by norm_num)
  have hGK : G.below ⊆ {q | F.c ≤ F.f (F.Θ 3 q)} := fun q hq => by
    refine le_trans ?_ (hmono q)
    by_cases hqb : q ∈ F.below
    · exact (hFl.ge ⟨hFb ▸ hqb, hGb ▸ hq⟩ : F.f q = F.c).ge
    · exact le_of_not_ge hqb
  have hlK : F.level ⊆ {q | F.c ≤ F.f (F.Θ 3 q)} := fun q hq =>
    le_trans (le_of_eq hq.symm) (hmono q)
  have hlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  refine ⟨τ, hτ, fun u₀ hu₀ => ?_⟩
  -- the lifts
  set n₀ : Y → ℝ × ℂ := fun q => frameCoord he q (u₀ q) with hn₀def
  have hn₀ : ∀ q, n₀ q ≠ 0 := fun q => frameCoord_ne_zero he (hu₀.2.1 q)
  have hn₀c : Continuous n₀ := continuous_frameCoord he hu₀.1
  obtain ⟨s₁, hs₁, hs₁p⟩ := F.exists_lift_below hn₀c hn₀
  obtain ⟨s₂, hs₂, hs₂p⟩ := exists_lift_above F G habove hn₀c hn₀ 3
  -- the factor and its direction
  set φ : Y → ℂ := fun q => spinorFactor (s₂ q) (s₁ q) with hφ
  have hφc : ContinuousOn φ F.level := continuousOn_spinorFactor
    (hs₂.mono hlK) (hs₁.mono hlb) fun q hq => (hs₂p q (hlK hq)).2
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := fun q hq => spinorFactor_ne_zero (hn₀ q)
    (hs₂p q (hlK hq)).1 (hs₂p q (hlK hq)).2 (hs₁p q (hlb hq)).1 (hs₁p q (hlb hq)).2
  obtain ⟨c, hc⟩ := Circle.exists_direction ⟨fun q : F.level => φ q, hφc.domRestrict⟩
    fun q => hφ0 q q.2
  have hcφ : ∀ q : F.level, φ q = ‖φ q‖ * c q := fun q => by
    rw [hc q]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ0 q q.2)))).symm
  let j : C(D.Surface, F.level) := ⟨fun p => ⟨D.inclusion p, hlevel p⟩,
    hemb.continuous.subtype_mk _⟩
  refine ⟨s₁, s₂, hFb ▸ hs₁, fun q hq => hs₁p q (hFb ▸ hq), hGb ▸ hs₂.mono hGK,
    fun q hq => hs₂p q (hGK (hGb ▸ hq)), fun P A A' m hP hA hA' hm' => ?_⟩
  let γ : Fin (D.genus + 1 - 1) → C(Circle, D.Surface) := fun i => ⟨D.lower i, ha.continuous i⟩
  have hmc : ∀ i, m i = Circle.degree (c.comp (j.comp (γ i))) := fun i => (hm' i).unique (by
    simpa using FarFloer.Cosmetic.winds_of_degree (u := c.comp (j.comp (γ i))) (ρ := 1)
      (f := fun θ => φ (D.inclusion (D.lower i (Circle.exp θ)))) continuous_id (fun θ => by simp)
      (hφc.comp_continuous (hemb.continuous.comp ((ha.continuous i).comp Circle.exp.continuous))
        fun θ => hlevel _) (fun θ => hφ0 _ (hlevel _))
      (fun θ => by simp only [Circle.periodic_exp θ]) fun θ => hcφ (j (γ i (Circle.exp θ))))
  -- the pairing
  have hPc := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  obtain ⟨Φ, ρ, hΦ⟩ := exists_band_jumps B hι.contMDiff hemb hι.injective_mfderiv hιl hLc hLi hτ
    hsign ha hb hFc' hPc hA
  obtain ⟨Φ', ρ', hΦ'⟩ := exists_band_jumps B' hι.contMDiff hemb hι.injective_mfderiv
    (hιl.trans hlev.symm) hLc.neg hLi₂ hτ
    hsign₂ hb ha hGc' (fun p hp => by rw [union_comm] at hp ⊢; exact hPc p hp) hA'
  set ψ := extend D.inclusion P 0
  have hψι : ∀ p, ψ (D.inclusion p) = P p := fun p => hemb.injective.extend_apply P 0 p
  have hψ : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun j => D.inclusion ∘ D.upper j)
      (range fun _ : Fin 1 => D.inclusion D.basepoint) ψ := by
    have h := Diag.isPeriodicDomain_image hemb (φ := ψ) (h := by
      rwa [show ψ ∘ D.inclusion = P from funext hψι])
    rwa [image_univ, hι.range_eq, image_iUnion, image_iUnion, image_singleton,
      ← range_const (ι := Fin 1), funext fun i => (range_comp D.inclusion (D.lower i)).symm,
      funext fun j => (range_comp D.inclusion (D.upper j)).symm] at h
  have hread : ∀ {q : Y}, q ∈ F.level → ψ q = P (invFun D.inclusion q) := fun {q} hq => by
    obtain ⟨p, rfl⟩ := hιl.ge hq
    rw [hψι, leftInverse_invFun hemb.injective p]
  have hev : ∀ {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ| ≤ e := fun he' =>
    eventually_of_mem (Ioo_mem_nhdsGT he') fun δ hδ => by rw [abs_of_pos hδ.1]; exact hδ.2.le
  obtain ⟨θ, hθ, hθ1, hdual, hθslab⟩ := DInvariant.FloerAnalysis.SpinPairing.exists_dual_slab hD F
    hFb hFl (fun i => hFc i) G hGb
    (hGl.trans (inter_comm _ _)) (fun j => hGc j) B B' hψ
    (a := fun i => τ * ρ i * B.o i * A i) (b := fun j => τ * ρ' j * B'.o j * A' j)
    (fun i θ hθ => by
      have hl : ∀ d, |d| ≤ B.ε i → ∀ θ, B.param i (d, θ) ∈ F.level := fun d hd θ =>
        hBl i (mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩)
      obtain ⟨p, hp⟩ := hιl.ge (hl 0 (by simpa using (B.ε_pos i).le) θ)
      have hnot : invFun D.inclusion (B.param i (0, θ)) ∉ ⋃ k, range (D.upper k) :=
          fun h => hθ (by
        rw [← hp, leftInverse_invFun hemb.injective p] at h
        obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
        exact hp ▸ mem_iUnion.2 ⟨k, u, congrArg D.inclusion hu⟩)
      filter_upwards [(hΦ i).2.2.2.2.2 θ hnot, hev (B.ε_pos i)] with δ hδ hδe
      rw [hread (hl δ hδe θ), hread (hl _ ((abs_neg δ).le.trans hδe) θ), hδ])
    (fun j θ hθ => by
      have hl : ∀ d, |d| ≤ B'.ε j → ∀ θ, B'.param j (d, θ) ∈ F.level := fun d hd θ =>
        hBl' j (mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩)
      obtain ⟨p, hp⟩ := hιl.ge (hl 0 (by simpa using (B'.ε_pos j).le) θ)
      have hnot : invFun D.inclusion (B'.param j (0, θ)) ∉ ⋃ k, range (D.lower k) := fun h =>
        hθ (by
          rw [← hp, leftInverse_invFun hemb.injective p] at h
          obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
          exact hp ▸ mem_iUnion.2 ⟨k, u, congrArg D.inclusion hu⟩)
      filter_upwards [(hΦ' j).2.2.2.2.2 θ hnot, hev (B'.ε_pos j)] with δ hδ hδe
      rw [hread (hl δ hδe θ), hread (hl _ ((abs_neg δ).le.trans hδe) θ), hδ]) 3
  obtain ⟨u, hu, hus, huc, hud⟩ := exists_smooth_field_near he hu₀
  have hm : ∀ i, Winds (fun r => spinorFactor (s₂ (B.param i (B.ε i, r)))
      (s₁ (B.param i (B.ε i, r)))) (ρ i * Circle.degree (c.comp (j.comp (γ i)))) := fun i =>
    FarFloer.Cosmetic.winds_edge_of_degree B i (hBl i) (j.comp (γ i)) (hΦ i).1 (hΦ i).2.1
      (hΦ i).2.2.1 (hΦ i).2.2.2.1 (hΦ i).2.2.2.2.1 hφc hφ0 hcφ
      (abs_of_pos (B.ε_pos i)).le
  have hdeg := DInvariant.FloerAnalysis.SpinPairing.degree_eq_sum_slab B o ho hθ hθ1 le_rfl hθslab
    hus hu.2.1 hn₀
    (fun q => by simpa only [hn₀def, ← frameMap_apply he] using hud q) hs₁ hs₁p
    hs₂ hs₂p hm
  refine ⟨e, he, u, hu, θ, ho, huc, hus, hθ, hθ1, hdual, ?_⟩
  rw [hdeg]
  simp only [Pi.neg_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmc]
  rcases B.o_eq i with h₁ | h₁ <;> rcases (hΦ i).1 with h₂ | h₂ <;> rw [h₁, h₂] <;>
    push_cast <;> ring

end FurtherProofs.ContactClass

end
