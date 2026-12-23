/-
The Fredholm index of a linearised Cauchy-Riemann equation does not depend on the frame.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge
import Canon.Published2.CauchyRiemannType

/-!
# Frames along a strip and the index

Two frames along a strip, real on the edges and with limits at the ends, differ by a field of
invertible linear maps that is bounded with its derivatives. Multiplication by the field is an
isomorphism of the spaces of sections of class `W^{1,p}` and `L^p`, and it carries the linearised
equation in the one frame to that in the other. So the one is Fredholm when the other is, and they
have the same index.

## Main results

* `Published2.DiskIndex.exists_multiplicationEquiv`: multiplication as an isomorphism.
* `Published2.DiskIndex.isFredholm_index_eq`: the index does not depend on the frame.
-/

open scoped ContDiff ENNReal Manifold Topology

open FloerAnalysis HeegaardFloer MeasureTheory Set

noncomputable section

namespace Published2.DiskIndex

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The linear maps on jets of a field and of its inverse are inverse to each other. -/
private theorem gaugeJet_gaugeJet {M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N) (h : ∀ y ∈ strip, ∀ v, M y (N y v) = v) {x : ℝ × ℝ}
    (hx : x ∈ strip) (q : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    CR.gaugeJet (M x) (fderiv ℝ M x (1, 0)) (fderiv ℝ M x (0, 1))
      (CR.gaugeJet (N x) (fderiv ℝ N x (1, 0)) (fderiv ℝ N x (0, 1)) q) = q := by
  have key : ∀ w v, M x (fderiv ℝ N x w v) + fderiv ℝ M x w (N x v) = 0 := fun w v => by
    have h1 := (hM.differentiable (by simp) x).hasFDerivAt.clm_apply
      ((hN.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    have h2 : HasFDerivWithinAt (fun y => M y (N y v)) (0 : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) strip x :=
      (hasFDerivWithinAt_const v x _).congr (fun y hy => h y hy v) (h x hx v)
    simpa using congrArg (fun T : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => T w)
      ((TR.uniqueDiffOn_stripSet x hx).eq h1.hasFDerivWithinAt h2)
  simp only [CR.gaugeJet_apply, map_add, h x hx, add_assoc, key, add_zero, Prod.mk.eta]

/-- Fields of linear maps that are inverse to each other on the strip give inverse maps of `L^p`. -/
private theorem coeffMap_coeffMap {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {P : ℝ × ℝ → V →L[ℝ] W} {Q : ℝ × ℝ → W →L[ℝ] V} (hP : ContinuousOn P strip)
    (hPb : ∃ C, ∀ x ∈ strip, ‖P x‖ ≤ C) (hQ : ContinuousOn Q strip)
    (hQb : ∃ C, ∀ x ∈ strip, ‖Q x‖ ≤ C) (h : ∀ x ∈ strip, ∀ v, Q x (P x v) = v)
    (f : Lp V p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
    CR.coeffMap Q (CR.coeffMap P f) = f := by
  refine Lp.ext ((CR.coeffMap_ae_eq hQ hQb _).trans ?_)
  filter_upwards [CR.coeffMap_ae_eq hP hPb f, CR.ae_mem_strip] with x hx hxs
  rw [hx, h x hxs]

/-- Multiplication by a field `G` of invertible linear maps, smooth up to the edges and bounded with
its inverse `G'` and their derivatives, as isomorphisms of the sections of class `W^{1,p}` and of
class `L^p`. -/
theorem exists_multiplicationEquiv {F₀ F₁ F₀' F₁' : ℝ → Submodule ℝ (Fin d → ℂ)}
    {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : ContDiffOn ℝ ∞ G strip)
    (hG' : ContDiffOn ℝ ∞ G' strip)
    (hinv : ∀ x ∈ strip, ∀ v, G' x (G x v) = v ∧ G x (G' x v) = v) {C : ℝ}
    (hb : ∀ x ∈ strip, ‖G x‖ ≤ C ∧ ‖fderivWithin ℝ G strip x‖ ≤ C)
    (hb' : ∀ x ∈ strip, ‖G' x‖ ≤ C ∧ ‖fderivWithin ℝ G' strip x‖ ≤ C)
    (h0 : ∀ t v, G (0, t) v ∈ F₀ t ↔ v ∈ F₀' t) (h1 : ∀ t v, G (1, t) v ∈ F₁ t ↔ v ∈ F₁' t) :
    ∃ (e : stripBoundarySpace F₀' F₁' p ≃L[ℝ] stripBoundarySpace F₀ F₁ p)
      (e' : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≃L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      (∀ η, ⇑(CR.jet (e η)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
        (G x (CR.jet η x).1, G x (CR.jet η x).2.1 + fderivWithin ℝ G strip x (1, 0) (CR.jet η x).1,
          G x (CR.jet η x).2.2 + fderivWithin ℝ G strip x (0, 1) (CR.jet η x).1)) ∧
      ∀ f, ⇑(e' f) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => G x (f x) := by
  obtain ⟨P, hP, hPG⟩ := TR.exists_extension_strip hG
  obtain ⟨Q, hQ, hQG⟩ := TR.exists_extension_strip hG'
  have hPb : ∀ x ∈ strip, ‖P x‖ ≤ C ∧ ‖fderiv ℝ P x‖ ≤ C := fun x hx => by
    rw [(hPG x hx).1, (hPG x hx).2]; exact hb x hx
  have hQb : ∀ x ∈ strip, ‖Q x‖ ≤ C ∧ ‖fderiv ℝ Q x‖ ≤ C := fun x hx => by
    rw [(hQG x hx).1, (hQG x hx).2]; exact hb' x hx
  have hPQ : ∀ x ∈ strip, ∀ v, P x (Q x v) = v := fun x hx v => by
    rw [(hPG x hx).1, (hQG x hx).1, (hinv x hx v).2]
  have hQP : ∀ x ∈ strip, ∀ v, Q x (P x v) = v := fun x hx v => by
    rw [(hPG x hx).1, (hQG x hx).1, (hinv x hx v).1]
  have e0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ strip := fun t => ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  have e1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := fun t => ⟨right_mem_Icc.2 zero_le_one, trivial⟩
  obtain ⟨hc, hcb⟩ := CR.continuousOn_gaugeJet hP hPb
  obtain ⟨hc', hcb'⟩ := CR.continuousOn_gaugeJet hQ hQb
  have hm := CR.gauge_mem (p := p) (F₀ := F₀') (F₁ := F₁') (F₀' := F₀) (F₁' := F₁) hP hPb
    (fun t v hv => by rw [(hPG _ (e0 t)).1]; exact (h0 t v).2 hv)
    (fun t v hv => by rw [(hPG _ (e1 t)).1]; exact (h1 t v).2 hv)
  have hm' := CR.gauge_mem (p := p) (F₀ := F₀) (F₁ := F₁) (F₀' := F₀') (F₁' := F₁') hQ hQb
    (fun t v hv => (h0 t _).1 (by rwa [← (hPG _ (e0 t)).1, hPQ _ (e0 t)]))
    (fun t v hv => (h1 t _).1 (by rwa [← (hPG _ (e1 t)).1, hPQ _ (e1 t)]))
  refine ⟨.equivOfInverse
      (((CR.coeffMap _).comp (stripBoundarySpace F₀' F₁' p).subtypeL).codRestrict _ hm)
      (((CR.coeffMap _).comp (stripBoundarySpace F₀ F₁ p).subtypeL).codRestrict _ hm')
      (fun η => Subtype.ext (coeffMap_coeffMap hc hcb hc' hcb'
        (fun x hx => gaugeJet_gaugeJet hQ hP hQP hx) (CR.jet η)))
      (fun ξ => Subtype.ext (coeffMap_coeffMap hc' hcb' hc hcb
        (fun x hx => gaugeJet_gaugeJet hP hQ hPQ hx) (CR.jet ξ))),
    .equivOfInverse (CR.coeffMap P) (CR.coeffMap Q)
      (coeffMap_coeffMap hP.continuous.continuousOn ⟨C, fun x hx => (hPb x hx).1⟩
        hQ.continuous.continuousOn ⟨C, fun x hx => (hQb x hx).1⟩ hQP)
      (coeffMap_coeffMap hQ.continuous.continuousOn ⟨C, fun x hx => (hQb x hx).1⟩
        hP.continuous.continuousOn ⟨C, fun x hx => (hPb x hx).1⟩ hPQ), fun η => ?_, fun f => ?_⟩
  · filter_upwards [CR.coeffMap_ae_eq hc hcb (CR.jet η), CR.ae_mem_strip] with x hx hxs
    refine hx.trans ?_
    rw [CR.gaugeJet_apply, (hPG x hxs).1, (hPG x hxs).2]
    rfl
  · filter_upwards [CR.coeffMap_ae_eq hP.continuous.continuousOn ⟨C, fun x hx => (hPb x hx).1⟩ f,
      CR.ae_mem_strip] with x hx hxs
    exact hx.trans (by rw [(hPG x hxs).1])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r r' : StripRep d X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The complex structure of a point of the strip, read in the frame. -/
private abbrev frameStructure (r : StripRep d X)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q))

/-- The terms of order zero of two linearisations along one map correspond under the change of
frame. -/
private theorem potential_frameChange (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ q ∈ strip, r'.map q = r.map q) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hl : r.IsLinearization J) (hl' : r'.IsLinearization J) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (v : Fin d → ℂ) :
    fderivWithin ℝ (Orientation.frameChange r r' 0) strip q (1, 0) v +
        frameStructure r' J q (fderivWithin ℝ (Orientation.frameChange r r' 0) strip q (0, 1) v) +
        r'.potential q (Orientation.frameChange r r' 0 q v) =
      Orientation.frameChange r r' 0 q (r.potential q v) := by
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  have hm0 : ∀ q ∈ strip, r'.map q = r.map (q.1, q.2 - 0) := fun q hq => by
    rw [sub_zero]; exact hm q hq
  obtain ⟨u, hu, hev, -⟩ := Orientation.exists_bumpSection hq Filter.univ_mem v
  have h := Orientation.operator_reframe (Orientation.isSmoothlyOver_of_isOver hr)
    (Orientation.isSmoothlyOver_of_isOver hr') hm0 hJ hl hl' hu q hqs
  have hC := ((Orientation.contDiffOn_frameChange hr hr' hm0).differentiableOn (by simp)) q hqs
  have hre : ∀ ξ : ℝ × ℝ → Fin d → ℂ,
      r.reframe r' 0 ξ = fun p => Orientation.frameChange r r' 0 p (ξ p) := fun ξ => by
    funext p
    rw [Orientation.reframe_eq]
    simp [stripShift]
  have hu0 : HasFDerivWithinAt u (0 : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) strip q :=
    ((hasFDerivAt_const v q).congr_of_eventuallyEq hev).hasFDerivWithinAt
  have hd := (hC.hasFDerivWithinAt.clm_apply hu0).fderivWithin (TR.uniqueDiffOn_stripSet q hqs)
  rw [hre, hre] at h
  simp only [StripRep.operator, if_pos hqs, hd, hu0.fderivWithin (TR.uniqueDiffOn_stripSet q hqs),
    hev.self_of_nhds] at h
  have hz : r.coframe q (J q.1 (r.map q) (r.frame q 0)) = 0 := by
    rw [map_zero]
    exact ((r.coframe q).congr_arg (map_zero _)).trans (map_zero _)
  simp only [ContinuousLinearMap.comp_zero, zero_add, zero_apply,
    ContinuousLinearMap.flip_apply] at h
  rw [hz, zero_add] at h
  exact h

/-- An injective linear map that carries the real vectors onto a set carries no others there. -/
private theorem mem_span_realVectors_iff {S : Set (Fin d → ℂ)} {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ (Fin d → ℂ)) (h : A '' realVectors d = S)
    (v : Fin d → ℂ) : v ∈ Submodule.span ℝ (realVectors d) ↔ A v ∈ S := by
  have hs : v ∈ Submodule.span ℝ (realVectors d) ↔ v ∈ realVectors d := by
    rw [show Submodule.span ℝ (realVectors d) = CR.realSubspace d from
      Submodule.span_eq (CR.realSubspace d)]
    exact Iff.rfl
  have hinj : Function.Injective A := Function.LeftInverse.injective (g := B) fun w =>
    DFunLike.congr_fun hBA w
  rw [hs, ← h, hinj.mem_set_image]

/-- **The index does not depend on the frame.** Along one map of the strip the linearised equation
in one frame is Fredholm when it is Fredholm in another, with the same index. -/
theorem isFredholm_index_eq (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ q ∈ strip, r'.map q = r.map q) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hl : r.IsLinearization J) (hl' : r'.IsLinearization J)
    {D D' : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors d))
      (fun _ => Submodule.span ℝ (realVectors d)) p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}
    (hD : CauchyRiemannType.IsRealCauchyRiemann
      (fun q => (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q))) r.potential D)
    (hD' : CauchyRiemannType.IsRealCauchyRiemann
      (fun q => (r'.coframe q).comp ((J q.1 (r'.map q)).comp (r'.frame q))) r'.potential D')
    (hF : D'.IsFredholm) : D.IsFredholm ∧ D.toLinearMap.index = D'.toLinearMap.index := by
  have hm0 : ∀ q ∈ strip, r'.map q = r.map (q.1, q.2 - 0) := fun q hq => by
    rw [sub_zero]; exact hm q hq
  have hm0' : ∀ q ∈ strip, r.map q = r'.map (q.1, q.2 - 0) := fun q hq => by
    rw [sub_zero]; exact (hm q hq).symm
  have hs := Orientation.isSmoothlyOver_of_isOver hr
  have hs' := Orientation.isSmoothlyOver_of_isOver hr'
  have hb := Orientation.hasBoundedDeriv_frameChange hs hs' hm0
  have hb' := Orientation.hasBoundedDeriv_frameChange hs' hs hm0'
  have hbound : ∀ {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      Orientation.HasBoundedDeriv G strip →
      ∃ C, ∀ x ∈ strip, ‖G x‖ ≤ C ∧ ‖fderivWithin ℝ G strip x‖ ≤ C := fun {G} hG => by
    obtain ⟨C₀, h₀⟩ := hG.2 0
    obtain ⟨C₁, h₁⟩ := hG.2 1
    refine ⟨max C₀ C₁, fun x hx => ⟨?_, ?_⟩⟩
    · simpa using Or.inl (h₀ x hx)
    · have := h₁ x hx
      rw [norm_iteratedFDerivWithin_one _ (Orientation.uniqueDiffOn_strip x hx)] at this
      exact this.trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound hb
  obtain ⟨C', hC'⟩ := hbound hb'
  have hG : ∀ q v, Orientation.frameChange r r' 0 q v = r'.coframe q (r.frame q v) := fun q v => by
    simp [Orientation.frameChange]
  have hG' : ∀ q v, Orientation.frameChange r' r 0 q v = r.coframe q (r'.frame q v) := fun q v => by
    simp [Orientation.frameChange]
  have hfc : ∀ q ∈ strip, ∀ v, r.frame q (r.coframe q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr.2.1 q hq).1 v
  have hcf : ∀ q ∈ strip, ∀ v, r.coframe q (r.frame q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr.2.1 q hq).2 v
  have hfc' : ∀ q ∈ strip, ∀ v, r'.frame q (r'.coframe q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr'.2.1 q hq).1 v
  have hcf' : ∀ q ∈ strip, ∀ v, r'.coframe q (r'.frame q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr'.2.1 q hq).2 v
  have hedge : ∀ {q : ℝ × ℝ} {T : Set X}, q ∈ strip →
      r.frame q '' realVectors d = tangentVectors T (r.map q) →
      r'.frame q '' realVectors d = tangentVectors T (r'.map q) → ∀ v,
      Orientation.frameChange r r' 0 q v ∈ Submodule.span ℝ (realVectors d) ↔
        v ∈ Submodule.span ℝ (realVectors d) := fun {q T} hq h h' v => by
    rw [mem_span_realVectors_iff (hr'.2.1 q hq).2 h', mem_span_realVectors_iff (hr.2.1 q hq).2 h,
      hG, hfc' q hq, hm q hq]
  let R : ℝ → Submodule ℝ (Fin d → ℂ) := fun _ => Submodule.span ℝ (realVectors d)
  obtain ⟨e, e', he, he'⟩ := exists_multiplicationEquiv (p := p) (F₀ := R) (F₁ := R) (F₀' := R)
    (F₁' := R) hb.1 hb'.1
    (fun q hq v => ⟨by rw [hG, hG', hfc' q hq, hcf q hq], by rw [hG, hG', hfc q hq, hcf' q hq]⟩)
    (C := max C C')
    (fun x hx => ⟨(hC x hx).1.trans (le_max_left _ _), (hC x hx).2.trans (le_max_left _ _)⟩)
    (fun x hx => ⟨(hC' x hx).1.trans (le_max_right _ _), (hC' x hx).2.trans (le_max_right _ _)⟩)
    (fun t => hedge ⟨left_mem_Icc.2 zero_le_one, trivial⟩ (hr.2.2.2.2.1 t).2 (hr'.2.2.2.2.1 t).2)
    (fun t => hedge ⟨right_mem_Icc.2 zero_le_one, trivial⟩ (hr.2.2.2.2.1 t).1 (hr'.2.2.2.2.1 t).1)
  have hint : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    have h : (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =ᵐ[volume] Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEq.rfl
    rw [← Measure.restrict_congr_set h]
    exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hconj : ∀ η, D' (e η) = e' (D η) := fun η => Lp.ext <| by
    filter_upwards [hD'.2.2 (e η), he η, he' (D η), hD.2.2 η, hint] with q h₁ h₂ h₃ h₄ hq
    have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    have hpot := potential_frameChange hr hr' hm hJ hl hl' hq (CR.jet η q).1
    have hstr : frameStructure r' J q (Orientation.frameChange r r' 0 q (CR.jet η q).2.2) =
        Orientation.frameChange r r' 0 q (frameStructure r J q (CR.jet η q).2.2) := by
      rw [hG, hG]
      show r'.coframe q (J q.1 (r'.map q) (r'.frame q (r'.coframe q (r.frame q _)))) =
        r'.coframe q (r.frame q (r.coframe q (J q.1 (r.map q) (r.frame q _))))
      rw [hfc' q hqs, hm q hqs]
      exact congrArg (r'.coframe q) (hfc q hqs _).symm
    have hsum : ∀ a b c b' b'' : Fin d → ℂ, a + b + (c + b') + b'' = a + c + (b + b' + b'') := by
      intros; abel
    rw [h₁, h₃, h₄, h₂, map_add, map_add, map_add, hstr, ← hpot]
    exact hsum _ _ _ _ _
  have hcomp : D = (e'.symm : _ →L[ℝ] _) ∘L D' ∘L (e : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun η => by simp [hconj]
  rw [hcomp]
  exact isFredholm_equiv_comp hF e e'.symm

end Published2.DiskIndex
