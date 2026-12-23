import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Skein.MullerBracelet.Proofs.ClosedLamination

/-!
# Isotopic loops

Two irreducible loops of a marked surface which a continuous isotopy fixing the marked points
carries to each other are isotopic as smooth diagrams: away from the marked points they are freely
homotopic and bound no discs.

## Main statements

* `Published.Links.IntegerLamination.isIsotopic_of_loop`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface}

/-- A smooth simple loop among the unmarked interior points is a diagram. -/
theorem isTransverseMulticurve_loop {n : ℕ} [Subsingleton (Fin n)] {isArc : Fin n → Bool}
    {c : Fin n → ℝ → M.carrier} (ha : ∀ i, isArc i = false)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c i)) (hp : ∀ i, Function.Periodic (c i) 1)
    (hv : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) t ≠ 0) (hf : ∀ i t, c i t ∈ M.freePoints)
    (hi : ∀ i s t, c i s = c i t → ∃ k : ℤ, t = s + k) : IsTransverseMulticurve M isArc c := by
  have hne : ∀ {i : Fin n}, isArc i ≠ true := fun {i} h ↦ by simp [ha i] at h
  refine ⟨fun i _ ↦ hp i, fun i ↦ (hs i).contMDiffOn, fun i t _ h ↦ hv i t ?_,
    fun i h ↦ absurd h hne, fun i t _ ↦ hf i t, fun i j s _ t _ e h ↦ absurd ?_ h,
    fun i j k r _ s _ t _ e _ ↦ Or.inl ?_, fun i j h ↦ absurd h hne⟩
  · rw [ha i, curveVelocityWithin, show paramDomain false = univ from rfl, mfderivWithin_univ] at h
    exact ContinuousLinearMap.ext_ring h
  · obtain rfl := Subsingleton.elim i j
    exact ⟨rfl, hi i s t e⟩
  · obtain rfl := Subsingleton.elim i j
    exact ⟨rfl, hi i r s e⟩

/-- **Irreducible loops which are carried to each other by an isotopy fixing the marked points are
isotopic as smooth diagrams.** -/
theorem isIsotopic_of_loop {D D' : CurveDiagram M} (hD : D.IsIrreducible) (hD' : D'.IsIrreducible)
    {i : Fin D.numCurves} {i' : Fin D'.numCurves} (h1 : ∀ j, j = i) (h1' : ∀ j, j = i')
    (hi : D.isArc i = false) (hi' : D'.isArc i' = false)
    (h : _root_.MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) D.image D'.image) :
    D.IsIsotopic D' := by
  let U := M.punctured
  have hval := contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := U)
  have hpt : ∀ {D : CurveDiagram M} {i : Fin D.numCurves}, D.isArc i = false →
      ∀ t, D.curve i t ∈ M.freePoints := fun {D i} hi t ↦
    D.isTransverse.mem_freePoints (by rw [hi]; exact mem_univ t)
  have hcomp : ∀ {D : CurveDiagram M} {i : Fin D.numCurves}, (∀ j, j = i) →
      D.image = D.component i := fun {D i} h1 ↦
    Subset.antisymm (iUnion_subset fun j ↦ by rw [h1 j]) (subset_iUnion D.component i)
  have hcur : ∀ {D : CurveDiagram M} {i : Fin D.numCurves}, D.isArc i = false → D.IsIrreducible →
      (∀ j, j = i) → ∃ c : ℝ → U, (∀ t, (c t : M.carrier) = D.curve i t) ∧
        _root_.Surface.IsCurveSystem (fun _ : Fin 1 ↦ c) ∧ Subtype.val '' range c = D.image := by
    intro D i hi hD h1
    have hsm := D.isTransverse.contMDiffOn i
    rw [hi, show paramDomain false = univ from rfl, contMDiffOn_univ] at hsm
    let c : ℝ → U := fun t ↦ ⟨D.curve i t, (hpt hi t).2⟩
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c := (ContMDiff.subtypeVal_comp_iff U c).1 hsm
    refine ⟨c, fun _ ↦ rfl, ⟨fun _ ↦ hc, fun _ t ↦ Subtype.ext (D.isTransverse.periodic hi t),
      fun _ t h0 ↦ ?_, fun _ _ s t e ↦ ⟨Subsingleton.elim _ _, ?_⟩, fun _ t ↦ ?_⟩, ?_⟩
    · have h2 := mfderiv_comp t (hval.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
      rw [h0, ContinuousLinearMap.comp_zero] at h2
      refine D.isTransverse.2.2.1 i t (by rw [hi]; exact mem_univ t) ?_
      rw [curveVelocityWithin, hi, show paramDomain false = univ from rfl, mfderivWithin_univ]
      exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L 1) h2
    · exact (hD.1 i i s (by rw [hi]; exact mem_univ s) t (by rw [hi]; exact mem_univ t)
        (congrArg Subtype.val e)).2
    · exact (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (hpt hi t).1
    · rw [← range_comp, hcomp h1, CurveDiagram.component, hi]
      exact image_univ.symm
  obtain ⟨c, hc, hcs, hcD⟩ := hcur hi hD h1
  obtain ⟨c', hc', hcs', hcD'⟩ := hcur hi' hD' h1'
  have hsim : ∀ {c : ℝ → U}, _root_.Surface.IsCurveSystem (fun _ : Fin 1 ↦ c) →
      _root_.Surface.IsSmoothSimpleClosedCurve (range c) := fun h ↦ h.isSmoothSimpleClosedCurve 0
  -- the loop bounds no disc off the marked points
  have hdisc : ¬ _root_.Surface.BoundsSmoothDisk (range c) := fun hd ↦ by
    obtain ⟨f, hf, hfc⟩ := hd.boundsDisk
    refine hD.2 i ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, ?_, ?_⟩
    · rw [image_comp, hfc, hcD, hcomp h1]
    · have : (Subtype.val ∘ f) '' {z | ‖(z : ℂ)‖ < 1} ∩ M.marked = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨z, -, rfl⟩, hz⟩
        exact (f z).2 hz
      rw [this, ncard_empty]
      exact Nat.zero_le _
  -- the isotopy of the surface without the marked points
  have hiso : _root_.MarkedSurface.AmbientIsotopic ∅ (range c) (range c') := by
    obtain ⟨g, hg, hg0, hgM, himg⟩ := h
    have hgU : ∀ t x, x ∈ U ↔ g t x ∈ U := fun t x ↦ not_congr
      ⟨fun hx ↦ (hgM t x hx).symm ▸ hx, fun hx ↦ (g t).injective (hgM t _ hx) ▸ hx⟩
    refine ⟨fun t ↦ (g t).subtype (hgU t), (hg.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _, Homeomorph.ext fun x ↦
        Subtype.ext (congrArg (fun e : M.carrier ≃ₜ M.carrier ↦ e x) hg0), fun _ _ h ↦ h.elim, ?_⟩
    refine Subtype.val_injective.image_injective ?_
    rw [hcD', ← himg, ← hcD, image_image, image_image]
    rfl
  obtain ⟨Φ, hΦ1, hΦ0, hΦ⟩ := (FurtherProofs.MullerBracelet.ambientIsotopic_iff_smoothIsotopic
    ((_root_.Manifold.Orientation.ofOther M.orientation).restrictOpens U) (hsim hcs) (hsim hcs')
    hdisc).1 hiso
  have : Subsingleton (Fin D.numCurves) := ⟨fun j k ↦ (h1 j).trans (h1 k).symm⟩
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun q : ℝ × ℝ ↦ (Φ (q.1, c q.2)).2 :=
    contMDiff_snd.comp (Φ.contMDiff.comp
      (contMDiff_fst.prodMk ((hcs.contMDiff 0).comp contMDiff_snd)))
  refine .rel _ _ ⟨fun _ s t ↦ (Φ (s, c t)).2, ⟨fun _ ↦ (hval.comp hsm).contMDiffOn, fun s ↦
    isTransverseMulticurve_loop (fun j ↦ h1 j ▸ hi) (fun _ ↦ (hval.comp hsm).comp
      (contMDiff_const.prodMk contMDiff_id)) (fun _ t ↦ ?_) (fun _ t h0 ↦ ?_) (fun _ t ↦ ?_)
      fun _ t t' e ↦ ?_, fun j t _ ↦ ?_⟩, ?_⟩
  · exact congrArg (fun x ↦ ((Φ (s, x)).2 : M.carrier)) (hcs.periodic 0 t)
  · -- the curve is the image of the moved curve under the inverse diffeomorphism
    have hψ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun u ↦ (Φ (s, c u)).2 :=
      hsm.comp (contMDiff_const.prodMk contMDiff_id)
    have hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : U ↦ (Φ.symm (s, x)).2 :=
      contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have hc0 : c = (fun x : U ↦ (Φ.symm (s, x)).2) ∘ fun u ↦ (Φ (s, c u)).2 := funext fun u ↦ by
      have : (s, (Φ (s, c u)).2) = Φ (s, c u) := Prod.ext (hΦ1 (s, c u)).symm rfl
      simp [this]
    have h2 := mfderiv_comp t (hval.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u ↦ (Φ (s, c u)).2) t = 0 := ContinuousLinearMap.ext
      fun v ↦ ((U.isLocalDiffeomorph_val (I := 𝓡∂ 2) (n := ∞) _).mfderivToContinuousLinearEquiv
        (by simp)).injective ((DFunLike.congr_fun (h2.symm.trans h0) v).trans (map_zero _).symm)
    refine hcs.mfderiv_ne_zero 0 t ?_
    have h3 := mfderiv_comp t (hG.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    rw [← hc0, hz, ContinuousLinearMap.comp_zero] at h3
    exact h3
  · let T := _root_.Skein.SurfaceDiagram.timeMap Φ.toHomeomorph hΦ1 s
    exact ⟨(𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1
      ((Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2) T.isOpenEmbedding (c t)).2
        (hcs.isInteriorPoint 0 t)), (Φ (s, c t)).2.2⟩
  · have h2 : Φ (s, c t) = Φ (s, c t') :=
      Prod.ext ((hΦ1 (s, c t)).trans (hΦ1 (s, c t')).symm) (Subtype.ext e)
    exact (hcs.eq_imp 0 0 t t' (congrArg Prod.snd (Φ.injective h2))).2
  · change ((Φ (0, c t)).2 : M.carrier) = D.curve j t
    rw [hΦ0, h1 j]
    exact hc t
  · have himg : ∀ j : Fin D.numCurves, (fun t ↦ ((Φ (1, c t)).2 : M.carrier)) ''
        paramDomain (D.isArc j) = D'.image := fun j ↦ by
      rw [h1 j, hi, show paramDomain false = univ from rfl, image_univ, ← hcD', ← hΦ, ← range_comp,
        ← range_comp]
      rfl
    have : Nonempty (Fin D.numCurves) := ⟨i⟩
    exact (iUnion_congr himg).trans (iUnion_const _)

end Published.Links.IntegerLamination
