/-
Isotopic framed links in a bordism are carried to each other by a diffeomorphism.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.OpensExtend
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.AmbientIsotopyStages
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Isotopic framed links in a bordism

An isotopy of framed links takes place in the interior of the manifold, so the isotopy extension
theorem, applied there, gives an ambient isotopy that is the identity near the boundary.

## Main results

* `Published2.exists_isBordismEquiv_of_isotopicB`: isotopic framed links in a bordism are carried
  to each other by a diffeomorphism that fixes the collars of the two ends.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published2

open BordismB

/-- A closed set that misses the boundary points of a collar of a compact space misses the points
of the collar of small height. -/
private theorem exists_forall_collar_notMem {F X : Type*} [TopologicalSpace F] [CompactSpace F]
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × F → X} (hc : Continuous c) {C : Set X}
    (hC : IsClosed C) (h : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 = 0 → c p ∉ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 ≤ ε → c p ∉ C := by
  let g : ℝ → EuclideanHalfSpace 1 := fun t =>
    ⟨WithLp.toLp 2 fun _ => max t 0, le_max_right t 0⟩
  have hg : Continuous g := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 fun _ : Fin 1 => ℝ).comp
      (continuous_pi fun _ => continuous_id.max continuous_const)) _
  have hgx : ∀ x : EuclideanHalfSpace 1, g (x.1 0) = x := fun x => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    change max (x.1 0) 0 = x.1 0
    exact max_eq_left x.2
  have hk : Continuous fun q : F × ℝ => c (g q.2, q.1) :=
    hc.comp ((hg.comp continuous_snd).prodMk continuous_fst)
  have hZ : IsClosed (Prod.snd '' ((fun q : F × ℝ => c (g q.2, q.1)) ⁻¹' C)) :=
    isClosedMap_snd_of_compactSpace _ (hC.preimage hk)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl 0 (by
    rintro ⟨q, hq, e⟩
    exact h (g q.2, q.1) ((congrArg (fun t : ℝ => max t 0) e).trans (max_self 0)) hq)
  refine ⟨ε / 2, half_pos hε, fun p hp hpC => ?_⟩
  have h0 : 0 ≤ p.1.1 0 := p.1.2
  have hm : p.1.1 0 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact hp.trans_lt (half_lt_self hε)
  have hpC' : c (g (p.1.1 0), p.2) ∈ C := by
    rw [hgx]
    exact hpC
  exact hb hm ⟨(p.2, p.1.1 0), hpC', rfl⟩

variable {S T : ClosedOrientedManifold 2} {W : BordismB S T}

/-- Framed links joined by a family of bands in a bordism are carried to each other by a
diffeomorphism that preserves the orientation and fixes the collars of the two ends. -/
theorem exists_isBordismEquiv_of_bandIsotopic {L L' : FramedLink (𝓡∂ (2 + 1)) W.carrier}
    (h : L.BandIsotopic L') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier,
      CGP.IsBordismEquiv W W ψ ∧ ψ '' (L : Set W.carrier) = L' := by
  obtain ⟨n, F, hF, hband, h0, h1⟩ := h
  let U : TopologicalSpace.Opens W.carrier :=
    ⟨(𝓡∂ (2 + 1)).interior W.carrier, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  obtain ⟨G, hG, hGb, hG0, hG1⟩ := exists_bands_opens_of_family hF hband (U := U)
    fun u hu i s t ht => (hband u hu).2.2.2.2 i s t ht
  let K₀ : FramedLink (𝓡∂ (2 + 1)) U := ⟨bandSet (G 0), n, G 0, hGb 0, rfl⟩
  let K₁ : FramedLink (𝓡∂ (2 + 1)) U := ⟨bandSet (G 1), n, G 1, hGb 1, rfl⟩
  have hK : K₀.BandIsotopic K₁ := ⟨n, G, hG, fun u _ => hGb u, rfl, rfl⟩
  obtain ⟨φ, hφ, hφ0, ⟨C, hC, hCφ⟩, hφ1⟩ :=
    (hK.ambientIsotopic (by simp)).exists_diffeomorph_family
  obtain ⟨ψ, hψo, hψU, hψC⟩ := Manifold.exists_diffeomorph_extend_opens_preserves (φ 1)
    (o := W.orientation) ((W.orientation.restrictOpens U).preserves_of_diffeomorph_family φ hφ
      hφ0 1) hC (hCφ 1)
  have hC' : IsClosed ((Subtype.val : U → W.carrier) '' C) :=
    (hC.image continuous_subtype_val).isClosed
  have hbd : ∀ w ∈ (𝓡∂ (2 + 1)).boundary W.carrier, w ∉ (Subtype.val : U → W.carrier) '' C := by
    rintro _ hw ⟨p, -, rfl⟩
    exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 p.2 hw
  rw [W.boundary_eq] at hbd
  obtain ⟨ε, hε, hin⟩ := exists_forall_collar_notMem
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous hC'
    fun p hp => hbd _ (Or.inl ⟨p, hp, rfl⟩)
  obtain ⟨δ, hδ, hout⟩ := exists_forall_collar_notMem
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous hC'
    fun p hp => hbd _ (Or.inr ⟨p, hp, rfl⟩)
  refine ⟨ψ, ⟨hψo, ⟨ε, hε, fun p hp => hψC _ (hin p (by linarith))⟩,
    ⟨δ, hδ, fun p hp => hψC _ (hout p (by linarith))⟩⟩, ?_⟩
  have e0 : (L : Set W.carrier) = Subtype.val '' bandSet (G 0) :=
    h0.trans (image_val_bandSet (U := (U : Set W.carrier)) hG0).symm
  have e1 : (L' : Set W.carrier) = Subtype.val '' bandSet (G 1) :=
    h1.trans (image_val_bandSet (U := (U : Set W.carrier)) hG1).symm
  have e2 : bandSet (G 1) = φ 1 '' bandSet (G 0) := hφ1.symm
  rw [e0, e1, e2, image_image, image_image]
  exact image_congr fun p _ => hψU p

/-- **Isotopic framed links in a bordism** are carried to each other by a diffeomorphism that
preserves the orientation and fixes the collars of the two ends. -/
theorem exists_isBordismEquiv_of_isotopicB {L L' : FramedLink (𝓡∂ (2 + 1)) W.carrier}
    (h : L.IsotopicB L') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier,
      CGP.IsBordismEquiv W W ψ ∧ ψ '' (L : Set W.carrier) = L' := by
  induction h with
  | rel x y hxy => exact exists_isBordismEquiv_of_bandIsotopic hxy
  | refl x =>
    exact ⟨Diffeomorph.refl _ _ _, ⟨Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩, image_id _⟩
  | symm x y _ ih =>
    obtain ⟨ψ, hψ, e⟩ := ih
    refine ⟨ψ.symm, hψ.symm, ?_⟩
    rw [← e, image_image]
    simp
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨ψ, hψ, e⟩ := ih1
    obtain ⟨φ, hφ, e'⟩ := ih2
    refine ⟨ψ.trans φ, hψ.trans hφ, ?_⟩
    rw [← e', ← e, image_image]
    rfl

end Published2
