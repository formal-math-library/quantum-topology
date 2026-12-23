import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementClasses
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Published2.CharacteristicSublink
import Canon.ReshetikhinTuraev.Refined.Witnesses

/-!
# Spin structures presented by sublinks

Surgery on a framed link with a sublink `C` gives a spin manifold.  In the proof of Rokhlin's
theorem the spin structure is described by its monodromy along all framed knots off the link,
officially by its difference from that of the 3-sphere on the meridians.  The two descriptions
agree.

## Main results

* `Published2.Links.SpinSurgery.hasSublinkParity_iff`: for a given gluing the spin structure belongs
  to `C` exactly if `C` is its official characteristic sublink.
* `Published2.Links.SpinSurgery.presentsSpin_iff`: the presentations of spin manifolds are the
  official ones.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Metric SpinModular
open Published2.Links.SpatialFramedLink (sphereLink framedLinkEquiv)

namespace Published2.Links.SpinSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {p₀ : Manifold.OrientedFrameBundle o}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {θ : Fin F.numComponents → ℝ × ℂ → M}

/-- A sign is its own inverse. -/
private theorem zsmul_eq_self {ε : ℤ} (hε : ε * ε = 1) (x : Additive ℤˣ) : ε • x = x := by
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hε) with rfl | rfl
  · exact one_zsmul x
  · rw [neg_one_zsmul]
    exact congrArg Additive.ofMul (Int.units_inv_eq_self x.toMul)

/-- The positive meridian of a tube is a loop of space, and every class whose values are signs has
the same value on it and on the disc circle of radius one. -/
private theorem exists_meridianLoop {n : ℕ} {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (S : Knot.Tube k) (i : Fin n) {L : Link} (hL : k.toPeriodOne = L) :
    ∃ d : C(Circle, ↥L.complement),
      (∀ z, S.toSphere.positiveMeridian i z = toSphereThree (d z).1) ∧
      ∀ (α : singularHomology 1 ↥L.complement →+ Additive ℤˣ) (c : C(Circle, ↥L.complement)),
        (∀ z : Circle, (c z).1 = S i (0, (z : ℂ))) →
          α (closedCurveClass d) = α (closedCurveClass c) := by
  subst hL
  obtain ⟨d, hd, hα⟩ := exists_positiveMeridianLoop S.toSphere S (Diffeomorph.refl _ _ _)
    (Manifold.sphereOrientation 3).preserves_diffeomorph_refl i ⟨false, fun _ _ _ => rfl⟩
  refine ⟨d, hd, fun α c hc => ?_⟩
  have hS := S.isOpenTubeFamily_toPeriodOne
  obtain ⟨v, hv, -⟩ := existsUnique_linkingValues hS α
  obtain ⟨ε, hε, hlk⟩ := exists_meridianSign hS i
  rw [show c = hS.discCircle i from ContinuousMap.ext fun z => Subtype.ext ((hc z).trans ?_),
    hv.apply_discCircle hS hlk, zsmul_eq_self hε]
  · exact hα hv
  · show S i (0, (z : ℂ)) = S i (2 * Real.pi * 0, (z : ℂ))
    rw [mul_zero]

omit [ConnectedSpace M] in
/-- Off the closed tube the map of a gluing is smooth and preserves orientation. -/
private theorem contMDiffAt_preservesAt (g : F.toLink.IsSurgeryGluing o.toOther τ ψ θ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ (Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)).toSphere.closedTube) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ x ∧ (Manifold.sphereOrientation 3).PreservesAt o ψ x := by
  have h : x ∉ F.toLink.sphereImage := fun hm => hx <| by
    rw [Knot.Tube.closedTube_eq]
    exact Or.inl (Knot.Tube.sphereImage_subset_openTube g.tubes _ hm)
  exact ⟨(g.exterior_localDiffeomorph x h).contMDiffAt, g.preservesAt_exterior h⟩

/-- A spin structure has a sign as value on a meridian of the tube of a gluing exactly if its class
has this value on the coordinate frames along the disc circle. -/
private theorem isMeridianValue_iff (g : F.toLink.IsSurgeryGluing o.toOther τ ψ θ)
    (s : Manifold.SpinStructureB o p₀) (i : Fin F.numComponents) (a : ℤˣ) :
    Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) s ψ
        (Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)).toSphere i a ↔
      frameClassEquiv finrank_euclideanSpace_fin p₀ s.1
        (closedCurveClass (g.exteriorFrame.comp (g.tubes.discCircle i))) = Additive.ofMul a := by
  set S := Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)
  obtain ⟨d, hd, hα⟩ :=
    exists_meridianLoop S i (congrArg (·.toLink) (framedLinkEquiv.symm_apply_apply F))
  obtain ⟨b, hb⟩ := Kirby.RefinedWitness.exists_isMeridianValue s S.toSphere (g := ψ)
    (fun x hx => ((contMDiffAt_preservesAt g hx).1.of_le (by simp)).contMDiffWithinAt)
    (fun x hx => (contMDiffAt_preservesAt g hx).2) i
  have key {b : ℤˣ} (hb : Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) s ψ
      S.toSphere i b) : frameClassEquiv finrank_euclideanSpace_fin p₀ s.1
        (closedCurveClass (g.exteriorFrame.comp (g.tubes.discCircle i))) = Additive.ofMul b := by
    obtain ⟨⟨q₀, σ₀, hσ₀, γ, γ', hγ, hγ', ⟨u, hu⟩, u', hu'⟩, h⟩ := hb
    have h1 := apply_imageLoop (F := F) (g := ψ) (Θ := Diffeomorph.refl _ _ _) (c := (-1 : ℤˣ))
      (by decide) s g (Manifold.sphereOrientation 3).preserves_diffeomorph_refl hd
      (fun z => .rfl) hσ₀ γ γ' hγ hγ' u u' hu hu'
    have h2 := hα ((frameClassEquiv finrank_euclideanSpace_fin p₀ s.1).comp
      (singularHomologyMap 1 g.exteriorFrame)) (g.tubes.discCircle i) fun z => by
        rw [Knot.Tube.ofPeriodOne_apply, mul_zero]
        rfl
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at h2
    rw [← h2]
    rw [h q₀ σ₀ hσ₀ γ γ' hγ hγ' u u' hu hu', ofMul_mul, add_comm] at h1
    exact (add_left_cancel h1).symm
  exact ⟨key, fun h => Additive.ofMul.injective ((key hb).symm.trans h) ▸ hb⟩

/-- The parity of a sublink in the proofs agrees with the official
`Published2.SpinSurgery.IsCharacteristicSublink`, for every gluing that exhibits a connected
manifold as the result of surgery and every spin structure. -/
theorem hasSublinkParity_iff (g : F.toLink.IsSurgeryGluing o.toOther τ ψ θ)
    (s : Manifold.SpinStructureB o p₀) (C : Finset (Fin F.numComponents)) :
    F.HasSublinkParity C
        (Manifold.SpinStructureB.otherEquiv p₀ finrank_euclideanSpace_fin le_rfl s) ψ ↔
      Published2.SpinSurgery.IsCharacteristicSublink s ψ
        (Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)).toSphere C := by
  rw [Canon.SpatialFramedLink.hasSublinkParity_iff g]
  refine forall_congr' fun i => ?_
  rw [isMeridianValue_iff g, ← signEquiv.injective.eq_iff]
  refine Eq.congr_right ?_
  split_ifs
  · exact signEquiv_neg_one.symm
  · exact (map_zero signEquiv).symm

/-- A spin structure whose difference from that of the 3-sphere is `-1` exactly on the meridians of
a sublink has the parity of the sublink. -/
private theorem hasSublinkParity_of_hasSurgeryValues (s : Manifold.SpinStructureB o p₀)
    (C : Finset (Fin F.numComponents)) (h : HasSurgeryValues F ψ (Additive.ofMul (-1 : ℤˣ))
      (frameClassEquiv finrank_euclideanSpace_fin p₀ s.1)
      (Additive.ofMul ∘ fun i => if i ∈ C then -1 else 1)) :
    F.HasSublinkParity C
      (Manifold.SpinStructureB.otherEquiv p₀ finrank_euclideanSpace_fin le_rfl s) ψ := by
  intro K i hK γ hγ lk hlk
  have hv (j) : signEquiv (lk j • (Additive.ofMul ∘ fun i => if i ∈ C then (-1 : ℤˣ) else 1) j) =
      if j ∈ C then (lk j : ZMod 2) else 0 := by
    rw [map_zsmul, Function.comp_apply]
    split_ifs
    · rw [signEquiv_neg_one, zsmul_one]
    · rw [ofMul_one, map_zero, smul_zero]
  refine (congrArg signEquiv (h K i hK γ hγ lk hlk)).trans ?_
  simp only [map_add, map_zsmul, map_sum, hv, signEquiv_neg_one]
  simp

/-- The framed links with a sublink that present a spin manifold in the proofs agree with the
official `Published2.SpinSurgery.PresentsSpin`, for all framed links and all connected Hausdorff
manifolds. -/
theorem presentsSpin_iff [T2Space M] (s : Manifold.SpinStructureB o p₀)
    (C : Finset (Fin F.numComponents)) :
    F.PresentsSpin C (Manifold.SpinStructureB.otherEquiv p₀ finrank_euclideanSpace_fin le_rfl s) ↔
      Published2.SpinSurgery.PresentsSpin (sphereLink F) C s := by
  constructor
  · rintro ⟨τ, ψ, θ, hτ, g, h⟩
    obtain ⟨φ, hφ⟩ := Kirby.Trace.exists_homeomorph_boundary_tube _
      (g.isDehnSurgeryVia (Equiv.refl _))
    exact ⟨inferInstance, _, ψ,
      ⟨Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ (Equiv.refl _),
        ⟨φ, fun x hx => hφ ⟨x, hx⟩⟩, fun x hx => (contMDiffAt_preservesAt g hx).1.contMDiffWithinAt,
        fun x hx => (contMDiffAt_preservesAt g hx).2⟩, (hasSublinkParity_iff g s C).1 h⟩
  · rintro ⟨-, T, f, hf, hC⟩
    obtain ⟨⟨n, K⟩, rfl⟩ := framedLinkEquiv.symm.surjective F
    have : CompactSpace M := Kirby.IsSurgery.compactSpace (L := sphereLink _) (o := o)
      ⟨inferInstance, T, hf.1, hf.2.1.choose, f, hf.2.1.choose_spec, hf.2.2⟩
    obtain ⟨τ, ψ, θ, hτ, g, h⟩ := exists_gluing_isMeridianValue_iff.{0} hf (L₀ := K.toLink)
      (v := K.toPeriodOneFramed.framing) (hv := K.toPeriodOneFramed.isFraming)
      (Knot.Link.IsotopicB.of_eq (congrArg
        (fun K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n => K.toLink.toSphere)
        K.ofPeriodOneFramed_toPeriodOneFramed)) fun _ => rfl
    exact ⟨τ, ψ, θ, hτ, g, hasSublinkParity_of_hasSurgeryValues s C
      ((h (c := (-1 : ℤˣ)) (by decide) p₀ s _).1 hC)⟩

end Published2.Links.SpinSurgery
