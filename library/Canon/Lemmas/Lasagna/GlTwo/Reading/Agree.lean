/-
Readings of a diagram that agree near the surface.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainPole
import Canon.Lemmas.Lasagna.GlTwo.Coned.Congr
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr
import Canon.Lemmas.Lasagna.GlTwo.Reading.Value

/-!
# Readings that agree near the surface

Two readings of one diagram with the same cone points at a parameter of each, the same points sent
to the surface there and maps equal near them have capped systems that agree.  If moreover their
diffeomorphisms of the inner and outer spheres agree round the links, they have one value.

## Main results

* `AgreeRound.mirrorConj`, `AgreeRound.refl_preimage_carrier`: agreement round mirrored sets and
  links.
* `Reading.agreeAt_toConed`: the capped systems agree.
* `Reading.sphereValue_congr`: one value.
* `Reading.sphereValue_comap`: the value of a pulled back reading.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Conjugates by the reflection agree round the mirrored set. -/
theorem AgreeRound.mirrorConj {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {S : Set S3}
    (h : AgreeRound g g' S) :
    AgreeRound (GlTwo.mirrorConj g) (GlTwo.mirrorConj g') (mirrorSphere ⁻¹' S) := by
  obtain ⟨φ, hφ, hS, he⟩ := h
  have h0 : ∀ x : S3, (mirrorSphere x : E4) 0 = (x : E4) 0 := fun x => by
    rw [coe_mirrorSphere, mirrorIsometry_apply]
    simp
  refine ⟨GlTwo.mirrorConj φ, preserves_mirrorConj hφ, fun z hz => ?_, fun z hz => ?_⟩
  · rw [mirrorConj_apply, h0]
    exact hS _ hz
  · rw [mirrorConj_apply, h0] at hz
    rw [mirrorConj_apply, mirrorConj_apply, he _ hz]

/-- A diffeomorphism agrees with itself round the points that it sends to a link. -/
theorem AgreeRound.refl_preimage_carrier (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K : SphereLink) :
    AgreeRound g g (g ⁻¹' K.carrier) := by
  obtain ⟨n, M, hM⟩ := exists_link_carrier K
  obtain ⟨y, hy, -⟩ := exists_notMem_carrier_of_finite K finite_empty
  exact AgreeRound.refl_of_isClosed g
    ((hM ▸ M.isCompact_carrier).isClosed.preimage g.continuous) (q := g.symm y)
    (by simpa using hy)

namespace Reading

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
  {D : Lasagna.Diagram L T} {Ψ : Reading P D} {Ψ' : Reading P' D} {p : P} {p' : P'}

/-- **Readings with the same cone points and the same maps near the points sent to the surface
have capped systems that agree.** -/
theorem agreeAt_toConed [DecidableEq ι] (hc : ∀ i, Ψ.centre i p = Ψ'.centre i p')
    (hS : ∀ z, (p, z) ∈ Ψ.dom ∧ Ψ.toFun (p, z) ∈ D.surface.carrier ↔
      (p', z) ∈ Ψ'.dom ∧ Ψ'.toFun (p', z) ∈ D.surface.carrier)
    (he : ∀ z, (p, z) ∈ Ψ.dom → Ψ.toFun (p, z) ∈ D.surface.carrier →
      ∀ᶠ w in 𝓝 z, Ψ'.toFun (p', w) = Ψ.toFun (p, w)) :
    Ψ.toConed.toCapped.AgreeAt Ψ'.toConed.toCapped p p' := by
  refine ConedSurface.agreeAt_toCapped hc hS ?_
  rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ z hz hU hU' v w ha hb
  change (p, z) ∈ Ψ.dom ∧ Ψ.toFun (p, z) ∈ D.surface.carrier at hz
  obtain ⟨-, hU₂⟩ := hU
  obtain ⟨hd', hU'₂⟩ := hU'
  change Ψ.toFun (p, z) ∈ U at hU₂
  change (p', z) ∈ Ψ'.dom at hd'
  change Ψ'.toFun (p', z) ∈ U' at hU'₂
  have hev := he z hz.1 hz.2
  have e := hev.self_of_nhds
  have h₁ : ∀ u, fderiv ℝ Ψ'.toFun (p', z) (0, u) = fderiv ℝ Ψ.toFun (p, z) (0, u) := fun u => by
    have k₁ : HasFDerivAt (fun w => Ψ.toFun (p, w))
        ((fderiv ℝ Ψ.toFun (p, z)).comp (ContinuousLinearMap.inr ℝ P (R3 × ℝ))) z :=
      ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hz.1)).differentiableAt
        (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
    have k₂ : HasFDerivAt (fun w => Ψ'.toFun (p', w))
        ((fderiv ℝ Ψ'.toFun (p', z)).comp (ContinuousLinearMap.inr ℝ P' (R3 × ℝ))) z :=
      ((Ψ'.contDiffOn'.contDiffAt (Ψ'.isOpen_dom'.mem_nhds hd')).differentiableAt
        (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right p' z)
    simpa using (DFunLike.congr_fun ((k₁.congr_of_eventuallyEq hev).unique k₂) u).symm
  rw [Ψ.fderiv_pulled hg (q := timePoint p z) hz.1 hU₂] at ha hb
  rw [Ψ'.fderiv_pulled hg' (q := timePoint p' z) hd' hU'₂,
    Ψ'.fderiv_pulled hg' (q := timePoint p' z) hd' hU'₂]
  simp only [timePoint, spacePoint_apply, Prod.mk.eta] at ha hb ⊢
  rw [h₁, h₁, e]
  have h := hg.pairDet_pos hg' hz.2 hU₂ (e ▸ hU'₂)
    (a := fderiv ℝ Ψ.toFun (p, z) (0, w)) (b := fderiv ℝ Ψ.toFun (p, z) (0, v))
    (by rw [← Prod.swap_swap (fderiv ℝ g _ _), hb]; rfl)
    (by rw [← Prod.swap_swap (fderiv ℝ g _ _), ha]; rfl)
  simp only [pairDet, Prod.fst_swap, Prod.snd_swap] at h ⊢
  linarith

variable [LinearOrder ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] {k : Type} [Field k]
  {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ}

/-- **Readings that agree near the surface, with diffeomorphisms of the spheres that agree round
the links, have one value.** -/
theorem sphereValue_congr (hc : ∀ i, Ψ.centre i p = Ψ'.centre i p')
    (hS : ∀ z, (p, z) ∈ Ψ.dom ∧ Ψ.toFun (p, z) ∈ D.surface.carrier ↔
      (p', z) ∈ Ψ'.dom ∧ Ψ'.toFun (p', z) ∈ D.surface.carrier)
    (he : ∀ z, (p, z) ∈ Ψ.dom → Ψ.toFun (p, z) ∈ D.surface.carrier →
      ∀ᶠ w in 𝓝 z, Ψ'.toFun (p', w) = Ψ.toFun (p, w))
    (hin : ∀ i, AgreeRound (Ψ.input i p) (Ψ'.input i p') (Ψ'.input i p' ⁻¹' (L i).carrier))
    (hout : AgreeRound (Ψ.output p) (Ψ'.output p') (Ψ'.output p' ⁻¹' T.carrier))
    (e : ∑ i, d i = m) : Ψ'.sphereValue B Bp p' e = Ψ.sphereValue B Bp p e := by
  have h := agreeAt_toConed hc hS he
  obtain ⟨a, ha⟩ := h.exists_heights
  refine Ψ.ends.sphereValue_congr Ψ'.ends B Bp h (fun i => (ha i).1) (fun i => (ha i).2)
    (fun i => ?_) ?_ orderRank_injective e
  · show AgreeRound (Ψ.inputView i (p, a i)) (Ψ'.inputView i (p', a i)) _
    rw [Ψ.inputView_eq (ha i).1.1, Ψ'.inputView_eq (ha i).2.1]
    have hsim := (hin i).mirrorConj.comp_right
      (preserves_similarity (Ψ'.centre i p').1
        (inv_pos.2 (sub_pos.2 (show (Ψ'.centre i p').2 < a i from (ha i).2.1))))
    simp only [sectionView, hc i, Diffeomorph.coe_trans]
    refine hsim.mono fun z hz => ?_
    obtain ⟨x, ⟨hx, hd⟩, rfl⟩ := hz
    have h' := ((Ψ'.mem_germ' p' i (x, a i) hd).1 hx).2
    simpa [skyPoint_eq, slopeFrom] using h'
  · refine hout.mirrorConj.mono fun z hz => ?_
    obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hz
    show Ψ'.output p' (mirrorSphere (Knot.stereoInv x)) ∈ T.carrier
    rw [← skyPoint_eq]
    exact (Ψ'.mem_top' p' (x, 1) zero_le_one).1 hx

/-- **The value of a reading pulled back along a map of parameters is the value at the image.** -/
theorem sphereValue_comap (Ψ : Reading P D) {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) (p' : P')
    (e : ∑ i, d i = m) :
    (Ψ.comap hφ).sphereValue B Bp p' e = Ψ.sphereValue B Bp (φ p') e :=
  sphereValue_congr (Ψ := Ψ) (Ψ' := Ψ.comap hφ) B Bp (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ _ => Eventually.of_forall
    fun _ => rfl) (fun i => .refl_preimage_carrier (Ψ.input i (φ p')) (L i))
    (.refl_preimage_carrier (Ψ.output (φ p')) T) e

end Reading

end Lasagna.GlTwo

end
