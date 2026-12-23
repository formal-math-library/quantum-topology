/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, Agree).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Congr
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereCongr
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Agree

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.Agree`,
whose other lemmas are used as they are.

## Main definitions and results

* `Reading.sphereValue_comap`
* `Reading.sphereValue_congr`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace Reading

open Lasagna.GlTwo.Reading

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
  {D : Lasagna.Diagram L T} {Ψ : Reading P D} {Ψ' : Reading P' D} {p : P} {p' : P'}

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
    (e : ∑ i, d i = m) : Reading.sphereValue Ψ' B Bp p' e = Reading.sphereValue Ψ B Bp p e := by
  have h := agreeAt_toConed hc hS he
  obtain ⟨a, ha⟩ := h.exists_heights
  refine CappedSystem.SphereEnds.sphereValue_congr Ψ.ends Ψ'.ends B Bp h (fun i => (ha i).1) (fun i
      => (ha i).2)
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
    Reading.sphereValue (Ψ.comap hφ) B Bp p' e = Reading.sphereValue Ψ B Bp (φ p') e :=
  sphereValue_congr (Ψ := Ψ) (Ψ' := Ψ.comap hφ) B Bp (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ _
      => Eventually.of_forall
    fun _ => rfl) (fun i => .refl_preimage_carrier (Ψ.input i (φ p')) (L i))
    (.refl_preimage_carrier (Ψ.output (φ p')) T) e

end Reading

end FloerLinks.LasagnaMachine

end
