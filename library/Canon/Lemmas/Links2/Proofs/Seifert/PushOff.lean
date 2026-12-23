import Canon.Lemmas.Links2.Proofs.Seifert.Surface
import Canon.Lemmas.StandardForms.Blanchfield.PushOff
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Congruence

/-!
# Push-offs of Seifert surfaces

`Canon.SeifertSurface.pushOff` moves the points of a Seifert surface of `ℝ³` by `ε` along the unit
normal.  The official positive push-off `StandardForms.Blanchfield.IsPositivePushOff` moves the
points of a Seifert surface of the 3-sphere along its positive unit normal in the sphere.  For small
`ε` the two maps differ by a homotopy in the complement of the surface.

## Main results

* `Published2.Links.Seifert.exists_isPositivePushOff_homotopic_iff`: the two push-offs of a surface
  bounded by a knot have the same homotopy class.
* `Published2.Links.Seifert.pushOff_comp_eq`: for links, curves are pushed off as in the official
  definition of Seifert matrices.
-/

open Set Filter Topology Metric Knot StandardForms.Blanchfield
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Seifert

/-- **Push-offs of curves agree**: for a Seifert surface of a link with any number of components and
every official positive unit normal field `ν` of the surface, the push-off of a curve of the surface
by `ε` is the one used in the official definition of Seifert matrices. -/
theorem pushOff_comp_eq {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (S : Canon.SeifertSurface L.toPeriodOne)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : IsSeifertMatrix.IsOrientedSurface L S.carrier ν) (ε : ℝ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ t, c t ∈ S.carrier) :
    (fun t => S.pushOff ε (c t)) = IsSeifertMatrix.pushOff ν ε c := by
  obtain ⟨ν', hν', hS⟩ := exists_isOrientedSurface S
  have hn : n ≠ 0 := (show 0 < n from S.numComponents_pos).ne'
  funext t
  rw [Canon.SeifertSurface.pushOff, ← hS (hc t), normal_eq_of_orientedSurface hn
    S.isConnected.isPreconnected hν.2.1 hν.2.2.1 hν'.2.2.2.1.continuous.continuousOn
    hν.2.2.2.1.continuous.continuousOn hν'.2.2.2.2.1 hν.2.2.2.2.1 hν'.2.2.2.2.2 hν.2.2.2.2.2 (hc t)]
  rfl

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (S : Canon.SeifertSurface k.toPeriodOne)

/-- The inverse stereographic projection from a surface of space onto its image in the sphere. -/
def toSphereHomeomorph : S.carrier ≃ₜ stereoInv '' S.carrier :=
  isEmbedding_stereoInv.homeomorphImage S.carrier

/-- Points go to their images. -/
@[simp] theorem coe_toSphereHomeomorph (x : S.carrier) :
    (toSphereHomeomorph S x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv x :=
  rfl

/-- The image in the 3-sphere of a `Canon.SeifertSurface` of a knot is an official Seifert surface
of the knot in the sphere. -/
theorem isSeifertSurface_toSphere : IsSeifertSurface k.toSphere (stereoInv '' S.carrier) :=
  (isOrientedSpan_seifertSurface S).isSeifertSurface.toSphere

/-- For small `ε > 0` the push-off by `ε` along the normal of the surface is, in the complement of
the surface, homotopic to every official positive push-off. -/
theorem eventually_pushOff_homotopic
    {f : C(stereoInv '' S.carrier, ↥(stereoInv '' S.carrier)ᶜ)}
    (hf : IsPositivePushOff k.toSphere (stereoInv '' S.carrier) f) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p : C(S.carrier, ↥(stereoInv '' S.carrier)ᶜ),
      (∀ x, (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv (S.pushOff ε x)) ∧
        p.Homotopic (f.comp (toSphereHomeomorph S)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hR : ∀ x, Manifold.sphereDiffeomorph (n := 3)
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))) x = x :=
    fun x => Subtype.ext (Manifold.coe_sphereDiffeomorph (n := 3) _ x)
  obtain ⟨ν, hν, hνS⟩ := exists_isOrientedSurface S
  filter_upwards [StandardForms.Blanchfield.eventually_pushOff_homotopic
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))) LinearMap.det_id (fun x hx h => by
      obtain ⟨y, -, rfl⟩ := hx
      exact stereoInv_ne_spherePole y (Subtype.ext h))
    (fun s => (hR _).trans (Link.toSphere_apply k 0 s).symm)
    (fun x => by rw [hR, stereoInv_injective.mem_set_image]) hν hf (toSphereHomeomorph S)
    (fun x => (hR _).symm)] with ε ⟨p, hp, hpf⟩
  exact ⟨p, fun x => by rw [hp, hR, hνS x.2]; rfl, hpf⟩

/-- **Push-offs agree**: a map from the image in the 3-sphere of a Seifert surface of a knot to its
complement is homotopic to an official positive push-off exactly when, for all small `ε > 0`, it is
homotopic to the push-off `Canon.SeifertSurface.pushOff` of the surface by `ε`. -/
theorem exists_isPositivePushOff_homotopic_iff
    (g : C(stereoInv '' S.carrier, ↥(stereoInv '' S.carrier)ᶜ)) :
    (∃ f, IsPositivePushOff k.toSphere (stereoInv '' S.carrier) f ∧ f.Homotopic g) ↔
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p : C(S.carrier, ↥(stereoInv '' S.carrier)ᶜ),
        (∀ x, (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv (S.pushOff ε x)) ∧
          p.Homotopic (g.comp (toSphereHomeomorph S)) := by
  constructor
  · rintro ⟨f, hf, hfg⟩
    filter_upwards [eventually_pushOff_homotopic S hf] with ε ⟨p, hp, hpf⟩
    exact ⟨p, hp, hpf.trans (hfg.comp (.refl _))⟩
  · intro h
    obtain ⟨f, hf⟩ := exists_isPositivePushOff (isSeifertSurface_toSphere S)
    obtain ⟨ε, ⟨p, hp, hpg⟩, p', hp', hpf⟩ := (h.and (eventually_pushOff_homotopic S hf)).exists
    obtain rfl : p = p' := ContinuousMap.ext fun x => Subtype.ext ((hp x).trans (hp' x).symm)
    have e : ∀ q : C(stereoInv '' S.carrier, ↥(stereoInv '' S.carrier)ᶜ),
        (q.comp (toSphereHomeomorph S : C(S.carrier, stereoInv '' S.carrier))).comp
          ((toSphereHomeomorph S).symm : C(stereoInv '' S.carrier, S.carrier)) = q :=
      fun q => by ext1; simp
    refine ⟨f, hf, ?_⟩
    rw [← e f, ← e g]
    exact (hpf.symm.trans hpg).comp (.refl _)

/-- **Push-offs of the whole surface agree**: a map from the image in the 3-sphere of a Seifert
surface of a knot to its complement is homotopic to an official positive push-off exactly when, for
all small `ε > 0`, the map `Canon.SeifertSurface.pushOffMap` misses the surface and is homotopic to
it in the complement. -/
theorem exists_isPositivePushOff_homotopic_iff_pushOffMap
    (g : C(stereoInv '' S.carrier, ↥(stereoInv '' S.carrier)ᶜ)) :
    (∃ f, IsPositivePushOff k.toSphere (stereoInv '' S.carrier) f ∧ f.Homotopic g) ↔
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : ∀ x, stereoInv (S.pushOffMap ε x) ∈ (stereoInv '' S.carrier)ᶜ,
        ContinuousMap.Homotopic
          ⟨fun x => (⟨stereoInv (S.pushOffMap ε x), h x⟩ : ↥(stereoInv '' S.carrier)ᶜ),
            (continuous_stereoInv.comp (S.pushOffMap ε).continuous).subtype_mk _⟩
          (g.comp (toSphereHomeomorph S)) := by
  refine (exists_isPositivePushOff_homotopic_iff S g).trans (eventually_congr (.of_forall fun ε =>
    ⟨fun ⟨p, hp, hpg⟩ => ⟨fun x => (hp x).symm ▸ (p x).2, ?_⟩,
      fun ⟨h, hg⟩ => ⟨_, fun _ => rfl, hg⟩⟩))
  convert hpg using 1
  exact ContinuousMap.ext fun x => Subtype.ext (hp x).symm

end Published2.Links.Seifert
