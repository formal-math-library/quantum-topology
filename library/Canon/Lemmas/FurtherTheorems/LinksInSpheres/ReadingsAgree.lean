/-
Readings of one surface in different coordinates have the same map, over any ring.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Assembly
import Canon.Lemmas.KhovanovStudies.RingMachine.Algebra.Grading
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.IsNatural
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShiftTheory

/-!
# Readings agree, for every number of colours and every ring

The link homology of space with exponents is a homology of links of the sphere that is natural in
cobordisms.  So readings whose omitted points differ by a rotation agree, and then every reading of
a map of the shell agrees with that of the identity.

## Main results

* `FurtherTheorems.LinksInSpheres.rotationsAgree`: images under a rotation agree.
* `FurtherTheorems.LinksInSpheres.agree_id`: every reading agrees with that of the identity.
-/

open FoamCat Knot Set Metric Manifold Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {N : ℕ} {k : Type} [CommRing k] {hM : HasLinkMaps N k}
  {hS : ∀ n, Lasagna.SphereBlind (linkFunctor hM n)}
  {hT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)}

/-- The comparison of two rotated charts is the isomorphism of the rotation between their
points. -/
theorem comparison_eq_act (B : KhovanovStudies.RingMachine.SphereTheory (shiftTheory hM hS hT))
    (hind : IsPathIndependent N k) (hP : HasChartPaths) {X : BallLink} {j : S₃ → X.space}
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hjb : (sphereOrientation 3).IsBoundary j X.orientation)
    {v w : S₃} {a b : LinkChart X} (hav : a.point = j v) (hbw : b.point = j w)
    (ha : ∀ x, a.toFun x = j ((Lasagna.Pole.sphereTurn v).symm (stereoInv x)))
    (hb : ∀ x, b.toFun x = j ((Lasagna.Pole.sphereTurn w).symm (stereoInv x)))
    {g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃}
    (hg : g = (Lasagna.Pole.sphereTurn v).symm.trans (Lasagna.Pole.sphereTurn w))
    (hgo : (sphereOrientation 3).Preserves (sphereOrientation 3) g) :
    ∃ hI : RoundLink.IsImage g (SpaceLink.round ⟨_, a.link⟩) (SpaceLink.round ⟨_, b.link⟩),
      ∀ u, IsComparison a b u → ∀ h j x,
        B.act g hgo ⟨_, a.link⟩ ⟨_, b.link⟩ hI h (Finsupp.single j x) =
          Finsupp.single j (u x) := by
  obtain ⟨hI, G, S, hG, hG0, hG1, hS', ⟨φ, hφ⟩, hu⟩ := exists_rotations hP hjs hjb hav hbw ha hb hg
  subst hG1
  refine ⟨hI, fun u hc h j x => ?_⟩
  have key := B.transport_track' G hG hG0 hgo ⟨_, a.link⟩ ⟨_, b.link⟩ hI S hS' h
    ((B.chart ⟨_, a.link⟩ h).symm (Finsupp.single j x))
  refine key.trans ((congrArg (shiftMap hM S) (LinearEquiv.apply_symm_apply
    (B.chart ⟨_, a.link⟩ h) (Finsupp.single j x))).trans ((shiftMap_single hM S j x).trans ?_))
  rw [eulerCharacteristic_track hφ, add_zero, KhovanovStudies.RingMachine.linkMap_eq hM (hu hind u hc)]

variable (hM hS hT) (hP : HasChartPaths) (hind : IsPathIndependent N k)
include hM hS hT hP hind

/-- **Cobordisms that are images of one another under the rotation between the points left out
agree.** -/
theorem rotationsAgree : RotationsAgree N k := by
  intro X Y j hjs hjb j' hjs' hjb' v w a b a' b' hav hbw hav' hbw' ha hb ha' hb' T T' g hg himg
  have hg' : g = (Lasagna.Pole.sphereTurn v).symm.trans (Lasagna.Pole.sphereTurn w) :=
    Diffeomorph.ext fun p => Subtype.ext ((hg p).trans rfl)
  have hgo : (sphereOrientation 3).Preserves (sphereOrientation 3) g := hg' ▸
    (Lasagna.Pole.preserves_sphereTurn v).diffeomorph_symm.diffeomorph_trans
      (Lasagna.Pole.preserves_sphereTurn w)
  let B := KhovanovStudies.RingMachine.Grading.sphereTheory (shiftTheory hM hS hT)
  obtain ⟨hI, hX⟩ := comparison_eq_act B hind hP hjs hjb hav hbw (fun x => ha x _ rfl)
    (fun x => hb x _ rfl) hg' hgo
  obtain ⟨hI', hY⟩ := comparison_eq_act B hind hP hjs' hjb' hav' hbw' (fun x => ha' x _ rfl)
    (fun x => hb' x _ rfl) hg' hgo
  intro u u' f f' hu hu' hf hf'
  refine LinearMap.ext fun x => ?_
  have key := B.isNatural g hgo ⟨_, a.link⟩ ⟨_, a'.link⟩ ⟨_, b.link⟩ ⟨_, b'.link⟩ hI hI' T T'
    himg 0 ((B.chart ⟨_, a.link⟩ 0).symm (Finsupp.single 0 x))
  have e := (B.chart ⟨_, a.link⟩ 0).apply_symm_apply (Finsupp.single (0 : ℤ) x)
  have hl := (congrArg (shiftMap hM T') (hX u hu 0 0 x)).trans (shiftMap_single hM T' 0 (u x))
  have hr := (congrArg (fun z => B.act g hgo ⟨_, a'.link⟩ ⟨_, b'.link⟩ hI' 0 (shiftMap hM T z))
    e).trans ((congrArg (B.act g hgo ⟨_, a'.link⟩ ⟨_, b'.link⟩ hI' 0)
      (shiftMap_single hM T 0 x)).trans (hY u' hu' 0 _ _))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← KhovanovStudies.RingMachine.linkMap_eq hM hf,
    ← KhovanovStudies.RingMachine.linkMap_eq hM hf']
  rcases (Finsupp.single_eq_single_iff _ _ _ _).1 (hr.symm.trans (key.symm.trans hl)) with h | h
  · exact h.2
  · exact h.1.trans h.2.symm

/-- **Every reading of a map of the shell agrees with that of the identity.** -/
theorem agree_id {X Y : BallLink} {R : ShellFrame X Y} {D : E₄ → E₄} {q : S₃} {τ : R3 → S₃}
    {a a' : LinkChart X} {b b' : LinkChart Y} {T : Knot.LinkCobordism a.link b.link}
    {T' : Knot.LinkCobordism a'.link b'.link} (hb : R.upper = b)
    (hT₀ : R.IsShellReading id R.omitted R.chart T) (hT' : R.IsShellReading D q τ T') :
    Agree N k T T' := by
  obtain ⟨r, p, U, hr, hlink, hU, hpU, hUoff, hUin, hqU, hfar⟩ := R.exists_far_open
  obtain ⟨φ, E, hφ, hDE, hE, hin, hfix⟩ := exists_shellJoined_collars hT'.1 (-p)
  obtain ⟨E', hE', hEE', hfix'⟩ := exists_shellJoined_supported hE hin
    (norm_eq_of_mem_sphere (-p)) hfix hU (show -((-p : S₃) : E₄) ∈ U by simpa using hpU)
  have hq₀ : R.SegmentOff E' R.omitted := fun t ht => by
    rw [hfix' _ ⟨shellAt_mem_roundShell _ ht, fun h => hqU t ht (subset_closure h)⟩]
    exact ShellFrame.segmentOff_id_omitted t ht
  obtain ⟨a₂, b₂, T₂, hT₂⟩ := ShellFrame.exists_isShellReading (R := R) hE' R.isSphereChart' hq₀
  exact Agree.trans hM hP hind
    (ShellFrame.agree_of_fixed_outside hM hP hind hfix' hUoff hUin hqU hT₀ hT₂ hr (hb ▸ hlink) hfar)
    (Agree.symm hM hP hind (ShellFrame.agree_of_joined (rotationsAgree hM hS hT hP hind) hM hP hind
      (hDE.trans hEE') (hT'.comp_coneMap φ hφ (isShellMap_coneMap φ hφ)) hT₂))

end FurtherTheorems.LinksInSpheres

end
