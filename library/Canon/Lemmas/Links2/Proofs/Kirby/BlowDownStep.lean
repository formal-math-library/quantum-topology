/-
Blow-downs of surgery presentations as unit circle steps between isotopies.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SignatureFunctional
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Links2.Proofs.Kirby.IsotopyStep
import Canon.Lemmas.Links2.Proofs.Kirby.TwistIsotopy
import Canon.Lemmas.Links2.Proofs.Kirby.UnitCircleStep

/-!
# Blow-downs are unit circle steps between isotopies

The official `Published2.KirbyMoves.IsPresentedBlowDown` removes any unknot with framing `±1` from a
surgery presentation of an oriented 3-manifold, by the twists of the 3-sphere about the unknot.  The
unit circle steps of the proofs, `Canon.SpatialFramedLink.IsUnitCircleStep`, remove a horizontal
unit circle from a framed link of `ℝ³` and twist the other strands in the cylinder over it.  They
are official blow-downs (`Canon.Lemmas.Links2.Proofs.Kirby.UnitCircleStep`).  Conversely every
official blow-down is a unit circle step between two isotopies of surgery presentations.

Route: the unknot is the great circle after a diffeomorphism of the sphere.  An isotopy that fixes
this circle moves the other components off the wall of the cylinder, and the full twists about the
circle carry it to an isotopy of the twisted components.  The twist in the cylinder is then the full
twist of the sphere followed by a diffeomorphism, so that the two links of `ℝ³` come from the given
ones by diffeomorphisms of the sphere.  These are isotopic to the identity by Cerf's theorem.

## Main results

* `Published2.Links.Kirby.exists_isUnitCircleStep_of_isBlowDownMap`: for the links and the twist.
* `Published2.Links.Kirby.exists_isUnitCircleStep_of_isPresentedBlowDown`: for presentations.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Real Topology
open Canon.CircleSurgery (phasedTwist phaseCorrection twistFraming)
open Knot.SphereTube (greatCircle)

namespace Published2.Links.Kirby

/-- Without a phase, the twist of the proofs is the full twist of the sphere. -/
theorem phasedTwist_zero (b : Bool) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircle.complement) :
    phasedTwist b (α := fun _ => 0) contDiff_const x =
      _root_.Kirby.fullTwistSphere (-twistFraming b) x := by
  have hw : Canon.SphereThree.wCoord x ≠ 0 :=
    (Manifold3.UnknotSurgery.mem_complement_greatCircle x).1 hx
  have he : Canon.SphereThree.wCoord x / (‖Canon.SphereThree.wCoord x‖ : ℂ) =
      Complex.exp (Complex.arg (Canon.SphereThree.wCoord x) * Complex.I) :=
    (div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))).2
      ((Complex.norm_mul_exp_arg_mul_I _).symm.trans (mul_comm _ _))
  apply Subtype.ext
  rw [← Canon.SphereThree.ofPair_coords (phasedTwist b _ x),
    Canon.CircleSurgery.coords_phasedTwist b _ hw, he, _root_.Kirby.coe_fullTwistSphere]
  ext i
  cases b <;> fin_cases i <;>
    simp [Canon.SphereThree.ofPair, _root_.Kirby.fullTwist, Canon.CircleSurgery.conjIf,
      twistFraming, Canon.SphereThree.zCoord, Canon.SphereThree.wCoord, Complex.exp_re,
      Complex.exp_im]
  all_goals ring

/-- **Phased twists.** A phased twist of the proofs is the full twist of the sphere followed by a
diffeomorphism of the sphere that preserves its orientation. -/
theorem exists_diffeomorph_phasedTwist (b : Bool) {α : ℂ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hN : ∀ᶠ w in 𝓝 Complex.I, w / (‖w‖ : ℂ) * Complex.exp (α w * Complex.I) = 1) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) D ∧
      ∀ x ∈ greatCircle.complement,
        D (_root_.Kirby.fullTwistSphere (-twistFraming b) x) = phasedTwist b hα x := by
  let D := (phaseCorrection b (α := fun _ => 0) contDiff_const).symm.trans (phaseCorrection b hα)
  have hD (x) (hx : x ∈ greatCircle.complement) :
      D (_root_.Kirby.fullTwistSphere (-twistFraming b) x) = phasedTwist b hα x := by
    rw [← phasedTwist_zero b hx]
    exact congrArg (phaseCorrection b hα)
      ((phaseCorrection b (α := fun _ => 0) contDiff_const).symm_apply_apply _)
  have hp : Knot.spherePole ∈ greatCircle.complement := by
    refine (Manifold3.UnknotSurgery.mem_complement_greatCircle _).2 fun h => ?_
    simpa [Knot.SphereTube.wCoord, Knot.spherePole] using congrArg Complex.im h
  have h1 : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
      (phasedTwist b hα) Knot.spherePole := by
    have h := Canon.CircleSurgery.preservesOrientationAt_phasedTwist b hα hN
      ((Manifold3.UnknotSurgery.mem_complement_greatCircle _).1 hp)
    rw [← Manifold.toOther_sphereOrientation] at h
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 h
  have h2 := Manifold.Orientation.PreservesAt.of_comp_right (ψ := D)
    (_root_.Kirby.preservesAt_fullTwistSphere (-twistFraming b) (Manifold.sphereOrientation 3) hp)
    (h1.congr_of_eventuallyEq (eventually_of_mem (greatCircle.complement.isOpen.mem_nhds hp)
      fun x hx => (hD x hx).symm)) (D.contMDiff.mdifferentiable (by simp) _)
    ((_root_.Kirby.contMDiffAt_fullTwistSphere _ hp).mdifferentiableAt (by simp))
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) _ _)
  exact ⟨D, fun x => h2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun y _ => D.isLocalDiffeomorph y) (mem_univ _) (mem_univ x), hD⟩

/-- **A unit circle step.** Let a unit circle with framing `±1` be removed from the framed link `A`
of `ℝ³` and the other components be twisted in the cylinder over it. A map of the 3-sphere, and this
map after a phased twist that agrees near the other components with the twist in the cylinder,
differ by a unit circle step. -/
theorem isUnitCircleStep_of_phasedTwist {M : Type*} {A B : Canon.SpatialFramedLink}
    {e : Option (Fin B.numComponents) ≃ Fin A.numComponents} {b : Bool}
    (hvia : A.IsCircleTwistVia B e (twistFraming b))
    (hcirc : A.curve (e none) = Canon.HopfPair.horizontalCircle) {α : ℂ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hN : ∀ᶠ w in 𝓝 Complex.I, w / (‖w‖ : ℂ) * Complex.exp (α w * Complex.I) = 1) {U : Set ℂ}
    (hU : IsOpen U) (hI : Complex.I ∈ U)
    (hαU : ∀ w ∈ U, α w = π / 2 - Canon.CircleSurgery.wallLead w)
    (hAU : ∀ k t, (Canon.toSphereThree (A.curve (e (some k)) t)).wCoord ∈ U)
    (hUeq : ∀ p, (Canon.toSphereThree p).wCoord ∈ U → phasedTwist b hα (Canon.toSphereThree p) =
      Canon.toSphereThree (Canon.fullTwist (-twistFraming b) p))
    {ψA ψB : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hψ : ∀ x ∉ A.toLink.sphereImage, ψA x = ψB (phasedTwist b hα x)) :
    A.IsUnitCircleStep ψA B ψB := by
  -- off the link `A` the phased twist is injective and leads off the link `B`
  have hout (q : Canon.SphereThree) (hq : q ∉ A.toLink.sphereImage) :
      q.wCoord ≠ 0 ∧ phasedTwist b hα q ∉ B.toLink.sphereImage := by
    have hw : q.wCoord ≠ 0 := fun h => hq <| by
      obtain ⟨s, hs⟩ := _root_.Kirby.exists_eq_cos_sin_of_norm_eq_one
        (mem_sphere_zero_iff_norm.1 q.2) (congrArg Complex.re h) (congrArg Complex.im h)
      refine ⟨_, mem_iUnion.2 ⟨e none, (2 * π)⁻¹ * s, congrFun hcirc _⟩, Subtype.ext ?_⟩
      rw [Knot.toSphereThree_eq_stereoInv, hs]
      exact _root_.Kirby.stereoInv_horizontalCircle s
    refine ⟨hw, ?_⟩
    rintro ⟨x, hx, hxq⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    have hkw : (Canon.toSphereThree (A.curve (e (some k)) t)).wCoord ≠ 0 := fun h =>
      (hvia.2.2 k t).1 (Canon.CircleSurgery.wCoord_toSphereThree_mem_wallTrace_iff.1
        (by rw [h]; exact ⟨by simp, by simp⟩))
    rw [(hvia.2.2 k t).2.1, ← hUeq _ (hAU k t)] at hxq
    exact hq ⟨_, mem_iUnion.2 ⟨e (some k), t, rfl⟩,
      Canon.CircleSurgery.injOn_phasedTwist b hα hkw hw hxq⟩
  refine ⟨e, twistFraming b, by cases b <;> simp [twistFraming], hcirc, hvia.2.1, hvia.2.2, ?_,
    fun q hq => ⟨_, (hout q hq).2, (hψ q hq).symm⟩, fun C hC hCW => ?_⟩
  · rw [hψ _ A.toLink.northPole_notMem_sphereImage,
      Canon.CircleSurgery.phasedTwist_northPole b hα hN]
  -- a phase for which the twist is the full twist over `C`
  let w : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => (Canon.toSphereThree p).wCoord
  have hw : Continuous w := Canon.SphereThree.continuous_wCoord.comp Canon.continuous_toSphereThree
  set K := C ∪ ⋃ k, range (A.curve (e (some k)))
  have hK : IsCompact K :=
    hC.union (isCompact_iUnion fun k => A.toLink.isCompact_range_curve (e (some k)))
  have hKW : Disjoint (w '' K) Canon.CircleSurgery.wallTrace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hW
    replace hW := Canon.CircleSurgery.wCoord_toSphereThree_mem_wallTrace_iff.1 hW
    rcases hp with hp | hp
    · exact disjoint_left.1 hCW hp hW
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
      exact (hvia.2.2 k t).1 hW
  obtain ⟨α', hα', U', -, hU', hKU', hUW', ⟨hI', hαU'⟩, hUeq'⟩ :=
    Canon.CircleSurgery.exists_phasedTwist_eq_fullTwist b (hK.image hw).isClosed hKW
  obtain ⟨φ, hφc, hφV, hφ⟩ := Canon.CircleSurgery.exists_ambientIsotopy_phasedTwist b hα hα'
    (hU.inter hU') ⟨hI, hI'⟩ fun z hz => (hαU' z hz.2).trans (hαU z hz.1).symm
  refine ⟨φ, hφc, eventually_nhdsSet_iff_exists.2 ⟨w ⁻¹' (U ∩ U'), (hU.inter hU').preimage hw,
    fun x hx => ?_, hφV⟩, fun p hp hpA => ?_⟩
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    show (Canon.toSphereThree (B.curve k t)).wCoord ∈ U ∩ U'
    rw [(hvia.2.2 k t).2.1, Canon.CircleSurgery.wCoord_toSphereThree_fullTwist]
    exact ⟨hAU k t, hKU' (mem_image_of_mem w (.inr (mem_iUnion.2 ⟨k, t, rfl⟩)))⟩
  · have hpA' : Canon.toSphereThree p ∉ A.toLink.sphereImage := fun h =>
      hpA (Canon.toSphereThree_injective.mem_set_image.1 h)
    obtain ⟨hp0, hpB⟩ := hout _ hpA'
    have h1 := hφ p _ hp0 (hUeq' p (hKU' (mem_image_of_mem w (.inl hp))))
    rw [hψ _ hpA', h1]
    exact ⟨fun h => hpB (h1 ▸ mem_image_of_mem _ h), rfl⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {m n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {α : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A diffeomorphism of the sphere that carries a framed link to another one carries its surgery
presentations, too. -/
theorem exists_isSurgeryAlong_comp (h : ∃ T, Export.IsSurgeryAlong L T o g)
    (hα : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) α)
    (e : Fin n ≃ Fin m) (he : ∀ i, (∀ t, L'.toLink i t = α (L.toLink (e i) t)) ∧
      L'.framing i = L.framing (e i)) : ∃ T, Export.IsSurgeryAlong L' T o (g ∘ α.symm) := by
  obtain ⟨T, hf, hg⟩ := h
  have hr := Export.SphereGluing.isSurgeryMap_relabel hg e fun _ => false
  let T' : Knot.Tube L'.toLink :=
    ((T.relabel e.toEmbedding fun _ => false).mapDiffeo α).copy L'.toLink fun i => (he i).1
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Knot.Tube.PreservesOrientation.mapDiffeo hr.2.1 hα
  refine ⟨T', fun i => ?_, Export.SphereGluing.isSurgeryMap_comp_of_eqOn hr hT' α.symm
    hα.diffeomorph_symm fun i t w _ => α.symm_apply_apply _⟩
  rw [Export.SphereGluing.sphereLinkingNumber_corePair_of_eq (T := T.relabel e.toEmbedding _)
    (T' := T') α hα (i := i) (j := i) fun p => rfl, Knot.Tube.sphereLinkingNumber_corePair_relabel,
    (he i).2]
  exact hf (e i)

/-- A diffeomorphism of the sphere that carries a framed link to another one and matches the
surgery presentations is an isotopy of surgery presentations, by Cerf's theorem. -/
theorem isPresentedIsotopy_of_diffeomorph (h : ∃ T, Export.IsSurgeryAlong L T o g)
    (h' : ∃ T, Export.IsSurgeryAlong L' T o g')
    (hα : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) α)
    (e : Fin n ≃ Fin m) (he : ∀ i, (∀ t, L'.toLink i t = α (L.toLink (e i) t)) ∧
      L'.framing i = L.framing (e i))
    (hg : KirbyMoves.AgreeOutside (𝓡 3) L.toLink g (g' ∘ α)) :
    KirbyMoves.IsPresentedIsotopy o L g L' g' := by
  obtain ⟨Φ, hΦ, -, h0, h1, K, hK, -, hΦK⟩ : Canon.IsIsotopicToIdIn (𝓡 3) univ α :=
    BordismPresentation.Signature.isIsotopicToIdIn_sphere_three α hα
  exact ⟨h, h', Φ, e, fun _ => false, ⟨hΦ, Diffeomorph.ext h0, K, hK, hΦK⟩,
    fun i => ⟨fun t => ((he i).1 t).trans (congrFun h1 _).symm, (he i).2⟩, by rwa [h1]⟩

/-- **Blow-downs in `ℝ³`.**  Let the map `τ` of the sphere carry the framed link `L` to `L'` as a
blow-down does.  Then diffeomorphisms `α` and `β` of the sphere carry `L` and `L'` to framed links
of `ℝ³`, so that maps of the sphere which `β ∘ τ ∘ α⁻¹` matches off the links differ by a unit
circle step. -/
theorem exists_isUnitCircleStep_of_isBlowDownMap (M : Type*)
    {τ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : KirbyMoves.IsBlowDownMap L L' τ) :
    ∃ (A B : Canon.SpatialFramedLink) (a : Fin A.numComponents ≃ Fin m)
      (c : Fin B.numComponents ≃ Fin n) (α β : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) α ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) β ∧
      (∀ i, (∀ t, (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere.toLink i t =
        α (L.toLink (a i) t)) ∧ A.framingNumber i = L.framing (a i)) ∧
      (∀ i, (∀ t, (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere.toLink i t =
        β (L'.toLink (c i) t)) ∧ B.framingNumber i = L'.framing (c i)) ∧
      ∀ ψA ψB : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        (∀ x ∉ L.toLink.carrier, ψA (α x) = ψB (β (τ x))) → A.IsUnitCircleStep ψA B ψB := by
  obtain ⟨k, ι, ψ, hι, hε, hψo, hψk, hτ, hb⟩ := h
  obtain ⟨b, hbε⟩ : ∃ b, L.framing k = twistFraming b :=
    hε.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hιk (i) : ι i ≠ k := (hι.le ⟨i, rfl⟩ :)
  -- the components other than the circle are moved into position for the twist in the cylinder
  obtain ⟨Φ, χ, hΦ, hχ, hΦk, hΦχ, hpos⟩ := _root_.Kirby.exists_isotopy_twistPosition
    (M := L.toLink.mapDiffeo ψ) (k := k) hψk (-twistFraming b)
  set α := ψ.trans (Φ 1)
  have hαo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) α :=
    hψo.diffeomorph_trans
      (Manifold.Orientation.preserves_of_diffeomorph_family _ Φ hΦ.1 hΦ.2.1 1)
  have hαk (t : ℝ) : (α (L.toLink k t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] := (congrArg Subtype.val (hΦk 1 t)).trans (hψk t)
  have hpole (i t) : L.toLink.mapDiffeo α i t ≠ Knot.spherePole := by
    rcases eq_or_ne i k with rfl | hi
    · intro h
      have h3 := congrFun (congrArg WithLp.ofLp ((hαk t).symm.trans (congrArg Subtype.val h))) 3
      simp [Knot.spherePole] at h3
    · exact (hpos i hi t).1
  -- the link in `ℝ³`
  obtain ⟨k', hk', hproj⟩ := Knot.Link.exists_toSphere_eq _ hpole
  obtain ⟨A, a, ha⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne
    (⟨k', L.framing⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
  obtain rfl : Knot.Link.ofPeriodOne A.toLink a = k' := congrArg Knot.IntFramedLink.toLink ha
  have hA (i s) : A.curve (a i) s =
      Knot.stereoProj (α (L.toLink i (2 * π * s)) : EuclideanSpace ℝ (Fin 4)) :=
    (congrArg (A.curve (a i)) (inv_mul_cancel_left₀ Real.two_pi_pos.ne' s).symm).trans (hproj i _)
  have hfr (i) : A.framingNumber (a i) = L.framing i :=
    congrFun (congrArg Knot.IntFramedLink.framing ha) i
  have hAα (i t) : Canon.toSphereThree (A.curve (a i) ((2 * π)⁻¹ * t)) = α (L.toLink i t) := by
    rw [hA, Knot.toSphereThree_eq_stereoInv, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    exact Knot.stereoInv_stereoProj_of_ne_spherePole (hpole i _)
  -- its twist in the cylinder over the circle
  obtain ⟨E, hE, hE'⟩ := _root_.Kirby.exists_optionEquiv_of_range_eq hι
  have hw (i t) : A.curve ((E.trans a) (some i)) t ∉ Canon.twistWall := by
    rw [Equiv.trans_apply, hE', hA]
    exact _root_.Kirby.stereoProj_notMem_twistWall (hpole _ _) (hpos _ (hιk i) _).2
  have hcirc : A.curve (a k) = Canon.HopfPair.horizontalCircle := funext fun s => by
    rw [hA, hαk, _root_.Kirby.stereoProj_circle]
  obtain ⟨B, c, e, hvia, he, he'⟩ : ∃ (B : Canon.SpatialFramedLink)
      (c : Fin B.numComponents ≃ Fin n) (e : Option (Fin B.numComponents) ≃ Fin A.numComponents),
      A.IsCircleTwistVia B e (twistFraming b) ∧ e none = a k ∧ ∀ i, e (some i) = a (ι (c i)) :=
    ⟨A.fullTwisted (-twistFraming b) n (E.trans a) hw, Equiv.refl _, E.trans a,
      ⟨(congrArg (fun x => range (A.curve (a x))) hE).trans
        ((congrArg range hcirc).trans Canon.SurgeryExamples.range_horizontalCircle),
        (congrArg (fun x => A.framingNumber (a x)) hE).trans ((hfr k).trans hbε),
        fun i t => ⟨hw i t, rfl, rfl⟩⟩, congrArg a hE, fun i => congrArg a (hE' i)⟩
  -- the phase of the twist near the other components
  let w : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => (Canon.toSphereThree p).wCoord
  have hwc : Continuous w := Canon.SphereThree.continuous_wCoord.comp Canon.continuous_toSphereThree
  obtain ⟨α₀, hα₀, U, hN, hU, hKU, -, ⟨hI, hαU⟩, hUeq⟩ :=
    Canon.CircleSurgery.exists_phasedTwist_eq_fullTwist b
      ((isCompact_iUnion fun i => A.toLink.isCompact_range_curve (e (some i))).image
        hwc).isClosed (disjoint_left.2 <| by
          rintro _ ⟨p, hp, rfl⟩ hW
          obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
          exact (hvia.2.2 i t).1 (Canon.CircleSurgery.wCoord_toSphereThree_mem_wallTrace_iff.1 hW))
  have hAU (i t) : w (A.curve (e (some i)) t) ∈ U :=
    hKU (mem_image_of_mem w (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  obtain ⟨D, hDo, hD⟩ := exists_diffeomorph_phasedTwist b hα₀ hN
  set β := (χ 1).trans D
  have hβ {x} (hx : x ∉ range (L.toLink k)) : β (τ x) = phasedTwist b hα₀ (α x) := by
    have hgc {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hθ : ∀ t, (θ (L.toLink k t) :
          EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
        θ x ∈ greatCircle.complement :=
      _root_.Kirby.mem_complement_greatCircle_of_notMem_range (M := L.toLink.mapDiffeo θ) hθ
        fun ⟨s, hs⟩ => hx ⟨s, θ.injective hs⟩
    rw [show τ x = _root_.Kirby.fullTwistSphere (-twistFraming b) (ψ x) from
      Subtype.ext (hbε ▸ hτ x hx), ← hD _ (hgc hαk)]
    exact congrArg D (hΦχ 1 _ (hgc hψk))
  refine ⟨A, B, a.symm, c, α, β, hαo, (Manifold.Orientation.preserves_of_diffeomorph_family _ χ
    hχ.1 hχ.2.1 1).diffeomorph_trans hDo, fun i => ?_, fun i => ⟨fun t => ?_, ?_⟩,
    fun ψA ψB hψ => isUnitCircleStep_of_phasedTwist hvia (he ▸ hcirc) hα₀ hN hU hI hαU hAU hUeq
      fun x hx => ?_⟩
  · obtain ⟨i, rfl⟩ := a.surjective i
    rw [a.symm_apply_apply]
    refine ⟨fun t => ?_, hfr i⟩
    rw [← hAα, Knot.toSphereThree_eq_stereoInv]
    rfl
  · have h := hUeq _ (hAU i ((2 * π)⁻¹ * t))
    rw [← (hvia.2.2 i _).2.1, he', hAα, Knot.toSphereThree_eq_stereoInv] at h
    rw [(hb (c i)).1, hβ fun ⟨s, hs⟩ => hιk (c i) (L.toLink.injective hs.symm).1]
    exact h.symm
  · have h := hvia.linkingMatrix_eq i i
    simp only [Canon.SpatialFramedLink.linkingMatrix, ↓reduceDIte, he, he',
      dif_neg (a.injective.ne (hιk (c i)).symm)] at h
    rw [(hb (c i)).2, ← Knot.Link.sphereLinkingNumber_mapDiffeo _ _ hαo, ← hk',
      Knot.Link.sphereLinkingNumber_symm,
      Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne A.toLink a (hιk (c i)).symm, hbε, ← hfr,
      sq]
    exact h
  · obtain ⟨y, rfl⟩ : ∃ y, α y = x := ⟨_, α.apply_symm_apply x⟩
    have hy : y ∉ L.toLink.carrier := fun h => hx <| by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, mem_iUnion.2 ⟨a i, mem_range_self _⟩, hAα i t⟩
    rw [hψ y hy, hβ fun h => hy (mem_iUnion.2 ⟨k, h⟩)]

/-- After a blow-down, the surgery presentations of the new link give presentations of the old one
through the twist. -/
theorem exists_isSurgeryAlong_of_isBlowDownMap
    {τ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : KirbyMoves.IsBlowDownMap L L' τ) (h' : ∃ T, Export.IsSurgeryAlong L' T o g') :
    ∃ g, (∃ T, Export.IsSurgeryAlong L T o g) ∧ ∀ x ∉ L.toLink.carrier, g x = g' (τ x) := by
  obtain ⟨k, ι, ψ, hι, hε, hψo, hψk, hτ, hb⟩ := h
  obtain ⟨T, hT, hg'⟩ := h'
  have : T2Space M := hg'.1
  refine ⟨_, Export.SphereGluing.exists_isSurgeryMap_blowUp hι hε hψo hψk (fun i =>
    ⟨fun t => (congrArg Subtype.val ((hb i).1 t)).trans (hτ _ fun ⟨s, hs⟩ => ?_), (hb i).2⟩) hT hg',
    fun x hx => congrArg g' (Subtype.ext (hτ x fun h => hx (mem_iUnion.2 ⟨k, h⟩))).symm⟩
  exact (hι.le ⟨i, rfl⟩ : ι i ≠ k) (L.toLink.injective hs.symm).1

/-- **Blow-downs are unit circle steps between isotopies.**  If two surgery presentations of an
oriented 3-manifold are related by an official blow-down, then isotopies of surgery presentations
lead from them to framed links of `ℝ³` whose gluings differ by a unit circle step. -/
theorem exists_isUnitCircleStep_of_isPresentedBlowDown
    (h : KirbyMoves.IsPresentedBlowDown o L g L' g') :
    ∃ (A B : Canon.SpatialFramedLink) (ψA ψB : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      KirbyMoves.IsPresentedIsotopy o L g
        (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere ψA ∧
      A.IsUnitCircleStep ψA B ψB ∧
      KirbyMoves.IsPresentedIsotopy o (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere ψB
        L' g' := by
  obtain ⟨hL, hL', τ, hτ, T, φ, hφ, hφg⟩ := h
  obtain ⟨A, B, a, c, α, β, hα, hβ, hA, hB, hstep⟩ := exists_isUnitCircleStep_of_isBlowDownMap M hτ
  obtain ⟨g₁, hg₁, hgτ⟩ := exists_isSurgeryAlong_of_isBlowDownMap hτ hL'
  obtain ⟨TB, hTB⟩ := exists_isSurgeryAlong_comp hL' hβ c hB
  refine ⟨A, B, g₁ ∘ α.symm, g' ∘ β.symm, isPresentedIsotopy_of_diffeomorph hL
    (exists_isSurgeryAlong_comp hg₁ hα a hA) hα a hA ⟨T, φ, hφ, fun x hx => ?_⟩,
    hstep _ _ fun x hx => ?_, isPresentedIsotopy_of_diffeomorph ⟨TB, hTB⟩ hL' hβ.diffeomorph_symm
      c.symm (fun i => ?_) ⟨TB, fun _ => Diffeomorph.refl _ _ _,
        ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩⟩
  · rw [hφg x hx, Function.comp_apply, Function.comp_apply, Function.comp_apply, α.symm_apply_apply,
      hgτ x fun h => hx (carrier_subset_closedTube T h)]
  · rw [Function.comp_apply, Function.comp_apply, α.symm_apply_apply, β.symm_apply_apply, hgτ x hx]
  · obtain ⟨i, rfl⟩ := c.surjective i
    rw [c.symm_apply_apply]
    exact ⟨fun t => (β.toEquiv.symm_apply_eq.2 ((hB i).1 t)).symm, (hB i).2.symm⟩

end Published2.Links.Kirby
