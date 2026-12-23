import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.DehnSurgery.PairPresentation
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Links.Proofs.Surgery.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SurgeryUnique

/-!
# Presentations of knots in homology spheres

A knot in a homology sphere is presented by a link without linking numbers whose components other
than the first have the framings `±1`: surgery on these gives the homology sphere and carries the
first component to the knot, and its framing to the Seifert framing. The library says this twice.
`Canon.IsPairPresentation` is about links in space, asks for the framing `0` of the first component
and takes the knot as a set; `DehnSurgery.IsPairPresentation` is about links in the 3-sphere, asks
for a solid torus of the first component with a Seifert-framed image, and allows every oriented
3-manifold. A link in space is a presentation in the one sense exactly when it is one, seen in the
sphere, in the other; and every presentation in the second sense comes from a link in space by
diffeomorphisms which preserve orientation.

## Main results

* `Published.Links.PairPresentation.isPairPresentation_iff`: the two notions agree for a link in
  space and a knot in a homology sphere.
* `Published.Links.PairPresentation.exists_knot`: what a link in space presents is a knot.
* `Published.Links.PairPresentation.isPairPresentation_iff_exists`: the presentations by links in
  the 3-sphere, in terms of those by links in space.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff Real

namespace Published.Links.PairPresentation

open Canon (SphereThree)
open Canon.Link.IsOpenTubeFamily (sphereTube)

variable {l : ℕ}

/-! ### Links in the 3-sphere -/

section Sphere

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM : Manifold.Orientation (𝓡 3) M} {oM' : Manifold.Orientation (𝓡 3) M'}
  {J : Knot.IntFramedLink (𝓡 3) SphereThree (l + 1)} {K : Knot.Link (𝓡 3) M 1}

/-- The first solid torus of a tube misses the other components of the link. -/
theorem apply_zero_mem_complement {J : Knot.Link (𝓡 3) SphereThree (l + 1)} (T : Knot.Tube J)
    (x : ℝ × ℂ) : T 0 x ∈ (J.sublink (Fin.succEmb l)).complement :=
  (Knot.Link.mem_complement _ _).2 fun i t ht =>
    Fin.succ_ne_zero i (T.injective ((T.core i.succ t).trans ht)).1

/-- If the link of a presentation misses a closed set, then a positively oriented tube with the
given framings misses it too, and the image of its first solid torus is Seifert framed. -/
theorem exists_positiveTube (h : DehnSurgery.IsPairPresentation J oM K) {C : Set SphereThree}
    (hC : IsClosed C) (hJ : ∀ i t, J.toLink i t ∉ C) :
    ∃ (T : Knot.Tube J.toLink) (φ : SphereThree → M),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ (∀ i x, T i x ∉ C) ∧
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = J.framing i) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succEmb l)) 0 1 oM φ ∧
      Canon.IsSeifertFramedTube oM.toOther K.carrier (φ ∘ T.circleTube 0) := by
  obtain ⟨-, -, T, φ, K₁, TK, hc, hs, hTK, hz, hcar⟩ := h
  obtain ⟨c, hc'⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  -- turn the first solid torus over if necessary, and make all of them thin
  let b : Fin (l + 1) → Bool := Fin.cons (c 0) fun _ => false
  obtain ⟨s, hs₀, hav⟩ := (T.conjOn b).exists_squeeze_notMem hC hJ
  let U := (T.conjOn b).squeeze s hs₀
  let V := (TK.conjOn fun _ => c 0).squeeze (fun _ => s 0) fun _ => hs₀ 0
  have hU : U.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Export.SphereGluing.preservesOrientation_squeeze (Fin.cases (hc' 0) hs.2.1) s hs₀
  have hV : V.PreservesOrientation oM := Fin.forall_fin_one.2 fun x => by
    have hx := hs.contMDiffAt_preservesAt (apply_zero_mem_complement U x)
    exact (hx.2.comp (hU 0 x) (hx.1.mdifferentiableAt (by simp))
      ((U.contMDiff_self 0 x).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (hTK _).symm)
  have hz' : V.IsZeroFramed := ((TK.conjOn _).isZeroFramed_squeeze_iff _ _).2 fun i =>
    (Knot.abelianization_fromPath_eq_one_congr ((TK.conjOn _).parallelLoop i) (TK.parallelLoop i)
      fun s => Subtype.ext (TK.conjOn_apply_one _ i _)).2 (hz i)
  refine ⟨U, φ, hU, hav, fun i => ?_,
    Export.SphereGluing.isSurgeryMap_squeeze hs (fun i => s i.succ) fun i => hs₀ i.succ, ?_⟩
  · rw [← ((T.conjOn b).corePair_squeeze_isotopicB s hs₀ i).sphereLinkingNumber_eq,
      T.corePair_conjOn, hc]
  · have h0 := V.isSeifertFramedTube_circleTube hV hz' 0
    rw [← K₁.carrier_eq_range, hcar] at h0
    convert h0 using 1
    exact funext fun p => (hTK _).symm

/-- A Seifert-framed solid torus is a zero-framed tube of a knot. -/
theorem exists_isZeroFramed [T2Space M] {C : Set M} {τ : Circle × ℂ → M}
    (h : Canon.IsSeifertFramedTube oM.toOther C τ) :
    ∃ (K₁ : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K₁),
      TK.circleTube 0 = τ ∧ TK.IsZeroFramed ∧ K₁.carrier = C := by
  have hl : Canon.IsFramedLinkTubes oM.toOther fun _ : Fin 1 => τ :=
    ⟨fun _ => by rw [show Canon.coreCircle τ = C from h.1.range_core]; exact h.1,
      fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨K₁, TK, -, -, hTK⟩ := hl.exists_tube
  have hcar : range (K₁ 0) = C := by
    rw [← TK.range_circleTube_core, hTK]
    exact h.1.range_core
  refine ⟨K₁, TK, congrFun hTK 0, Fin.forall_fin_one.2 ?_, K₁.carrier_eq_range.trans hcar⟩
  rw [← hcar, ← congrFun hTK 0] at h
  exact (TK.isNullHomologousCurve_longitude_iff h.1).1 h.2

/-- A presentation is carried along by diffeomorphisms of the 3-sphere and of the manifold which
preserve orientation. -/
theorem isPairPresentation_mapDiffeo (h : DehnSurgery.IsPairPresentation J oM K)
    (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hg : oM.Preserves oM' g) {K' : Knot.Link (𝓡 3) M' 1}
    (hK : K'.carrier = g '' K.carrier) :
    DehnSurgery.IsPairPresentation ⟨J.toLink.mapDiffeo Φ, J.framing⟩ oM' K' := by
  obtain ⟨h1, h2, T, φ, K₁, TK, hc, hs, hTK, hz, hcar⟩ := h
  have := hs.1
  have : T2Space M' := g.toHomeomorph.t2Space
  have hs' := Export.SphereGluing.isSurgeryMap_comp_of_eqOn
    (T := (T.mapDiffeo Φ).sublink (Fin.succEmb l)) hs (hs.2.1.mapDiffeo hΦ) Φ.symm
    hΦ.diffeomorph_symm fun i t w _ => Φ.symm_apply_apply _
  refine ⟨fun i j hij => ?_, h2, T.mapDiffeo Φ, fun y => g (φ (Φ.symm y)), K₁.mapDiffeo g,
    TK.mapDiffeo g, fun i => ?_, hs'.comp_diffeomorph g hg, fun x => ?_,
    (TK.isZeroFramed_mapDiffeo_iff g).2 hz, ?_⟩
  · rw [Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ, h1 i j hij]
  · exact (Knot.Link.sphereLinkingNumber_mapDiffeo (T.corePair i) Φ hΦ 0 1).trans (hc i)
  · simp [hTK]
  · rw [Knot.Link.carrier_mapDiffeo, hcar, hK]

end Sphere

/-! ### Links in space -/

variable {L : Canon.Link} (e : Fin (l + 1) ≃ Fin L.numComponents)
  {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The components other than the first one, numbered by those which follow it. -/
theorem exists_otherComponents_equiv :
    ∃ ρ : Fin l ≃ Fin (L.sublink (L.otherComponents (e 0))).numComponents,
      ∀ i, (L.otherComponents (e 0)).orderEmbOfFin rfl (ρ i) = e i.succ := by
  set C := L.otherComponents (e 0)
  have hC : ∀ j, j ∈ C ↔ j ≠ e 0 := fun j => by
    simp [C, Canon.Link.otherComponents]
  let ν : Fin l → C := fun i => ⟨e i.succ, (hC _).2 (e.injective.ne (Fin.succ_ne_zero i))⟩
  have hν : Function.Bijective ν := by
    refine ⟨fun i j h => Fin.succ_injective _ (e.injective (congrArg Subtype.val h)), fun j => ?_⟩
    obtain ⟨i, hi⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (fun h0 : i = 0 => (hC j).1 j.2 (h0 ▸ hi.symm))
    exact ⟨k, Subtype.ext hi⟩
  exact ⟨(Equiv.ofBijective ν hν).trans (C.orderIsoOfFin rfl).symm.toEquiv, fun i =>
    congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply (ν i))⟩

/-- Every tube of period `2π` about a link in space comes from tubes of period one. -/
theorem exists_ofPeriodOne_eq (S : Knot.Tube (Knot.Link.ofPeriodOne L e)) :
    ∃ (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hT : L.IsOpenTubeFamily T),
      Knot.Tube.ofPeriodOne hT e = S := by
  have hS := S.isOpenTubeFamily_toPeriodOne
  refine ⟨fun j => S.toPeriodOne (e.symm j),
    { smooth := fun j => hS.smooth _
      periodic := fun j => hS.periodic _
      deriv_bijective := fun j => hS.deriv_bijective _
      eq_imp := fun i j p q h =>
        ⟨e.symm.injective (hS.eq_imp _ _ p q h).1, (hS.eq_imp _ _ p q h).2⟩
      core := fun j t => ?_ }, Knot.Tube.ext fun i p => ?_⟩
  · refine (hS.core _ t).trans ?_
    show L.curve (e (e.symm j)) ((2 * π)⁻¹ * (2 * π * t)) = _
    rw [e.apply_symm_apply, inv_mul_cancel_left₀ (by positivity)]
  · show S (e.symm (e i)) (2 * π * ((2 * π)⁻¹ * p.1), p.2) = S i p
    rw [e.symm_apply_apply, mul_inv_cancel_left₀ (by positivity)]

/-- In the sphere the tubes about a link in space, read on the circle, do not depend on the
period. -/
theorem circleTube_toSphere_ofPeriodOne (hT : L.IsOpenTubeFamily T) (i : Fin (l + 1)) :
    (Knot.Tube.ofPeriodOne hT e).toSphere.circleTube i = sphereTube T (e i) :=
  funext fun p => Knot.Tube.toSphere_ofPeriodOne_arg hT e i p.1 p.2

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Surgery on the components other than the first, along positively oriented tubes about a link
in space, in its two forms. -/
theorem exists_isSurgeryGluing_iff [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {ψ : SphereThree → M} (hT : L.IsOpenTubeFamily T)
    (hl : Canon.IsFramedLinkTubes (Canon.ManifoldOrientation.sphere 3) (sphereTube T)) :
    (∃ σ, (L.sublink (L.otherComponents (e 0))).IsSurgeryGluing o.toOther
      (fun a => T ((L.otherComponents (e 0)).orderEmbOfFin rfl a)) ψ σ) ↔
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
        ((Knot.Tube.ofPeriodOne hT e).toSphere.sublink (Fin.succEmb l)) 0 1 o ψ := by
  obtain ⟨ρ, hρ⟩ := exists_otherComponents_equiv e
  have hU : ((Knot.Tube.ofPeriodOne hT e).toSphere.sublink (Fin.succEmb l)).circleTube =
      sphereTube (L := L.sublink (L.otherComponents (e 0)))
        (fun a => T ((L.otherComponents (e 0)).orderEmbOfFin rfl a)) ∘ ρ := funext fun i => by
    refine (circleTube_toSphere_ofPeriodOne e hT i.succ).trans ?_
    rw [← hρ]
    rfl
  rw [SurgeryMap.isSurgeryMap_iff, Manifold.toOther_sphereOrientation, and_iff_right ‹T2Space M›,
    hU]
  constructor
  · rintro ⟨σ, g⟩
    exact ⟨_, (g.isFramedSurgeryGluing (Canon.Link.isFramedLinkTubes_sublink hl _)).reindex ρ⟩
  · rintro ⟨σ, g⟩
    have g' := g.reindex ρ.symm
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at g'
    exact ⟨_, (hT.sublink _).isSurgeryGluing_of_isFramedSurgeryGluing g'⟩

/-- From a presentation by a link in space, seen in the sphere, one reads a surgery on the
components other than the first, which carries the solid torus of the first to a Seifert-framed
one. -/
theorem exists_isSurgeryGluing {f : Fin L.numComponents → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    {K : Knot.Link (𝓡 3) M 1} (h : DehnSurgery.IsPairPresentation
      ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩ oM K) :
    ∃ T φ σ, L.HasTubeFramings T f ∧
      Canon.IsFramedLinkTubes (Canon.ManifoldOrientation.sphere 3) (sphereTube T) ∧
      (L.sublink (L.otherComponents (e 0))).IsSurgeryGluing oM.toOther
        (fun a => T ((L.otherComponents (e 0)).orderEmbOfFin rfl a)) φ σ ∧
      Canon.IsSeifertFramedTube oM.toOther K.carrier (φ ∘ sphereTube T (e 0)) := by
  obtain ⟨U, φ, hU, hav, hc, hs, hK⟩ := exists_positiveTube h
    (C := {Knot.spherePole}) isClosed_singleton fun i t => Knot.stereoInv_ne_spherePole _
  obtain ⟨S, rfl⟩ := Knot.Tube.exists_toSphere_eq U hav
  obtain ⟨T, hT, rfl⟩ := exists_ofPeriodOne_eq e S
  have hl : Canon.IsFramedLinkTubes (Canon.ManifoldOrientation.sphere 3) (sphereTube T) := by
    have h0 := Knot.Tube.isFramedLinkTubes_circleTube _ hU
    rw [Manifold.toOther_sphereOrientation,
      show (Knot.Tube.ofPeriodOne hT e).toSphere.circleTube = sphereTube T ∘ e from
        funext (circleTube_toSphere_ofPeriodOne e hT)] at h0
    refine ⟨e.surjective.forall.2 h0.tube, fun i j hij => ?_, inferInstance⟩
    simpa using h0.disjoint (e.symm.injective.ne hij)
  have := hs.1
  obtain ⟨σ, g⟩ := (exists_isSurgeryGluing_iff e hT hl).2 hs
  refine ⟨T, φ, σ, (Knot.Tube.hasTubeFramings_iff hT e f).2 fun i => ?_, hl, g, ?_⟩
  · rw [← Knot.Tube.sphereLinkingNumber_corePair_toSphere]
    exact hc i
  · rwa [← circleTube_toSphere_ofPeriodOne e hT]

/-- The components of a link in space which is a presentation, seen in the sphere, do not link, and
the framings of those other than the first are units. -/
theorem linkingNumber_eq_zero_and_isUnit {f : Fin L.numComponents → ℤ}
    {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    (h : DehnSurgery.IsPairPresentation
      ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩ oM K) :
    (∀ i j (hij : i ≠ j), L.linkingNumber hij = 0) ∧ ∀ i, i ≠ e 0 → IsUnit (f i) := by
  refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have hij' := ne_of_apply_ne e hij
    exact (Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne L e hij').symm.trans (h.1 i j hij')
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_apply_ne e hi)
    exact Int.isUnit_iff.2 (h.2.1 i)

end Manifold

variable {M : Canon.OrientedHomologySphere} {K : Knot.Link (𝓡 3) M.carrier 1}
  {f : Fin L.numComponents → ℤ}

/-- A link in space that presents a knot in a homology sphere presents it as a link in the
3-sphere. -/
theorem isPairPresentation_toSphere (h : Canon.IsPairPresentation M K.carrier L (e 0) f) :
    DehnSurgery.IsPairPresentation ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩
      (Manifold.Orientation.ofOther M.orientation) K := by
  obtain ⟨T, ψ, σ, hT, hl, g, hK⟩ := id h.gluing
  have hsf := h.isSeifertFramedTube_of_gluing hT hl g
  rw [hK] at hsf
  rw [← Manifold.Orientation.toOther_ofOther M.orientation] at g hsf
  obtain ⟨K₁, TK, hTK, hz, hcar⟩ := exists_isZeroFramed hsf
  refine ⟨fun i j hij => ?_, fun i =>
    Int.isUnit_iff.1 (h.unit _ (e.injective.ne (Fin.succ_ne_zero i))),
    (Knot.Tube.ofPeriodOne hT.1 e).toSphere, ψ, K₁, TK,
    fun i => Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hT e i,
    (exists_isSurgeryGluing_iff e hT.1 hl).1 ⟨σ, g⟩, fun x => ?_, hz, hcar⟩
  · exact (Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne L e hij).trans (h.linking _ _ _)
  · rw [← TK.circleTube_comp_exp, ← Knot.Tube.circleTube_comp_exp, hTK,
      circleTube_toSphere_ofPeriodOne]
    rfl

/-- In a homology sphere a Seifert-framed solid torus is no longer Seifert framed when it is
twisted. -/
theorem eq_zero_of_isSeifertFramedTube_comp_discTwist {C : Set M.carrier}
    {τ : Circle × ℂ → M.carrier} {b : ℤ} (h : Canon.IsSeifertFramedTube M.orientation C τ)
    (hb : Canon.IsSeifertFramedTube M.orientation C (τ ∘ Canon.discTwist b)) : b = 0 := by
  obtain ⟨F, hF⟩ := h.1.exists_torusHom
  have h0 : F (Canon.torusBaseClass 0 1) = 1 := (hF 0 1).1 <| by
    convert h.2 using 1
    exact ContinuousMap.ext fun z => Subtype.ext (by
      simp [Canon.IsOrientedTube.coe_torusMap, Canon.IsOrientedTube.longitude, Canon.torusCurve])
  have h1 : F (Canon.torusBaseClass b 1) = 1 := (hF b 1).1 <| by
    convert hb.2 using 1
    exact ContinuousMap.ext fun z => Subtype.ext (by
      simp [Canon.IsOrientedTube.coe_torusMap, Canon.IsOrientedTube.longitude, Canon.torusCurve,
        Canon.discTwist_apply])
  refine h.1.eq_zero_of_isNullHomologousCurve_meridian ((hF b 0).2 ?_)
  rwa [show Canon.torusBaseClass b 1 = Canon.torusBaseClass b 0 * Canon.torusBaseClass 0 1 by
    rw [Canon.torusBaseClass_mul, add_zero, zero_add], map_mul, h0, mul_one] at h1

/-- A link in space that presents a knot in a homology sphere as a link in the 3-sphere presents
it as a link in space. -/
theorem isPairPresentation_of_toSphere (h : DehnSurgery.IsPairPresentation
      ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩
      (Manifold.Orientation.ofOther M.orientation) K) :
    Canon.IsPairPresentation M K.carrier L (e 0) f := by
  obtain ⟨hlk, hu⟩ := linkingNumber_eq_zero_and_isUnit e h
  obtain ⟨T, φ, σ, hT, hl, g, hK⟩ := exists_isSurgeryGluing e h
  rw [Manifold.Orientation.toOther_ofOther] at g hK
  have hcore : φ '' Canon.coreCircle (sphereTube T (e 0)) = K.carrier := by
    rw [Canon.coreCircle, ← range_comp]
    exact hK.1.range_core
  refine ⟨?_, hu, hlk, T, φ, σ, hT, hl, g, hcore⟩
  -- twisted so that its framing is zero, the solid torus of the first component is Seifert framed
  obtain ⟨T', hT', hl', hne, hk⟩ := hT.twistComponent hl (e 0) (-f (e 0))
  rw [add_neg_cancel] at hT'
  have g' : (L.sublink (L.otherComponents (e 0))).IsSurgeryGluing M.orientation
      (fun a => T' ((L.otherComponents (e 0)).orderEmbOfFin rfl a)) φ σ := by
    convert g using 2 with a
    exact hne _ (Finset.ne_of_mem_erase ((L.otherComponents (e 0)).orderEmbOfFin_mem rfl a))
  have hcore' : φ '' Canon.coreCircle (sphereTube T' (e 0)) = K.carrier := by
    rw [← hcore, hk, Canon.coreCircle, Canon.coreCircle]
    simp [Canon.discTwist_apply]
  have h' : Canon.IsPairPresentation M K.carrier L (e 0) (Function.update f (e 0) 0) :=
    ⟨Function.update_self _ _ _, fun i hi => by
      rw [Function.update_of_ne hi]
      exact hu i hi, hlk, T', φ, σ, hT', hl', g', hcore'⟩
  have hK' := h'.isSeifertFramedTube_of_gluing hT' hl' g'
  rw [hcore', hk] at hK'
  exact neg_eq_zero.1 (eq_zero_of_isSeifertFramedTube_comp_discTwist hK hK')

/-- **The two notions agree for links in space.** A link in space presents a knot in a homology
sphere in the sense of `Canon.IsPairPresentation` exactly when, seen in the 3-sphere, it is a
surgery presentation `DehnSurgery.IsPairPresentation` of the knot. -/
theorem isPairPresentation_iff :
    Canon.IsPairPresentation M K.carrier L (e 0) f ↔
      DehnSurgery.IsPairPresentation ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩
        (Manifold.Orientation.ofOther M.orientation) K :=
  ⟨isPairPresentation_toSphere e, isPairPresentation_of_toSphere e⟩

/-- What a link in space presents is a knot, and any component of the link can be numbered
first. -/
theorem exists_knot {C : Set M.carrier} {k₀ : Fin L.numComponents}
    (h : Canon.IsPairPresentation M C L k₀ f) :
    ∃ (l : ℕ) (e : Fin (l + 1) ≃ Fin L.numComponents) (K : Knot.Link (𝓡 3) M.carrier 1),
      e 0 = k₀ ∧ K.carrier = C := by
  obtain ⟨τ, hτ⟩ := h.exists_isSeifertFramedTube
  rw [← Manifold.Orientation.toOther_ofOther M.orientation] at hτ
  obtain ⟨K, -, -, -, hK⟩ := exists_isZeroFramed hτ
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero k₀.pos.ne'
  exact ⟨l, (finCongr hl.symm).trans (Equiv.swap (finCongr hl.symm 0) k₀), K, by simp, hK⟩

/-- **Presentations by links in the 3-sphere.** A framed link in the 3-sphere is a surgery
presentation `DehnSurgery.IsPairPresentation` of a knot in an oriented 3-manifold exactly when
diffeomorphisms which preserve orientation carry to it, and to the knot, a link in space and what
it presents in the sense of `Canon.IsPairPresentation`. -/
theorem isPairPresentation_iff_exists {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {J : Knot.IntFramedLink (𝓡 3) SphereThree (l + 1)}
    {K : Knot.Link (𝓡 3) M 1} :
    DehnSurgery.IsPairPresentation J oM K ↔
      ∃ (N : Canon.OrientedHomologySphere) (C : Set N.carrier) (L : Canon.Link)
        (e : Fin (l + 1) ≃ Fin L.numComponents) (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
        (g : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M),
        Canon.IsPairPresentation N C L (e 0) (fun j => J.framing (e.symm j)) ∧
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        (Manifold.Orientation.ofOther N.orientation).Preserves oM g ∧
        (Knot.Link.ofPeriodOne L e).toSphere.mapDiffeo Φ = J.toLink ∧ g '' C = K.carrier := by
  constructor
  · intro h
    obtain ⟨-, -, T, φ, -, -, -, hs, -⟩ := id h
    obtain ⟨hM, -, k, r, s, he, -, -, hks, hko, hcov, hdet, hglue, -⟩ := hs
    have : CompactSpace M := Manifold3.SurgeryData.compactSpace he.isEmbedding hks
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hko i x)) hcov hdet hglue
    obtain ⟨X, g, hg⟩ := CGP.exists_smallModel oM
    rw [← Manifold.Orientation.toOther_ofOther X.orientation,
      Manifold.Orientation.preserves_toOther_iff] at hg
    obtain ⟨k, hk⟩ := J.toLink.exists_isotopic_toSphere
    obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hk.symm.exists_diffeomorph_family_sphere
    have hΦ := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1
    have hJ : k.toSphere.mapDiffeo (ψ 1) = J.toLink := Knot.Link.ext hψ1
    have h' := isPairPresentation_mapDiffeo h (ψ 1).symm hΦ.diffeomorph_symm g.symm
      hg.diffeomorph_symm (K.carrier_mapDiffeo g.symm)
    rw [← hJ, show (k.toSphere.mapDiffeo (ψ 1)).mapDiffeo (ψ 1).symm = k.toSphere from
      Knot.Link.ext fun i t => (ψ 1).symm_apply_apply _] at h'
    rw [← k.ofPeriodOne_toPeriodOne] at h' hJ
    let e : Fin (l + 1) ≃ Fin k.toPeriodOne.numComponents := Equiv.refl _
    obtain ⟨hlk, hu⟩ := linkingNumber_eq_zero_and_isUnit e (f := J.framing) h'
    obtain ⟨T, φ, σ, hT, -, g', -⟩ := exists_isSurgeryGluing e (f := J.framing) h'
    have hX : Canon.IsIntegralHomologySphere X.carrier := g'.isIntegralHomologySphere_of_split
      (hT.sublink _) (fun a => hu _ (Finset.ne_of_mem_erase
        ((k.toPeriodOne.otherComponents (e 0)).orderEmbOfFin_mem rfl a)))
      fun a b hab => hlk _ _
        (((k.toPeriodOne.otherComponents (e 0)).orderEmbOfFin rfl).injective.ne hab)
    refine ⟨⟨X, hX⟩, _, k.toPeriodOne, e, ψ 1, g,
      isPairPresentation_of_toSphere e (M := ⟨X, hX⟩) (f := J.framing) h', hΦ, hg, hJ, ?_⟩
    rw [K.carrier_mapDiffeo]
    exact g.toEquiv.image_symm_image _
  · rintro ⟨N, C, L, e, Φ, g, h, hΦ, hg, hJ, hK⟩
    obtain ⟨-, -, K', -, rfl⟩ := exists_knot h
    have h' := isPairPresentation_mapDiffeo (isPairPresentation_toSphere e h) Φ hΦ g hg hK.symm
    simp only [hJ, e.symm_apply_apply] at h'
    exact h'

end Published.Links.PairPresentation
