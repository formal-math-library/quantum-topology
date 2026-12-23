/-
Isotopies between surgery presentations of a 3-manifold: the steps of the proofs and the official
ones.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SignatureFunctional
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Balls
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Links2.Proofs.Kirby.GluedBy
import Canon.Lemmas.Manifold.CarriedIsotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Space
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Published2.KirbyMoves.Presentation

/-!
# Isotopies between surgery presentations

An isotopy step of the proofs relates two framed links with gluings onto one manifold: a
diffeomorphism of the 3-sphere, the end of an isotopy of `ℝ³`, carries the one link to the other and
matches the two exterior maps.  The official relation between surgery presentations asks for an
isotopy of the 3-sphere, and lets the exterior maps differ by an isotopy of the manifold.  So two
presentations are officially related by an isotopy exactly when an isotopy step leads from the one
to the other after such a change of the exterior map.

Route: by Cerf's theorem the diffeomorphism of an isotopy step is isotopic to the identity of the
sphere.  Conversely the end of an isotopy of the sphere fixes a neighbourhood of the point at
infinity after a motion in the complement of the link, which the exterior map carries to an isotopy
of the manifold; what is left is, again by Cerf's theorem, the end of an isotopy of `ℝ³`.

## Main results

* `Published2.Links.Kirby.isPresentedIsotopy_iff`: the comparison.
* `Published2.Links.Kirby.isPresentedIsotopy_of_isIsotopyStep`: isotopy steps are official
  isotopies.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.Kirby

/-- A diffeomorphism of the 3-sphere that moves nothing near the point at infinity comes from an
isotopy of `ℝ³`, by Cerf's theorem. -/
theorem exists_ambientIsotopy (b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hb : ∀ᶠ x in 𝓝 Knot.spherePole, b x = x) :
    ∃ φ : Canon.AmbientIsotopy, φ.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id ∧
      ∀ p, b (Knot.stereoInv p) = Knot.stereoInv (φ.toFun 1 p) := by
  obtain ⟨O, hbO, hO, hpO⟩ := _root_.eventually_nhds_iff.1 hb
  obtain ⟨ψ, K, hK, -, -, hψK, hψ⟩ := HandleCalculus.exists_transplant_symm (a := Knot.stereoInv)
    isOpen_univ Knot.stereoInv_injective.injOn (fun x _ =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
        (.of_forall fun y => Knot.contMDiff_stereoInv y) (Knot.mfderiv_stereoInv_bijective x))
    hO.isClosed_compl.isCompact (fun x hx => by
      rw [image_univ, Knot.range_stereoInv_eq_compl_pole]
      exact fun h => hx (h ▸ hpO)) b fun y hy => hbO y (not_not.1 hy)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := FurtherProofs.SmoothIsotopy.isIsotopicToIdIn_ball hR hK hKR ψ
    hψK
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1 h2
  refine ⟨⟨fun t => Φ t, fun t => (Φ t).symm, h1.contDiff, h2.contDiff,
    fun t => (Φ t).symm_apply_apply, fun t => (Φ t).apply_symm_apply, h3⟩, ?_, fun p => ?_⟩
  · filter_upwards [hK.compl_mem_cocompact] with x hx
    exact (congrFun h4 x).trans (hψK x hx)
  · exact (hψ p (mem_univ p)).trans (congrArg _ (congrFun h4 p).symm)

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A diffeomorphism of the 3-sphere that takes a point off a link to another one is undone near the
point by an isotopy that does not move the link. -/
theorem exists_isIsotopicToIdIn_complement
    {a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : Canon.IsIsotopicToIdIn (𝓡 3) univ a) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ L.complement) (hax : a x ∈ L.complement) :
    ∃ g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) g ∧
      (∃ C, IsClosed C ∧ C ⊆ L.complement ∧ ∀ t, ∀ y ∉ C, g t y = y) ∧
      ∀ᶠ y in 𝓝 x, g 1 (a y) = y := by
  obtain ⟨c, hc, hce, hcU, rfl⟩ := Canon.exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 3))
    (L.complement.isOpen.inter (L.complement.isOpen.preimage a.continuous)) ⟨hx, hax⟩
  obtain ⟨o, ho, ho'⟩ := HandleCalculus.exists_orientation_ball
    (Manifold.sphereOrientation 3).toOther (Canon.euclideanOrientation 3) (hc 0)
    (a.contMDiff.mdifferentiable (by simp) _)
    (ha.isCompactlyIsotopicToId.isOrientationPreserving _)
  obtain ⟨_, ⟨Φ, h1, -, h3, rfl, K, hK, hKL, hΦ⟩, hΦc⟩ :=
    HandleCalculus.exists_isIsotopicToIdIn_ball L.complement.isOpen
      L.isPathConnected_compl_carrier_sphere.isConnected.isPreconnected
      (a.isLocalDiffeomorph.comp hc) (a.injective.comp hce.injective)
      (range_subset_iff.2 fun p => (hcU (mem_range_self p)).2) hc hce.injective
      (range_subset_iff.2 fun p => (hcU (mem_range_self p)).1) ho' ho 1
  refine ⟨Φ, ⟨h1, Diffeomorph.ext h3, K, hK, hΦ⟩, ⟨K, hK.isClosed, hKL, hΦ⟩,
    mem_of_superset (hce.isOpenMap.image_mem_nhds (closedBall_mem_nhds 0 one_pos)) ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hΦc p hp

/-- A tube around the image of a link under a diffeomorphism, with components renumbered and
reversed. -/
theorem exists_closedTube_eq_image
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (h : ∀ i t, L'.reorient ε i t = b (L (e i) t)) :
    ∃ T' : Knot.Tube L', T'.closedTube = b '' T.closedTube := by
  refine ⟨((T.mapDiffeo b).relabel e.toEmbedding ε).copy L' fun i t => ?_, ?_⟩
  · exact (congrArg (L' i) (Knot.Link.flip_flip (ε i) t).symm).trans (h i _)
  · refine Eq.trans ?_ (T.closedTube_map b b.contMDiff b.injective fun x =>
      (b.mfderivToContinuousLinearEquiv (by simp) x).injective)
    refine Eq.trans (iUnion_congr fun i => ?_) (e.surjective.iUnion_comp fun j =>
      (T.mapDiffeo b) j '' (univ ×ˢ closedBall (0 : ℂ) 1))
    refine Eq.trans (image_comp ((T.mapDiffeo b) (e i)) (Knot.Tube.flipCLE (ε i)) _)
      (congrArg _ ?_)
    have hinv : Function.Involutive (Knot.Tube.flipCLE (ε i)) := fun p => by cases ε i <;> simp
    rw [image_eq_preimage_of_inverse hinv hinv]
    ext p
    cases ε i <;> simp

/-- A closed tube of a link contains the link. -/
theorem carrier_subset_closedTube (T : Knot.Tube L) : L.carrier ⊆ T.closedTube := by
  refine iUnion_mono fun i => ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨(t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, T.core i t⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A B : Canon.SpatialFramedLink}
  {ψA ψB : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **Isotopies of surgery presentations.**  Two framed links of `ℝ³` with maps to an oriented
3-manifold are officially related by an isotopy of surgery presentations exactly when both are glued
onto the manifold and an isotopy step leads from the first to the second with a map that agrees with
the given one up to an isotopy of the manifold. -/
theorem isPresentedIsotopy_iff :
    KirbyMoves.IsPresentedIsotopy o (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere ψA
        (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere ψB ↔
      A.IsGluedBy o.toOther ψA ∧ B.IsGluedBy o.toOther ψB ∧ ∃ ψ, A.IsIsotopyStep ψA B ψ ∧
        KirbyMoves.AgreeOutside (𝓡 3)
          (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere.toLink ψ ψB := by
  set LA := (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere
  set LB := (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere
  have hA : ∀ i t, LA.toLink i t = Knot.stereoInv (A.curve i ((2 * Real.pi)⁻¹ * t)) :=
    fun _ _ => rfl
  have hB : ∀ i t, LB.toLink i t = Knot.stereoInv (B.curve i ((2 * Real.pi)⁻¹ * t)) :=
    fun _ _ => rfl
  have hmul : ∀ b (t : ℝ), (2 * Real.pi)⁻¹ * Knot.Link.flip b t =
      Knot.Link.flip b ((2 * Real.pi)⁻¹ * t) := fun b t => by
    cases b <;> simp only [Knot.Link.flip_true, Knot.Link.flip_false, mul_neg]
  have hrev : ∀ r (i : Fin A.numComponents) t,
      (A.reverseComponents r).curve i t = A.curve i (Knot.Link.flip (r i) t) := fun r i t => by
    show (if r i then A.curve i (-t) else A.curve i t) = _
    cases r i <;> rfl
  constructor
  · rintro ⟨hgA, hgB, α, e, ε, hα, hL, T, φ, hφ, hφψ⟩
    refine ⟨(isGluedBy_iff A).2 hgA, (isGluedBy_iff B).2 hgB, ?_⟩
    have hc : ∀ i t, α 1 (LA.toLink (e i) t) = LB.toLink i (Knot.Link.flip (ε i) t) := fun i t =>
      ((hL i).1 t).symm
    -- the isotopy can be chosen to fix the point at infinity
    obtain ⟨g, hg, ⟨C, hC, hCL, hgC⟩, hgp⟩ := exists_isIsotopicToIdIn_complement (L := LB.toLink)
      (BordismPresentation.Signature.isIsotopicToIdIn_sphere_three (α 1)
        (Manifold.Orientation.preserves_of_diffeomorph_family _ α hα.1 hα.2.1 1))
      (x := Knot.spherePole) (fun h => by
        obtain ⟨i, t, h⟩ := mem_iUnion.1 h
        exact Knot.stereoInv_ne_spherePole _ h) fun h => by
          obtain ⟨i, t, h⟩ := mem_iUnion.1 h
          rw [← Knot.Link.flip_flip (ε i) t] at h
          exact Knot.stereoInv_ne_spherePole _ ((α 1).injective ((hc i _).trans h))
    set b := (α 1).trans (g 1)
    have hb : ∀ i t, b (LA.toLink (e i) t) = LB.toLink i (Knot.Link.flip (ε i) t) := fun i t =>
      (congrArg (g 1) (hc i t)).trans
        (hgC 1 _ fun h => hCL h (mem_iUnion.2 ⟨i, mem_range_self _⟩))
    have hbc : ∀ x, b x ∈ LB.toLink.carrier ↔ x ∈ LA.toLink.carrier := fun x => by
      constructor <;> intro h
      · obtain ⟨i, t, h⟩ := mem_iUnion.1 h
        rw [← Knot.Link.flip_flip (ε i) t] at h
        exact mem_iUnion.2 ⟨e i, _, b.injective ((hb i _).trans h)⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
        obtain ⟨i, rfl⟩ := e.surjective j
        exact mem_iUnion.2 ⟨i, _, (hb i t).symm⟩
    obtain ⟨φ', hφ'c, hφ'⟩ := exists_ambientIsotopy b hgp
    have hcurve : ∀ (i : Fin B.numComponents) (t : ℝ), φ'.toFun 1
        ((A.reverseComponents fun j => ε (e.symm j)).curve (e i) t) = B.curve i t := fun i t => by
      have h := hb i (Knot.Link.flip (ε i) (2 * Real.pi * t))
      rw [hA, hB, hmul, Knot.Link.flip_flip, inv_mul_cancel_left₀ Real.two_pi_pos.ne', hφ'] at h
      rw [hrev, e.symm_apply_apply]
      exact Knot.stereoInv_injective h
    refine ⟨ψA ∘ b.symm, ⟨fun j => ε (e.symm j), φ', b, e.symm, hφ'c, fun p => ?_, fun i t => ?_,
      fun i => (hL (e.symm i)).2.trans (congrArg LA.framing (e.apply_symm_apply i)), fun q => ?_,
      fun q hq => congrArg ψA (b.symm_apply_apply q)⟩, ?_⟩
    · rw [Knot.toSphereThree_eq_stereoInv]
      exact hφ' p
    · obtain ⟨j, rfl⟩ := e.surjective i
      exact (hcurve j t).trans (by rw [e.symm_apply_apply])
    · rw [Knot.sphereImage_eq_carrier_ofPeriodOne A.toLink (Equiv.refl _),
        Knot.sphereImage_eq_carrier_ofPeriodOne B.toLink (Equiv.refl _)]
      exact hbc q
    · obtain ⟨T', hT'⟩ := exists_closedTube_eq_image (L' := LB.toLink) T b e ε fun i t =>
        (hb i t).symm
      obtain ⟨τ, σ, hτ, G⟩ := (isGluedBy_iff B).2 hgB
      have hLBc : ∀ {z}, z ∈ LB.toLink.complement → z ∉ B.toLink.sphereImage := fun {z} hz => by
        rwa [Knot.sphereImage_eq_carrier_ofPeriodOne B.toLink (Equiv.refl _)]
      have : T2Space M := hgB.choose_spec.2.1
      obtain ⟨Ξ, hΞ, hΞψ, -⟩ := hg.exists_carried (q := ψB) LB.toLink.complement.isOpen
        (fun z hz => G.exterior_localDiffeomorph z (hLBc hz))
        (fun z hz z' hz' => G.exterior_injective (hLBc hz) (hLBc hz')) hC hCL hgC
      refine ⟨T', fun t => (φ t).trans (Ξ t), ⟨hΞ.1.comp (contMDiff_fst.prodMk hφ.1), ?_, ?_⟩,
        fun x hx => ?_⟩
      · show (φ 0).trans (Ξ 0) = _
        rw [hφ.2.1, hΞ.2.1]
        rfl
      · obtain ⟨-, -, K, hK, hφK⟩ := hφ
        obtain ⟨-, -, K', hK', hΞK⟩ := hΞ
        refine ⟨K ∪ K', hK.union hK', fun t x hx => ?_⟩
        show Ξ t (φ t x) = x
        rw [hφK t x fun h => hx (.inl h), hΞK t x fun h => hx (.inr h)]
      · obtain ⟨y, rfl⟩ := b.surjective x
        rw [hT'] at hx
        have hy : y ∉ T.closedTube := fun h => hx (mem_image_of_mem b h)
        show Ξ 1 (φ 1 (ψA (b.symm (b y)))) = _
        rw [b.symm_apply_apply, hφψ y hy]
        refine hΞψ 1 _ fun h => hy (carrier_subset_closedTube T ?_)
        obtain ⟨i, t, h⟩ := mem_iUnion.1 h
        rw [← Knot.Link.flip_flip (ε i) t] at h
        exact mem_iUnion.2 ⟨e i, _, (α 1).injective ((hc i _).trans h)⟩
  · rintro ⟨hgA, hgB, ψ, ⟨r, φ₀, Φ, e, -, hΦ, hcurve, hnumber, -, hψ⟩, T, φ, hφ, hφψ⟩
    have hpres : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ := by
      rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.toOther_sphereOrientation]
      exact φ₀.isOrientationPreserving_of_toSphereThree Φ hΦ
    obtain ⟨α, hα, -, hα0, hα1, K, hK, -, hαK⟩ : Canon.IsIsotopicToIdIn (𝓡 3) univ Φ :=
      BordismPresentation.Signature.isIsotopicToIdIn_sphere_three Φ hpres
    have hc : ∀ i t, LB.toLink (e i) t = Φ (LA.toLink.reorient r i t) := fun i t => by
      have h := hcurve i ((2 * Real.pi)⁻¹ * t)
      rw [hrev, ← hmul] at h
      refine Eq.trans ?_ (congrArg Φ (hA i _).symm)
      rw [hB, ← h, ← Knot.toSphereThree_eq_stereoInv, hΦ]
    obtain ⟨T', hT'⟩ := exists_closedTube_eq_image (L' := LA.toLink) T Φ.symm e r fun i t =>
      (Φ.toEquiv.symm_apply_eq.2 (hc i t)).symm
    refine ⟨(isGluedBy_iff A).1 hgA, (isGluedBy_iff B).1 hgB, α, e.symm, fun i => r (e.symm i),
      ⟨hα, Diffeomorph.ext hα0, K, hK, hαK⟩, fun i => ?_, T', φ, hφ, fun x hx => ?_⟩
    · obtain ⟨j, rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      refine ⟨fun t => ?_, hnumber j⟩
      show LB.toLink (e j) (Knot.Link.flip (r (e.symm (e j))) t) = α 1 (LA.toLink j t)
      rw [e.symm_apply_apply, hc, hα1]
      exact congrArg (fun s => Φ (LA.toLink j s)) (Knot.Link.flip_flip (r j) t)
    · have hx' : Φ x ∉ T.closedTube := fun h =>
        hx (hT' ▸ ⟨Φ x, h, Φ.symm_apply_apply x⟩)
      refine Eq.trans (congrArg (φ 1) (hψ x fun h => ?_).symm)
        ((hφψ _ hx').trans (congrArg ψB (congrFun hα1 x).symm))
      rw [Knot.sphereImage_eq_carrier_ofPeriodOne A.toLink (Equiv.refl _)] at h
      exact hx (carrier_subset_closedTube T' h)

/-- **Isotopy steps.**  An isotopy step between framed links glued onto an oriented 3-manifold is an
official isotopy of surgery presentations. -/
theorem isPresentedIsotopy_of_isIsotopyStep (hA : A.IsGluedBy o.toOther ψA)
    (hB : B.IsGluedBy o.toOther ψB) (h : A.IsIsotopyStep ψA B ψB) :
    KirbyMoves.IsPresentedIsotopy o (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere ψA
      (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere ψB :=
  let ⟨T, _⟩ := isGluedBy_iff B |>.1 hB
  isPresentedIsotopy_iff.2 ⟨hA, hB, ψB, h, T, fun _ => Diffeomorph.refl _ _ _,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

end Published2.Links.Kirby
