/-
The unknot with framing `1` presents the projective plane with one orientation only.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Gluing
import Canon.Lemmas.HandleCalculus.KirbyDiagram.HollowSphereLoop
import Canon.Lemmas.HandleCalculus.KirbyDiagram.TubeMatching
import Canon.Lemmas.Bordism.PlaneSumEulerCharacteristic
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The orientation of the manifold presented by the unknot with framing `1`

Two presentations of the projective plane by framed knots isotopic to the unknot with framing `1`
give a homeomorphism of it: the tubes correspond under a diffeomorphism of the sphere, which
extends radially over the ball and over the handle, and by coning over the last ball.  If the
orientations of the presentations were opposite, it would carry the signature `1` to `-1`.

* `HandleCalculus.exists_homeomorph_of_isDottedPresentation`: the homeomorphism.
* `HandleCalculus.not_isDottedPresentation_sphere`: such a knot does not present the 4-sphere.
* `HandleCalculus.not_isDottedPresentation_projectivePlane_reversed`: a framed knot isotopic to
  the unknot with framing `1` does not present the projective plane with the orientation opposite
  to the complex one.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev R4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The conjugation of the closed unit disc, or the identity. -/
def discFlip (b : Bool) : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  bif b then Complex.conjLIE.toHomeomorph.subtype fun z => by simp else Homeomorph.refl _

/-- The conjugation of the circle, or the identity. -/
def circleFlip (b : Bool) : Circle ≃ Circle :=
  bif b then Equiv.inv Circle else Equiv.refl _

/-- A closed manifold presented by a framed knot with the 3-sphere as the result of its surgery
is its trace capped with one ball. -/
theorem exists_capping {W : Type} [TopologicalSpace W] [ChartedSpace R4 W]
    [IsManifold (𝓡 4) ∞ W] {o : Manifold.Orientation (𝓡 4) W}
    {L : Knot.IntFramedLink (𝓡 3) S3 1} {d : Set (Fin 1)} (hd : d = ∅)
    (h : Kirby.IsDottedPresentation L d W o)
    (hL : Knot.IntFramedLink.IsotopicB
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3) S3 1) L) :
    ∃ (T : Knot.Tube L.toLink) (φ : Kirby.Trace (Kirby.attachingMap T) → W)
      (ψ : closedBall (0 : R4) 1 → W) (g : R4 → W),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      IsClosedEmbedding φ ∧ IsClosedEmbedding ψ ∧ range φ ∪ range ψ = univ ∧
      range φ ∩ range ψ = φ '' Kirby.Trace.surgeredSphere (Kirby.attachingMap T) ∧
      range φ ∩ range ψ = ψ '' {p | ‖(p : R4)‖ = 1} ∧
      (∀ p, g p.1 = φ (Kirby.Trace.ball (Kirby.attachingMap T) p)) ∧
      ∀ p ∈ closedBall (0 : R4) 1, ContMDiffAt (𝓡 4) (𝓡 4) ∞ g p ∧
        (Manifold.Orientation.euclidean 4).PreservesAt o g p := by
  subst hd
  obtain ⟨-, T, c, ε, m, f, -, hf, -, hlk, φ, g, η, hφ, hgφ, hgs, hgo, -, -, -, hend⟩ := h
  rcases hend with ⟨-, hb, -⟩ | ⟨-, S', ε', ψ, hS', hψ, hu, hi, hi', -⟩
  · exfalso
    have hne : Kirby.Trace.hollowBoundary (fun j => Kirby.attachingMap T (f j))
        (c '' (∅ : Set (Fin 1))) ε = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 : φ ⟨x, hx.1⟩ ∈ (𝓡 4).boundary W := hb.ge ⟨⟨x, hx.1⟩, hx, rfl⟩
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
      exact h1
    obtain ⟨x, hx⟩ := Kirby.Trace.exterior_nonempty
      (t := fun j => Kirby.attachingMap T (f j)) (fun i j p q e => by
        obtain ⟨hij, hpq⟩ := Kirby.attachingMap_injective T (f i) (f j) p q e
        exact ⟨f.injective hij, hpq⟩)
    refine Set.eq_empty_iff_forall_notMem.1 hne
        (Kirby.Trace.ball _ ⟨x, sphere_subset_closedBall x.2⟩)
      ⟨fun p _ => ⟨mem_closedBall_zero_iff.1 p.2, fun a ha => ?_⟩, Or.inl (Or.inl ⟨x, hx, rfl⟩)⟩
    simp at ha
  have hgs' : Function.Surjective f := fun i => by
    have : i ∈ Set.range f := by rw [hf]; simp
    exact this
  have hm : m = 1 := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, hgs'⟩)
  subst hm
  have htT : (fun j => Kirby.attachingMap T (f j)) = Kirby.attachingMap T := funext fun j => by
    simp [Subsingleton.elim (f j) j]
  have key : ∀ (t : Fin 1 → Circle × closedBall (0 : ℂ) 1 → S3)
      (φ : Kirby.Trace.hollow t (c '' (∅ : Set (Fin 1))) ε → W),
      t = Kirby.attachingMap T → IsClosedEmbedding φ →
      range φ ∪ range ψ = univ →
      range φ ∩ range ψ = φ '' {x | (x : Kirby.Trace t) ∈
        Kirby.Trace.hollowBoundary t (c '' (∅ : Set (Fin 1))) ε} →
      (∀ (p : closedBall (0 : R4) 1) (x : Kirby.Trace.hollow t (c '' (∅ : Set (Fin 1))) ε),
        (x : Kirby.Trace t) = Kirby.Trace.ball t p → g p = φ x) →
      ∃ φ' : Kirby.Trace (Kirby.attachingMap T) → W, IsClosedEmbedding φ' ∧ range φ' = range φ ∧
        range φ' ∪ range ψ = univ ∧
        range φ' ∩ range ψ = φ' '' Kirby.Trace.surgeredSphere (Kirby.attachingMap T) ∧
        ∀ p, g p.1 = φ' (Kirby.Trace.ball (Kirby.attachingMap T) p) := by
    rintro t φ rfl hφ hu hi hg
    have hmem : ∀ x : Kirby.Trace (Kirby.attachingMap T),
        x ∈ Kirby.Trace.hollow (Kirby.attachingMap T) (c '' (∅ : Set (Fin 1))) ε := fun x p _ =>
      ⟨mem_closedBall_zero_iff.1 p.2, fun a ha => by simp at ha⟩
    let e : Kirby.Trace (Kirby.attachingMap T) ≃ₜ
        Kirby.Trace.hollow (Kirby.attachingMap T) (c '' (∅ : Set (Fin 1))) ε :=
      { toFun := fun x => ⟨x, hmem x⟩
        invFun := fun x => x
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    have hr : range (φ ∘ e) = range φ := e.surjective.range_comp φ
    refine ⟨φ ∘ e, hφ.comp e.isClosedEmbedding, hr, by rw [hr, hu], ?_, fun p => hg p _ rfl⟩
    rw [hr, hi, image_comp]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨-, h1 | ⟨p, ⟨a, ha, -⟩, -⟩⟩
      · exact ⟨x, h1, rfl⟩
      · simp at ha
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hmem y, Or.inl hy⟩
  obtain ⟨φ', hφ', hr, hu', hi₁, hg'⟩ := key _ φ htT hφ hu hi hgφ
  -- the boundary of the trace is the 3-sphere, so the cap has no hole
  obtain ⟨-, T₀, hT₀, e₀, -⟩ :=
    (Kirby.isSurgery_greatCircle_one).of_isotopicB (L' := L) hL
  obtain ⟨e₁⟩ := Kirby.Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T₀ T fun i =>
    (hT₀ i).trans (hlk i (notMem_empty i)).symm
  let A : Set (Kirby.Trace (Kirby.attachingMap T)) :=
    Kirby.Trace.surgeredSphere (Kirby.attachingMap T)
  let B : Set (Kirby.hollowBall S' ε') := {p | (p : R4) ∈ Kirby.hollowSphere S' ε'}
  have hAB : φ' '' A = ψ '' B := hi₁.symm.trans (by rw [hr, hi'])
  let eB : A ≃ₜ B := (hφ'.isEmbedding.homeomorphImage A).trans
    ((Homeomorph.setCongr hAB).trans (hψ.isEmbedding.homeomorphImage B).symm)
  let eH : B ≃ₜ Kirby.hollowSphere S' ε' :=
    (IsEmbedding.subtypeVal.homeomorphImage B).trans (Homeomorph.setCongr (by
      show Subtype.val '' (Subtype.val ⁻¹' Kirby.hollowSphere S' ε') = _
      rw [Subtype.image_preimage_coe, inter_eq_right]
      exact fun p hp => hp.1))
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace (Kirby.hollowSphere S' ε') :=
    ((e₀.trans e₁).trans (eB.trans eH)).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain rfl := eq_empty_of_simplyConnectedSpace_hollowSphere hS'
  have hball : Kirby.hollowBall ∅ ε' = closedBall (0 : R4) 1 := by
    ext p; simp [Kirby.hollowBall]
  let eC : closedBall (0 : R4) 1 ≃ₜ Kirby.hollowBall ∅ ε' := Homeomorph.setCongr hball.symm
  have hrc : range (ψ ∘ eC) = range ψ := eC.surjective.range_comp ψ
  refine ⟨T, φ', ψ ∘ eC, g, fun i => hlk i (notMem_empty i), hφ', hψ.comp eC.isClosedEmbedding,
    by rw [hrc, hu'], by rw [hrc, hi₁], ?_, hg', fun p hp => ?_⟩
  · rw [hrc, hr, hi', image_comp]
    congr 1
    ext q
    constructor
    · rintro ⟨-, h1 | ⟨a, ha, -⟩⟩
      · exact ⟨⟨q.1, hball.le q.2⟩, h1, Subtype.ext rfl⟩
      · exact ha.elim
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨mem_closedBall_zero_iff.1 p.2, fun a ha => ha.elim⟩, Or.inl hp⟩
  · have hin : p ∈ Kirby.hollowBall (c '' (∅ : Set (Fin 1))) ε :=
      ⟨mem_closedBall_zero_iff.1 hp, fun a ha => by simp at ha⟩
    have hint := Or.inr (a := p ∈ interior (Kirby.hollowBall (c '' (∅ : Set (Fin 1))) ε))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := g p))
    exact ⟨hgs p hin hint, hgo p hin hint⟩

/-- The flip of the disc conjugates or fixes a point. -/
theorem coe_discFlip (b : Bool) (w : closedBall (0 : ℂ) 1) :
    (discFlip b w : ℂ) = if b then (starRingEnd ℂ) w else w := by
  cases b <;> rfl

/-- The flip of the circle moves `exp t` to `exp (-t)` or fixes it. -/
theorem circleFlip_exp (b : Bool) (t : ℝ) :
    circleFlip b (Circle.exp t) = Circle.exp (if b then -t else t) := by
  cases b
  · rfl
  · exact (Circle.exp_neg t).symm

/-- The flip of the disc is the flip of the circle on the unit circle. -/
theorem discFlip_coe (b : Bool) (a : Circle) :
    discFlip b ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩ =
      ⟨circleFlip b a, mem_closedBall_zero_iff.2 (circleFlip b a).norm_coe.le⟩ := by
  cases b
  · rfl
  · exact Subtype.ext (Circle.coe_inv_eq_conj a).symm

/-- Two closed manifolds presented by framed knots isotopic to the unknot with framing `1` are
homeomorphic, by a map which is differentiable with orientation preserving differential at some
point. -/
theorem exists_homeomorph_of_isDottedPresentation {W W' : Type} [TopologicalSpace W]
    [ChartedSpace R4 W] [IsManifold (𝓡 4) ∞ W] {o : Manifold.Orientation (𝓡 4) W}
    [TopologicalSpace W'] [T2Space W'] [ChartedSpace R4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : Manifold.Orientation (𝓡 4) W'} {L : Knot.IntFramedLink (𝓡 3) S3 1} {d : Set (Fin 1)}
    (h₀ : Kirby.IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
      Knot.IntFramedLink (𝓡 3) S3 1) ∅ W o)
    (h : Kirby.IsDottedPresentation L d W' o') (hd : d = ∅)
    (hL : Knot.IntFramedLink.IsotopicB
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3) S3 1) L) :
    ∃ (E : W ≃ₜ W') (x : W), MDifferentiableAt (𝓡 4) (𝓡 4) E x ∧ o.PreservesAt o' E x := by
  have := h₀.compactSpace
  obtain ⟨T, φ, ψ, g, hT, hφ, hψ, hu, hA, hB, hg, hgs⟩ := exists_capping rfl h₀
    ⟨Equiv.refl _, fun _ => false,
      Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl), fun _ => rfl⟩
  obtain ⟨T', φ', ψ', g', hT', hφ', hψ', hu', hA', hB', hg', hgs'⟩ := exists_capping hd h hL
  obtain ⟨e, Ξ, a, b, hΞo, hΞ⟩ := exists_diffeomorph_tubes T T' hT hT' hL
  -- the map of the traces
  let R := Homeomorph.radialExtensionClosedBall Ξ.toHomeomorph
  have hR : ∀ x : S3, R ⟨x, sphere_subset_closedBall x.2⟩ =
      ⟨Ξ x, sphere_subset_closedBall (Ξ x).2⟩ := fun x =>
    Subtype.ext (Homeomorph.radialExtension_of_mem_sphere Ξ.toHomeomorph x)
  have hext : ∀ i u v, Ξ (Kirby.attachingMap T i (u, v)) =
      Kirby.attachingMap T' i (circleFlip (a 0) u, discFlip (b 0) v) := by
    intro i u v
    obtain rfl := Subsingleton.elim i 0
    rw [← Circle.exp_arg u, circleFlip_exp, Kirby.attachingMap_exp, Kirby.attachingMap_exp,
      coe_discFlip, hΞ 0 _ _ (by
        split_ifs
        · rw [Complex.norm_conj]; exact mem_closedBall_zero_iff.1 v.2
        · exact mem_closedBall_zero_iff.1 v.2), Subsingleton.elim (e 0) 0]
    cases a 0 <;> cases b 0 <;> simp
  obtain ⟨F, hFb, hFh⟩ := exists_traceHomeomorph (t := Kirby.attachingMap T)
    (t' := Kirby.attachingMap T') R (discFlip (a 0)) (discFlip (b 0)) (circleFlip (a 0))
    (discFlip_coe (a 0)) fun i u v => by
      rw [hR]; simp only [hext i u v]
  have hnorm : ∀ v, ‖(discFlip (b 0) v : ℂ)‖ = ‖(v : ℂ)‖ := fun v => by
    rw [coe_discFlip]
    split_ifs
    · exact Complex.norm_conj _
    · rfl
  have hexterior : ∀ x, Ξ x ∈ Kirby.Trace.exterior (Kirby.attachingMap T') ↔
      x ∈ Kirby.Trace.exterior (Kirby.attachingMap T) := by
    refine fun x => ⟨fun hx i u v hv hxv => ?_, fun hx i u v hv hxv => ?_⟩
    · exact hx i (circleFlip (a 0) u) (discFlip (b 0) v) (by rwa [hnorm])
        (by rw [← hext, hxv])
    · refine hx i ((circleFlip (a 0)).symm u) ((discFlip (b 0)).symm v) ?_ (Ξ.toEquiv.injective ?_)
      · rwa [← hnorm, Homeomorph.apply_symm_apply]
      · show Ξ _ = Ξ x
        rw [hext, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply, hxv]
  have hFA : F '' Kirby.Trace.surgeredSphere (Kirby.attachingMap T) =
      Kirby.Trace.surgeredSphere (Kirby.attachingMap T') := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩ | hh, rfl⟩
      · rw [hFb, hR]
        exact Or.inl ⟨Ξ x, (hexterior x).2 hx, rfl⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hh
        rw [hFh]
        exact Or.inr (mem_iUnion.2 ⟨i, _, (hnorm q.2).trans hq, rfl⟩)
    · rintro _ (⟨x, hx, rfl⟩ | hh)
      · obtain ⟨y, rfl⟩ := Ξ.surjective x
        exact ⟨_, Or.inl ⟨y, (hexterior y).1 hx, rfl⟩, by rw [hFb, hR]; rfl⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hh
        refine ⟨Kirby.Trace.handle _ i ((discFlip (a 0)).symm q.1, (discFlip (b 0)).symm q.2),
          Or.inr (mem_iUnion.2 ⟨i, _, ?_, rfl⟩), ?_⟩
        · show ‖((discFlip (b 0)).symm q.2 : ℂ)‖ = 1
          rw [← hnorm, Homeomorph.apply_symm_apply]
          exact hq
        · rw [hFh, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  -- the map of the last balls
  let S₀ : Set (closedBall (0 : R4) 1) := {p | ‖(p : R4)‖ = 1}
  let A₀ := Kirby.Trace.surgeredSphere (Kirby.attachingMap T)
  let A₁ := Kirby.Trace.surgeredSphere (Kirby.attachingMap T')
  let sp : S₀ ≃ₜ S3 := (IsEmbedding.subtypeVal.homeomorphImage S₀).trans (Homeomorph.setCongr (by
    ext p
    refine ⟨?_, fun hp => ⟨⟨p, sphere_subset_closedBall hp⟩, mem_sphere_zero_iff_norm.1 hp, rfl⟩⟩
    rintro ⟨q, hq, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hq))
  let p₀ : S₀ ≃ₜ A₀ := (hψ.isEmbedding.homeomorphImage S₀).trans
    ((Homeomorph.setCongr (hB.symm.trans hA)).trans (hφ.isEmbedding.homeomorphImage A₀).symm)
  let p₁ : S₀ ≃ₜ A₁ := (hψ'.isEmbedding.homeomorphImage S₀).trans
    ((Homeomorph.setCongr (hB'.symm.trans hA')).trans (hφ'.isEmbedding.homeomorphImage A₁).symm)
  have hp₀ : ∀ q, φ (p₀ q) = ψ q := fun q => congrArg Subtype.val
    ((hφ.isEmbedding.homeomorphImage A₀).apply_symm_apply
      (Homeomorph.setCongr (hB.symm.trans hA) (hψ.isEmbedding.homeomorphImage S₀ q)))
  have hp₁ : ∀ q, φ' (p₁ q) = ψ' q := fun q => congrArg Subtype.val
    ((hφ'.isEmbedding.homeomorphImage A₁).apply_symm_apply
      (Homeomorph.setCongr (hB'.symm.trans hA') (hψ'.isEmbedding.homeomorphImage S₀ q)))
  let FA : A₀ ≃ₜ A₁ := (F.isEmbedding.homeomorphImage A₀).trans (Homeomorph.setCongr hFA)
  let hS : S3 ≃ₜ S3 := sp.symm.trans (p₀.trans (FA.trans (p₁.symm.trans sp)))
  let G := Homeomorph.radialExtensionClosedBall hS
  have hG : ∀ q : S₀, G q = (p₁.symm (FA (p₀ q)) : closedBall (0 : R4) 1) := fun q => by
    apply Subtype.ext
    show Homeomorph.radialExtension hS (sp q : R4) = _
    rw [Homeomorph.radialExtension_of_mem_sphere]
    show (sp (p₁.symm (FA (p₀ (sp.symm (sp q))))) : R4) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  obtain ⟨E, hEf, -⟩ := exists_homeomorph_of_union hφ hψ hφ' hψ' hu hu' F G fun x q => by
    constructor
    · intro hxq
      obtain ⟨q₀, hq₀, hq⟩ := hB.subset ⟨⟨x, hxq⟩, mem_range_self q⟩
      obtain rfl := hψ.injective hq
      have hx : x = p₀ ⟨q₀, hq₀⟩ := hφ.injective (hxq.trans (hp₀ ⟨q₀, hq₀⟩).symm)
      show φ' (F x) = ψ' (G (⟨q₀, hq₀⟩ : S₀))
      rw [hG, ← hp₁, Homeomorph.apply_symm_apply, hx]
      rfl
    · intro hxq
      obtain ⟨q₁, hq₁, hq⟩ := hB'.subset ⟨⟨F x, hxq⟩, mem_range_self (G q)⟩
      have hq₀ : q ∈ S₀ := by
        show ‖(q : R4)‖ = 1
        rw [← Homeomorph.norm_radialExtension hS q, ← Homeomorph.coe_radialExtensionClosedBall,
          ← hψ'.injective hq]
        exact hq₁
      have h1 : F x = FA (p₀ ⟨q, hq₀⟩) := hφ'.injective (by
        rw [hxq, ← p₁.apply_symm_apply (FA (p₀ ⟨q, hq₀⟩)), hp₁, ← hG])
      rw [← hp₀ ⟨q, hq₀⟩, F.injective (h1.trans rfl)]
  -- near an inner point of the ball it is `g' ∘ R ∘ g⁻¹`
  let u : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set x₀ : R4 := (1 / 2 : ℝ) • (u : R4) with hx₀
  have hx₀n : ‖x₀‖ = 1 / 2 := by rw [hx₀, norm_smul, norm_eq_of_mem_sphere]; norm_num
  have hx₀b : x₀ ∈ ball (0 : R4) 1 := mem_ball_zero_iff.2 (by rw [hx₀n]; norm_num)
  obtain ⟨hRd, hRo⟩ := preservesAt_radialExtension Ξ hΞo u
  set Re := Homeomorph.radialExtension Ξ.toHomeomorph
  have hEg : ∀ p ∈ ball (0 : R4) 1, E (g p) = g' (Re p) := fun p hp => by
    rw [hg ⟨p, ball_subset_closedBall hp⟩, hEf, hFb, ← hg']
    rfl
  have hloc : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x₀ := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx₀b) fun p hp =>
        (hgs p (ball_subset_closedBall hp)).1) ?_
    obtain ⟨A, hA, -⟩ := (hgs x₀ (ball_subset_closedBall hx₀b)).2
    exact (funext hA : ⇑A = _) ▸ A.bijective
  have hRb : Re x₀ ∈ closedBall (0 : R4) 1 := mem_closedBall_zero_iff.2 (by
    rw [Homeomorph.norm_radialExtension, hx₀n]; norm_num)
  have hd' : MDifferentiableAt (𝓡 4) (𝓡 4) g' (Re x₀) :=
    (hgs' _ hRb).1.mdifferentiableAt (by simp)
  have hcomp : ∀ᶠ p in nhds x₀, E (g p) = g' (Re p) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx₀b) hEg
  have hd₁ : MDifferentiableAt (𝓡 4) (𝓡 4) (g' ∘ Re) x₀ := hd'.comp x₀ hRd
  have hd₂ : MDifferentiableAt (𝓡 4) (𝓡 4) (E ∘ g) x₀ := hd₁.congr_of_eventuallyEq hcomp
  have hEd : MDifferentiableAt (𝓡 4) (𝓡 4) E (g x₀) := by
    obtain ⟨Φ, hΦx, hΦ⟩ := hloc
    have h1 : (E : _ → _) =ᶠ[nhds (g x₀)] (E ∘ g) ∘ Φ.symm := by
      filter_upwards [Φ.open_target.mem_nhds (by rw [hΦ hΦx]; exact Φ.map_source hΦx)] with y hy
      exact congrArg E ((hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)).symm
    have h2 : MDifferentiableAt (𝓡 4) (𝓡 4) Φ.symm (g x₀) :=
      Φ.symm.mdifferentiableAt (by simp) (by rw [hΦ hΦx]; exact Φ.map_source hΦx)
    refine (MDifferentiableAt.comp (g x₀) ?_ h2).congr_of_eventuallyEq h1
    rwa [show Φ.symm (g x₀) = x₀ by rw [hΦ hΦx]; exact Φ.left_inv hΦx]
  refine ⟨E, g x₀, hEd, ?_⟩
  have h1 : (Manifold.Orientation.euclidean 4).PreservesAt o' (E ∘ g) x₀ :=
    (((hgs' _ hRb).2).comp hRo hd' hRd).congr_of_eventuallyEq (Filter.EventuallyEq.symm hcomp)
  exact (hgs x₀ (ball_subset_closedBall hx₀b)).2.of_comp_right h1 hEd
    ((hgs x₀ (ball_subset_closedBall hx₀b)).1.mdifferentiableAt (by simp))

/-- The unknot with framing `1` and no dot presents the projective plane. -/
theorem isDottedPresentation_greatCircle_one :
    Kirby.IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
      Knot.IntFramedLink (𝓡 3) S3 1) ∅ Kirby.ProjectivePlane
      Kirby.ProjectivePlane.orientation := by
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact Kirby.isDottedPresentation_projectivePlane

/-- A framed knot isotopic to the unknot with framing `1` does not present the projective plane
with the orientation opposite to the complex one. -/
theorem not_isDottedPresentation_projectivePlane_reversed {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) S3 k} {d : Set (Fin k)} (hd : d = ∅)
    (hL : Knot.IntFramedLink.IsotopicB
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3) S3 1) L) :
    ¬ Kirby.IsDottedPresentation L d Kirby.ProjectivePlane
      (-Kirby.ProjectivePlane.orientation) := by
  intro h
  obtain rfl : k = 1 := by obtain ⟨e, -⟩ := hL; simpa using Fintype.card_congr e
  have := isDottedPresentation_greatCircle_one.connectedSpace
  obtain ⟨E, x, hEd, ho⟩ :=
    exists_homeomorph_of_isDottedPresentation isDottedPresentation_greatCircle_one h hd hL
  have h2 := isSignature_map_homeomorph Kirby.ProjectivePlane.isSignature_orientation E hEd ho
  have h3 := h2.eq_of_compactSpace Kirby.ProjectivePlane.isSignature_orientation.neg_orientation
  norm_num at h3

/-- A framed knot isotopic to the unknot with framing `1` does not present the 4-sphere, whose
Euler characteristic is `2` and not `3`. -/
theorem not_isDottedPresentation_sphere {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) S3 k} {d : Set (Fin k)} (hd : d = ∅)
    (hL : Knot.IntFramedLink.IsotopicB
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3) S3 1) L)
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    ¬ Kirby.IsDottedPresentation L d (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o := by
  intro h
  obtain rfl : k = 1 := by obtain ⟨e, -⟩ := hL; simpa using Fintype.card_congr e
  obtain ⟨E, -⟩ :=
    exists_homeomorph_of_isDottedPresentation isDottedPresentation_greatCircle_one h hd hL
  have h1 := AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph E
  rw [Kirby.ProjectivePlane.eulerCharacteristic_eq, AlgebraicTopology.eulerCharacteristic_unitSphere] at h1
  norm_num at h1

end HandleCalculus
