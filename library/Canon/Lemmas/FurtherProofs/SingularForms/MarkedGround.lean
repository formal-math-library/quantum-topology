/-
Grounds and total bundles which are marked by an arc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Marked
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedSelfDual
import Canon.Lemmas.FurtherProofs.Orbifold.GivenLift
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderRotor

/-!
# Marked grounds

The bundle of a ground in the 3-sphere is marked by an arc in its core.  If the frames of its lift
to the unit quaternions fit to those of the one-forms off the core, then the bundles of all surfaces
in `ℝ × S³` which stand on the ground are marked by the line times the arc.

## Main definition

* `FurtherProofs.Orbifold.Ground.IsMarkedBy G w f`

## Main result

* `FurtherProofs.Orbifold.Ground.IsTotal.isMarked`
-/

open scoped Manifold Quaternion
open Set Metric

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The bundle of the ground is marked by the set `w`, and its lift has the frames `f`.  Off the
core they fit to the frames of the functions and one-forms. -/
structure Ground.IsMarkedBy (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : G.Space → ℍ[ℝ]) : Prop where
  subset_core : w ⊆ G.core
  isMarked : G.bundle.IsMarked (G.point ⁻¹' w)
    (fun _ : Unit => (singularSet (𝓡 3) G.Space ∪ G.point ⁻¹' w)ᶜ) fun _ => f
  continuousOn : ContinuousOn (fun x => (sphereRotor G.frame G.point x)⁻¹ * f x)
    (G.point ⁻¹' (G.region \ G.core) \ singularSet (𝓡 3) G.Space)

variable {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : G.Space → ℍ[ℝ]}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

/-- The ground lies over the 3-sphere. -/
theorem Ground.isOverSphere (hG : G.base = sphereFrame) : G.frame.IsOverSphere G.point :=
  fun y hy => by
  refine ⟨?_, hG ▸ G.det_pos hy⟩
  obtain ⟨g, hyg, -, hg, -, h⟩ := (G.isLocalDiffeomorphAt (proj y)).exists_lift
    (w := (lift (G.point (proj y) : ConeManifold G.link) : Cover (𝓡 3) (ConeManifold G.link)))
    (proj_lift _)
  refine ((ConeManifold.contMDiff_proj _).comp y
    (hg.contMDiffAt (g.open_source.mem_nhds hyg))).congr_of_eventuallyEq ?_
  filter_upwards [g.open_source.mem_nhds hyg] with z hz using (h z hz).1.symm

section

variable (h : G.IsTotal F)
include h

/-- Over the region the surface is the line times the link of the ground. -/
private theorem mem_zeros_iff {t : ℝ} {x : G.Space} (hx : G.point x ∈ G.region) :
    (t, G.point x) ∈ D.zeros ↔ x ∈ singularSet (𝓡 3) G.Space := by
  obtain ⟨e, he⟩ := h.isIdentification (t, x) ⟨mem_univ _, mem_univ _, hx⟩
  have h1 := he.toIsLift.mem_singularSet_iff
  rw [ConeManifold.singularSet_eq, singularSet_prod] at h1
  exact h1.trans (and_iff_right (mem_univ _))

/-- The part of the region off the surface and the line times `w`. -/
private theorem image_still : G.still D '' (univ ×ˢ (singularSet (𝓡 3) G.Space ∪ G.point ⁻¹' w)ᶜ ∩
    (G.still D).source) = (univ ×ˢ (G.region \ w) : Set (ℝ × _)) \ D.zeros := by
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨t, x⟩, ⟨⟨-, hx⟩, -, -, hx'⟩, ⟨⟩⟩
    exact ⟨⟨mem_univ _, hx', fun h => hx (.inr h)⟩,
      fun h' => hx (.inl ((mem_zeros_iff h hx').1 h'))⟩
  · rintro ⟨⟨-, hy, hyw⟩, h'⟩
    obtain ⟨x, rfl⟩ := G.point.surjective y
    exact ⟨(t, x), ⟨⟨mem_univ _, not_or.2 ⟨mt (mem_zeros_iff h hy).2 h', hyw⟩⟩, mem_univ _,
      mem_univ _, hy⟩, rfl⟩

/-- The frames off the core. -/
private theorem isUnitLift_cylinderRotor (hG : G.base = sphereFrame) :
    F.IsUnitLift ((univ ×ˢ G.coreᶜ : Set (ℝ × _)) \ D.zeros)
      (fun _ : Unit => (univ ×ˢ G.coreᶜ : Set (ℝ × _)) \ D.zeros)
      fun _ => cylinderRotor T fun q => q where
  isOpen _ := (isOpen_univ.prod G.isClosed_core.isOpen_compl).sdiff
    (ConeManifold.singularSet_eq (D := D) ▸ isClosed_singularSet (X := ConeManifold D))
  iUnion_eq := iUnion_const _
  isUnitFrame _ := by
    refine ⟨fun _ => norm_rotor _, fun x hx q => ?_⟩
    have hreg : (lift x : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) ∈ regular :=
      ConeManifold.mem_regular_iff.2 (by
        rw [proj_lift]
        exact hx.2)
    exact (h.agreesAlong.isCovered.isSmoothAt_comp_iff (x := x) fun h => hx.1.2 h.2).2
      (T.isSmoothAt_cylinderRotor (r := fun q : ConeManifold D => q)
        ((isOpen_regular.eventually_mem hreg).mono fun y hy =>
          ⟨ConeManifold.contMDiff_proj y, (hG ▸ h.isPositiveOver) y hy⟩) q)
  continuousOn _ _ := (continuousOn_const (c := 1)).congr fun x _ =>
    inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [cylinderRotor, norm_rotor]))

/-- Over the region and off the core the frames fit. -/
private theorem continuousOn_inv_mul (hG : G.base = sphereFrame) (hf : G.IsMarkedBy w f) :
    ContinuousOn (fun q : ConeManifold D => (f (G.point.symm q.2))⁻¹ *
      cylinderRotor T (fun q => q) q) (((univ ×ˢ (G.region \ w) : Set (ℝ × _)) \ D.zeros) ∩
        ((univ ×ˢ G.coreᶜ : Set (ℝ × _)) \ D.zeros)) := by
  refine ((hf.continuousOn.comp (G.point.symm.continuous.comp continuous_snd).continuousOn
    fun q hq => ?_).inv₀ fun q hq => ?_).congr fun q hq => ?_
  · obtain ⟨t, y⟩ := q
    obtain ⟨x, rfl⟩ := G.point.surjective y
    rw [Function.comp_apply, G.point.symm_apply_apply]
    exact ⟨⟨hq.1.1.2.1, hq.2.1.2⟩, fun hx => hq.1.2 ((mem_zeros_iff h hq.1.1.2.1).2 hx)⟩
  · exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.1 (by simp [sphereRotor, norm_rotor])))
      (norm_ne_zero_iff.1 (by simp [(hf.isMarked.isUnitLift.isUnitFrame ()).1]))
  · obtain ⟨t, y⟩ := q
    obtain ⟨x, rfl⟩ := G.point.surjective y
    have hx : (t, x) ∈ (G.still D).source := ⟨mem_univ _, mem_univ _, hq.1.1.2.1⟩
    obtain ⟨e, he⟩ := h.isIdentification (t, x) hx
    have h1 := (he.mem_regular_iff he.lift_mem_source).1 (he.apply_lift ▸
      ConeManifold.mem_regular_iff.2 (by
        rw [proj_lift]
        exact hq.1.2))
    have h2 := cylinderRotor_eq (G.isOverSphere hG) h.isIdentification (a := 0)
      (r := fun q : ConeManifold D => q) (fun p _ => Prod.ext (add_zero _).symm rfl) hx h1.2
    show (f (G.point.symm (G.point x)))⁻¹ * cylinderRotor T (fun q => q) (G.still D (t, x)) =
      ((sphereRotor G.frame G.point (G.point.symm (G.point x)))⁻¹ *
        f (G.point.symm (G.point x)))⁻¹
    rw [G.point.symm_apply_apply, mul_inv_rev, inv_inv, h2]

/-- The isotropy acts on the fibres over the surface. -/
private theorem isTwistedAt (hf : G.IsMarkedBy w f) {q : ConeManifold D} (hq : q ∈ D.zeros) :
    F.IsTwistedAt q := by
  obtain ⟨t, y⟩ := q
  obtain ⟨x, rfl⟩ := G.point.surjective y
  by_cases hx : G.point x ∈ G.region
  · have hx' : (t, x) ∈ (G.still D).source := ⟨mem_univ _, mem_univ _, hx⟩
    refine h.agreesAlong_still.isCovered.symm.isTwistedAt ((G.still D).map_source hx') ?_
    have h1 := (hf.isMarked.isTwistedAt ((mem_zeros_iff h hx).1 hq)).cylinder t
    rwa [← (G.still D).left_inv hx'] at h1
  · have h1 := ConeManifold.isTwistedAt_selfDualAlgebra T hq
    have h2 := h.agreesAlong.isCovered.isTwistedAt (x := ((t, G.point x) : ConeManifold D))
      (fun h => hx (G.core_subset h.2))
    exact h2 h1

end

/-- **The bundle of a surface on a marked ground** is marked by the line times the arc. -/
theorem Ground.IsTotal.isMarked (h : G.IsTotal F) (hG : G.base = sphereFrame)
    (hf : G.IsMarkedBy w f) : F.IsMarked (univ ×ˢ w : Set (ℝ × _))
      (Sum.elim (fun _ : Unit => (univ ×ˢ (G.region \ w) : Set (ℝ × _)) \ D.zeros)
        fun _ : Unit => (univ ×ˢ G.coreᶜ : Set (ℝ × _)) \ D.zeros)
      (Sum.elim (fun _ q => f (G.point.symm q.2)) fun _ => cylinderRotor T fun q => q) := by
  have hs := ConeManifold.singularSet_eq (D := D)
  refine ⟨?_, fun {q} hq => isTwistedAt h hf (hs.le hq), fun {q} hq hq' => ?_⟩
  · have h1 : (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ univ ×ˢ w)ᶜ =
        ((univ ×ˢ (G.region \ w) : Set (ℝ × _)) \ D.zeros) ∪
          ((univ ×ˢ G.coreᶜ : Set (ℝ × _)) \ D.zeros) := by
      rw [hs]
      ext q
      refine ⟨fun hq => ?_, ?_⟩
      · by_cases hc : q.2 ∈ G.core
        · exact .inl ⟨⟨mem_univ _, G.core_subset hc, fun h => hq (.inr ⟨mem_univ _, h⟩)⟩,
            fun h => hq (.inl h)⟩
        · exact .inr ⟨⟨mem_univ _, hc⟩, fun h => hq (.inl h)⟩
      · rintro (hq | hq) (h | h)
        exacts [hq.2 h, hq.1.2.2 h.2, hq.2 h, hq.1.2 (hf.subset_core h.2)]
    rw [h1]
    have h2 := hf.isMarked.isUnitLift.cylinder.image h.agreesAlong_still
    rw [image_still h] at h2
    exact h2.sum (isUnitLift_cylinderRotor h hG) fun _ _ => continuousOn_inv_mul h hG hf
  · rw [hs] at hq'
    obtain ⟨t, y⟩ := q
    obtain ⟨x, rfl⟩ := G.point.surjective y
    have hx : G.point x ∈ G.region := G.core_subset (hf.subset_core hq.2)
    have h1 := ((hf.isMarked.isOddAt hq.2 (mt (mem_zeros_iff h hx).2 hq')).cylinder t).image
      h.agreesAlong_still ⟨mem_univ _, mem_univ _, hx⟩
    rw [image_still h] at h1
    exact .of_comp (e := Sum.inl) h1

end FurtherProofs.Orbifold
