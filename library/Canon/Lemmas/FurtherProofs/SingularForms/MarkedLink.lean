/-
Links on a marked ground.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.SingularForms.MarkedGround

/-!
# Links on a marked ground

The bundles of all links which stand on a marked ground in the 3-sphere are marked by the arc.

## Main definitions

* `FurtherProofs.Orbifold.Ground.liftSet`, `FurtherProofs.Orbifold.Ground.liftFrame`: the lifts
  of these bundles to the unit quaternions.

## Main result

* `FurtherProofs.Orbifold.Ground.IsLink.isMarked`
-/

open scoped Manifold Quaternion Topology
open Set Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N]

/-- The open sets over which the bundles of links on a ground that is marked by the arc `w` have
frames: the region without the arc, and the complement of the core. -/
def Ground.liftSet (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (q : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Unit ⊕ Unit → Set N :=
  Sum.elim (fun _ => q ⁻¹' (G.region \ w) \ singularSet (𝓡 3) N)
    fun _ => q ⁻¹' G.coreᶜ \ singularSet (𝓡 3) N

/-- The frames over these sets: those of the ground, and those of the functions and one-forms. -/
def Ground.liftFrame (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : G.Space → ℍ[ℝ])
    (S : MetricFrame (𝓡 3) N 3) (q : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Unit ⊕ Unit → N → ℍ[ℝ] :=
  Sum.elim (fun _ x => f (G.point.symm (q x))) fun _ => sphereRotor S q

variable {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : G.Space → ℍ[ℝ]}
  {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {B : QuaternionBundle S}
  {S' : MetricFrame (𝓡 3) N 3} {B' : QuaternionBundle S'}
  {q : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The bundle of a link on a marked ground** is marked by the arc. -/
theorem Ground.IsLink.isMarked (h : G.IsLink B) (hG : G.base = sphereFrame)
    (hf : G.IsMarkedBy w f)
    (hq : ∀ x, S'.AgreesAt S q x ∧ B'.AgreesAt B.toMetricBundle q x) :
    B'.IsMarked (q ⁻¹' w) (G.liftSet w q) (G.liftFrame f S' q) := by
  let j : OpenPartialHomeomorph N (ConeManifold C) := q.toOpenPartialHomeomorph
  have hj : B'.AgreesAlong B.toMetricBundle j := .of_forall fun x _ => (hq x).2
  have hjS : S'.IsIdentification S j := .of_forall fun x _ => (hq x).1
  have hr : S.IsOverSphere fun x => x := fun y hy =>
    ⟨ConeManifold.contMDiff_proj y, (hG ▸ h.isPositiveOver) y hy⟩
  have hreg {x : N} (hx : x ∉ singularSet (𝓡 3) N) : (lift x : Cover (𝓡 3) N) ∈ regular := by
    obtain ⟨e, he⟩ := hjS x trivial
    rw [← he.mem_regular_iff he.lift_mem_source, he.apply_lift, ConeManifold.mem_regular_iff,
      proj_lift, ← ConeManifold.singularSet_eq]
    exact mt he.mem_singularSet_iff.1 hx
  -- the region of the ground as a part of the orbifold
  let i : OpenPartialHomeomorph G.Space N := (G.part C).trans j.symm
  have hi : G.bundle.AgreesAlong B'.toMetricBundle i := h.agreesAlong_part.trans hj.symm
  have hqi (z : G.Space) : q (i z) = G.point z := q.apply_symm_apply _
  have hz (x : N) : G.point (G.point.symm (q x)) = q x := G.point.apply_symm_apply _
  have hiq (x : N) : i (G.point.symm (q x)) = x :=
    (congrArg q.symm (hz x)).trans (q.symm_apply_apply x)
  have his {z : G.Space} : z ∈ i.source ↔ G.point z ∈ G.region :=
    ⟨fun hz => hz.1.2, fun hz => ⟨⟨trivial, hz⟩, trivial⟩⟩
  have hsing {z : G.Space} (hz : G.point z ∈ G.region) :
      i z ∈ singularSet (𝓡 3) N ↔ z ∈ singularSet (𝓡 3) G.Space := by
    obtain ⟨e, he, -⟩ := hi.isPositive z (his.2 hz)
    exact he.mem_singularSet_iff
  have hV : i '' ((singularSet (𝓡 3) G.Space ∪ G.point ⁻¹' w)ᶜ ∩ i.source) =
      q ⁻¹' (G.region \ w) \ singularSet (𝓡 3) N := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
      have hz' := his.1 hzi
      exact ⟨(congrArg (· ∈ G.region \ w) (hqi z)).mpr ⟨hz', fun h1 => hz (.inr h1)⟩,
        fun h1 => hz (.inl ((hsing hz').1 h1))⟩
    · rintro ⟨⟨hx, hxw⟩, hxs⟩
      refine ⟨G.point.symm (q x), ⟨?_, his.2 ((hz x).symm ▸ hx)⟩, hiq x⟩
      rintro (h2 | h2)
      · exact hxs (hiq x ▸ (hsing ((hz x).symm ▸ hx)).2 h2)
      · exact hxw (hz x ▸ h2)
  have h1 := hf.isMarked.isUnitLift.image hi
  rw [hV] at h1
  have h2 : B'.IsUnitLift (q ⁻¹' G.coreᶜ \ singularSet (𝓡 3) N)
      (fun _ : Unit => q ⁻¹' G.coreᶜ \ singularSet (𝓡 3) N) fun _ => sphereRotor S' q := by
    have ho := (G.isClosed_core.isOpen_compl.preimage q.continuous).sdiff
      (isClosed_singularSet (I := 𝓡 3))
    refine ⟨fun _ => ho, iUnion_const _, fun _ => ⟨fun _ => norm_rotor _, fun x hx p => ?_⟩,
      fun _ _ => ?_⟩
    · have h3 : S.formAlgebra.IsSmoothAt
          (fun y => sphereRotor S (fun x => x) y * p * (sphereRotor S (fun x => x) y)⁻¹) (j x) := by
        refine hr.isSmoothAt ?_ p
        obtain ⟨e, he⟩ := hjS x trivial
        exact he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 (hreg hx.2)
      refine ((hj.isCovered.isSmoothAt_comp_iff trivial).2
        ((h.agreesAlong.isCovered.isSmoothAt_comp_iff hx.1).2 h3)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_singularSet.isOpen_compl.mem_nhds hx.2] with y hy
      exact congrArg (fun r => r * p * r⁻¹)
        (sphereRotor_eq hr hjS (r' := q) (fun _ _ => rfl) trivial (hreg hy)).symm
    · refine (continuousOn_const (c := 1)).congr fun x _ => inv_mul_cancel₀ ?_
      exact norm_ne_zero_iff.1 (by simp [sphereRotor, norm_rotor])
  have hzr {x : N} (hx : q x ∈ G.region) (hxc : q x ∉ G.core) :
      G.point (G.point.symm (q x)) ∈ G.region \ G.core := (hz x).symm ▸ ⟨hx, hxc⟩
  have hzs {x : N} (hx : q x ∈ G.region) (hxs : x ∉ singularSet (𝓡 3) N) :
      G.point.symm (q x) ∉ singularSet (𝓡 3) G.Space := fun h4 =>
    hxs (hiq x ▸ (hsing ((hz x).symm ▸ hx)).2 h4)
  have h3 := h1.sum h2 fun _ _ => by
    refine ((hf.continuousOn.comp (G.point.symm.continuous.comp q.continuous).continuousOn
      fun x hx => ⟨hzr hx.1.1.1 hx.2.1, hzs hx.1.1.1 hx.1.2⟩).inv₀ fun x hx => ?_).congr
        fun x hx => ?_
    · exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.1 (by simp [sphereRotor, norm_rotor])))
        (norm_ne_zero_iff.1 (by simp [(hf.isMarked.isUnitLift.isUnitFrame ()).1]))
    · have h4 := sphereRotor_eq hr h.isIdentification (r' := G.point) (fun _ _ => rfl)
        (x := G.point.symm (q x)) ⟨trivial, (hzr hx.1.1.1 hx.2.1).1⟩ ?_
      · have h5 := sphereRotor_eq hr hjS (r' := q) (fun _ _ => rfl) (x := x) trivial (hreg hx.1.2)
        have h6 := h5.symm.trans ((congrArg (sphereRotor S fun x => x) (hz x).symm).trans h4)
        have h7 (a b : ℍ[ℝ]) : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by rw [mul_inv_rev, inv_inv]
        exact (congrArg ((f (i.symm x))⁻¹ * ·) h6).trans (h7 _ _)
      · obtain ⟨e, he, -⟩ := hi.isPositive _ (his.2 ((hz x).symm ▸ hx.1.1.1))
        rw [← he.mem_regular_iff he.lift_mem_source, he.apply_lift, hiq]
        exact hreg hx.1.2
  refine ⟨?_, fun {x} hx => ?_, fun {x} hxw hx => ?_⟩
  · refine (congrArg (B'.IsUnitLift · _ _) (Set.ext fun x => ?_)).mp h3
    have h4 : q x ∈ w → q x ∈ G.core := fun h4 => hf.subset_core h4
    have h5 : q x ∈ G.core → q x ∈ G.region := fun h5 => G.core_subset h5
    simp only [mem_union, mem_sdiff, mem_preimage, mem_compl_iff]
    tauto
  · by_cases hxG : q x ∈ G.region
    · have h4 := hf.isMarked.isTwistedAt ((hsing ((hz x).symm ▸ hxG)).1 ((hiq x).symm ▸ hx))
      exact hi.symm.isCovered.isTwistedAt (hiq x ▸ i.map_source (his.2 ((hz x).symm ▸ hxG))) h4
    · refine hj.isCovered.isTwistedAt trivial (h.agreesAlong.isCovered.isTwistedAt
        (fun h4 => hxG (G.core_subset h4)) (S.isTwistedAt_formAlgebra ?_))
      obtain ⟨e, he⟩ := hjS x trivial
      exact he.mem_singularSet_iff.2 hx
  · have hxG : q x ∈ G.region := G.core_subset (hf.subset_core hxw)
    have h4 := (hf.isMarked.isOddAt (x := G.point.symm (q x))
      ((congrArg (· ∈ w) (hz x)).mpr hxw) (hzs hxG hx)).image hi (his.2 ((hz x).symm ▸ hxG))
    rw [hV, hiq] at h4
    exact .of_comp (e := Sum.inl) h4

end FurtherProofs.Orbifold
