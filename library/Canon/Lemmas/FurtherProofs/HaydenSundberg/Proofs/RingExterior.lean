/-
The exterior of a knot with its rings in the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Manifold3.FillingInterior
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistComplement
import Canon.Manifold.Orientation.Sphere
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# The exterior of a knot with its rings

Let a knot in the 3-sphere avoid the circles of sites.  The exterior of the knot and the circles is
a compact orientable smooth manifold bounded by tori, with the complement as interior.  The twist
carries it into the complement of the twisted knot.  This map is onto on fundamental groups, and the
slopes of the filling that gives the exterior of the twisted knot contract.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsTwistTubes.exteriorTwist`: the twist from the exterior to the
  complement of the twisted knot.

## Main results

* `FurtherProofs.HaydenSundberg.IsTwistTubes.exists_boundaryTori`
* `FurtherProofs.HaydenSundberg.IsTwistTubes.isDehnFilling_curve`
* `FurtherProofs.HaydenSundberg.IsTwistTubes.surjective_map_exteriorTwist`
* `FurtherProofs.HaydenSundberg.IsTwistTubes.nullhomotopic_exteriorTwist`
-/

noncomputable section

open Set Metric Topology Function
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- The complement of a link is homeomorphic to the exterior less its boundary. -/
theorem nonempty_homeomorph_compl_boundary {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) : Nonempty (L.complement ≃ₜ ↥(TopManifold.boundary 3 T.exterior)ᶜ) := by
  obtain ⟨e⟩ := T.nonempty_complement_homeomorph_interior_exterior
  have h : Subtype.val '' (TopManifold.boundary 3 T.exterior)ᶜ = interior T.exterior := by
    rw [T.boundary_exterior, T.interior_exterior, ← T.exterior_inter_closedTube]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ hx
      exact hy ⟨y.2, hx⟩
    · exact fun hx => ⟨⟨x, fun h => hx (T.closedTube_eq ▸ .inl h)⟩, fun h => hx h.2, rfl⟩
  exact ⟨e.trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)).symm⟩

/-- The exterior of a link in the 3-sphere is an orientable smooth manifold. -/
theorem exists_orientableAtlas {n : ℕ} {L : Knot.Link (𝓡 3) SphereThree n} (T : Knot.Tube L) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) T.exterior) (_ : IsManifold (𝓡∂ 3) ∞ T.exterior),
      Manifold.IsOrientableB (𝓡∂ 3) T.exterior := by
  classical
  obtain ⟨cs, hM, hval, hret⟩ := T.exists_linkExteriorAtlas
  refine ⟨cs, hM, Manifold.IsOrientableB.of_bijective_mfderiv ⟨Manifold.sphereOrientation 3⟩
    (hval.of_le (by simp)) fun x => ?_⟩
  let r : SphereThree → T.exterior := fun y => if h : y ∈ T.exterior then ⟨y, h⟩ else x
  have hr : ∀ z : T.exterior, r z = z := fun z => dif_pos z.2
  have h := (((hret r hr x x.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp x
    ((hval x).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    fun z _ => z.2).hasMFDerivAt Filter.univ_mem
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : T.exterior → SphereThree) x
  have hinj : Injective A := LeftInverse.injective fun v => DFunLike.congr_fun
    (hasMFDerivAt_unique h ((hasMFDerivAt_id x).congr_of_eventuallyEq (.of_forall hr))) v
  have hb : Bijective A := ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hinj⟩
  exact hb

namespace IsTwistTubes

variable {r : ℕ} {κ : Fin r → ℂ × ℝ → SphereThree} {K : Knot.Link (𝓡 3) SphereThree 1}
  {T : Knot.Tube K} {s : ℝ} (h : IsTwistTubes κ (T.circleTube 0) s)
  (hK : Disjoint K.carrier (twistCircles κ))
include h hK

/-- The exterior of a knot in the 3-sphere and the circles of the sites is a smooth orientable
manifold, with the tori about the knot and the circles as boundary tori. -/
theorem exists_boundaryTori :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (twistExterior κ (T.circleTube 0) s))
      (_ : IsManifold (𝓡∂ 3) ∞ (twistExterior κ (T.circleTube 0) s))
      (B : Manifold3.BoundaryTori (twistExterior κ (T.circleTube 0) s) (r + 1)),
      Manifold.IsOrientableB (𝓡∂ 3) (twistExterior κ (T.circleTube 0) s) ∧ B.torus = h.torus := by
  have ha := exists_orientableAtlas (h.ringTube hK)
  rw [h.exterior_ringTube hK] at ha
  obtain ⟨cs, hM, o⟩ := ha
  refine ⟨cs, hM, ⟨h.torus, fun i => ?_, fun i j hij => ?_, ?_⟩, o, rfl⟩
  · refine (Continuous.isClosedEmbedding (Continuous.subtype_mk
      (h.isOpenEmbedding.continuous.comp (by fun_prop)) _) fun p q e => ?_).isEmbedding
    have e' := h.injective (congrArg Subtype.val e)
    simp only [Prod.mk.injEq, true_and] at e'
    exact Prod.ext (Circle.ext e'.2) e'.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    exact hij (congrArg Prod.fst (h.injective (congrArg Subtype.val e))).symm
  · exact h.iUnion_range_torus.trans TopManifold.boundary_eq_modelBoundary

/-- The complement of the knot and the circles is homeomorphic to the exterior less its boundary. -/
theorem nonempty_homeomorph_interior
    [ChartedSpace (EuclideanHalfSpace 3) (twistExterior κ (T.circleTube 0) s)] :
    Nonempty ((ringLink h.isTwistSites hK).complement ≃ₜ
      (𝓡∂ 3).interior (twistExterior κ (T.circleTube 0) s)) := by
  have e := nonempty_homeomorph_compl_boundary (h.ringTube hK)
  rw [h.exterior_ringTube hK, TopManifold.boundary_eq_modelBoundary,
    ModelWithCorners.compl_boundary] at e
  exact e

/-- The complement of the twisted knot is homeomorphic to the exterior less its boundary. -/
theorem nonempty_homeomorph_compl_boundary_twistedExterior (n : Fin r → ℤ) :
    Nonempty ((twistedLink h.isTwistSites hK n).complement ≃ₜ
      ↥(TopManifold.boundary 3 (twistedExterior κ (T.circleTube 0) n))ᶜ) := by
  have e := nonempty_homeomorph_compl_boundary (h.twistedTube hK n)
  rwa [h.exterior_twistedTube hK] at e

/-- The exterior lies in the complement. -/
theorem mem_complement_of_mem_twistExterior {x : SphereThree}
    (hx : x ∈ twistExterior κ (T.circleTube 0) s) :
    x ∈ (ringLink h.isTwistSites hK).complement :=
  (h.ringTube hK).exterior_subset_coe_complement ((h.exterior_ringTube hK).symm ▸ hx)

/-- The twist from the exterior of the knot and the circles to the complement of the twisted
knot. -/
def exteriorTwist (n : Fin r → ℤ) :
    C(twistExterior κ (T.circleTube 0) s, (twistedLink h.isTwistSites hK n).complement) :=
  (twistComplement h.isTwistSites hK n).comp
    ⟨fun x => ⟨x, h.mem_complement_of_mem_twistExterior hK x.2⟩,
      continuous_subtype_val.subtype_mk _⟩

@[simp] theorem coe_exteriorTwist (n : Fin r → ℤ) (x : twistExterior κ (T.circleTube 0) s) :
    (h.exteriorTwist hK n x : SphereThree) = twist κ n x := rfl

/-- The inclusion of the exterior in the complement is bijective on fundamental groups. -/
theorem bijective_map_inclusion (x : twistExterior κ (T.circleTube 0) s) :
    Bijective (FundamentalGroup.map (⟨fun x => ⟨x, h.mem_complement_of_mem_twistExterior hK x.2⟩,
      continuous_subtype_val.subtype_mk _⟩ :
        C(twistExterior κ (T.circleTube 0) s, (ringLink h.isTwistSites hK).complement)) x) := by
  have key : ∀ (E : Set SphereThree) (hE : (h.ringTube hK).exterior = E)
      (hs : ∀ x ∈ E, x ∈ (ringLink h.isTwistSites hK).complement) (x : E),
      Bijective (FundamentalGroup.map (⟨fun x => ⟨x, hs x x.2⟩,
        continuous_subtype_val.subtype_mk _⟩ :
          C(E, (ringLink h.isTwistSites hK).complement)) x) := by
    rintro E rfl hs x
    exact FundamentalGroup.map_bijective_of_homotopyEquiv (h.ringTube hK).exteriorHomotopyEquiv x
  exact key _ (h.exterior_ringTube hK) _ x

omit hK in
/-- The exterior is compact. -/
theorem compactSpace_twistExterior : CompactSpace (twistExterior κ (T.circleTube 0) s) :=
  isCompact_iff_compactSpace.1 (h.isOpenEmbedding.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.isCompact

/-- Every loop off the twisted knot comes from the interior of the exterior. -/
theorem surjective_map_exteriorTwist
    [ChartedSpace (EuclideanHalfSpace 3) (twistExterior κ (T.circleTube 0) s)]
    [IsManifold (𝓡∂ 3) ∞ (twistExterior κ (T.circleTube 0) s)] (n : Fin r → ℤ)
    (x : (𝓡∂ 3).interior (twistExterior κ (T.circleTube 0) s)) :
    Surjective (FundamentalGroup.map ((h.exteriorTwist hK n).comp
      ⟨Subtype.val, continuous_subtype_val⟩) x) := by
  have := h.compactSpace_twistExterior
  have : SimplyConnectedSpace SphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T'⟩ := Knot.Tube.nonempty_sphere
    (ringLink h.isTwistSites (disjoint_carrier_twistedLink h.isTwistSites hK n))
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3)
    (F := twistExterior κ (T.circleTube 0) s)
  rw [show ⟨Subtype.val, continuous_subtype_val⟩ = e.toFun from (ContinuousMap.ext he).symm]
  intro g
  obtain ⟨g, rfl⟩ := surjective_map_twistComplement h.isTwistSites hK n T' _ g
  obtain ⟨g, rfl⟩ := (h.bijective_map_inclusion hK (e.toFun x)).2 g
  obtain ⟨g, rfl⟩ := (FundamentalGroup.map_bijective_of_homotopyEquiv e x).2 g
  refine ⟨g, ?_⟩
  induction g using Quotient.inductionOn with | _ l => rfl

/-- **The slopes contract.**  The curve that runs once about the `i`-th circle and `n i` times
along it contracts in the complement of the twisted knot. -/
theorem nullhomotopic_exteriorTwist (n : Fin r → ℤ) (i : Fin r) (c : C(Circle,
    twistExterior κ (T.circleTube 0) s)) (hc : ∀ u, c u = h.torus i.succ (u, u ^ n i)) :
    ((h.exteriorTwist hK n).comp c).Nullhomotopic := by
  obtain ⟨g, -, hg, -, -, -, -, hm⟩ := h.isDehnFillingGluing n
  have hmem : ∀ y ∈ twistedExterior κ (T.circleTube 0) n,
      y ∈ (twistedLink h.isTwistSites hK n).complement := fun y hy =>
    (h.twistedTube hK n).exterior_subset_coe_complement ((h.exterior_twistedTube hK n).symm ▸ hy)
  refine ContinuousMap.nullhomotopic_of_extends_closedBall _
    ⟨fun z => ⟨g i (z, 1), hmem _ (g i (z, 1)).2⟩, ?_⟩ fun u => Subtype.ext ?_
  · exact (continuous_subtype_val.comp ((hg i).continuous.comp (by fun_prop))).subtype_mk _
  · exact (congrArg Subtype.val (hm i u)).trans 
      (congrArg (fun x : twistExterior κ (T.circleTube 0) s => twist κ n x.1) (hc u).symm)

omit hK in
/-- **The exterior of the twisted knot as a Dehn filling**, in terms of the boundary tori: the tori
about the circles are filled along the curves with coefficients `(1, n i)`. -/
theorem isDehnFilling_curve_succ
    [ChartedSpace (EuclideanHalfSpace 3) (twistExterior κ (T.circleTube 0) s)]
    {B : Manifold3.BoundaryTori (twistExterior κ (T.circleTube 0) s) (r + 1)}
    (hB : B.torus = h.torus) (n : Fin r → ℤ) :
    Manifold3.IsDehnFilling (twistExterior κ (T.circleTube 0) s)
      (fun i : Fin r => range (B.torus i.succ)) (fun i => B.curve i.succ 1 (n i))
      (twistedExterior κ (T.circleTube 0) n) := by
  have hc : (fun i => B.curve i.succ 1 (n i)) = fun i u => h.torus i.succ (u, u ^ n i) := by
    funext i u
    rw [Manifold3.BoundaryTori.curve, hB, zpow_one]
  rw [hc, hB]
  exact h.isDehnFilling n

omit hK in
/-- The filling in terms of the set of tori that are filled. -/
theorem isDehnFilling_curve
    [ChartedSpace (EuclideanHalfSpace 3) (twistExterior κ (T.circleTube 0) s)]
    {B : Manifold3.BoundaryTori (twistExterior κ (T.circleTube 0) s) (r + 1)}
    (hB : B.torus = h.torus) {n : Fin r → ℤ} {d : Fin (r + 1) → ℤ × ℤ}
    (hd : ∀ i : Fin r, d i.succ = (1, n i)) :
    Manifold3.IsDehnFilling (twistExterior κ (T.circleTube 0) s)
      (fun i : ({0}ᶜ : Set (Fin (r + 1))) => range (B.torus i))
      (fun i : ({0}ᶜ : Set (Fin (r + 1))) => B.curve i (d i).1 (d i).2)
      (twistedExterior κ (T.circleTube 0) n) := by
  let σ : Fin r ≃ ({0}ᶜ : Set (Fin (r + 1))) := Equiv.ofBijective
    (fun i => ⟨i.succ, Fin.succ_ne_zero i⟩)
    ⟨fun i j e => Fin.succ_injective r (congrArg Subtype.val e),
      fun i => (Fin.exists_succ_eq.2 i.2).imp fun j hj => Subtype.ext hj⟩
  refine (Manifold3.isDehnFilling_comp_equiv_iff σ).1 ?_
  have hc : ∀ i, B.curve (σ i) (d (σ i)).1 (d (σ i)).2 = B.curve i.succ 1 (n i) := fun i => by
    show B.curve i.succ (d i.succ).1 (d i.succ).2 = _
    rw [hd]
  simp only [hc]
  exact h.isDehnFilling_curve_succ hB n

end IsTwistTubes

end FurtherProofs.HaydenSundberg

end
