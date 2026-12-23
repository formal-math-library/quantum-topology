/-
The JSJ decomposition of the exterior of a cable of the trefoil.
-/
import Canon.Knot.Cable
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Hyperbolic.CentraliserSquares
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TrefoilBoundaryTorus
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableGroup
import Canon.Lemmas.FurtherTheorems.GraphKnot.CableGroup
import Canon.Lemmas.FurtherTheorems.GraphKnot.TrefoilGroup
import Canon.Manifold3.JSJDecomposition

/-!
# A cable of the trefoil

Let `C` be the curve of type `(3, 2)` on the boundary of the untwisted tube of the trefoil, which is
the `(15, 2)`-cable.  The JSJ decomposition of the exterior of `C` consists of one torus, the one
about the trefoil, and both pieces are Seifert fibred.  The exterior itself is not, since its group
has no centre, and it is not hyperbolic either, since it contains the group of the trefoil.

## Main results

* `FurtherTheorems.GraphKnot.isEmpty_seifertFibration_cableTube`
* `FurtherTheorems.GraphKnot.isJSJDecomposition_companionTorus`
* `FurtherTheorems.GraphKnot.exists_isCable_isJSJDecomposition`: the example, in short.
-/

open Set Topology Metric FundamentalGroup Manifold3 Monoid
open Knot.TorusKnotTube (tube)
open FurtherProofs.GraphManifold (cableTube)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphKnot

variable {h : Int.gcd 2 3 = 1} {C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {κ : ℝ} {u v : ℤ}

/-- The group of a cable of the trefoil is that of the trefoil with a root of the slope. -/
private theorem exists_isCablePushout (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C) :
    ∃ c, Alexander.IsCablePushout (FundamentalGroup.map hC.outerPush ((tube 2 3 h 0).basePoint 0))
      c ((tube 2 3 h 0).meridianClass 0 ^ (3 : ℤ) * (tube 2 3 h 0).parallelClass 0 ^ (2 : ℤ)) 2 :=
  (hC.exists_pushout two_pos).imp fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩

/-- No power of the slope is central in the group of the trefoil. -/
private theorem eq_zero_of_mem_center {k : ℤ} (hk : ((tube 2 3 h 0).meridianClass 0 ^ (3 : ℤ) *
    (tube 2 3 h 0).parallelClass 0 ^ (2 : ℤ)) ^ k ∈ Subgroup.center (FundamentalGroup
      (Knot.torusKnot 2 3 h).complement ((tube 2 3 h 0).basePoint 0))) : k = 0 := by
  obtain ⟨Θ, hl, i, j, hi, hj, hm⟩ := exists_mulEquiv_two_three h
  exact eq_zero_of_forall_commute Θ hl hi hj hm three_ne_zero fun g =>
    (Subgroup.mem_center_iff.1 hk g).symm

/-- The slope has infinite order in the group of the trefoil. -/
private theorem not_isOfFinOrder_slope : ¬ IsOfFinOrder ((tube 2 3 h 0).meridianClass 0 ^ (3 : ℤ) *
    (tube 2 3 h 0).parallelClass 0 ^ (2 : ℤ)) := fun hf => by
  obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1 hf
  exact hk (eq_zero_of_mem_center (h1 ▸ Subgroup.one_mem _))

/-- The group of the trefoil embeds in that of its cable. -/
theorem injective_map_outerPush (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C) :
    Function.Injective (FundamentalGroup.map hC.outerPush ((tube 2 3 h 0).basePoint 0)) := by
  obtain ⟨c, hc⟩ := exists_isCablePushout hC
  exact hc.injective not_isOfFinOrder_slope two_ne_zero

/-- The boundary torus of the exterior of a cable of the trefoil is injective on fundamental
groups. -/
theorem isPi1Injective_boundary_cableTube (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C)
    (huv : 2 * v - 3 * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    IsPi1Injective (TopManifold.boundary 3 ↥(cableTube hC huv h0 h1).exterior) := by
  obtain ⟨Θ, hl, -⟩ := exists_mulEquiv_two_three h
  obtain ⟨c, hc⟩ := exists_isCablePushout hC
  let A : Fin 2 → Type := fun i => Multiplicative (ZMod (![3, 2] i))
  obtain ⟨f, hf, g, hg⟩ : ∃ f : FundamentalGroup (Knot.torusKnot 2 3 h).complement
      ((tube 2 3 h 0).basePoint 0) →* A 0, f ((tube 2 3 h 0).parallelClass 0) = 1 ∧ ∃ g, f g ≠ 1 :=
    exists_monoidHom_zmod_three Θ hl
  have hA : ∀ a : A 0, a ^ (3 : ℤ) = 1 :=
    (by decide : ∀ a : Multiplicative (ZMod 3), a ^ (3 : ℤ) = 1)
  obtain ⟨x, hx, hx'⟩ : ∃ x : A 1, x ^ (2 : ℤ) = 1 ∧ x ≠ 1 :=
    (by decide : ∃ x : Multiplicative (ZMod 2), x ^ (2 : ℤ) = 1 ∧ x ≠ 1)
  obtain ⟨F, hF, hFc⟩ := hc.exists_hom (CoprodI A) (CoprodI.of.comp f) (CoprodI.of x) (by
    rw [← map_zpow, hx, map_one, MonoidHom.comp_apply, map_mul, map_zpow, map_zpow, hf, hA,
      one_zpow, mul_one, map_one])
  obtain ⟨δ, hδ⟩ := exists_path_map_torusLoop hC huv h0 h1
  -- the parallel of the cable is the slope
  let E := (MulEquiv.ofBijective _ ((cableTube hC huv h0 h1).map_exteriorInclusion_bijective
    (boundaryMap (cableTube hC huv h0 h1) (Circle.exp 0, Circle.exp 0)))).trans
      (fundamentalGroupMulEquivOfPath δ)
  have hE : E (FundamentalGroup.map (boundaryMap (cableTube hC huv h0 h1)) _ (fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 1 0)))) = c ^ (2 : ℤ) :=
    hδ.trans hc.rel
  refine isPi1Injective_boundary_of_coprodI _ (F.comp E.toMonoidHom) ?_ (fun l => ?_) fun hfin => ?_
  · refine (congrArg F hE).trans ?_
    rw [map_zpow, hFc, ← map_zpow, hx, map_one]
  · revert l
    refine Fin.forall_fin_two.2 ⟨⟨E.symm (FundamentalGroup.map hC.outerPush _ g), ?_⟩, E.symm c, ?_⟩
    · show CoprodI.lift _ (F (E (E.symm _))) ≠ 1
      rw [E.apply_symm_apply, ← MonoidHom.comp_apply F, hF, MonoidHom.comp_apply, CoprodI.lift_of,
        Pi.mulSingle_eq_same]
      exact hg
    · show CoprodI.lift _ (F (E (E.symm _))) ≠ 1
      rw [E.apply_symm_apply, hFc, CoprodI.lift_of, Pi.mulSingle_eq_same]
      exact hx'
  · have h2 := E.toMonoidHom.isOfFinOrder hfin
    rw [show E.toMonoidHom _ = _ from hE, ← hc.rel] at h2
    exact not_isOfFinOrder_slope ((injective_map_outerPush hC).isOfFinOrder_iff.1 h2)

/-- **The exterior of a cable of the trefoil is not Seifert fibred**: the group has no centre. -/
theorem isEmpty_seifertFibration_cableTube (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C)
    (huv : 2 * v - 3 * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    IsEmpty (SeifertFibration ↥(cableTube hC huv h0 h1).exterior) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨x, d, hd, hdc⟩ := exists_ne_one_forall_mul_comm _ S
    (isPi1Injective_boundary_cableTube hC huv h0 h1)
  have := C.pathConnectedSpace_complement_knot
  obtain ⟨c, hc⟩ := exists_isCablePushout hC
  let E : FundamentalGroup ↥(cableTube hC huv h0 h1).exterior x ≃*
      FundamentalGroup C.complement (hC.outerPush ((tube 2 3 h 0).basePoint 0)) :=
    (mulEquivOfHomotopyEquiv (cableTube hC huv h0 h1).exteriorHomotopyEquiv x).trans
      (fundamentalGroupMulEquivOfPathConnected _ _)
  have hE : E d ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun g => by
    obtain ⟨g, rfl⟩ := E.surjective g
    rw [← map_mul, ← map_mul, hdc]
  obtain ⟨k, hk, hkc⟩ := hc.exists_zpow_eq_of_mem_center not_isOfFinOrder_slope (by norm_num)
    (fun htop => one_ne_zero (α := ℤ) (eq_zero_of_mem_center (Subgroup.mem_center_iff.2 fun g => by
      obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.1 (htop ▸ Subgroup.mem_top g)
      rw [zpow_one]
      exact (Commute.refl _).zpow_left r))) hE
  rw [eq_zero_of_mem_center hkc, zpow_zero, map_one] at hk
  exact hd (E.map_eq_one_iff.1 hk)

/-- **The complement of a cable of the trefoil is not hyperbolic**: the group of the trefoil is not
commutative and has a centre. -/
theorem isEmpty_completeStructure_complement (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C) :
    IsEmpty (Hyperbolic.CompleteStructure ↥C.complement) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨Θ, hl, -⟩ := exists_mulEquiv_two_three h
  obtain ⟨a, b, hab⟩ := exists_not_commute_mul_self Θ
  have hinj := injective_map_outerPush hC
  have hcomm := fun g => (commute_of_eq_sq Θ hl g).map
    (FundamentalGroup.map hC.outerPush ((tube 2 3 h 0).basePoint 0))
  refine hab (hinj ?_)
  simp only [map_mul]
  exact (S.fundamentalGroup_mul_self_comm
    (fun h => ne_one_of_eq_sq Θ hl (hinj (h.trans (map_one _).symm))) (hcomm a) (hcomm b)).eq

/-- The torus about the trefoil is injective on fundamental groups in the exterior of the cable. -/
theorem isPi1Injective_companionTorus (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C)
    (huv : 2 * v - 3 * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    IsPi1Injective (range (companionTorus hC huv h0 h1)) := by
  have := (Knot.torusKnot 2 3 h).pathConnectedSpace_complement_knot
  let b := (tube 2 3 h 0).exteriorInclusion.comp (boundaryMap (tube 2 3 h 0))
  refine isPi1Injective_range (companionTorus_injective hC huv h0 h1) (p := 1) fun α β hαβ => ?_
  have hb : Function.Injective (FundamentalGroup.map b 1) := fun α β h' =>
    injective_map_boundaryMap _
      (Knot.TorusKnotTube.isPi1Injective_boundary_exterior_two_three h 0) 1
        (((tube 2 3 h 0).map_exteriorInclusion_bijective _).1
          ((map_comp_apply _ _ _ _).symm.trans (h'.trans (map_comp_apply _ _ _ _))))
  have ho := FundamentalGroup.map_injective_of_pathConnectedSpace hC.outerPush
    (injective_map_outerPush hC) (b 1)
  have hcomp : hC.outerPush.comp b =
      (cableTube hC huv h0 h1).exteriorInclusion.comp (companionTorus hC huv h0 h1) :=
    ContinuousMap.ext fun x => Subtype.ext ((tube 2 3 h 0).shrink_scale_two_torus _ x.2)
  have key : ∀ g : C(Circle × Circle, C.complement),
      g = (cableTube hC huv h0 h1).exteriorInclusion.comp (companionTorus hC huv h0 h1) →
        FundamentalGroup.map g 1 α = FundamentalGroup.map g 1 β := by
    rintro _ rfl
    rw [map_comp_apply, map_comp_apply, hαβ]
  exact hb (ho ((map_comp_apply _ _ _ _).symm.trans
    ((key _ hcomp).trans (map_comp_apply _ _ _ _))))

/-- **The JSJ decomposition of a cable of the trefoil**: the torus about the trefoil cuts the
exterior into two Seifert fibred pieces. -/
theorem isJSJDecomposition_companionTorus (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C)
    (huv : 2 * v - 3 * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    IsJSJDecomposition {range (companionTorus hC huv h0 h1)} ∧
      ∀ x ∉ range (companionTorus hC huv h0 h1), Nonempty (SeifertFibration
        ↥(connectedComponentIn (range (companionTorus hC huv h0 h1))ᶜ x)) := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_tube h two_ne_zero three_ne_zero
  have hpieces : ∀ x ∉ range (companionTorus hC huv h0 h1), Nonempty (SeifertFibration
      ↥(connectedComponentIn (range (companionTorus hC huv h0 h1))ᶜ x)) := fun x hx =>
    nonempty_seifertFibration_piece hC huv h0 h1 two_ne_zero S hS hx
  refine ⟨⟨⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_, fun x hx => Or.inl ?_⟩,
    fun 𝒮 h𝒮 => ?_⟩, hpieces⟩
  · rintro _ rfl
    have he : Nonempty (range (companionTorus hC huv h0 h1) ≃ₜ Circle × Circle) :=
      ⟨((companionTorus hC huv h0 h1).continuous.isClosedEmbedding
        (companionTorus_injective hC huv h0 h1)).isEmbedding.toHomeomorph.symm⟩
    obtain ⟨c, hc, hc0⟩ := exists_collar_companionTorus hC huv h0 h1
    refine ⟨he, ?_, (isPi1Injective_companionTorus hC huv h0 h1).isLoopContractible
      |>.isIncompressible_of_torus (cableTube hC huv h0 h1).isTopologicalManifold_exterior he⟩
    rw [← show (fun x => c (x, 0)) = companionTorus hC huv h0 h1 from funext hc0]
    exact isTwoSided_of_isOpenEmbedding_real_of_disjoint hc
      (TorusBoundary.disjoint_range_boundary hc)
  · rw [sUnion_singleton] at hx ⊢
    exact hpieces x hx
  · rw [ssubset_singleton_iff.1 h𝒮, isGeometricDecomposition_empty_iff_forall_connectedComponent]
    intro hgeo
    have := C.pathConnectedSpace_complement_knot
    have := (cableTube hC huv h0 h1).pathConnectedSpace_exterior
    rcases hgeo (companionTorus hC huv h0 h1 1) with hs | ⟨S', -⟩
    · rw [PreconnectedSpace.connectedComponent_eq_univ, nonempty_seifertFibration_univ_iff] at hs
      exact (isEmpty_seifertFibration_cableTube hC huv h0 h1).false hs.some
    · rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at S'
      obtain ⟨e⟩ := (cableTube hC huv h0 h1).nonempty_complement_homeomorph_interior_exterior
      refine (isEmpty_completeStructure_complement hC).false (S'.transport (e.trans
        ((cableTube hC huv h0 h1).isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr ?_)).symm))
      rw [(cableTube hC huv h0 h1).range_interior_exterior,
        (cableTube hC huv h0 h1).interior_exterior]

/-- The curve of type `(3, 2)` on the boundary of the untwisted tube of the trefoil is the
`(15, 2)`-cable: the parallel of this tube turns six times around the trefoil. -/
theorem isCable_of_isTorusCurve (hC : (tube 2 3 h 0).IsTorusCurve 3 2 C) :
    Knot.IsCable 15 2 (Knot.torusKnot 2 3 h) C := by
  refine ⟨tube 2 3 h (-(2 * 3)), Knot.TorusKnotTube.isZeroFramed_tube 2 3 h,
    Knot.TorusKnotTube.preservesOrientation_tube 2 3 h _, C, fun t => ?_, .refl _⟩
  have hb : Knot.TorusKnotTube.bend 2 3 0 (((2 : ℤ) : ℝ) * t,
        Complex.exp ((((3 : ℤ) : ℝ) * t : ℝ) * Complex.I)) =
      Knot.TorusKnotTube.bend 2 3 (-(2 * 3)) (((2 : ℤ) : ℝ) * t,
        Complex.exp ((((15 : ℤ) : ℝ) * t : ℝ) * Complex.I)) := by
    simp only [Knot.TorusKnotTube.bend, Knot.SphereTube.rho, Knot.SphereTube.twist,
      Complex.norm_exp_ofReal_mul_I, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hC t]
  refine Subtype.ext ?_
  rw [Knot.TorusKnotTube.coe_tube, Knot.TorusKnotTube.coe_tube, Knot.TorusKnotTube.tubeFun, hb]
  rfl

/-- **A knot whose exterior has a JSJ torus.**  The exterior of the `(15, 2)`-cable of the trefoil
is cut by one torus into Seifert fibred pieces, and it is not Seifert fibred itself. -/
theorem exists_isCable_isJSJDecomposition (h : Int.gcd 2 3 = 1) :
    ∃ C, Knot.IsCable 15 2 (Knot.torusKnot 2 3 h) C ∧ ∃ (T : Knot.Tube C) (S : Set ↥T.exterior),
      IsJSJDecomposition {S} ∧
        (∀ x ∉ S, Nonempty (SeifertFibration ↥(connectedComponentIn Sᶜ x))) ∧
          IsEmpty (SeifertFibration ↥T.exterior) := by
  have hC : (tube 2 3 h 0).IsTorusCurve 3 2 ((tube 2 3 h 0).torusKnot 0 3 2 1 one_ne_zero
    (Int.isCoprime_iff_gcd_eq_one.2 rfl)) := fun t => by
      rw [Knot.Tube.torusKnot_apply, one_mul]
  have huv : (2 : ℤ) * 2 - 3 * 1 = 1 := rfl
  obtain ⟨h1, h2⟩ := isJSJDecomposition_companionTorus hC huv one_half_pos one_half_lt_one
  exact ⟨_, isCable_of_isTorusCurve hC, _, _, h1, h2, isEmpty_seifertFibration_cableTube hC huv _ _⟩

end FurtherTheorems.GraphKnot

end
