/-
Unit circle steps between glued framed links, and the official blow-down of a presented 3-manifold.
-/
import Canon.Bridge.Proofs.Kirby.FennRourke
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Links2.Proofs.Kirby.GluedBy
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Published2.KirbyMoves.Presentation

/-!
# Unit circle steps are blow-downs of surgery presentations

The proofs say with `Canon.SpatialFramedLink.IsUnitCircleStep` that two framed links of `ℝ³`, with
maps that glue the results of surgery on them to one 3-manifold, differ by a horizontal unit circle
with framing `±1`, the other strands being twisted inside the cylinder over the circle. The official
`Published2.KirbyMoves.IsPresentedBlowDown` removes any unknot with framing `±1` from a surgery
presentation of an oriented 3-manifold, by the twists of the 3-sphere about the unknot.  Every unit
circle step of glued links is a blow-down of surgery presentations.  The converse, up to isotopies,
is in `Canon.Lemmas.Links2.Proofs.Kirby.BlowDownStep`.

## Main results

* `Published2.Links.Kirby.isPresentedBlowDown_of_isUnitCircleStep`
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Real Topology

namespace Published2.Links.Kirby

/-- The squared distance from the vertical axis, and the height. -/
def axisCoord (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (p 0 ^ 2 + p 1 ^ 2, p 2)

/-- Both coordinates are smooth. -/
theorem contDiff_axisCoord : ContDiff ℝ ∞ axisCoord :=
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i :=
    contDiff_euclidean.1 contDiff_id
  (((hc 0).pow 2).add ((hc 1).pow 2)).prodMk (hc 2)

/-- Rotations about the vertical axis keep both coordinates. -/
theorem axisCoord_rotateVertical (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisCoord (Canon.rotateVertical a p) = axisCoord p :=
  Prod.ext (Canon.rotateVertical_radius a p) (Canon.rotateVertical_apply_two a p)

/-- Bounded coordinates come from a bounded set. -/
theorem isCompact_preimage_axisCoord {L : Set (ℝ × ℝ)} (hL : IsCompact L) :
    IsCompact (axisCoord ⁻¹' L) := by
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  refine isCompact_of_isClosed_isBounded (hL.isClosed.preimage contDiff_axisCoord.continuous)
    ((isBounded_iff_subset_closedBall 0).2 ⟨R + R ^ 2 + 1, fun p hp => ?_⟩)
  have h := mem_closedBall_zero_iff.1 (hR hp)
  have h1 : p 0 ^ 2 + p 1 ^ 2 ≤ R := (le_abs_self _).trans ((norm_fst_le (axisCoord p)).trans h)
  have h2 : |p 2| ≤ R := (norm_snd_le (axisCoord p)).trans h
  have h3 : p 2 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le (p 2)]) ((le_abs_self _).trans h2)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h
  have h4 := _root_.Kirby.norm_sq_coords p
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg p, sq_nonneg (‖p‖ - 1)]

/-- The twists in the cylinder commute with the rotations about its axis. -/
theorem fullTwist_rotateVertical (m : ℤ) (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Canon.fullTwist m (Canon.rotateVertical a p) =
      Canon.rotateVertical a (Canon.fullTwist m p) := by
  by_cases h : p 0 ^ 2 + p 1 ^ 2 < 1
  · simp only [Canon.fullTwist, Canon.rotateVertical_radius, if_pos h,
      Canon.rotateVertical_apply_two, Canon.rotateVertical_rotateVertical, add_comm]
  · simp only [Canon.fullTwist, Canon.rotateVertical_radius, if_neg h]

/-- The gap between the two twists is the same before and after a twist. -/
theorem phaseGap_fullTwist (m k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    _root_.Kirby.phaseGap m (Canon.fullTwist k p) = _root_.Kirby.phaseGap m p := by
  unfold Canon.fullTwist
  split
  · exact _root_.Kirby.phaseGap_rotateVertical m _ p
  · rfl

/-- The inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stereoInv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Knot.stereoInv := fun x =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
    (.of_forall fun y => Knot.contMDiff_stereoInv y) (Knot.mfderiv_stereoInv_bijective x)

/-- **The two twists agree on a compact set after a diffeomorphism.**  On a compact set of `ℝ³` off
the wall of the cylinder, the full twists in the cylinder are the full twists of the sphere about
the great circle, preceded by a diffeomorphism of the sphere that fixes the wall. -/
theorem exists_diffeomorph_fullTwistSphere (m : ℤ) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hCw : Disjoint C Canon.twistWall) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
      (∀ p ∈ Canon.twistWall, ψ (Knot.stereoInv p) = Knot.stereoInv p) ∧
      ∀ p ∈ C, _root_.Kirby.fullTwistSphere m (ψ (Knot.stereoInv p)) =
        Knot.stereoInv (Canon.fullTwist m p) := by
  have hw : ∀ p, axisCoord p ∈ ({1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ↔ p ∈ Canon.twistWall := fun p => by
    simp only [axisCoord, mem_prod, mem_singleton_iff, mem_Icc, Canon.twistWall, mem_ofPred_eq,
      abs_le]
  obtain ⟨L, hL, hCL, hLw⟩ := exists_compact_between (hC.image contDiff_axisCoord.continuous)
    (isClosed_singleton.prod (isClosed_Icc (a := (-1 : ℝ)) (b := 1))).isOpen_compl
    (show axisCoord '' C ⊆ (({1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)ᶜ by
      rintro _ ⟨p, hp, rfl⟩ h
      exact disjoint_left.1 hCw hp ((hw p).1 h))
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ × ℝ)
    isOpen_interior.isClosed_compl (hC.image contDiff_axisCoord.continuous).isClosed
    (disjoint_left.2 fun x hx hx' => hx (hCL hx'))
  -- the angle: the gap, cut off near the wall and near infinity
  set u : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p => χ (axisCoord p) * _root_.Kirby.phaseGap m p with hu
  have hu0 : ∀ p, axisCoord p ∉ interior L → u p = 0 := fun p hp => by
    show χ (axisCoord p) * _ = 0
    rw [show χ (axisCoord p) = 0 from hχ0 hp, zero_mul]
  have hurot : ∀ a p, u (Canon.rotateVertical a p) = u p := fun a p => by
    simp only [hu, axisCoord_rotateVertical, _root_.Kirby.phaseGap_rotateVertical]
  have hus : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : axisCoord p ∈ L
    · exact (χ.contMDiff.contDiff.comp contDiff_axisCoord).contDiffAt.mul
        (_root_.Kirby.contDiffAt_phaseGap m fun h => hLw hp ((hw p).2 h))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hL.isClosed.isOpen_compl.preimage contDiff_axisCoord.continuous).mem_nhds hp]
        with q hq using hu0 q fun h => hq (interior_subset h)
  have hrot (ε : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Canon.rotateVertical (ε * q.1 * u q.2) q.2 := by
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 j := fun j =>
      (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
    have hθ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ε * q.1 * u q.2 :=
      (contDiff_const.mul contDiff_fst).mul (hus.comp contDiff_snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff,
      contDiff_euclidean]
    intro j
    fin_cases j
    · exact ((Real.contDiff_cos.comp hθ).mul (hc 0)).sub ((Real.contDiff_sin.comp hθ).mul (hc 1))
    · exact ((Real.contDiff_sin.comp hθ).mul (hc 0)).add ((Real.contDiff_cos.comp hθ).mul (hc 1))
    · exact hc 2
  have hinv (ε s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
      Canon.rotateVertical (ε * s * u (Canon.rotateVertical (-ε * s * u p) p))
        (Canon.rotateVertical (-ε * s * u p) p) = p := by
    rw [hurot, Canon.rotateVertical_rotateVertical]
    convert Canon.rotateVertical_zero p using 2
    ring
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, -⟩ := Manifold.exists_diffeomorph_family_implant
    (I := 𝓡 3) (J := 𝓡 3) Knot.stereoInv_injective isLocalDiffeomorph_stereoInv
    (isCompact_preimage_axisCoord hL)
    (k := fun s p => Canon.rotateVertical (-1 * s * u p) p)
    (l := fun s p => Canon.rotateVertical (1 * s * u p) p)
    (hrot (-1)) (hrot 1) (fun s p => by simpa using hinv (-1) s p) (fun s p => hinv 1 s p)
    (fun p => by simp) (fun s p hp => by
      rw [hu0 p fun h => hp (show axisCoord p ∈ L from interior_subset h), mul_zero,
        Canon.rotateVertical_zero])
  refine ⟨Ξ 1, Manifold.Orientation.preserves_of_diffeomorph_family _ Ξ hΞ
    (Diffeomorph.ext hΞ0) 1, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hΞq, hu0 p fun h => hLw (interior_subset h) ((hw p).2 hp), mul_zero,
      Canon.rotateVertical_zero]
  · have hpw : Canon.rotateVertical (-1 * 1 * u p) p ∉ Canon.twistWall := fun h =>
      disjoint_left.1 hCw hp ((_root_.Kirby.rotateVertical_mem_twistWall_iff _ p).1 h)
    refine Subtype.ext ?_
    rw [hΞq, _root_.Kirby.coe_fullTwistSphere,
      ← _root_.Kirby.stereoInv_gapRotation_fullTwist m hpw, _root_.Kirby.gapRotation,
      phaseGap_fullTwist, _root_.Kirby.phaseGap_rotateVertical, fullTwist_rotateVertical,
      Canon.rotateVertical_rotateVertical]
    congr 2
    convert Canon.rotateVertical_zero _ using 2
    show _ + -1 * 1 * (χ (axisCoord p) * _) = 0
    rw [show χ (axisCoord p) = 1 from hχ1 (mem_image_of_mem _ hp)]
    ring

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The image of a tube of a link of the 3-sphere under a diffeomorphism that fixes the link. -/
theorem exists_openTube_eq_image (T : Knot.Tube L)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg : ∀ i t, g (L i t) = L i t) :
    ∃ T' : Knot.Tube L, T'.openTube = g '' T.openTube :=
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) g x) := fun x =>
    ((g.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  ⟨(T.map g g.contMDiff g.injective hd).copy L fun i t => (hg i t).symm,
    T.openTube_map g g.contMDiff g.injective hd⟩

/-- A tube of a link of the 3-sphere can be chosen to contain a given point off the link. -/
theorem exists_mem_openTube (k : Fin n) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : ∀ i t, L i t ≠ y) : ∃ T : Knot.Tube L, y ∈ T.openTube := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere L
  have hc : ∀ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}, (∀ i t, L i t ≠ x) →
      x ∈ L.carrierᶜ := fun {x} hx h => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 h
    exact hx i t e
  obtain ⟨g, hg, hgL, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 3)
    L.complement.isOpen L.isPathConnected_compl_carrier_sphere.isConnected.isPreconnected
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (T.mem_complement k 0 (one_div_ne_zero (two_ne_zero (α := ℂ)))) (hc hy)
  obtain ⟨T', hT'⟩ := exists_openTube_eq_image T g fun i t => hgL _ fun h =>
    h (mem_iUnion.2 ⟨i, t, rfl⟩)
  exact ⟨T', hT' ▸ ⟨_, mem_iUnion.2 ⟨k, (0, 1 / 2), ⟨mem_univ _, by norm_num⟩, rfl⟩, hg⟩⟩

/-- Space squashed towards the horizontal plane by the factor `c`. -/
def squash (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, c * p 2]

/-- Squashing is smooth in the factor and the point. -/
theorem contDiff_squash : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => squash q.1 q.2 := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 j := fun j =>
    (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact hc 0
  · exact hc 1
  · exact contDiff_fst.mul (hc 2)

/-- Factors multiply. -/
theorem squash_squash (c d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    squash c (squash d p) = squash (c * d) p := by
  ext j
  fin_cases j <;> simp [squash, mul_assoc]

/-- The factor one moves nothing. -/
theorem squash_one (p : EuclideanSpace ℝ (Fin 3)) : squash 1 p = p := by
  ext j
  fin_cases j <;> simp [squash]

/-- Squashing is undone by the inverse factor. -/
theorem squash_inv_squash {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    squash c⁻¹ (squash c p) = p := by
  rw [squash_squash, inv_mul_cancel₀ hc.ne', squash_one]

/-- The differential of squashed space in the sphere is injective. -/
theorem injective_mfderiv_stereoInv_squash {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun p => Knot.stereoInv (squash c p)) p) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := squash c
      invFun := squash c⁻¹
      left_inv := squash_inv_squash hc
      right_inv := fun p => by simpa using squash_inv_squash (inv_pos.2 hc) p
      contMDiff_toFun := (contDiff_squash.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (contDiff_squash.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Knot.stereoInv ∘ e) p :=
    (e.isLocalDiffeomorph p).comp (𝓡 3) _ (isLocalDiffeomorph_stereoInv (e p))
  exact (h.mfderivToContinuousLinearEquiv (by simp)).injective

/-- Squashing keeps the wall of the cylinder inside itself. -/
theorem squash_mem_twistWall {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Canon.twistWall) : squash c p ∈ Canon.twistWall := by
  refine ⟨hp.1, ?_⟩
  show |c * p 2| ≤ 1
  rw [abs_mul, abs_of_nonneg hc.1]
  exact mul_le_one₀ hc.2 (abs_nonneg _) hp.2

/-- The wall of the cylinder is compact. -/
theorem isCompact_twistWall : IsCompact Canon.twistWall := by
  refine isCompact_of_isClosed_isBounded ?_
    ((isBounded_iff_subset_closedBall 0).2 ⟨2, fun p hp => ?_⟩)
  · have hc (i : Fin 3) : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := by fun_prop
    exact (isClosed_eq (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      (isClosed_le (hc 2).abs continuous_const)
  · have h := _root_.Kirby.norm_sq_coords p
    have h2 : p 2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hp.2
    rw [mem_closedBall_zero_iff]
    nlinarith [hp.1, norm_nonneg p]

/-- **A tube around the wall.**  Let one component of a link of the 3-sphere be the unit circle of
the horizontal plane of `ℝ³`, and let the others miss the wall of the cylinder over it.  If a tube
of the link contains the point at infinity, then some tube contains this point and the wall. -/
theorem exists_twistWall_subset_openTube {k : Fin n}
    (hk : ∀ t, L k t = Knot.stereoInv (Canon.HopfPair.horizontalCircle ((2 * π)⁻¹ * t)))
    (hw : ∀ i ≠ k, ∀ t, ∀ p ∈ Canon.twistWall, L i t ≠ Knot.stereoInv p) (T : Knot.Tube L)
    (hT : Knot.spherePole ∈ T.openTube) :
    ∃ T' : Knot.Tube L, Knot.spherePole ∈ T'.openTube ∧
      ∀ p ∈ Canon.twistWall, Knot.stereoInv p ∈ T'.openTube := by
  -- the circle lies in the tube, so the wall does after squashing it
  have hF : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => squash q.1 q.2 := contDiff_squash
  have h0 : ∀ p ∈ Canon.twistWall, Knot.stereoInv (squash 0 p) ∈ T.openTube := fun p hp => by
    obtain ⟨s, hs⟩ := (Canon.SurgeryExamples.range_horizontalCircle.symm ▸
      (show squash 0 p ∈ Canon.horizontalUnitCircle from ⟨hp.1, zero_mul _⟩) :
        squash 0 p ∈ range Canon.HopfPair.horizontalCircle)
    refine mem_iUnion.2 ⟨k, (2 * π * s, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, ?_⟩
    rw [T.core, hk, inv_mul_cancel_left₀ Real.two_pi_pos.ne', hs]
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, (∀ p ∈ Canon.twistWall, Knot.stereoInv (squash δ p) ∈
      T.openTube) ∧ 0 < δ ∧ δ < 1 := by
    have h := isCompact_twistWall.eventually_forall_of_forall_eventually
      (P := fun δ p => Knot.stereoInv (squash δ p) ∈ T.openTube) (x₀ := (0 : ℝ)) fun p hp =>
        ((Knot.continuous_stereoInv.comp hF.continuous).tendsto (0, p)).eventually
          (T.isOpen_openTube.mem_nhds (h0 p hp))
    exact ((h.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  -- the squashing is carried out by an isotopy of the sphere that fixes the other components
  let c : ℝ → ℝ := fun t => 1 - t * (1 - δ)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨show 0 < 1 - t * (1 - δ) by nlinarith [ht.1, ht.2],
      show 1 - t * (1 - δ) ≤ 1 by nlinarith [ht.1, ht.2]⟩
  let G : ℝ × EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => Knot.stereoInv (squash (c q.1) q.2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ G := by
    refine Knot.contMDiff_stereoInv.comp ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact hF.comp ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  have hGi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun p => G (t, p) := fun t ht p q h => by
    rw [← squash_inv_squash (hc t ht).1 p, ← squash_inv_squash (hc t ht).1 q,
      Knot.stereoInv_injective h]
  have hGd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun p => G (t, p)) p) := fun t ht p =>
    injective_mfderiv_stereoInv_squash (hc t ht).1 p
  obtain ⟨Φ, σ, -, -, -, ⟨C, -, hCW, hfix⟩, -, -, hσ, -, hΦ⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (E := EuclideanSpace ℝ (Fin 3)) (I' := 𝓡 3)
      (F := G) isOpen_univ hG.contMDiffOn isCompact_twistWall (subset_univ _)
      (fun t ht => (hGi t ht).injOn) (fun t ht p _ => hGd t ht p)
      (W := ({Knot.spherePole} ∪ ⋃ i ∈ ({k}ᶜ : Set (Fin n)), range (L i))ᶜ)
      (isClosed_singleton.union ((toFinite _).isClosed_biUnion fun i _ =>
        (L.isCompact_range_component i).isClosed)).isOpen_compl fun t ht p hp => by
          rintro (h | h)
          · exact Knot.stereoInv_ne_spherePole _ h
          · obtain ⟨i, hi, s, hs⟩ := mem_iUnion₂.1 h
            exact hw i hi s _ (squash_mem_twistWall ⟨(hc t ht).1.le, (hc t ht).2⟩ hp) hs
  have hΦw : ∀ p ∈ Canon.twistWall, Φ 1 (Knot.stereoInv p) = Knot.stereoInv (squash δ p) :=
    fun p hp => by
      have h := hΦ 1 p hp
      simp only [G, c, hσ, zero_mul, sub_zero, squash_one, one_mul, sub_sub_cancel] at h
      exact h
  have hΦL : ∀ i t, Φ 1 (L i t) = L i t := fun i t => by
    by_cases hi : i = k
    · subst hi
      have hp : Canon.HopfPair.horizontalCircle ((2 * π)⁻¹ * t) ∈ Canon.twistWall :=
        ⟨Real.cos_sq_add_sin_sq _, show |(0 : ℝ)| ≤ 1 by simp⟩
      rw [hk, hΦw _ hp]
      congr 1
      ext j
      fin_cases j <;> simp [squash, Canon.HopfPair.horizontalCircle]
    · exact hfix 1 _ fun h => hCW h (Or.inr (mem_biUnion (show i ∈ ({k}ᶜ : Set (Fin n)) from hi)
        (mem_range_self t)))
  obtain ⟨T', hT'⟩ := exists_openTube_eq_image T (Φ 1).symm fun i t => by
    conv_lhs => rw [← hΦL i t]
    exact (Φ 1).symm_apply_apply _
  refine ⟨T', hT' ▸ ⟨_, hT, ?_⟩, fun p hp => hT' ▸ ⟨_, hδ p hp, ?_⟩⟩
  · conv_lhs => rw [← hfix 1 Knot.spherePole fun h => hCW h (Or.inl rfl)]
    exact (Φ 1).symm_apply_apply _
  · rw [← hΦw p hp]
    exact (Φ 1).symm_apply_apply _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **An isotopy of space seen in a manifold.**  Let an open set of `ℝ³` be embedded in a
3-manifold by the map `q`, and let an ambient isotopy of `ℝ³` fix all points outside a compact
subset of the open set.  Then there is an isotopy of the manifold with compact support whose end
undoes the end of the given isotopy. -/
theorem exists_isCompactlySupportedIsotopy [T2Space M] {q : EuclideanSpace ℝ (Fin 3) → M}
    {W C : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q z) (hinj : InjOn q W)
    (hC : IsCompact C) (hCW : C ⊆ W) (φ : Canon.AmbientIsotopy)
    (hφ : ∀ s, ∀ x ∉ C, φ.toFun s x = x) :
    ∃ Ξ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) Ξ ∧
      ∀ p ∈ W, Ξ 1 (q (φ.toFun 1 p)) = q p := by
  have hφ' : ∀ s, ∀ x ∉ C, φ.invFun s x = x := fun s x hx => by
    conv_lhs => rw [← hφ s x hx]
    exact φ.left_inv s x
  have hm : ∀ s, ∀ z ∈ W, φ.toFun s z ∈ W := fun s z hz => by
    by_contra h
    have h1 : φ.toFun s (φ.toFun s z) = φ.toFun s z := hφ s _ fun h' => h (hCW h')
    have h2 := congrArg (φ.invFun s) h1
    rw [φ.left_inv, φ.left_inv] at h2
    rw [h2] at h
    exact h hz
  have hm' : ∀ s, ∀ z ∈ W, φ.invFun s z ∈ W := fun s z hz => by
    by_contra h
    have h1 : φ.invFun s (φ.invFun s z) = φ.invFun s z := hφ' s _ fun h' => h (hCW h')
    have h2 := congrArg (φ.toFun s) h1
    rw [φ.right_inv, φ.right_inv] at h2
    rw [h2] at h
    exact h hz
  have h1 := Manifold.contMDiff_implantOn (I := 𝓡 3) hW hq hinj hC hCW φ.smooth hφ hm
  have h2 := Manifold.contMDiff_implantOn (I := 𝓡 3) hW hq hinj hC hCW φ.smooth_inv hφ' hm'
  have hcomp : ∀ {k l : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ z ∈ W, l z ∈ W) → (∀ z, k (l z) = z) →
      ∀ x, Manifold.implantOn q W k (Manifold.implantOn q W l x) = x := fun {k l} hl hkl x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hl z hz), hkl]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  refine ⟨fun s => ⟨⟨Manifold.implantOn q W (φ.invFun s), Manifold.implantOn q W (φ.toFun s),
      hcomp (hm' s) (φ.right_inv s), hcomp (hm s) (φ.left_inv s)⟩,
    h2.comp (contMDiff_const.prodMk contMDiff_id), h1.comp (contMDiff_const.prodMk contMDiff_id)⟩,
    ⟨h2, Diffeomorph.ext fun x => ?_, q '' C, ?_, fun s x hx => ?_⟩, fun p hp => ?_⟩
  · show Manifold.implantOn q W (φ.invFun 0) x = x
    have h0 : φ.invFun 0 = fun z => z := funext fun z => by
      conv_lhs => rw [← φ.map_zero z]
      exact φ.left_inv 0 z
    rw [h0, Manifold.implantOn_id hinj]
  · exact hC.image_of_continuousOn fun z hz =>
      (hq z (hCW hz)).contMDiffAt.continuousAt.continuousWithinAt
  · exact Manifold.implantOn_of_notMem_image hinj (hφ' s) hx
  · show Manifold.implantOn q W (φ.invFun 1) _ = _
    rw [Manifold.implantOn_apply hinj _ (hm 1 p hp), φ.left_inv]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {ψA ψB : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {A B : Canon.SpatialFramedLink}

/-- **Unit circle steps are blow-downs.**  Let the maps `ψA` and `ψB` exhibit one oriented
3-manifold as the result of surgery on the framed link `A` of `ℝ³` and as that of surgery on `B`.
If the two gluings differ by a unit circle step, then the two surgery presentations are related by a
blow-down in the official sense: the one in which the removed unknot is the unit circle of the
horizontal plane, the other strands miss the wall of the cylinder over it, and the maps agree up to
an isotopy of the manifold that comes from one of `ℝ³` and keeps `B` fixed. -/
theorem isPresentedBlowDown_of_isUnitCircleStep (hA : A.IsGluedBy o.toOther ψA)
    (hB : B.IsGluedBy o.toOther ψB) (h : A.IsUnitCircleStep ψA B ψB) :
    KirbyMoves.IsPresentedBlowDown o (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere ψA
      (Knot.IntFramedLink.ofPeriodOne B (Equiv.refl _)).toSphere ψB := by
  refine ⟨(isGluedBy_iff A).1 hA, (isGluedBy_iff B).1 hB, ?_⟩
  obtain ⟨τ, σ, hτ, g⟩ := hB
  obtain ⟨-, -, -, b, hb⟩ := (FramedSurgery.isSurgeryGluing_iff o).1 g
  have := hb.t2Space
  obtain ⟨e, ε, hε, hcirc, hfr, hk, -, -, hstep⟩ := h
  set L := (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)).toSphere with hL
  have hne : ∀ i, e (some i) ≠ e none := fun i => e.injective.ne (Option.some_ne_none i)
  have hLt : ∀ i t, L.toLink i t = Knot.stereoInv (A.curve i ((2 * π)⁻¹ * t)) := fun _ _ => rfl
  -- a tube that contains the wall and the point at infinity
  obtain ⟨T₀, hT₀⟩ := exists_mem_openTube (L := L.toLink) (e none) (y := Knot.spherePole)
    fun i t => Knot.stereoInv_ne_spherePole _
  obtain ⟨T, hTp, hTw⟩ := exists_twistWall_subset_openTube (k := e none)
    (fun t => by rw [hLt, hcirc]) (fun i hi t p hp h => by
      obtain ⟨_ | j, rfl⟩ := e.surjective i
      · exact hi rfl
      · exact (hk j _).1 (Knot.stereoInv_injective h ▸ hp)) T₀ hT₀
  -- the part of space outside it, and the other components
  have hK : IsCompact (Knot.stereoInv ⁻¹' T.openTubeᶜ) :=
    (Knot.isEmbedding_stereoInv.isInducing.isCompact_preimage_iff fun x hx => by
      rw [Knot.range_stereoInv_eq_compl_pole]
      exact fun h => hx (h ▸ hTp)).2 T.isOpen_openTube.isClosed_compl.isCompact
  have hKw : Disjoint (Knot.stereoInv ⁻¹' T.openTubeᶜ) Canon.twistWall :=
    disjoint_left.2 fun p hp hp' => hp (hTw p hp')
  obtain ⟨ψ, hψo, hψw, hψ⟩ := exists_diffeomorph_fullTwistSphere (-ε)
    (hK.union (isCompact_iUnion fun i => A.toLink.isCompact_range_curve (e (some i))))
    (hKw.union_left (disjoint_left.2 fun p hp hp' => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact (hk i t).1 hp'))
  -- the isotopy of the manifold
  obtain ⟨φ, hφc, hφB, hφ⟩ := hstep _ hK hKw
  obtain ⟨C, hC, hCB, hφC⟩ : ∃ C, IsCompact C ∧ C ⊆ B.toLink.imageᶜ ∧
      ∀ s, ∀ x ∉ C, φ.toFun s x = x := by
    obtain ⟨K, hK, hKφ⟩ := mem_cocompact.1 hφc
    obtain ⟨U, hU, hBU, hUφ⟩ := mem_nhdsSet_iff_exists.1 hφB
    refine ⟨K \ U, hK.diff hU, fun x hx hxB => hx.2 (hBU hxB), fun s x hx => ?_⟩
    by_cases hxK : x ∈ K
    · exact hUφ (not_not.1 fun h => hx ⟨hxK, h⟩) s
    · exact hKφ hxK s
  have hBS : ∀ {p}, p ∈ B.toLink.imageᶜ → Knot.stereoInv p ∉ B.toLink.sphereImage :=
    fun {p} hp h => by
      rw [← Knot.toSphereThree_eq_stereoInv] at h
      exact hp (Canon.toSphereThree_injective.mem_set_image.1 h)
  obtain ⟨Ξ, hΞ, hΞψ⟩ := exists_isCompactlySupportedIsotopy (q := ψB ∘ Knot.stereoInv)
    B.toLink.isCompact_image.isClosed.isOpen_compl
    (fun z hz => (isLocalDiffeomorph_stereoInv z).comp (𝓡 3) M
      (g.exterior_localDiffeomorph _ (hBS hz)))
    (fun p hp p' hp' h => Knot.stereoInv_injective
      (g.exterior_injective (hBS hp) (hBS hp') h)) hC hCB φ hφC
  refine ⟨_root_.Kirby.fullTwistSphere (-ε) ∘ ψ, ⟨e none, ⟨fun i => e (some i), fun i j hij =>
    Option.some_injective _ (e.injective hij)⟩, ψ, ?_, ?_, hψo, fun t => ?_, fun x _ => ?_,
    fun i => ⟨fun t => ?_, ?_⟩⟩, T, Ξ, hΞ, fun x hx => ?_⟩
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨i, rfl⟩
      exact hne i
    · obtain ⟨_ | i, rfl⟩ := e.surjective x
      · exact absurd rfl hx
      · exact ⟨i, rfl⟩
  · show A.framingNumber (e none) = 1 ∨ A.framingNumber (e none) = -1
    rwa [hfr]
  · have hw : Canon.HopfPair.horizontalCircle ((2 * π)⁻¹ * t) ∈ Canon.twistWall :=
      ⟨Real.cos_sq_add_sin_sq _, show |(0 : ℝ)| ≤ 1 by simp⟩
    rw [hLt, hcirc, hψw _ hw]
    exact _root_.Kirby.stereoInv_horizontalCircle t
  · show _ = _root_.Kirby.fullTwist (-A.framingNumber (e none)) (ψ x)
    rw [hfr]
    rfl
  · show Knot.stereoInv (B.curve i ((2 * π)⁻¹ * t)) = _root_.Kirby.fullTwistSphere (-ε)
      (ψ (Knot.stereoInv (A.curve (e (some i)) ((2 * π)⁻¹ * t))))
    rw [hψ _ (Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩)), (hk i _).2.1]
  · have hvia : A.IsCircleTwistVia B e ε :=
      ⟨(congrArg range hcirc).trans Canon.SurgeryExamples.range_horizontalCircle, hfr, hk⟩
    have h1 := hvia.linkingMatrix_eq i i
    simp only [Canon.SpatialFramedLink.linkingMatrix, dif_neg (hne i).symm, ↓reduceDIte] at h1
    show B.framingNumber i = A.framingNumber (e (some i)) - A.framingNumber (e none) *
      (Knot.Link.ofPeriodOne A.toLink (Equiv.refl _)).toSphere.sphereLinkingNumber
        (e (some i)) (e none) ^ 2
    rw [h1, hfr, Knot.Link.sphereLinkingNumber_symm,
      Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne A.toLink _ (hne i).symm, sq]
    rfl
  · have hxo : x ∉ T.openTube := fun h => hx <|
      iUnion_mono (fun i => image_mono (Set.prod_mono le_rfl ball_subset_closedBall)) h
    obtain ⟨p, rfl⟩ : x ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv_eq_compl_pole]
      exact fun h => hxo (h ▸ hTp)
    have hpA : p ∉ A.toLink.image := fun h => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      refine hxo (mem_iUnion.2 ⟨i, (2 * π * t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, ?_⟩)
      rw [T.core, hLt, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
    obtain ⟨h1, h2⟩ := hφ p hxo hpA
    have h3 := hΞψ (Canon.fullTwist (-ε) p) fun h => h1 ((hφB.self_of_nhdsSet _ h 1).symm ▸ h)
    rw [Knot.toSphereThree_eq_stereoInv] at h2
    rw [← h2]
    refine h3.trans ?_
    show _ = ψB (_root_.Kirby.fullTwistSphere (-ε) (ψ (Knot.stereoInv p)))
    rw [hψ p (Or.inl hxo)]
    rfl

end Published2.Links.Kirby
