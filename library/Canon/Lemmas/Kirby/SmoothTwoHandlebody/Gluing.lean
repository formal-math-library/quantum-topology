/-
The manifold glued from the ball and several handles along collars of the rings in the ball.
-/
import Canon.Lemmas.Kirby.DualHandles.CollarGluing
import Canon.Lemmas.Manifold.DiscreteCopies

/-!
# Handles glued to the ball along disjoint collars

For collars `J i` of the handle with disjoint images the manifold `(handlesGluing J).Space` is glued
from one copy of the part `r < 3/5` of the closed ball for each collar and the closed ball without
the images of `r ≤ 11/20`, by the maps `J i` on `11/20 < r < 3/5`.

## Main definitions

* `Kirby.DualHandles.handlesGluing`: the gluing data.

## Main results

* `Kirby.DualHandles.t2Space_handlesGluing`,
  `Kirby.DualHandles.exists_orientation_handlesGluing`.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ} (J : Fin n → RingCollar)

/-- The collars have disjoint images. -/
def AreDisjoint : Prop := ∀ i j, ∀ x ∈ nearRing, ∀ y ∈ nearRing, J i x = J j y → i = j

/-- The images of `r ≤ 11/20`. -/
def cuts : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ i, (J i).cut

/-- The closed ball without the images of `r ≤ 11/20`. -/
def farRegion : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1 ∩ (cuts J)ᶜ

/-- The removed set is compact. -/
theorem isCompact_cuts : IsCompact (cuts J) := isCompact_iUnion fun i => (J i).isCompact_cut

/-- Charts of the far part. -/
theorem exists_domainChart_farRegion (p : farRegion J) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) (farRegion J), (p : EuclideanSpace ℝ (Fin 4)) ∈ c.source :=
  exists_domainChart_ballInter (isCompact_cuts J).isClosed.isOpen_compl p

instance : ChartedSpace (EuclideanHalfSpace 4) (farRegion J) :=
  Manifold.DomainChart.chartedSpace (exists_domainChart_farRegion J)

instance : IsManifold (𝓡∂ 4) ∞ (farRegion J) :=
  Manifold.DomainChart.isManifold (exists_domainChart_farRegion J)

instance : IsManifold (𝓡∂ 4) 1 (farRegion J) := IsManifold.of_le (n := ∞) (by simp)

instance : ChartedSpace (EuclideanHalfSpace 4) (Fin n × nearPiece) :=
  Manifold.copiesChartedSpace _ _ _

instance : IsManifold (𝓡∂ 4) ∞ (Fin n × nearPiece) := Manifold.isManifold_copies

instance : IsManifold (𝓡∂ 4) 1 (Fin n × nearPiece) := IsManifold.of_le (n := ∞) (by simp)

/-- The overlap on the near side. -/
def handlesOverlap : TopologicalSpace.Opens (Fin n × nearPiece) :=
  ⟨{x | x.2 ∈ nearOverlap}, nearOverlap.isOpen.preimage continuous_snd⟩

/-- The overlap on the far side is made of the images of the parts `11/20 < r < 3/5`. -/
def ballOverlap : TopologicalSpace.Opens (farRegion J) where
  carrier := {y | ∃ i, (y : EuclideanSpace ℝ (Fin 4)) ∈ J i '' nearRing}
  is_open' := isOpen_iff_eventually.2 fun y hy => by
    obtain ⟨i, x, hx, e⟩ := hy
    have h := (J i).eventually_mem x hx
    rw [e] at h
    exact ((continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (s := univ) (fun z _ => z.2.1)).eventually h |>.filter_mono (by simp)).mono
        fun z hz => ⟨i, hz⟩

variable {J} (hJ : AreDisjoint J)

include hJ in
/-- A point of one image lies in the removed set exactly when its preimage has `r ≤ 11/20`. -/
theorem apply_mem_cuts_iff {i : Fin n} {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearRing) :
    J i x ∈ cuts J ↔ ‖zPart x‖ ≤ 11 / 20 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, ((J i).apply_mem_cut_iff hx).2 h⟩⟩
  obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 h
  obtain rfl := hJ j i y (RingCollar.mem_nearRing hy) x hx e
  exact ((J j).apply_mem_cut_iff hx).1 ⟨y, hy, e⟩

include hJ in
/-- A point of the overlap on the far side is `J i x` with `11/20 < r < 3/5`. -/
theorem exists_of_mem_ballOverlap {y : farRegion J} (hy : y ∈ ballOverlap J) :
    ∃ i, ∃ x ∈ nearRing, J i x = y ∧ (J i).invFun y = x ∧ 11 / 20 < ‖zPart x‖ := by
  obtain ⟨i, x, hx, e⟩ := hy
  refine ⟨i, x, hx, e, e ▸ (J i).left_inv x hx, not_le.1 fun h => y.2.2 ?_⟩
  rw [← e]
  exact (apply_mem_cuts_iff hJ hx).2 h

include hJ in
/-- The maps `J i` carry the overlap on the near side to that on the far side. -/
theorem apply_mem_ballOverlap {x : Fin n × nearPiece} (hx : x ∈ handlesOverlap) :
    ∃ h : J x.1 x.2 ∈ farRegion J, (⟨_, h⟩ : farRegion J) ∈ ballOverlap J := by
  have hr := RingCollar.mem_nearRing_of_mem_nearOverlap hx
  refine ⟨⟨(J x.1).mapsTo hr, fun h => ?_⟩, x.1, x.2, hr, rfl⟩
  have h' := (apply_mem_cuts_iff hJ hr).1 h
  linarith [(show 11 / 20 < ‖zPart (x.2 : EuclideanSpace ℝ (Fin 4))‖ from hx)]

include hJ in
/-- A point of the overlap on the far side comes from the overlap on the near side. -/
theorem exists_mem_handlesOverlap {y : farRegion J} (hy : y ∈ ballOverlap J) :
    ∃ x ∈ handlesOverlap (n := n), J x.1 x.2 = (y : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨i, x, hx, e, -, h⟩ := exists_of_mem_ballOverlap hJ hy
  exact ⟨(i, ⟨x, ring_subset_closedBall hx.1, hx.2⟩), h, e⟩

variable [NeZero n]

include hJ in
/-- The far part is not empty. -/
theorem nonempty_farRegion : (farRegion J).Nonempty := by
  have hz : ‖zPart (toR4 (((7 / 12 : ℝ) : ℂ), 0))‖ = 7 / 12 := by
    rw [zPart_toR4, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hx : toR4 (((7 / 12 : ℝ) : ℂ), 0) ∈ nearRing := by
    refine ⟨(mem_ring_iff_of_half_le (by rw [hz]; norm_num)).2 ?_, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq, hz, wPart_toR4, norm_zero]
      norm_num
    · show ‖zPart _‖ < 3 / 5
      rw [hz]
      norm_num
  refine ⟨_, (J 0).mapsTo hx, fun h => ?_⟩
  have := (apply_mem_cuts_iff hJ hx).1 h
  rw [hz] at this
  norm_num at this

open Classical in
/-- A point of the far part, with a default value. -/
def toFarRegion (x : EuclideanSpace ℝ (Fin 4)) : farRegion J :=
  if h : x ∈ farRegion J then ⟨x, h⟩ else ⟨_, (nonempty_farRegion hJ).some_mem⟩

/-- In the far part the point is the given one. -/
theorem val_toFarRegion {x : EuclideanSpace ℝ (Fin 4)} (h : x ∈ farRegion J) :
    (toFarRegion hJ x : EuclideanSpace ℝ (Fin 4)) = x := by
  rw [toFarRegion, dif_pos h]

variable (J) in
open Classical in
/-- The index of the collar whose image contains the point, with a default value. -/
def collarIndex (y : EuclideanSpace ℝ (Fin 4)) : Fin n :=
  if h : ∃ i, y ∈ J i '' nearRing then h.choose else 0

include hJ in
/-- The index of a point of an image. -/
theorem collarIndex_eq {i : Fin n} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ J i '' nearRing) :
    collarIndex J y = i := by
  have h : ∃ i, y ∈ J i '' nearRing := ⟨i, hy⟩
  rw [collarIndex, dif_pos h]
  obtain ⟨x, hx, e⟩ := h.choose_spec
  obtain ⟨x', hx', e'⟩ := hy
  exact hJ _ _ x hx x' hx' (e.trans e'.symm)

variable (J) in
/-- The inverse gluing map. -/
def handlesInv (y : farRegion J) : Fin n × nearPiece :=
  (collarIndex J y, toNear ((J (collarIndex J y)).invFun y))

include hJ in
/-- The inverse gluing map at a value of a collar. -/
theorem handlesInv_eq {y : farRegion J} {x : Fin n × nearPiece} (hx : x ∈ handlesOverlap)
    (h : J x.1 x.2 = y) : handlesInv J y = x := by
  have hr := RingCollar.mem_nearRing_of_mem_nearOverlap hx
  have hi := collarIndex_eq hJ ⟨_, hr, h⟩
  refine Prod.ext hi (Subtype.ext ?_)
  show (toNear ((J (collarIndex J y)).invFun y) : EuclideanSpace ℝ (Fin 4)) = x.2
  rw [hi, ← h, (J x.1).left_inv _ hr]
  exact val_toNear x.2.2

/-- On the overlap the gluing map is the collar. -/
theorem val_toFarRegion_apply {x : Fin n × nearPiece} (hx : x ∈ handlesOverlap) :
    (toFarRegion hJ (J x.1 x.2) : EuclideanSpace ℝ (Fin 4)) = J x.1 x.2 :=
  val_toFarRegion hJ (apply_mem_ballOverlap hJ hx).1

/-- The gluing map is smooth. -/
theorem contMDiffAt_toFarRegion {x : Fin n × nearPiece} (hx : x ∈ handlesOverlap) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x : Fin n × nearPiece => toFarRegion hJ (J x.1 x.2)) x := by
  obtain ⟨i, q⟩ := x
  refine (Manifold.isLocalDiffeomorphAt_copy i q).contMDiffAt_comp_iff.1 ?_
  refine Manifold.DomainChart.contMDiffAt_of_comp_val (exists_domainChart_farRegion J) _ _ _ ?_
  refine (((J i).smooth _ (RingCollar.mem_nearRing_of_mem_nearOverlap hx)).contMDiffAt.comp q
    (Manifold.DomainChart.contMDiff_val exists_domainChart_near q)).congr_of_eventuallyEq ?_
  filter_upwards [nearOverlap.isOpen.mem_nhds hx] with z hz
  exact val_toFarRegion_apply hJ (x := (i, z)) hz

include hJ in
/-- The inverse gluing map is smooth. -/
theorem contMDiffAt_handlesInv {y : farRegion J} (hy : y ∈ ballOverlap J) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (handlesInv J) y := by
  obtain ⟨i, x, hx, e, -, -⟩ := exists_of_mem_ballOverlap hJ hy
  have hev : ∀ᶠ z : farRegion J in 𝓝 y, (z : EuclideanSpace ℝ (Fin 4)) ∈ J i '' nearRing := by
    have h := (J i).eventually_mem x hx
    rw [e] at h
    exact (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (s := univ) (fun z _ => z.2.1)).eventually h |>.filter_mono (by simp)
  have hg : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun z : farRegion J => toNear ((J i).invFun z)) y := by
    refine Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart_near _ _ _ ?_
    refine ((e ▸ (J i).smooth_inv x hx).contMDiffAt.comp y
      (Manifold.DomainChart.contMDiff_val (exists_domainChart_farRegion J) y)).congr_of_eventuallyEq
        ?_
    filter_upwards [hev] with z hz
    obtain ⟨z', hz', e'⟩ := hz
    show (toNear ((J i).invFun z) : EuclideanSpace ℝ (Fin 4)) = (J i).invFun z
    rw [← e', (J i).left_inv z' hz']
    exact val_toNear ⟨ring_subset_closedBall hz'.1, hz'.2⟩
  refine ((Manifold.contMDiff_copy i _).comp y hg).congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  show (collarIndex J z, toNear ((J (collarIndex J z)).invFun z)) = _
  rw [collarIndex_eq hJ hz]
  rfl

/-- The data gluing the near parts of the handles to the far part along the collars. -/
def handlesGluing : Manifold.OpenGluing (Fin n × nearPiece) (farRegion J) where
  U := handlesOverlap
  V := ballOverlap J
  σ x := toFarRegion hJ (J x.1 x.2)
  τ := handlesInv J
  σ_mem x hx := by
    obtain ⟨h, h'⟩ := apply_mem_ballOverlap hJ hx
    show toFarRegion hJ (J x.1 x.2) ∈ ballOverlap J
    rwa [toFarRegion, dif_pos h]
  τ_mem y hy := by
    obtain ⟨x, hx, e⟩ := exists_mem_handlesOverlap hJ hy
    rwa [handlesInv_eq hJ hx e]
  τ_σ x hx := handlesInv_eq hJ hx (val_toFarRegion_apply hJ hx).symm
  σ_τ y hy := Subtype.ext <| by
    obtain ⟨x, hx, e⟩ := exists_mem_handlesOverlap hJ hy
    rw [handlesInv_eq hJ hx e, val_toFarRegion_apply hJ hx, e]
  continuousOn_σ _ hx := (contMDiffAt_toFarRegion hJ hx).continuousAt.continuousWithinAt
  continuousOn_τ _ hy := (contMDiffAt_handlesInv hJ hy).continuousAt.continuousWithinAt

/-- The gluing data are smooth. -/
theorem isSmooth_handlesGluing : (handlesGluing hJ).IsSmooth (𝓡∂ 4) ∞ :=
  ⟨fun _ hx => contMDiffAt_toFarRegion hJ hx, fun _ hy => contMDiffAt_handlesInv hJ hy⟩

/-- The glued space is a smooth manifold. -/
instance isManifold_handlesGluing : IsManifold (𝓡∂ 4) ∞ (handlesGluing hJ).Space :=
  Manifold.OpenGluing.isManifold (isSmooth_handlesGluing hJ)

instance : IsManifold (𝓡∂ 4) 1 (handlesGluing hJ).Space := IsManifold.of_le (n := ∞) (by simp)

/-- The glued space is Hausdorff. -/
theorem t2Space_handlesGluing : T2Space (handlesGluing hJ).Space := by
  refine (handlesGluing hJ).t2Space fun x y hx hy => ?_
  obtain ⟨i, x⟩ := x
  have hsl : ∀ U : Set nearPiece, IsOpen U → IsOpen (({i} : Set (Fin n)) ×ˢ U) := fun U hU =>
    (isOpen_discrete _).prod hU
  have hle : ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ ≤ 11 / 20 :=
    not_lt.1 fun h => hx (show x ∈ nearOverlap from h)
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨({i} : Set (Fin n)) ×ˢ
        {z : nearPiece | ‖zPart (z : EuclideanSpace ℝ (Fin 4))‖ < 11 / 20}, univ,
      hsl _ (isOpen_lt (contDiff_zPart.continuous.comp continuous_subtype_val).norm
        continuous_const), isOpen_univ, ⟨rfl, hlt⟩, mem_univ _,
      fun z hz hzU => absurd hzU (not_lt.2 (le_of_lt (α := ℝ) hz.2))⟩
  · have hr : (x : EuclideanSpace ℝ (Fin 4)) ∈ nearRing :=
      ⟨(mem_ring_iff_of_half_le (by linarith)).2 (mem_closedBall_zero_iff.1 x.2.1), x.2.2⟩
    have hne : J i x ≠ (y : EuclideanSpace ℝ (Fin 4)) := fun e => y.2.2 (e ▸
      (apply_mem_cuts_iff hJ hr).2 hle)
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
    obtain ⟨O, hOA, hO, hxO⟩ := _root_.mem_nhds_iff.1
      (((J i).smooth _ hr).continuousAt.preimage_mem_nhds (hA.mem_nhds hxA))
    refine ⟨{i} ×ˢ (Subtype.val ⁻¹' O), Subtype.val ⁻¹' B,
      hsl _ (hO.preimage continuous_subtype_val), hB.preimage continuous_subtype_val, ⟨rfl, hxO⟩,
      hyB, ?_⟩
    rintro ⟨j, z⟩ ⟨rfl, hz⟩ hzU hzB
    refine Set.disjoint_left.1 hAB (hOA hz) ?_
    show J j z ∈ B
    rw [← val_toFarRegion_apply hJ (x := (j, z)) hzU]
    exact hzB

/-- The glued manifold is orientable. -/
theorem exists_orientation_handlesGluing :
    Nonempty (Manifold.Orientation (𝓡∂ 4) (handlesGluing hJ).Space) := by
  have hA := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart_near
  have hB := Manifold.DomainChart.contMDiff_val (exists_domainChart_farRegion J)
  have hAb := Manifold.DomainChart.bijective_mfderiv_val (I := 𝓡∂ 4) exists_domainChart_near rfl
  have hBb := Manifold.DomainChart.bijective_mfderiv_val (exists_domainChart_farRegion J) rfl
  have hsnd : ∀ x : Fin n × nearPiece,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (Prod.snd : Fin n × nearPiece → nearPiece) x :=
    fun x => Manifold.isLocalDiffeomorphAt_snd_copies x
  have hA' : ContMDiff (𝓡∂ 4) (𝓡 4) 1
      fun x : Fin n × nearPiece => (x.2 : EuclideanSpace ℝ (Fin 4)) :=
    (hA.comp Manifold.contMDiff_snd_copies).of_le (by simp)
  obtain ⟨oA, hoA, -⟩ := Manifold.Orientation.existsUnique_preserves
    (Manifold.Orientation.euclidean 4) hA' fun x => by
      rw [show (fun x : Fin n × nearPiece => (x.2 : EuclideanSpace ℝ (Fin 4))) =
          Subtype.val ∘ Prod.snd from rfl, mfderiv_comp x ((hA _).mdifferentiableAt (by simp))
        ((hsnd x).contMDiffAt.mdifferentiableAt (by simp))]
      exact (hAb x.2).comp ((hsnd x).bijective_mfderiv (by simp))
  obtain ⟨oB, hoB, -⟩ := Manifold.Orientation.existsUnique_preserves
    (Manifold.Orientation.euclidean 4) (hB.of_le (by simp)) hBb
  have hD : (handlesGluing hJ).IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => ((isSmooth_handlesGluing hJ).1 x hx).of_le (by simp),
      fun y hy => ((isSmooth_handlesGluing hJ).2 y hy).of_le (by simp)⟩
  have hσ : ∀ x ∈ (handlesGluing hJ).U, oA.PreservesAt oB (handlesGluing hJ).σ x := fun x hx => by
    have hr := RingCollar.mem_nearRing_of_mem_nearOverlap hx
    refine preservesAt_of_factor hoB hB (hoA x) ((hA' x).mdifferentiableAt one_ne_zero)
      ((hD.1 x hx).mdifferentiableAt one_ne_zero) (((J x.1).smooth _ hr).differentiableAt (by simp))
      ((J x.1).det_pos _ hr) ?_
    have hfst : ∀ᶠ z in 𝓝 x, z.1 = x.1 :=
      (continuous_fst.tendsto x).eventually (mem_of_eq_of_mem rfl (mem_nhds_discrete.2 rfl) :
        ({x.1} : Set (Fin n)) ∈ 𝓝 x.1)
    filter_upwards [handlesOverlap.isOpen.mem_nhds hx, hfst] with z hz hz1
    show (toFarRegion hJ (J z.1 z.2) : EuclideanSpace ℝ (Fin 4)) = J x.1 z.2
    rw [val_toFarRegion_apply hJ hz, hz1]
  obtain ⟨oS, -, -⟩ := Manifold.OpenGluing.exists_orientation hD oA oB hσ
  exact ⟨oS⟩

end Kirby.DualHandles
