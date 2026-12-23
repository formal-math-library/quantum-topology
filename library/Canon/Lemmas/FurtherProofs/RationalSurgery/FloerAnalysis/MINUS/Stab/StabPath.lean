/-
The path of a long neck: the split path twisted on the zone of the cut-off.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathTwist
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ZonePath

/-!
# The path of a long neck

On the tuples with one point in the annulus of the cut-off of the neck, one on the torus off the
puncture and the others in a compact set of tuples off the fixed disc the split path is changed to
the conjugate of `i` by the derivative of the blend of the pair, cut off by a function `χ₃` of the
others and a function `κ` of the sum.  The new path is nearly symmetric and differs from the split
path on the image of a compact core only.

## Main definitions

* `FloerAnalysis.Stab.farSide`, `FloerAnalysis.Stab.neckAnnulus`,
  `FloerAnalysis.Stab.puncturedPiece`, `FloerAnalysis.Stab.neckZoneChart`: the zone.
* `FloerAnalysis.Stab.neckTwist`, `FloerAnalysis.Stab.stabPath`: the field and the path.
* `FloerAnalysis.Stab.IsNeckZone`: the conditions on the parameters.

## Main results

* `FloerAnalysis.Stab.stabPath_apply`: the path on the zone.
* `FloerAnalysis.Stab.IsNeckZone.stabPath_eq_base`: it is the split path off the core.
* `FloerAnalysis.Stab.IsNeckZone.isNearlySymmetricPathFor_stabPath`: it is nearly symmetric.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c c₀ : BoundaryCoordinates X 1) (r : ℝ)

/-! ### The zone -/

/-- The open side of the fixed disc of radius three away from the centre. -/
def farSide : Set X := interior ((c₀.coord 0).symm '' closedBall 0 3)ᶜ

/-- The coordinate on the annulus about the circle of radius `r`. -/
def neckAnnulus : OpenPartialHomeomorph X ℂ :=
  (c₀.coord 0).trans (OpenPartialHomeomorph.ofSet (ball 0 3 ∩ {ζ : ℂ | r / 2 < ‖ζ‖ ∧ ‖ζ‖ < 3 * r})
    (isOpen_ball.inter ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))))

omit [RiemannSurface X] in
/-- The far side and the annulus are disjoint. -/
theorem disjoint_farSide_neckAnnulus :
    Disjoint (OpenPartialHomeomorph.ofSet (farSide c₀) isOpen_interior).target
      (neckAnnulus c₀ r).source := by
  refine disjoint_left.2 fun x hx ⟨hxs, hxr⟩ => interior_subset hx
    ⟨c₀.coord 0 x, ball_subset_closedBall hxr.1, (c₀.coord 0).left_inv hxs⟩

/-- The torus off the closed disc of radius two at the puncture, as a piece of the model. -/
def puncturedPiece : OpenPartialHomeomorph AngleTorus (ModelSurface c) :=
  (newMap c).restrOpen ((torusCoordinates.coord 0).symm '' closedBall 0 2)ᶜ
    (isClosed_disc torusCoordinates_target (by norm_num)).isOpen_compl

/-- The piece of the torus is holomorphic both ways. -/
theorem contMDiffOn_puncturedPiece :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (puncturedPiece c) (puncturedPiece c).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (puncturedPiece c).symm (puncturedPiece c).target :=
  ⟨(contMDiffOn_newMap c).1.mono inter_subset_left,
    (contMDiffOn_newMap c).2.mono inter_subset_left⟩

/-- The old piece misses the punctured piece. -/
theorem disjoint_oldPiece_puncturedPiece :
    Disjoint (oldPiece c).target (puncturedPiece c).target := by
  refine Set.disjoint_left.2 fun p hp hb => ?_
  obtain ⟨y, ⟨hy, hy2⟩, rfl⟩ : ∃ y ∈ (puncturedPiece c).source, newMap c y = p :=
    ⟨_, (puncturedPiece c).map_target hb, (puncturedPiece c).right_inv hb⟩
  have hx := (oldPiece c).map_target hp
  have he : oldMap c ((oldPiece c).symm (newMap c y)) = newMap c y := (oldPiece c).right_inv hp
  obtain ⟨hxs, hne, hys, heq⟩ :=
    coord_of_oldMap_eq_newMap c (oldPiece_source_subset c hx) hy he
  rw [oldPiece_source] at hx
  refine hy2 ⟨torusCoordinates.coord 0 y, mem_closedBall_zero_iff.2 ?_,
    (torusCoordinates.coord 0).left_inv hys⟩
  have hbig : (1 / 2 : ℝ) < ‖c.coord 0 ((oldPiece c).symm (newMap c y))‖ :=
    lt_of_not_ge fun h => hx ⟨_, mem_closedBall_zero_iff.2 h, (c.coord 0).left_inv hxs⟩
  rw [heq, norm_inv, inv_le_comm₀ (norm_pos_iff.2 hne) two_pos, ← one_div]
  exact hbig.le

omit [RiemannSurface X] in
/-- The coordinate on the annulus is holomorphic both ways. -/
theorem contMDiffOn_neckAnnulus :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (neckAnnulus c₀ r) (neckAnnulus c₀ r).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (neckAnnulus c₀ r).symm (neckAnnulus c₀ r).target :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)).mono inter_subset_left,
    (contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0)).mono fun _ hz => hz.2⟩

omit [RiemannSurface X] in
/-- A point on the far side is off the disc of radius three. -/
theorem norm_coord_of_mem_farSide {c₀ : BoundaryCoordinates X 1} {a : X} (ha : a ∈ farSide c₀)
    (ha₀ : a ∈ (c₀.coord 0).source) : 3 < ‖c₀.coord 0 a‖ :=
  lt_of_not_ge fun hle => interior_subset ha
    ⟨_, mem_closedBall_zero_iff.2 hle, (c₀.coord 0).left_inv ha₀⟩

/-- A point off the disc of radius two has lift off the lattice. -/
theorem centredLift_mem_offLattice_half {e : AngleTorus}
    (he : e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2) :
    centredLift e ∈ offLattice torusPeriods (1 / 2) := by
  have := centredLift_mem_offLattice he
  norm_num at this ⊢
  exact this

variable [Nonempty X] {m : ℕ}

/-- The chart of the zone of a long neck. -/
@[reducible] def neckZoneChart :
    OpenPartialHomeomorph (SymmetricProductSpace X m × (ℂ × AngleTorus))
      (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) :=
  zoneChart (oldPiece c) (puncturedPiece c).open_target (disjoint_oldPiece_puncturedPiece c)
    (neckAnnulus c₀ r) isOpen_interior (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c)

/-- The derivative of the chart of the zone. -/
@[reducible] def neckZoneDeriv (q : SymmetricProductSpace X m × (ℂ × AngleTorus)) :
    ((Fin m → ℂ) × (ℂ × ℂ)) →L[ℝ] (Fin (m + 1 + 1) → ℂ) :=
  zoneDeriv (oldPiece c) (puncturedPiece c).open_target (disjoint_oldPiece_puncturedPiece c)
    (neckAnnulus c₀ r) isOpen_interior (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c) q

/-- The field on the zone: the twist cut off by the other points and by the sum. -/
def neckTwist (χ₃ : SymmetricProductSpace X m → ℝ) (κ : AngleTorus → ℝ) (l : ℝ) (β : ℂ → ℝ)
    (q : SymmetricProductSpace X m × (ℂ × AngleTorus)) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (χ₃ q.1 * κ (torusBlend (l / 4) β q.2).2) • blendTwist (l / 4) β q.2

/-- **The path of a long neck.** -/
def stabPath (χ : AngleTorus → ℝ) (χ₃ : SymmetricProductSpace X m → ℝ) (κ : AngleTorus → ℝ)
    (l : ℝ) (β : ℂ → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x) :
    ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y :=
  zonePath (oldPiece c) (puncturedPiece c).open_target (disjoint_oldPiece_puncturedPiece c)
    (neckAnnulus c₀ r) isOpen_interior (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c)
    (neckBasePath c χ J) (neckTwist χ₃ κ l β)

/-- **On the zone the path is the conjugate of `i` by the field.** -/
theorem stabPath_apply (χ : AngleTorus → ℝ) (χ₃ : SymmetricProductSpace X m → ℝ)
    (κ : AngleTorus → ℝ) (l : ℝ) (β : ℂ → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x)
    (s : ℝ) {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) (v : Fin m → ℂ) (u : ℂ × ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s (neckZoneChart c c₀ r q) (neckZoneDeriv c c₀ r q (v, u)) =
      neckZoneDeriv c c₀ r q (Complex.I • v, conjI (neckTwist χ₃ κ l β q) u) :=
  zonePath_apply (J := neckBasePath c χ J) (N := neckTwist χ₃ κ l β) _ _ _ _ _ _ _
    (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
    (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_neckAnnulus c₀ r).2
    (contMDiffOn_puncturedPiece c).1 (contMDiffOn_puncturedPiece c).2 s hq v u

/-- The core of the zone: the others in `K₃`, the point of the neck where the cut-off varies and
that of the torus off the open disc of radius `9/4`. -/
def zoneCore (K₃ : Set (SymmetricProductSpace X m)) :
    Set (SymmetricProductSpace X m × (ℂ × AngleTorus)) :=
  K₃ ×ˢ ({ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r} ×ˢ
    ((torusCoordinates.coord 0).symm '' ball 0 (9 / 4))ᶜ)

/-! ### The conditions on the parameters -/

/-- The parameters of the path of a long neck: the coordinate shrunk by `l`, the cut-off of the
neck at `r`, the cut-offs `χ₃` of the others and `κ` of the sum, and a twist that is small and
smooth on the zone. -/
structure IsNeckZone (B l : ℝ) (β : ℂ → ℝ) (χ₃ : SymmetricProductSpace X m → ℝ)
    (κ : AngleTorus → ℝ) (K₃ : Set (SymmetricProductSpace X m)) : Prop where
  /-- The coordinate is shrunk. -/
  shrunk : IsShrunkCoordinate c c₀ l
  /-- The cut-off of the neck. -/
  cutoff : IsNeckCutoff β B r
  /-- The neck is long. -/
  long : 8 * l ≤ r
  /-- The radius is small. -/
  radius : 3 * r ≤ 1
  /-- The cut-off of the others is smooth. -/
  contMDiff_others : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ₃
  /-- It lies between zero and one. -/
  others_mem_Icc : ∀ x, χ₃ x ∈ Icc (0 : ℝ) 1
  /-- It vanishes off the compact set. -/
  others_eq_zero : ∀ x ∉ K₃, χ₃ x = 0
  /-- The set is compact. -/
  isCompact : IsCompact K₃
  /-- Its tuples have distinct points. -/
  nodup : ∀ x ∈ K₃, (points x).Nodup
  /-- Its tuples lie off the fixed disc. -/
  far : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀
  /-- The cut-off of the sum is smooth. -/
  contMDiff_sum : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ κ
  /-- It lies between zero and one. -/
  sum_mem_Icc : ∀ e, κ e ∈ Icc (0 : ℝ) 1
  /-- It vanishes on the disc of radius `5/2`. -/
  sum_eq_zero : ∀ e ∈ (torusCoordinates.coord 0).symm '' closedBall 0 (5 / 2), κ e = 0
  /-- The twist on the zone. -/
  twist : ∀ q : ℂ × AngleTorus, r / 2 < ‖q.1‖ → ‖q.1‖ < 3 * r →
    centredLift q.2 ∈ offLattice torusPeriods (1 / 2) →
    HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torusBlend (l / 4) β) q
        (show ℂ × ℂ →L[ℝ] ℂ × ℂ from 1 + blendTwist (l / 4) β q) ∧
      ‖blendTwist (l / 4) β q‖ ≤ 1 / 2 ∧
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ (blendTwist (l / 4) β) q ∧
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (torusBlend (l / 4) β) q ∧
      ∀ k : ℝ, (∀ᶠ z in 𝓝 q.1, β z = k) →
        Scaling.mulI (ℂ × ℂ) * blendTwist (l / 4) β q =
          blendTwist (l / 4) β q * Scaling.mulI (ℂ × ℂ)

namespace IsNeckZone

variable {c c₀ r} {B l : ℝ} {β : ℂ → ℝ} {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)} (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)

include h

/-- A point that is not in the fixed disc below the radius `4 l` is in the old piece. -/
theorem mem_oldPiece {a : X} (ha : a ∈ (c₀.coord 0).source → 4 * l ≤ ‖c₀.coord 0 a‖) :
    a ∈ (oldPiece c).source :=
  mem_oldPiece_source c h.shrunk.target fun hac => by
    obtain ⟨h₀, hlt⟩ := (h.shrunk.mem_source a).1 hac
    exact not_lt.2 (ha h₀) hlt

/-- **The domain of the chart of the zone.** -/
theorem mem_source_iff {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} :
    q ∈ (neckZoneChart c c₀ r).source ↔ (∀ a ∈ points q.1, a ∈ farSide c₀) ∧
      (r / 2 < ‖q.2.1‖ ∧ ‖q.2.1‖ < 3 * r) ∧
      q.2.2 ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2 := by
  refine (mem_zoneChart_source (oldPiece c) (puncturedPiece c).open_target
    (disjoint_oldPiece_puncturedPiece c) (neckAnnulus c₀ r) isOpen_interior
    (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c)).trans ?_
  constructor
  · rintro ⟨hx, hζ, -, he, -⟩
    exact ⟨fun a ha => (hx a ha).1, hζ.1.2, he.2⟩
  · rintro ⟨hx, hζ, he⟩
    have hζ3 : ‖q.2.1‖ < 3 := by linarith [h.radius]
    have hζt : q.2.1 ∈ (c₀.coord 0).target := by
      rw [h.shrunk.target₀, mem_ball_zero_iff]; linarith
    have hsrc : q.2.2 ∈ (puncturedPiece c).source := by
      refine ⟨?_, he⟩
      rw [newMap_source c h.shrunk.target]
      exact fun hq => he (image_mono (closedBall_subset_closedBall (by norm_num)) hq)
    refine ⟨fun a ha => ⟨hx a ha, h.mem_oldPiece fun ha₀ => ?_⟩,
      ⟨⟨mem_ball_zero_iff.2 hζ3, hζ⟩, hζt⟩, h.mem_oldPiece fun _ => ?_, hsrc,
      (puncturedPiece c).map_source hsrc⟩
    · linarith [norm_coord_of_mem_farSide (hx a ha) ha₀, h.long, h.radius]
    · rw [show c₀.coord 0 ((neckAnnulus c₀ r).symm q.2.1) = q.2.1 from
        (c₀.coord 0).right_inv hζt]
      linarith [hζ.1, h.long]

/-- The twist at a point of the zone. -/
theorem twist_of_mem {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) :
    HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torusBlend (l / 4) β) q.2
        (show ℂ × ℂ →L[ℝ] ℂ × ℂ from 1 + blendTwist (l / 4) β q.2) ∧
      ‖blendTwist (l / 4) β q.2‖ ≤ 1 / 2 ∧
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ (blendTwist (l / 4) β)
        q.2 ∧
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (torusBlend (l / 4) β)
        q.2 ∧
      ∀ k : ℝ, (∀ᶠ z in 𝓝 q.2.1, β z = k) →
        Scaling.mulI (ℂ × ℂ) * blendTwist (l / 4) β q.2 =
          blendTwist (l / 4) β q.2 * Scaling.mulI (ℂ × ℂ) :=
  h.twist q.2 ((h.mem_source_iff).1 hq).2.1.1 ((h.mem_source_iff).1 hq).2.1.2
    (centredLift_mem_offLattice_half ((h.mem_source_iff).1 hq).2.2)

/-- The core lies in the domain. -/
theorem zoneCore_subset : zoneCore r K₃ ⊆ (neckZoneChart c c₀ r).source := by
  rintro ⟨x, ζ, e⟩ ⟨hx, ⟨hζ₁, hζ₂⟩, he⟩
  refine (h.mem_source_iff).2 ⟨h.far x hx, ⟨?_, ?_⟩, fun he' => he ?_⟩
  · linarith [h.cutoff.pos]
  · linarith [h.cutoff.pos]
  · exact image_mono (closedBall_subset_ball (by norm_num)) he'

/-- The core is compact. -/
theorem isCompact_zoneCore : IsCompact (zoneCore r K₃) := by
  refine h.isCompact.prod (IsCompact.prod ?_ ?_)
  · refine (isCompact_closedBall (0 : ℂ) (2 * r)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2
  · exact ((torusCoordinates.coord 0).isOpen_image_symm_of_subset_target isOpen_ball
      (torusCoordinates_target ▸ ball_subset_ball (by norm_num))).isClosed_compl.isCompact

/-- The field is at most a half. -/
theorem norm_neckTwist_le {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) :
    ‖neckTwist χ₃ κ l β q‖ ≤ 1 / 2 ∧
      ‖neckTwist χ₃ κ l β q‖ ≤ ‖blendTwist (l / 4) β q.2‖ := by
  have hle : ‖neckTwist χ₃ κ l β q‖ ≤ ‖blendTwist (l / 4) β q.2‖ := by
    rw [neckTwist, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (h.others_mem_Icc _).1 (h.sum_mem_Icc _).1)]
    exact mul_le_of_le_one_left (norm_nonneg (blendTwist (l / 4) β q.2))
      (mul_le_one₀ (h.others_mem_Icc _).2 (h.sum_mem_Icc _).1 (h.sum_mem_Icc _).2)
  exact ⟨hle.trans (h.twist_of_mem hq).2.1, hle⟩

/-- The field is smooth on the domain. -/
theorem contMDiffOn_neckTwist :
    ContMDiffOn (zoneModel m) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ (neckTwist χ₃ κ l β)
      (neckZoneChart c c₀ r).source := by
  intro q hq
  obtain ⟨-, -, hT, hΓ, -⟩ := h.twist_of_mem hq
  have h₁ : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℝ) ∞
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => χ₃ q.1) q :=
    h.contMDiff_others.contMDiffAt.comp q contMDiffAt_fst
  have h₂ : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℝ) ∞
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        κ (torusBlend (l / 4) β q.2).2) q :=
    h.contMDiff_sum.contMDiffAt.comp q
      (contMDiffAt_snd.comp q (hΓ.comp q contMDiffAt_snd))
  exact ((h₁.mul h₂).smul (hT.comp q contMDiffAt_snd)).contMDiffWithinAt

/-- Off the core the field commutes with `i`. -/
theorem neckTwist_comm {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) (hqK : q ∉ zoneCore r K₃) :
    Scaling.mulI (ℂ × ℂ) * neckTwist χ₃ κ l β q =
      neckTwist χ₃ κ l β q * Scaling.mulI (ℂ × ℂ) := by
  have hzero : ∀ t : ℝ, t = 0 → Scaling.mulI (ℂ × ℂ) * (t • blendTwist (l / 4) β q.2) =
      (t • blendTwist (l / 4) β q.2) * Scaling.mulI (ℂ × ℂ) := by
    rintro _ rfl
    refine ContinuousLinearMap.ext fun v => ?_
    show Complex.I • ((0 : ℝ) • blendTwist (l / 4) β q.2 v) =
      (0 : ℝ) • blendTwist (l / 4) β q.2 (Complex.I • v)
    rw [zero_smul, zero_smul, smul_zero]
  obtain ⟨-, -, -, -, hcomm⟩ := h.twist_of_mem hq
  obtain ⟨⟨hζ₁, hζ₂⟩, he2⟩ := ((h.mem_source_iff).1 hq).2
  by_cases hx : q.1 ∈ K₃
  swap
  · exact hzero _ (by rw [h.others_eq_zero _ hx, zero_mul])
  by_cases hζ : r ≤ ‖q.2.1‖ ∧ ‖q.2.1‖ ≤ 2 * r
  · refine hzero _ (mul_eq_zero_of_right _ (h.sum_eq_zero _ (not_not.1 fun hs => ?_)))
    refine hqK ⟨hx, hζ, fun he => notMem_closedBall_of_torusBlend (a := 1 / 16) ?_ hs
      (image_mono (fun w hw => ?_) he)⟩
    · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
        (h.cutoff.mem_Icc _).1, Real.norm_of_nonneg (by linarith [h.shrunk.pos])]
      have hl₄ : 0 ≤ l / 4 := by linarith [h.shrunk.pos]
      refine (mul_le_of_le_one_left (div_nonneg hl₄ (norm_nonneg _))
        (h.cutoff.mem_Icc _).2).trans ?_
      rw [div_le_iff₀ (by linarith [h.cutoff.pos])]
      linarith [h.long]
    · rw [mem_closedBall_zero_iff]
      linarith [mem_ball_zero_iff.1 hw]
  · rw [not_and_or, not_le, not_le] at hζ
    obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ᶠ z in 𝓝 q.2.1, β z = k := by
      rcases hζ with hlt | hlt
      · exact ⟨1, ((isOpen_lt continuous_norm continuous_const).eventually_mem hlt).mono
          fun z hz => h.cutoff.eq_one z (le_of_lt hz)⟩
      · exact ⟨0, ((isOpen_lt continuous_const continuous_norm).eventually_mem hlt).mono
          fun z hz => h.cutoff.eq_zero z (le_of_lt hz)⟩
    refine ContinuousLinearMap.ext fun v => ?_
    show Complex.I • ((χ₃ q.1 * κ (torusBlend (l / 4) β q.2).2) • blendTwist (l / 4) β q.2 v) =
      (χ₃ q.1 * κ (torusBlend (l / 4) β q.2).2) • blendTwist (l / 4) β q.2 (Complex.I • v)
    rw [smul_comm]
    exact congrArg _ (ContinuousLinearMap.ext_iff.1 (hcomm k hk) v)

/-- **The points of a value on the zone** and the sides on which they lie. -/
theorem points_zone {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) :
    ∃ a : X, a ∈ (oldMap c).source ∧ a ∈ (c₀.coord 0).source ∧ c₀.coord 0 a = q.2.1 ∧
      points (neckZoneChart c c₀ r q) =
        newMap c q.2.2 ::ₘ oldMap c a ::ₘ (points q.1).map (oldMap c) ∧
      newMap c q.2.2 ∈ (puncturedPiece c).target ∧
      ∀ b ∈ points q.1, b ∈ (oldMap c).source ∧
        ∀ ρ, 4 * l ≤ ρ → ρ ≤ 3 → oldMap c b ∉ innerSide c c₀ ρ := by
  obtain ⟨hU, hζ, hfζ, -, hy⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
  refine ⟨(neckAnnulus c₀ r).symm q.2.1, oldPiece_source_subset c hfζ,
    (c₀.coord 0).map_target hζ.2, (c₀.coord 0).right_inv hζ.2, points_zoneChart _ _ _ _ _ _ _ q,
    hy, fun b hb => ⟨oldPiece_source_subset c (hU b hb).2, fun ρ hρl hρ hin => ?_⟩⟩
  obtain ⟨hb₀, hbρ⟩ :=
    (h.shrunk.oldMap_mem_innerSide_iff hρl (oldPiece_source_subset c (hU b hb).2)).1 hin
  linarith [norm_coord_of_mem_farSide (hU b hb).1 hb₀]

/-- The zone lies in the open set of the split path. -/
theorem mapsTo_neckNearDiagonal {V : Set (SymmetricProductSpace X (m + 1))}
    (hV : ∀ x : SymmetricProductSpace X (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V) :
    MapsTo (neckZoneChart (m := m) c c₀ r) (neckZoneChart c c₀ r).source
      (neckNearDiagonal c V) := by
  intro q hq
  by_contra hn
  obtain ⟨⟨x, e⟩, ⟨hx, he⟩, hxe⟩ := not_not.1 fun hy => hn (Or.inl hy)
  obtain ⟨a, has, ha₀, hval, hpts, -, -⟩ := h.points_zone hq
  have hsrc := mem_source_of_mem_core (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) (wideCore_subset c)
    (torusCore_subset_band c h.shrunk.target) hx he
  have hmem : oldMap c a ∈ points (splitChart (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) (x, e)) := by
    rw [hxe, hpts]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  rw [splitChart_apply, points_appendPoint, points_map, Multiset.mem_cons] at hmem
  rcases hmem with hae | hax
  · refine oldMap_notMem_torusBand h.shrunk has (fun _ => ?_)
      (hae ▸ torusCore_subset_band c h.shrunk.target he)
    rw [hval]
    linarith [((h.mem_source_iff).1 hq).2.1.1, h.long]
  · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 hax
    obtain rfl := (oldMap c).injOn (oldPiece_source_subset c
      (((mem_splitChart_source _ _ _).1 hsrc).1 b hb)) has hba
    exact hn (hxe ▸ mem_splitNearDiagonal_of_mem _ _ _ hsrc (hV x ⟨b, hb, ha₀⟩))

variable {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace X (m + 1))}
  (hV : ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
    (neckBasePath c χ J))

include hV hJ in
/-- **Off the core the path is the split path.** -/
theorem stabPath_eq_base {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : y ∉ neckZoneChart c c₀ r '' zoneCore r K₃) (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s y v = neckBasePath c χ J s y v :=
  zonePath_eq _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
    (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_neckAnnulus c₀ r).2
    (contMDiffOn_puncturedPiece c).1 (contMDiffOn_puncturedPiece c).2 hJ
    (h.mapsTo_neckNearDiagonal hV) (fun _ hq => (h.norm_neckTwist_le hq).1)
    (fun _ hq hqK => h.neckTwist_comm hq hqK) hs hy v

include hV hJ in
/-- **The path is nearly symmetric** off the core, for sizes of the metric against which the
twist is small. -/
theorem isNearlySymmetricPathFor_stabPath (hg : IsInvariantI g) {μ M : ℝ} (hμ : 0 < μ)
    (hsize : ∀ q ∈ zoneCore r K₃,
      g.inner (oldPiece c ((neckAnnulus c₀ r).symm q.2.1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1)) ∈ Icc μ M ∧
        g.inner (puncturedPiece c q.2.2) (Stab.planeDeriv (puncturedPiece c) q.2.2 1)
          (Stab.planeDeriv (puncturedPiece c) q.2.2 1) ∈ Icc μ M ∧
        8 * M * ‖neckTwist χ₃ κ l β q‖ < μ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (neckNearDiagonal c V \ neckZoneChart c c₀ r '' zoneCore r K₃) g
      (stabPath c c₀ r χ χ₃ κ l β J) :=
  Stab.isNearlySymmetricPathFor_zonePath _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1
    (contMDiffOn_oldPiece c).2 (contMDiffOn_neckAnnulus c₀ r).1
    (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1
    (contMDiffOn_puncturedPiece c).2 hJ (h.mapsTo_neckNearDiagonal hV)
    (fun _ hq => (h.norm_neckTwist_le hq).1) (fun _ hq hqK => h.neckTwist_comm hq hqK)
    h.isCompact_zoneCore h.zoneCore_subset (fun q hq => h.nodup q.1 hq.1)
    h.contMDiffOn_neckTwist hg hμ hsize

end IsNeckZone

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
