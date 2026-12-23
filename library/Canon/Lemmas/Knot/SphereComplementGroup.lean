/-
The fundamental group of the complement of a compact set of Euclidean 3-space, and of the
complement of its image in the 3-sphere.
-/
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Complements of compact sets in `ℝ³` and in the 3-sphere

The inverse stereographic projection `Knot.stereoInv` identifies `ℝ³` with the 3-sphere minus the
pole `(0, 0, 0, 1)`.  For a compact subset `C` of `ℝ³` the complement of the image of `C` in the
3-sphere is the image of the complement of `C` together with the pole.

* `Knot.isPathConnected_compl_image_stereoInv`: if the complement of `C` is path-connected, so
  is the complement of its image in the 3-sphere.
* `Knot.nonempty_mulEquiv_fundamentalGroup_compl_stereoInv`: the two complements then have
  isomorphic fundamental groups, at all base points.
-/

open Set Metric Topology

namespace Knot

/-- The complement in the 3-sphere of the image of a compact subset `C` of `ℝ³` under the inverse
stereographic projection is path-connected as soon as the complement of `C` is: it is the image
of the complement of `C` together with a small round neighbourhood of the pole. -/
theorem isPathConnected_compl_image_stereoInv {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hpc : IsPathConnected Cᶜ) : IsPathConnected (stereoInv '' C)ᶜ := by
  have hA : IsClosed (stereoInv '' C) := (hC.image continuous_stereoInv).isClosed
  have hpole : spherePole ∉ stereoInv '' C := by
    rintro ⟨y, -, hy⟩
    have h1 : stereoInv y ∈ range stereoInv := mem_range_self y
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hy
  -- a chart around the pole
  have hj : Continuous fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y :=
    (Homeomorph.neg (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).continuous.comp
      continuous_stereoInv
  have hjinj : Function.Injective fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y :=
    fun a b hab => stereoInv_injective (neg_injective hab)
  have h0 : -stereoInv 0 = spherePole := by
    apply Subtype.ext
    rw [coe_neg_sphere, stereoInv_zero]
    ext i
    fin_cases i <;> simp [spherePole]
  have hopen : IsOpen ((fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y) ⁻¹' (stereoInv '' C)ᶜ) :=
    hA.isOpen_compl.preimage hj
  have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      (fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y) ⁻¹' (stereoInv '' C)ᶜ := by
    show -stereoInv 0 ∈ (stereoInv '' C)ᶜ
    rw [h0]
    exact hpole
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  -- the two pieces
  have hU : IsPathConnected (stereoInv '' Cᶜ) := hpc.image continuous_stereoInv
  have hV : IsPathConnected ((fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y) ''
      ball (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).isPathConnected
      ⟨0, mem_ball_self hr⟩).image hj
  have hUsub : stereoInv '' Cᶜ ⊆ (stereoInv '' C)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact hy (stereoInv_injective hzy ▸ hz)
  have hVsub : (fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y) ''
      ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ (stereoInv '' C)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact hrsub hy
  have hcompl : ∀ x ∈ (stereoInv '' C)ᶜ, x ≠ spherePole → x ∈ stereoInv '' Cᶜ := by
    intro x hx hxp
    have h1 : x ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      exact hxp
    obtain ⟨y, rfl⟩ := h1
    exact ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩
  have hunion : (stereoInv '' C)ᶜ = stereoInv '' Cᶜ ∪
      (fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y) ''
        ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxp : x = spherePole
      · right
        exact ⟨0, mem_ball_self hr, by rw [hxp]; exact h0⟩
      · left
        exact hcompl x hx hxp
    · exact union_subset hUsub hVsub
  -- a common point: the image of a point of the ball other than its centre
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  set w : EuclideanSpace ℝ (Fin 3) := (r / (2 * ‖v‖)) • v with hw
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hwball : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    rw [mem_ball_zero_iff, hw, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
    rw [this]
    linarith
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact smul_ne_zero (by positivity) hv
  have hwpole : -stereoInv w ≠ spherePole := by
    rw [← h0]
    exact fun h => hw0 (hjinj h)
  have hcommon : -stereoInv w ∈ stereoInv '' Cᶜ ∩
      (fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y) ''
        ball (0 : EuclideanSpace ℝ (Fin 3)) r :=
    ⟨hcompl _ (hVsub ⟨w, hwball, rfl⟩) hwpole, ⟨w, hwball, rfl⟩⟩
  rw [hunion]
  exact hU.union hV ⟨_, hcommon⟩

/-- **The group of the complement of a compact set of space, and of its image in the
3-sphere.**  Let `C` be a compact subset of `ℝ³` with path-connected complement.  Then the
complement in the 3-sphere of the image of `C` under the inverse stereographic projection is
path-connected, and its fundamental group at any base point is isomorphic to the fundamental
group of the complement of `C` at any base point. -/
theorem nonempty_mulEquiv_fundamentalGroup_compl_stereoInv {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hpc : IsPathConnected Cᶜ) :
    IsPathConnected (stereoInv '' C)ᶜ ∧
      ∀ (x : ↥Cᶜ) (y : ↥(stereoInv '' C)ᶜ),
        Nonempty (FundamentalGroup ↥(stereoInv '' C)ᶜ y ≃* FundamentalGroup ↥Cᶜ x) := by
  have hconn := isPathConnected_compl_image_stereoInv hC hpc
  refine ⟨hconn, fun x y => ?_⟩
  have hA : IsClosed (stereoInv '' C) := (hC.image continuous_stereoInv).isClosed
  have hpole : spherePole ∉ stereoInv '' C := by
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  have hAC : ∀ z, stereoInv z ∈ stereoInv '' C ↔ z ∈ C := fun z =>
    ⟨fun ⟨z', hz', h⟩ => stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have : PathConnectedSpace ↥(stereoInv '' C)ᶜ := isPathConnected_iff_pathConnectedSpace.1 hconn
  let ι : C(↥Cᶜ, ↥(stereoInv '' C)ᶜ) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij := map_bijective_of_coe_eq_stereoInv hA hpole hAC ι (fun _ => rfl) x
  let e₁ : FundamentalGroup ↥Cᶜ x ≃* FundamentalGroup ↥(stereoInv '' C)ᶜ (ι x) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι x) hbij
  let p : Path (ι x) y := PathConnectedSpace.somePath (ι x) y
  exact ⟨(e₁.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath p)).symm⟩

end Knot
