/-
A slice surface of a knot as a surface under a level of `ℝ³ × ℝ`.
-/
import Canon.Knot.Slice
import Canon.Lemmas.Knot.LevelSurface
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Slice surfaces as level surfaces

A slice surface of a knot lies in the unit ball of `ℝ⁴`.  After a rotation the knot misses the
pole `(0, 0, 0, 1)`, so it is the image `k.toSphere` of a knot `k` of `ℝ³`, and the surface
misses the pole too.  The inversion at the pole of radius `√2` is a diffeomorphism of `ℝ⁴` minus
the pole; it carries the closed unit ball minus the pole onto the half-space `y₃ ≤ 0` and the
unit sphere minus the pole onto the hyperplane `y₃ = 0`, where it is the stereographic
projection.  So the image of the surface is a compact surface in the half-space `y₃ ≤ 0` whose
points at `y₃ = 0` are the points of `k`; a change of the last coordinate makes it a level
surface over `k` in the sense of `Knot.IsLevelSurface`.

## Main results

* `Knot.poleInversion`: the inversion at the pole, with its coordinates and its values on the
  ball and on the sphere.
* `Knot.poleLevelChart`: the chart of `ℝ⁴` minus the pole with values in `ℝ³ × ℝ`.
* `Knot.IsSliceSurface.exists_isLevelSurface`: a slice surface of genus `g` of a knot `K` gives a
  knot `k` of `ℝ³` with `K` isotopic to `k.toSphere` and a level surface over `k`, homeomorphic
  to the slice surface.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot

/-- The inversion of `ℝ⁴` at the pole `(0, 0, 0, 1)` of the unit sphere, of radius `√2`:
`y ↦ N + 2 (y - N) / ‖y - N‖²`.  It exchanges the closed unit ball minus the pole with the closed
half-space `y₃ ≤ 0`, and on the unit sphere it is the stereographic projection. -/
noncomputable def poleInversion (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanGeometry.inversion (EuclideanSpace.single 3 1) (√2) y

/-- The inversion at the pole is an involution. -/
theorem poleInversion_poleInversion (y : EuclideanSpace ℝ (Fin 4)) :
    poleInversion (poleInversion y) = y :=
  EuclideanGeometry.inversion_inversion _ (by positivity) y

/-- The inversion at the pole fixes the pole and nothing else goes to the pole. -/
theorem poleInversion_eq_pole {y : EuclideanSpace ℝ (Fin 4)} :
    poleInversion y = EuclideanSpace.single 3 1 ↔ y = EuclideanSpace.single 3 1 :=
  EuclideanGeometry.inversion_eq_center (by positivity)

/-- The inversion at the pole is smooth off the pole. -/
theorem contDiffOn_poleInversion :
    ContDiffOn ℝ ∞ poleInversion {EuclideanSpace.single 3 (1 : ℝ)}ᶜ :=
  ContDiffOn.inversion contDiffOn_const contDiffOn_const contDiffOn_id fun _ h => h

/-- The square of the distance to the pole. -/
theorem norm_sub_pole_sq (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y - EuclideanSpace.single 3 1‖ ^ 2 = ‖y‖ ^ 2 - 2 * y 3 + 1 := by
  rw [norm_sq_eq_sum_four, norm_sq_eq_sum_four]
  simp
  ring

/-- The coordinates of the image of a point under the inversion at the pole. -/
theorem poleInversion_apply (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    poleInversion y i = 2 / (‖y‖ ^ 2 - 2 * y 3 + 1) * (y i - (EuclideanSpace.single 3 1 :
      EuclideanSpace ℝ (Fin 4)) i) + (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) i := by
  rw [← norm_sub_pole_sq]
  simp [poleInversion, EuclideanGeometry.inversion, dist_eq_norm, div_pow]

/-- Off the pole, the square of the distance to the pole is positive. -/
theorem norm_sub_pole_sq_pos {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ≠ EuclideanSpace.single 3 1) : 0 < ‖y‖ ^ 2 - 2 * y 3 + 1 := by
  rw [← norm_sub_pole_sq]
  exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hy)) 2

/-- The last coordinate of the image of a point under the inversion at the pole. -/
theorem poleInversion_apply_three (y : EuclideanSpace ℝ (Fin 4))
    (hy : y ≠ EuclideanSpace.single 3 1) :
    poleInversion y 3 = (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 - 2 * y 3 + 1) := by
  have h := norm_sub_pole_sq_pos hy
  rw [poleInversion_apply]
  simp
  field_simp
  ring

/-- The inversion at the pole carries the closed unit ball minus the pole onto the half-space
`y₃ ≤ 0`. -/
theorem poleInversion_apply_three_nonpos_iff {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ≠ EuclideanSpace.single 3 1) :
    poleInversion y 3 ≤ 0 ↔ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := norm_sub_pole_sq_pos hy
  rw [poleInversion_apply_three y hy, div_nonpos_iff, mem_closedBall_zero_iff]
  constructor
  · rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact absurd h h'.not_gt
    · have : ‖y‖ ^ 2 ≤ 1 ^ 2 := by linarith
      exact le_of_sq_le_sq this zero_le_one
  · intro h'
    right
    have : ‖y‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
    exact ⟨by linarith, h.le⟩

/-- The inversion at the pole carries the unit sphere minus the pole onto the hyperplane
`y₃ = 0`. -/
theorem poleInversion_apply_three_eq_zero_iff {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ≠ EuclideanSpace.single 3 1) : poleInversion y 3 = 0 ↔ ‖y‖ = 1 := by
  have h := norm_sub_pole_sq_pos hy
  rw [poleInversion_apply_three y hy, div_eq_zero_iff]
  constructor
  · rintro (h' | h')
    · have : ‖y‖ ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this
    · exact absurd h' h.ne'
  · intro h'
    left
    rw [h']
    ring

/-- On the unit sphere, the first three coordinates of the inversion at the pole are those of
the stereographic projection. -/
theorem poleInversion_of_norm_eq_one {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (h3 : y 3 ≠ 1) :
    (!₂[poleInversion y 0, poleInversion y 1, poleInversion y 2] : EuclideanSpace ℝ (Fin 3)) =
      stereoProj y := by
  have h1 : (1 : ℝ) - y 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  have h2 : ‖y‖ ^ 2 - 2 * y 3 + 1 = 2 * (1 - y 3) := by
    rw [hy]
    ring
  ext i
  fin_cases i <;> simp [poleInversion_apply, h2, stereoProj] <;> field_simp <;>
    exact Or.inl trivial

/-! ### The chart of `ℝ⁴` off the pole with values in `ℝ³ × ℝ` -/

/-- The linear change of the last coordinate into a height: `y ↦ ((y₀, y₁, y₂), 1 + y₃ / C)`. -/
noncomputable def toLevel (C : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[y 0, y 1, y 2], 1 + y 3 / C)

/-- The inverse of `toLevel C`: `(x, u) ↦ (x₀, x₁, x₂, C (u - 1))`. -/
noncomputable def ofLevel (C : ℝ) (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[x.1 0, x.1 1, x.1 2, C * (x.2 - 1)]

/-- The map `ofLevel C` is a left inverse of `toLevel C`. -/
theorem ofLevel_toLevel {C : ℝ} (hC : C ≠ 0) (y : EuclideanSpace ℝ (Fin 4)) :
    ofLevel C (toLevel C y) = y := by
  ext i
  fin_cases i <;> simp [ofLevel, toLevel]
  field_simp

/-- The map `ofLevel C` is a right inverse of `toLevel C`. -/
theorem toLevel_ofLevel {C : ℝ} (hC : C ≠ 0) (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    toLevel C (ofLevel C x) = x := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [ofLevel, toLevel]
  · simp [ofLevel, toLevel]
    field_simp
    ring

/-- The map `toLevel C` is smooth. -/
theorem contDiff_toLevel (C : ℝ) : ContDiff ℝ ∞ (toLevel C) := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  refine ContDiff.prodMk ?_ (contDiff_const.add ((hc 3).div_const C))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2

/-- The map `ofLevel C` is smooth. -/
theorem contDiff_ofLevel (C : ℝ) : ContDiff ℝ ∞ (ofLevel C) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) × ℝ => x.1 j :=
    fun j => contDiff_euclidean.1 contDiff_fst j
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact contDiff_const.mul (contDiff_snd.sub contDiff_const)

/-- The chart of `ℝ⁴` minus the pole with values in `ℝ³ × ℝ`: the inversion at the pole, followed
by the change of the last coordinate `y₃` into the height `1 + y₃ / C`. -/
noncomputable def poleLevelChart (C : ℝ) (hC : C ≠ 0) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun y := toLevel C (poleInversion y)
  invFun x := poleInversion (ofLevel C x)
  source := {EuclideanSpace.single 3 1}ᶜ
  target := ofLevel C ⁻¹' {EuclideanSpace.single 3 1}ᶜ
  map_source' y hy := by
    change ofLevel C (toLevel C (poleInversion y)) ≠ _
    rw [ofLevel_toLevel hC]
    exact fun h => hy (poleInversion_eq_pole.1 h)
  map_target' x hx := fun h => hx (poleInversion_eq_pole.1 h)
  left_inv' y _ := by
    rw [ofLevel_toLevel hC, poleInversion_poleInversion]
  right_inv' x _ := by
    rw [poleInversion_poleInversion, toLevel_ofLevel hC]
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton.preimage (contDiff_ofLevel C).continuous
  continuousOn_toFun :=
    (contDiff_toLevel C).continuous.comp_continuousOn contDiffOn_poleInversion.continuousOn
  continuousOn_invFun :=
    contDiffOn_poleInversion.continuousOn.comp (contDiff_ofLevel C).continuous.continuousOn
      fun _ hx => hx

/-- The chart `poleLevelChart C` is smooth on its domain. -/
theorem contDiffOn_poleLevelChart (C : ℝ) (hC : C ≠ 0) :
    ContDiffOn ℝ ∞ (poleLevelChart C hC) (poleLevelChart C hC).source :=
  (contDiff_toLevel C).comp_contDiffOn contDiffOn_poleInversion

/-- The inverse of the chart `poleLevelChart C` is smooth on its domain. -/
theorem contDiffOn_poleLevelChart_symm (C : ℝ) (hC : C ≠ 0) :
    ContDiffOn ℝ ∞ (poleLevelChart C hC).symm (poleLevelChart C hC).target :=
  contDiffOn_poleInversion.comp (contDiff_ofLevel C).contDiffOn fun _ hx => hx

/-- Transport of an adapted chart `φ` along a chart `e`: if the sets `A` and `A'` correspond
under `e` and `φ` carries `A` onto `B`, then the composite of `e.symm` and `φ` carries `A'` onto
`B`. -/
theorem image_symm_trans_inter_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : OpenPartialHomeomorph Y X) (φ : OpenPartialHomeomorph Y Z)
    {A : Set Y} {A' : Set X} {B : Set Z} (hA : ∀ y ∈ e.source, e y ∈ A' ↔ y ∈ A)
    (hφ : φ '' (φ.source ∩ A) = φ.target ∩ B) :
    (e.symm.trans φ) '' ((e.symm.trans φ).source ∩ A') = (e.symm.trans φ).target ∩ B := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
    have hx' := hx
    rw [OpenPartialHomeomorph.trans_source] at hx'
    obtain ⟨hx1, hx2⟩ := hx'
    refine ⟨(e.symm.trans φ).map_source hx, ?_⟩
    have h1 : e.symm x ∈ A := (hA _ (e.map_target hx1)).1 (by rwa [e.right_inv hx1])
    have h2 : φ (e.symm x) ∈ φ.target ∩ B := by
      rw [← hφ]
      exact ⟨_, ⟨hx2, h1⟩, rfl⟩
    exact h2.2
  · rintro ⟨hz, hzB⟩
    have hz' := hz
    rw [OpenPartialHomeomorph.trans_target] at hz'
    obtain ⟨hz1, hz2⟩ := hz'
    have h2 : z ∈ φ '' (φ.source ∩ A) := by
      rw [hφ]
      exact ⟨hz1, hzB⟩
    obtain ⟨w, ⟨hw, hwA⟩, rfl⟩ := h2
    have hw' : w ∈ e.source := by simpa [φ.left_inv hw] using hz2
    refine ⟨e w, ⟨?_, (hA w hw').2 hwA⟩, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨e.map_source hw', by simpa [e.left_inv hw'] using hw⟩
    · simp [e.left_inv hw']

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ}

/-- A slice surface of the image in the sphere of a knot `k` of `ℝ³` becomes, under the inversion
at the pole, a level surface over `k`. -/
theorem IsSliceSurface.exists_isLevelSurface_of_toSphere
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsSliceSurface k.toSphere S g) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsLevelSurface F k ∧ Nonempty (S ≃ₜ F) := by
  have hcomp : IsCompact S := isCompact_iff_compactSpace.2 h.2.2.compactSpace
  have hmem : ∀ t, (k.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) ∈ S := by
    intro t
    have : (k.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' k.toSphere.carrier :=
      ⟨_, mem_iUnion.2 ⟨0, t, rfl⟩, rfl⟩
    rw [← h.2.1] at this
    exact this.1
  have hsph : ∀ y ∈ S, ‖y‖ = 1 → ∃ t, y = stereoInv (k 0 t) := by
    intro y hy hy1
    have : y ∈ S ∩ sphere 0 1 := ⟨hy, by simpa using hy1⟩
    rw [h.2.1] at this
    obtain ⟨z, hz, rfl⟩ := this
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    exact ⟨t, by rw [Subsingleton.elim i 0]; rfl⟩
  have hN : ∀ y ∈ S, y ≠ EuclideanSpace.single 3 1 := by
    intro y hy hyN
    obtain ⟨t, ht⟩ := hsph y hy (by rw [hyN]; simp)
    exact stereoInv_ne_pole (k 0 t) (ht ▸ hyN)
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) => poleInversion y 3) S :=
    (continuous_apply 3).comp_continuousOn
      ((PiLp.continuous_ofLp 2 _).comp_continuousOn (contDiffOn_poleInversion.continuousOn.mono hN))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hC : 0 < |M| + 1 := by positivity
  set e := poleLevelChart (|M| + 1) hC.ne' with he
  have hsrc : S ⊆ e.source := hN
  have hsnd : ∀ y, (e y).2 = 1 + poleInversion y 3 / (|M| + 1) := fun y => rfl
  refine ⟨e '' S, ⟨?_, ?_, ?_, ?_⟩, ⟨e.homeomorphOfImageSubsetSource hsrc rfl⟩⟩
  · exact hcomp.image_of_continuousOn (e.continuousOn.mono hsrc)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, hqφ, hφ, hφs, hball', hS'⟩ := h.1 q hq
    refine ⟨e.symm.trans φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    rotate_left 4
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨e.map_source (hsrc hq), by simpa [e.left_inv (hsrc hq)] using hqφ⟩
    · exact hφ.comp ((contDiffOn_poleLevelChart_symm _ hC.ne').mono fun x hx => hx.1)
        fun x hx => hx.2
    · exact (contDiffOn_poleLevelChart _ hC.ne').comp (hφs.mono fun z hz => hz.1) fun z hz => hz.2
    · refine image_symm_trans_inter_eq e φ (fun y hy => ?_) hball'
      change (e y).2 ≤ 1 ↔ _
      rw [hsnd, ← poleInversion_apply_three_nonpos_iff hy]
      constructor
      · intro h1
        by_contra h2
        have := div_pos (not_le.1 h2) hC
        linarith
      · intro h1
        have := div_nonpos_of_nonpos_of_nonneg h1 hC.le
        linarith
    · refine image_symm_trans_inter_eq e φ (fun y hy => ?_) hS'
      constructor
      · rintro ⟨y', hy', hyy'⟩
        rwa [← e.injOn (hsrc hy') hy hyy']
      · exact fun hy' => ⟨y, hy', rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hsnd]
    have h1 : |poleInversion y 3| ≤ |M| := (hM y hy).trans (le_abs_self M)
    have h2 : -|M| ≤ poleInversion y 3 := by linarith [neg_abs_le (poleInversion y 3)]
    have h3 : -(|M| + 1) < poleInversion y 3 := by linarith
    have h4 : -1 < poleInversion y 3 / (|M| + 1) := by
      rw [lt_div_iff₀ hC]
      linarith
    linarith
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx1⟩
      have h1 : poleInversion y 3 = 0 := by
        have h2 : 1 + poleInversion y 3 / (|M| + 1) = 1 := hx1
        have h3 : poleInversion y 3 / (|M| + 1) = 0 := by linarith
        rcases div_eq_zero_iff.1 h3 with h4 | h4
        · exact h4
        · exact absurd h4 hC.ne'
      have hy1 : ‖y‖ = 1 := (poleInversion_apply_three_eq_zero_iff (hN y hy)).1 h1
      obtain ⟨t, rfl⟩ := hsph y hy hy1
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change k 0 t = (!₂[poleInversion _ 0, poleInversion _ 1, poleInversion _ 2] : _)
        rw [poleInversion_of_norm_eq_one hy1 (stereoInv_apply_three_ne_one _),
          stereoProj_stereoInv]
      · exact hx1.symm
    · rintro ⟨t, rfl⟩
      have hy1 : ‖(stereoInv (k 0 t) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
      have h1 : poleInversion (stereoInv (k 0 t) : EuclideanSpace ℝ (Fin 4)) 3 = 0 :=
        (poleInversion_apply_three_eq_zero_iff (stereoInv_ne_pole _)).2 hy1
      have h2 : e (stereoInv (k 0 t) : EuclideanSpace ℝ (Fin 4)) = (k 0 t, 1) := by
        refine Prod.ext ?_ ?_
        · change (!₂[poleInversion _ 0, poleInversion _ 1, poleInversion _ 2] : _) = k 0 t
          rw [poleInversion_of_norm_eq_one hy1 (stereoInv_apply_three_ne_one _),
            stereoProj_stereoInv]
        · rw [hsnd, h1]
          simp
      exact ⟨⟨_, hmem t, h2⟩, rfl⟩

/-- **A slice surface as a level surface.**  Let `S` be a slice surface of genus `g` of a knot
`K` in the three-sphere.  Then `K` is isotopic to the image in the sphere of a knot `k` of `ℝ³`
and there is a level surface `F` over `k` in `ℝ³ × ℝ` that is homeomorphic to `S`; it is of
genus `g` with one boundary circle. -/
theorem IsSliceSurface.exists_isLevelSurface (h : IsSliceSurface K S g) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)),
      IsLevelSurface F k ∧ K.IsotopicB k.toSphere ∧ Nonempty (S ≃ₜ F) ∧
        Surface.IsOfType F g 1 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, A, hk, hiso⟩ := K.exists_rotate_eq_toSphere
  have hK : Subtype.val '' (K.rotate A).carrier = A '' (Subtype.val '' K.carrier) := by
    rw [Link.carrier_rotate, image_image, image_image]
    rfl
  have h' : IsSliceSurface (K.rotate A) (A '' S) g :=
    IsSliceSurface.image_of_norm_eq (Φ := A) (Ψ := A.symm) A.contDiff A.symm.contDiff
      A.symm_apply_apply A.apply_symm_apply A.norm_map hK h
  rw [hk] at h' hiso
  obtain ⟨F, hF, ⟨e⟩⟩ := h'.exists_isLevelSurface_of_toSphere
  have e' : S ≃ₜ F := (A.toHomeomorph.image S).trans e
  exact ⟨k, F, hF, hiso, ⟨e'⟩, h.2.2.of_homeomorph e'⟩

end Knot
