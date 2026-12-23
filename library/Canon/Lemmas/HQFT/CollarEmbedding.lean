/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Collars of the bases of an X-cobordism as embedded cylinders

Each base of an X-cobordism has a collar.  Its part at the heights in `[0, 1]` is an embedding
of the cylinder over the base which preserves the orientations: from the incoming base the
cylinder runs upwards, and at the outgoing base its top is on the base.

Route: the differential of such an embedding is invertible, so it is enough to compare the
orientations at the end of each segment of the cylinder.  There both are fixed by the sign rule
of the base, because the differential of a map of manifolds with boundary scales the inward
normal by a nonnegative factor, here nonzero.

## Main results

* `HQFT.XCobordism.exists_baseCollar₀`, `HQFT.XCobordism.exists_baseCollar₁`: the collars.
* `HQFT.XCobordism.exists_collarEmbedding₀`, `HQFT.XCobordism.exists_collarEmbedding₁`: the
  embedded cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold.ProdOverHalfSpace InstantonFloer

universe u v

noncomputable section

namespace HQFT

variable {n : ℕ}

/-- A differentiable map of oriented manifolds with boundary preserves the orientations at the
image of a point of an immersed end, if its differential is invertible there, it sends the point
to the boundary, and the end and its image obey the same sign rule. -/
theorem preservesAt_toOrientation_of_boundaryOrientationDet {Y V N : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) 1 Y] [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) V] [IsManifold (𝓡∂ (n + 1)) 1 V]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
    [IsManifold (𝓡∂ (n + 1)) 1 N] (oY : ManifoldOrientation (𝓡 n) Y)
    (o : ManifoldOrientation (𝓡∂ (n + 1)) V) (o' : ManifoldOrientation (𝓡∂ (n + 1)) N)
    {i : Y → V} {f : V → N} {y : Y}
    (hi : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) i y)
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (i y))
    (hbij : Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (i y)))
    (hb : f (i y) ∈ (𝓡∂ (n + 1)).boundary N)
    (hs : 0 < ((((o.sign (i y) * oY.sign y : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) i y)) *
      ((((o'.sign (f (i y)) * oY.sign y : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (f ∘ i) y))) :
    o.toOrientation.PreservesAt o'.toOrientation f (i y) := by
  rw [ManifoldOrientation.preservesAt_toOrientation_iff]
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) i y
  let D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (i y)
  have hcomp : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (f ∘ i) y = D.comp A := mfderiv_comp y hf hi
  have h0 : ∀ v, D (A v) 0 = 0 := fun v => by
    have h := Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary (hf.comp y hi) hb v
    rw [hcomp] at h
    exact h
  rw [hcomp] at hs
  change 0 < _ * LinearMap.det D.toLinearMap
  have hkey := boundaryOrientationDet_comp_left D h0
  have hdet : LinearMap.det D.toLinearMap ≠ 0 :=
    ((LinearEquiv.ofBijective D.toLinearMap hbij).isUnit_det').ne_zero
  set a := D (EuclideanSpace.single 0 1) 0
  set p := boundaryOrientationDet A
  set q := boundaryOrientationDet (D.comp A)
  set d := LinearMap.det D.toLinearMap
  rw [Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul] at hs
  set σ : ℝ := ((o.sign (i y) : ℤ) : ℝ)
  set τ : ℝ := ((o'.sign (f (i y)) : ℤ) : ℝ)
  set s : ℝ := ((oY.sign y : ℤ) : ℝ)
  have hss : s * s = 1 := ManifoldOrientation.coe_sign_mul_self _
  have hpq : 0 < σ * τ * (p * q) :=
    lt_of_lt_of_eq hs (by linear_combination (σ * τ * p * q) * hss)
  rw [Units.val_mul, Int.cast_mul]
  change 0 < σ * τ * d
  rcases eq_or_lt_of_le (mfderiv_single_zero_nonneg hf hb) with ha | ha
  · have ha' : a = 0 := ha.symm
    rw [ha', zero_mul, zero_eq_mul] at hkey
    rcases hkey with h | h
    · exact absurd h hdet
    · exact absurd hpq (by simp [h])
  · have ha' : 0 < a := ha
    have hp : p ≠ 0 := fun h => by simp [h] at hpq
    have h : σ * τ * d * (p * p) = a * (σ * τ * (p * q)) := by
      linear_combination (-(σ * τ * p)) * hkey
    exact pos_of_mul_pos_left (h ▸ mul_pos ha' hpq) (mul_self_nonneg p)

namespace XManifold

variable {X : Type v} [TopologicalSpace X] {x : X} (M : XManifold.{u} X x n)
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  [IsManifold (𝓡∂ (n + 1)) ∞ N]

/-- A collar read through an involution `e` of `ℝ` which maps `[0, 1]` to nonnegative heights
embeds the cylinder, and preserves the orientations if it does so at the level of height `0`. -/
theorem exists_cylinder_map_of_collar {c : EuclideanHalfSpace 1 × M.M → N}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c) (hci : Injective c)
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (hee : ∀ s, e (e s) = s)
    (he0 : ∀ t : Icc (0 : ℝ) 1, 0 ≤ e t) (o : ManifoldOrientation (𝓡∂ (n + 1)) N)
    {b : Icc (0 : ℝ) 1} (heb : e b = 0) {i : M.M → N} (hi : ∀ m, c (halfLineMk 0, m) = i m)
    (hib : ∀ m, i m ∈ (𝓡∂ (n + 1)).boundary N)
    (hs : ∀ m, 0 < (((((OrientedCylinder.orientation M.orientation).sign (M.slice b m) *
          M.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (M.slice b) m)) *
      ((((o.sign (i m) * M.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) i m))) :
    ∃ j : OrientedCylinder.Space n M.M → N, ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j ∧ Injective j ∧
      (∀ p, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j p)) ∧
      (OrientedCylinder.orientation M.orientation).IsPreserving o j ∧
      ∀ t m, j (M.slice t m) = c (halfLineMk (e t), m) := by
  let g : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1 := fun t => halfLineMk (e t)
  have hg : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ g :=
    contMDiff_halfLineMk_comp (he.contMDiff.comp contMDiff_subtypeVal_Icc) he0
  have hgval : (e ∘ halfLineCoord) ∘ g = Subtype.val := funext fun t => by
    simp only [comp_apply, g]
    rw [halfLineCoord_mk_of_nonneg (he0 t), hee]
  have hgi : Injective g := Injective.of_comp (hgval ▸ Subtype.val_injective)
  have hgd : ∀ t, Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) g t) := fun t => by
    have h := mfderiv_comp t
      (((he.contMDiff.comp contMDiff_halfLineCoord) (g t)).mdifferentiableAt (by simp))
      ((hg t).mdifferentiableAt (by simp))
    rw [hgval] at h
    have h2 := injective_mfderiv_subtypeVal_Icc t
    rw [h] at h2
    exact Injective.of_comp h2
  let D := ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M.M) ∞
  let G : OrientedCylinder.Space n M.M → EuclideanHalfSpace 1 × M.M := Prod.map g id ∘ D.symm
  let j : OrientedCylinder.Space n M.M → N := c ∘ G
  have hG : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ 1).prod (𝓡 n)) ∞ G :=
    (hg.prodMap contMDiff_id).comp D.symm.contMDiff
  have hj : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j := hc.contMDiff.comp hG
  have hjd : ∀ p, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j p) := fun p => by
    have hgp : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g (D.symm p).1 :=
      (hg _).mdifferentiableAt (by simp)
    rw [mfderiv_comp p ((hc _).mdifferentiableAt (by simp)) ((hG p).mdifferentiableAt (by simp)),
      mfderiv_comp p (((hg.prodMap contMDiff_id) _).mdifferentiableAt (by simp))
        ((D.symm.contMDiff p).mdifferentiableAt (by simp)),
      mfderiv_prodMap hgp mdifferentiableAt_id, mfderiv_id]
    exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (((hgd _).prodMap injective_id).comp
        (D.symm.mfderivToContinuousLinearEquiv (by simp) p).injective)
  have hjslice : ∀ t m, j (M.slice t m) = c (halfLineMk (e t), m) := fun _ _ => rfl
  refine ⟨j, hj, hci.comp ((hgi.prodMap injective_id).comp D.symm.injective), hjd, fun p => ?_,
    hjslice⟩
  obtain ⟨⟨t₀, m⟩, rfl⟩ := D.surjective p
  have hji : j ∘ M.slice b = i := funext fun m' => by
    rw [comp_apply, hjslice, heb, hi]
  have hbij : ∀ q, Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j q) := fun q =>
    let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j q
    ⟨hjd q, L.toLinearMap.injective_iff_surjective.1 (hjd q)⟩
  have hcont : Continuous fun t => M.slice t m :=
    (ModelChange.homeomorph _ _ _).continuous.comp (continuous_id.prodMk continuous_const)
  refine (ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).1
    (Manifold.Orientation.PreservesAt.of_isPreconnected (x₀ := M.slice b m)
      (isPreconnected_range hcont) (fun q _ => (hj q).of_le (by simp)) (fun q _ => hbij q)
      ⟨b, rfl⟩ ?_ ⟨t₀, rfl⟩)
  refine preservesAt_toOrientation_of_boundaryOrientationDet M.orientation _ _
    ((M.contMDiff_slice b m).mdifferentiableAt (by simp)) ((hj _).mdifferentiableAt (by simp))
    (hbij _) ?_ ?_
  · rw [← comp_apply (f := j), hji]
    exact hib m
  · rw [← comp_apply (f := j), hji]
    exact hs m

end XManifold

namespace XCobordism

variable {X : Type v} [TopologicalSpace X] {x : X} (W : XCobordism.{u} X x n)

/-- The incoming base of an X-cobordism has a collar. -/
theorem exists_baseCollar₀ : ∃ c : EuclideanHalfSpace 1 × W.base₀.M → W.W,
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c ∧ Injective c ∧
      ∀ m, c (halfLineMk 0, m) = W.incl₀ m :=
  exists_collar_of_embedding W.contMDiff₀ W.isClosedEmbedding₀.injective
    (fun m => W.range_union.subset (Or.inl ⟨m, rfl⟩))
    (Bordism.HQFTBridge.injective_mfderiv_incl₀ W.toCobordism)

/-- The outgoing base of an X-cobordism has a collar. -/
theorem exists_baseCollar₁ : ∃ c : EuclideanHalfSpace 1 × W.base₁.M → W.W,
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c ∧ Injective c ∧
      ∀ m, c (halfLineMk 0, m) = W.incl₁ m :=
  exists_collar_of_embedding W.contMDiff₁ W.isClosedEmbedding₁.injective
    (fun m => W.range_union.subset (Or.inr ⟨m, rfl⟩))
    (Bordism.HQFTBridge.injective_mfderiv_incl₁ W.toCobordism)

/-- The heights in `[0, 1]` of a collar of the incoming base form an embedded cylinder over it
with the same orientation, whose bottom is on the base. -/
theorem exists_collarEmbedding₀ {c : EuclideanHalfSpace 1 × W.base₀.M → W.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = W.incl₀ m) :
    ∃ j : W.xBase₀.cylinderCobordism.W → W.W, ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j ∧
      Injective j ∧ (∀ p, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j p)) ∧
      W.xBase₀.cylinderCobordism.orientation.IsPreserving W.orientation j ∧
      ∀ t m, j (W.xBase₀.slice t m) = c (halfLineMk t, m) :=
  W.xBase₀.exists_cylinder_map_of_collar (e := id) hc hci contDiff_id (fun _ => rfl)
    (fun t => t.2.1) W.orientation (b := ⊥) rfl hc0
    (fun m => W.range_union.subset (Or.inl ⟨m, rfl⟩))
    fun m => mul_pos_of_neg_of_neg (W.xBase₀.cylinderCobordism.orientation₀ m) (W.orientation₀ m)

/-- The heights in `[0, 1]` of a collar of the outgoing base form, read downwards, an embedded
cylinder over it with the same orientation, whose top is on the base. -/
theorem exists_collarEmbedding₁ {c : EuclideanHalfSpace 1 × W.base₁.M → W.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = W.incl₁ m) :
    ∃ j : W.xBase₁.cylinderCobordism.W → W.W, ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j ∧
      Injective j ∧ (∀ p, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j p)) ∧
      W.xBase₁.cylinderCobordism.orientation.IsPreserving W.orientation j ∧
      ∀ (t : Icc (0 : ℝ) 1) m, j (W.xBase₁.slice t m) = c (halfLineMk (1 - t), m) :=
  W.xBase₁.exists_cylinder_map_of_collar (e := fun s => 1 - s) hc hci
    (contDiff_const.sub contDiff_id) (fun _ => sub_sub_self _ _)
    (fun t => sub_nonneg.2 t.2.2) W.orientation (b := ⊤) (sub_self _) hc0
    (fun m => W.range_union.subset (Or.inr ⟨m, rfl⟩))
    fun m => mul_pos (W.xBase₁.cylinderCobordism.orientation₁ m) (W.orientation₁ m)

end XCobordism

end HQFT

end
