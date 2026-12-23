/-
Necks over products of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Visible
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Pairing

/-!
# Necks around surfaces

The product of an annulus and a closed surface is the neck around a hole along the surface.  Its
covering has no extension to the hole, and the bundle is not trivial on the surface.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck`: the necks, with their coverings
  `FurtherProofs.PropertyP.SurfaceNeck.piece`.
* `FurtherProofs.PropertyP.SurfaceNeck.places`: parallel copies of the surface in the neck.
* `FurtherProofs.PropertyP.SurfaceNeck.IsIn K X k`: the twisted space `X` contains the neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace AlgebraicTopology

noncomputable section

namespace FurtherProofs.PropertyP

/-- The standard frame of the plane. -/
def planeFrame (i : Fin 2) (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z := (![1, Complex.I] i : ℂ)

theorem isLocalFrameOn_planeFrame : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ planeFrame univ := by
  refine ⟨fun {z} _ => ?_, fun {z} _ => ?_, fun i => ?_⟩
  · have h := Complex.basisOneI.linearIndependent
    rwa [Complex.coe_basisOneI] at h
  · have h := Complex.basisOneI.span_eq
    rw [Complex.coe_basisOneI] at h
    exact h.ge
  · exact (contMDiff_vectorSpace_iff_contDiff (V := planeFrame i).2 contDiff_const).contMDiffOn

/-- A closed surface with two maps to the circle, the second of which has an odd product with some
map, and an orthonormal frame of the sum of its tangent bundle and a line. -/
structure SurfaceNeck where
  /-- The surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [connectedSpace : ConnectedSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  /-- The normal parts of the frame. -/
  normal : Fin 3 → carrier → ℝ
  /-- The tangent parts of the frame. -/
  tangent : Fin 3 → (s : carrier) → TangentSpace (𝓡 2) s
  isStableFrame : IsStableFrame (𝓡 2) normal tangent
  /-- The first map to the circle. -/
  left : carrier → ℂ
  /-- The second map to the circle. -/
  right : carrier → ℂ
  contMDiff_left : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ left
  contMDiff_right : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ right
  norm_left (s : carrier) : ‖left s‖ = 1
  norm_right (s : carrier) : ‖right s‖ = 1
  exists_odd : ∃ (o : Manifold.Orientation (𝓡 2) carrier) (u : carrier → ℂ) (m : ℤ),
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u right = m

namespace SurfaceNeck

instance : CoeSort SurfaceNeck Type := ⟨carrier⟩

variable (K : SurfaceNeck)

instance : TopologicalSpace K := K.topologicalSpace
instance : T2Space K := K.t2Space
instance : CompactSpace K := K.compactSpace
instance : ConnectedSpace K := K.connectedSpace
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) K := K.chartedSpace
instance : IsManifold (𝓡 2) ∞ K := K.isManifold

/-- The Euler characteristic of the surface, with the opposite sign. -/
def complexity : ℤ := -eulerCharacteristic K

/-- The product of an annulus and the surface. -/
def region : Opens (ℂ × K) where
  carrier := {p | Real.exp (-1) < ‖p.1‖ ∧ ‖p.1‖ < Real.exp 1}
  is_open' := (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_fst.norm continuous_const)

variable {K} in
theorem ne_zero_of_mem {p : ℂ × K} (hp : p ∈ K.region) : p.1 ≠ 0 := fun h => by
  have h1 := (Real.exp_pos (-1)).trans hp.1
  simp [h] at h1

/-- The functions whose square roots define the covering. -/
def label : Fin 2 → ℂ × K → ℂ := ![fun p => K.left p.2 * p.1, fun p => K.right p.2]

theorem isLabelling : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) K.label K.region where
  contMDiffOn := by
    refine Fin.forall_fin_two.2 ⟨?_, (K.contMDiff_right.comp contMDiff_snd).contMDiffOn⟩
    exact contMDiffOn_complex_mul (K.contMDiff_left.comp contMDiff_snd).contMDiffOn
      contMDiffOn_fst
  ne_zero := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => mul_ne_zero ?_ (ne_zero_of_mem hp), fun p _ => ?_⟩
    · exact norm_ne_zero_iff.1 (K.norm_left p.2 ▸ one_ne_zero)
    · exact norm_ne_zero_iff.1 (K.norm_right p.2 ▸ one_ne_zero)

theorem finrank_neck : finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 2)) = 4 := by simp

/-- The frame of the product with the plane. -/
theorem isLocalFrameOn : IsLocalFrameOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (ℂ × EuclideanSpace ℝ (Fin 2)) ∞
    (stableFrame planeFrame K.normal K.tangent) univ :=
  isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame K.isStableFrame

/-- **The covering of the neck.** -/
def piece : Piece (Fin 2 → ℤˣ) pairTwist := K.isLabelling.piece finrank_neck K.isLocalFrameOn

/-- The projection of the covering. -/
def base : K.piece → ℂ × K := K.isLabelling.base finrank_neck K.isLocalFrameOn

variable {K}

theorem base_mem (x : K.piece) : K.base x ∈ K.region := IsLabelling.base_mem x

@[simp] theorem base_smul (g : Fin 2 → ℤˣ) (x : K.piece) : K.base (g • x) = K.base x :=
  IsLabelling.base_smul g x

theorem contMDiff_base : ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ K.base := IsLabelling.contMDiff_base

theorem isLocalDiffeomorph_base : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ K.base :=
  IsLabelling.isLocalDiffeomorph_base

theorem mfderiv_base_frame (i : Fin 4) (x : K.piece) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) K.base x (K.piece.frame i x) =
      stableFrame planeFrame K.normal K.tangent i (K.base x) :=
  IsLabelling.mfderiv_base_frame i x

/-- The points of the covering over one point are an orbit. -/
theorem base_eq_iff {x y : K.piece} : K.base x = K.base y ↔ ∃ g : Fin 2 → ℤˣ, g • x = y :=
  IsLabelling.base_eq_iff

theorem range_base : range K.base = K.region := IsLabelling.range_base

/-- The part of the covering over a compact set is compact. -/
theorem isCompact_preimage_base {C : Set (ℂ × K)} (hC : IsCompact C) (h : C ⊆ K.region) :
    IsCompact (K.base ⁻¹' C) := IsLabelling.isCompact_preimage_base hC h

variable (K)

/-- The coordinate in the plane. -/
def plane (x : K.piece) : ℂ := (K.base x).1

variable {K}

theorem contMDiff_plane : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ K.plane := contMDiff_fst.comp contMDiff_base

theorem plane_ne_zero (x : K.piece) : K.plane x ≠ 0 := ne_zero_of_mem (base_mem x)

variable (K)

/-- The neck as a slab: the time is the logarithm of the radius. -/
def slab : Slab K.piece where
  region := univ
  time x := (Real.log ‖K.plane x‖ + 1) / 2
  isOpen_region := isOpen_univ
  smul_mem _ _ _ := trivial
  time_smul g x _ := by rw [plane, plane, base_smul]
  contMDiffOn_time := fun x _ => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (Real.log ‖z‖ + 1) / 2) (K.plane x) :=
      (((contDiffAt_norm ℝ (plane_ne_zero x)).log (norm_ne_zero_iff.2 (plane_ne_zero x))).add
        contDiffAt_const).div_const 2
    exact (h1.contMDiffAt.comp x (contMDiff_plane x)).contMDiffWithinAt
  isCompact {a b} ha hb := by
    have h1 : IsCompact {z : ℂ | Real.exp (2 * a - 1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (2 * b - 1)} := by
      refine (isCompact_closedBall (0 : ℂ) (Real.exp (2 * b - 1))).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
      simpa using hz.2
    convert isCompact_preimage_base (h1.prod (isCompact_univ (X := K))) ?_ using 1
    · ext x
      have h2 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (plane_ne_zero x)
      have h3 : (Real.exp (2 * a - 1) ≤ ‖K.plane x‖ ∧ ‖K.plane x‖ ≤ Real.exp (2 * b - 1)) ↔
          (Real.log ‖K.plane x‖ + 1) / 2 ∈ Icc a b := by
        rw [← Real.le_log_iff_exp_le h2, ← Real.log_le_iff_le_exp h2, mem_Icc]
        constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
      exact ⟨fun hx => ⟨h3.2 hx.2, trivial⟩, fun hx => ⟨trivial, h3.1 hx.1⟩⟩
    · rintro ⟨z, s⟩ ⟨hz, -⟩
      exact ⟨(Real.exp_lt_exp.2 (by linarith)).trans_le hz.1,
        hz.2.trans_lt (Real.exp_lt_exp.2 (by linarith))⟩

/-- The angle in the plane is a map of the neck to the circle. -/
theorem isAngle_slab : K.slab.IsAngle fun x => K.plane x / ‖K.plane x‖ where
  contMDiffOn := fun x _ => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) (K.plane x) :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (contDiffAt_norm ℝ (plane_ne_zero x))).inv (by simpa using plane_ne_zero x))
    exact (h1.contMDiffAt.comp x (contMDiff_plane x)).contMDiffWithinAt
  norm_eq_one x _ := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (plane_ne_zero x))]
  apply_smul g x _ := by rw [plane, plane, base_smul]

/-- The places of `m` parallel copies of the surface in the neck. -/
def places {X : TwistedSpace} {k : K.piece → X.toPiece} (hk : Piece.IsPart k) (m : ℕ) :
    List (Place X.toPiece) :=
  (K.slab.map hk).places 0 (List.replicate m ⟨_, K.isAngle_slab.map hk⟩)

/-- **The twisted space `X` contains the neck**: the orientation and the spin structure are those of
`X`, and up to a homotopy the complex structure of `X` is that of the product of the plane and the
surface. -/
structure IsIn (X : TwistedSpace) (k : K.piece → X.toPiece) : Prop where
  isPart : Piece.IsPart k
  carriesField : Piece.CarriesField k (fun x => normalField K.normal (K.base x).2) X.complexField

end SurfaceNeck

end FurtherProofs.PropertyP
