/-
A torus with two marked points.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.FurtherTheory.GraphHQFT.TorusPoles

/-!
# A torus with two marked points

The map off the marked points is given by an angle that turns once around each of them, in opposite
directions.

## Main definitions

* `FurtherTheory.GraphHQFT.MarkedSurface.dipole`: the marked surface.

## Main results

* `FurtherTheory.GraphHQFT.MarkedSurface.exists_isMeridian`: the elements `μ` of straight paths.
-/

open Set Filter Topology HQFT DefectTQFT.SurfaceModel Manifold
open FurtherTheorems.GraphHQFT.Dipole (coord coord_zero)
open scoped Manifold unitInterval Real

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace MarkedSurface

open TorusPoles

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The torus with two marked points of the signs `ε`, with a map to `X` that is given by the loop
`l` around them. -/
def dipole (l : Path x x) (ε : Bool → Bool) : MarkedSurface X x where
  toPointedClosedManifold := torus
  marks := poles
  finite_marks := finite_range _
  disjoint_marks := disjoint_left.2 fun m hm h =>
    zero_notMem_poles ((h : m = (0 : FlatTorus 2)) ▸ hm)
  direction a := rayOfNeZero ℝ (towards a.2.choose) (towards_ne_zero _)
  sign a := ε a.2.choose
  mapClass := .mk ⟨(angleLoop l).comp angle, fun m hm => (congrArg (angleLoop l)
    (angle_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 4) ((congrArg coord hm).trans coord_zero))).trans
      (angleLoop_of_mem l FurtherTheorems.GraphHQFT.Dipole.zero_mem_restAngles)⟩

variable (l : Path x x) (ε : Bool → Bool)

/-- The base point of the torus. -/
def dipolePoint : (dipole l ε).Point :=
  ⟨⟨(0 : FlatTorus 2), zero_notMem_poles⟩, rfl⟩

/-- A marked point. -/
def pole (e : Bool) : (dipole l ε).marks :=
  ⟨upright e (1 / 4), e, rfl⟩

theorem choose_pole (e : Bool) : (pole l ε e).2.choose = e :=
  upright_injective (pole l ε e).2.choose_spec

theorem pole_bijective : Function.Bijective (pole l ε) :=
  ⟨fun _ _ h => upright_injective (congrArg Subtype.val h), fun ⟨_, e, h⟩ => ⟨e, Subtype.ext h⟩⟩

/-- The straight path to a marked point. -/
def straight (e : Bool) : (dipole l ε).Arrival (dipolePoint l ε) (pole l ε e) :=
  ⟨TorusPoles.straight e, straight_notMem e, tendsto_inf.2
    ⟨((TorusPoles.straight e).continuous.tendsto' 1 _ (TorusPoles.straight e).target).mono_left
      inf_le_left, tendsto_comap_iff.2 (by
        have h : (dipole l ε).direction (pole l ε e) =
            rayOfNeZero ℝ (towards e) (towards_ne_zero e) :=
          (ray_eq_iff _ _).2 (by rw [choose_pole]; exact .refl _)
        rw [h]
        exact (congrArg (fun v => Tendsto _ _ (𝓝 v)) (normalize_someVector (towards_ne_zero e))).mpr
          (tendsto_const_nhds.congr' (eventually_normalize_straight e |>.mono fun _ => .symm)))⟩⟩

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- A loop along which the angle rises by a full turn has the element of the loop `l`. -/
theorem elem_of_rises {γ : Path (dipolePoint l ε).1 (dipolePoint l ε).1}
    (h : Rises angle γ 0 (0 + 2 * π)) :
    elem φ (.mk γ : (dipole l ε).Loop (dipolePoint l ε)) =
      φ (.op (FundamentalGroup.fromPath (.mk l))) := by
  have h₀ : angle (dipolePoint l ε).1 = ((0 : ℝ) : Real.Angle) :=
    angle_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 4) coord_zero
  refine congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) (Quotient.sound ?_)
  exact homotopic_of_rises l h (h₀ ▸ FurtherTheorems.GraphHQFT.Dipole.zero_mem_restAngles) fun _ => rfl

/-- The element `μ` of the straight path to a marked point is that of the loop or its inverse. -/
theorem exists_isMeridian (e : Bool) : ∃ μ, (straight l ε e).IsMeridian μ ∧ elem φ μ =
    if ε e = e then φ (.op (FundamentalGroup.fromPath (.mk l))) else
      (φ (.op (FundamentalGroup.fromPath (.mk l))))⁻¹ := by
  obtain ⟨μ, hμ, -⟩ := (straight l ε e).existsUnique_isMeridian
  refine ⟨μ, hμ, ?_⟩
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  obtain ⟨t, ⟨q, δ, c, hδ, hc, rfl⟩, ht⟩ := (hμ.and (eventually_rises e)).exists
  have h := ht (N := if ε e then -1 else 1) hδ fun s => by
    refine (hc s).trans (congrArg (turn (M := torus.M) _ _) ?_)
    change (if ε (pole l ε e).2.choose then (-1 : ℝ) else 1) * (((1 : ℤˣ) : ℤ) : ℝ) * _ = _
    rw [choose_pole]
    push_cast
    ring
  have hK : (bif e then -(if ε e then -1 else 1) else if ε e then -1 else 1 : ℤ) =
      if ε e = e then 1 else -1 := by
    generalize ε e = b
    cases e <;> cases b <;> rfl
  rw [hK] at h
  split_ifs at h ⊢
  · have e₁ : ((1 : ℤ) : ℝ) * (2 * π) = 0 + 2 * π := by simp
    exact elem_of_rises l ε φ (e₁ ▸ h)
  · have e₁ : ((-1 : ℤ) : ℝ) * (2 * π) + (1 : ℤ) * (2 * π) = 0 := by simp
    have e₂ : 0 + ((1 : ℤ) : ℝ) * (2 * π) = 0 + 2 * π := by simp
    have h := h.symm.add 1
    rw [e₁, e₂] at h
    rw [← elem_of_rises l ε φ h, ← elem_symm]
    exact congrArg (elem φ) (congrArg Path.Homotopic.Quotient.mk (Path.symm_symm _).symm)

end MarkedSurface

end FurtherTheory.GraphHQFT

end
