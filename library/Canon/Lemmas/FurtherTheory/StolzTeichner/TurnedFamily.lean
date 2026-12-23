import Canon.Lemmas.FurtherTheory.StolzTeichner.Plane
import Canon.Lemmas.FurtherTheory.StolzTeichner.WholePlane
import Mathlib.Analysis.Complex.Circle

/-!
# Turned charts of the super Euclidean plane

The elements `v` of `Spin(2)` turn the coordinates of a chart, `z` by `v²` and `θ` by `v⁻¹`.  An
open piece of the plane with all its turned charts is a family of super Euclidean surfaces.

## Main definitions

* `FurtherTheory.PlaneIsometry.rotation V v`: the rotation by `v`.
* `FurtherTheory.PlaneChart.turn`: the turned charts.
* `FurtherTheory.turnedFamily q hD`: the piece of the plane with these charts.
* `FurtherTheory.plane`: the plane over the point.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {M S : CSManifold.{u}}

theorem conj_circle_sq (v : Circle) : starRingEnd ℂ ((v : ℂ) ^ 2) = ((v⁻¹ : Circle) : ℂ) ^ 2 := by
  rw [map_pow, ← Circle.coe_inv_eq_conj]

/-- The point turned by the element `v` of `Spin(2)`. -/
def PlanePoint.turn {U : Opens M.space} (m : PlanePoint M U) (v : Circle) : PlanePoint M U where
  z := (v : ℂ) ^ 2 • m.z
  zbar := ((v⁻¹ : Circle) : ℂ) ^ 2 • m.zbar
  θ := ((v⁻¹ : Circle) : ℂ) • m.θ
  parity_z := by rw [(M.functions U).parity_smul, m.parity_z]
  parity_zbar := by rw [(M.functions U).parity_smul, m.parity_zbar]
  parity_θ := by rw [(M.functions U).parity_smul, m.parity_θ, smul_neg]
  conj x hx := by
    obtain ⟨c, hc, hc'⟩ := m.conj x hx
    refine ⟨_, hc.smul hx _, ?_⟩
    rw [map_mul, conj_circle_sq]
    exact hc'.smul hx _

theorem PlanePoint.turn_turn {U : Opens M.space} (m : PlanePoint M U) (v w : Circle) :
    (m.turn v).turn w = m.turn (w * v) := by
  refine PlanePoint.ext ?_ ?_ ?_
  · change _ ^ 2 • _ ^ 2 • _ = _ ^ 2 • _
    rw [smul_smul, ← mul_pow, Circle.coe_mul]
  · change _ ^ 2 • _ ^ 2 • _ = _ ^ 2 • _
    rw [smul_smul, ← mul_pow, mul_inv, Circle.coe_mul]
  · change _ • _ • _ = _ • _
    rw [smul_smul, mul_inv, Circle.coe_mul]

theorem PlanePoint.turn_one {U : Opens M.space} (m : PlanePoint M U) : m.turn 1 = m := by
  refine PlanePoint.ext ?_ ?_ ?_
  · change _ ^ 2 • _ = _
    rw [Circle.coe_one, one_pow, one_smul]
  · change _ ^ 2 • _ = _
    rw [inv_one, Circle.coe_one, one_pow, one_smul]
  · change _ • _ = _
    rw [inv_one, Circle.coe_one, one_smul]

theorem PlanePoint.turn_restrict {U V : Opens M.space} (m : PlanePoint M U) (h : V ≤ U)
    (v : Circle) : (m.restrict h).turn v = (m.turn v).restrict h :=
  PlanePoint.ext (map_smul _ _ _).symm (map_smul _ _ _).symm (map_smul _ _ _).symm

theorem PlanePoint.turn_pullback {N : CSManifold.{u}} {U : Opens N.space} (m : PlanePoint N U)
    (f : Hom M N) (v : Circle) : (m.pullback f).turn v = (m.turn v).pullback f :=
  PlanePoint.ext (map_smul _ _ _).symm (map_smul _ _ _).symm (map_smul _ _ _).symm

theorem PlanePoint.turn_move (a : PlanePoint M ⊤) (ε : ℤˣ) (m : PlanePoint M ⊤)
    (v : Circle) : (a.move ε m).turn v = (a.turn v).move ε (m.turn v) := by
  refine PlanePoint.ext (smul_add _ _ _) ?_ ?_
  · change _ • (a.zbar + m.zbar + a.θ * ((ε : ℤ) • m.θ)) = _ • a.zbar + _ • m.zbar +
      (_ • a.θ) * ((ε : ℤ) • (_ • m.θ))
    rw [smul_add, smul_add, smul_comm (ε : ℤ), smul_mul_smul_comm, pow_two]
  · change _ • (a.θ + (ε : ℤ) • m.θ) = _ • a.θ + (ε : ℤ) • _ • m.θ
    rw [smul_add, smul_comm (ε : ℤ)]

theorem PlanePoint.turn_comp {N : CSManifold.{u}} (m : PlanePoint N ⊤) (f : Hom M N)
    (v : Circle) : (m.turn v).comp f = (m.comp f).turn v := by
  rw [comp, comp, ← turn_pullback, turn_restrict]

theorem PlanePoint.turn_eq_iff {U : Opens M.space} {m m' : PlanePoint M U} {v : Circle} :
    m.turn v = m' ↔ m = m'.turn v⁻¹ := by
  constructor
  · rintro rfl
    rw [turn_turn, inv_mul_cancel, turn_one]
  · rintro rfl
    rw [turn_turn, mul_inv_cancel, turn_one]

/-- The rotation of the plane by the element `v` of `Spin(2)`. -/
def PlaneIsometry.rotation (V : Opens S.space) (v : Circle) : PlaneIsometry S V where
  shift :=
    { z := 0
      zbar := 0
      θ := 0
      parity_z := map_zero _
      parity_zbar := map_zero _
      parity_θ := by rw [map_zero, neg_zero]
      conj := fun x hx => ⟨0, by
        have := S.hasValue_algebraMap hx 0
        rw [map_zero] at this
        exact ⟨this, by rwa [map_zero]⟩⟩ }
  spin := Units.map (algebraMap ℂ (S.functions V)).toMonoidHom (Circle.toUnits v)
  parity_spin := by
    change (S.functions V).parity (algebraMap ℂ _ (v : ℂ)) = algebraMap ℂ _ (v : ℂ)
    rw [Algebra.algebraMap_eq_smul_one, (S.functions V).parity_smul, map_one]
  norm_spin x hx := ⟨v, Circle.norm_coe v, S.hasValue_algebraMap hx v⟩

theorem restrict_pullback_algebraMap (p : Hom M S) {V : Opens S.space} {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap V) (c : ℂ) :
    M.restrict hW (p.pullback V (algebraMap ℂ _ c)) = algebraMap ℂ _ c := by
  rw [AlgHom.commutes, AlgHom.commutes]

theorem PlaneIsometry.sends_rotation (p : Hom M S) {V : Opens S.space} {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap V) (v : Circle) (m : PlanePoint M W) :
    (PlaneIsometry.rotation V v).Sends p hW m (m.turn v) := by
  have h := restrict_pullback_algebraMap p hW
  have h0 : M.restrict hW (p.pullback V 0) = 0 := by rw [map_zero, map_zero]
  refine PlanePoint.ext ?_ ?_ ?_
  · change _ ^ 2 • _ = M.restrict hW (p.pullback V 0) +
      M.restrict hW (p.pullback V (algebraMap ℂ _ (v : ℂ))) ^ 2 * _
    rw [h0, h, zero_add, ← map_pow, ← Algebra.smul_def]
  · change _ ^ 2 • _ = M.restrict hW (p.pullback V 0) +
      M.restrict hW (p.pullback V (algebraMap ℂ _ ((v⁻¹ : Circle) : ℂ))) ^ 2 * _ +
        M.restrict hW (p.pullback V 0) * _
    rw [h0, h, zero_add, zero_mul, add_zero, ← map_pow, ← Algebra.smul_def]
  · change _ • _ = M.restrict hW (p.pullback V 0) +
      M.restrict hW (p.pullback V (algebraMap ℂ _ ((v⁻¹ : Circle) : ℂ))) * _
    rw [h0, h, zero_add, ← Algebra.smul_def]

namespace PlaneChart

/-- The chart turned by the element `v` of `Spin(2)`. -/
def turn (c : PlaneChart M) (v : Circle) : PlaneChart M := ⟨c.domain, c.coords.turn v⟩

theorem isometricAt_turn (p : Hom M S) (c : PlaneChart M) (v w : Circle) {y : M.space}
    (hy : y ∈ c.domain) : IsometricAt p (c.turn v) (c.turn w) y := by
  refine ⟨⊤, .rotation ⊤ (w * v⁻¹), c.domain, le_rfl, le_rfl, le_top, hy, ?_⟩
  have := PlaneIsometry.sends_rotation (V := ⊤) p (le_top : c.domain ≤ _) (w * v⁻¹)
    ((c.coords.turn v).restrict le_rfl)
  rw [PlanePoint.turn_restrict] at this
  change PlaneIsometry.Sends p _ _ _ (((c.coords.turn v).turn _).restrict _) at this
  rw [PlanePoint.turn_turn, inv_mul_cancel_right] at this
  exact this

theorem IsOpenEmbedding.turn {p : Hom M S} {c : PlaneChart M} (h : c.IsOpenEmbedding p)
    (v : Circle) : (c.turn v).IsOpenEmbedding p := by
  obtain ⟨O, hO, h1, h2⟩ := h
  refine ⟨(fun x : S.space × ℂ => (x.1, ((v⁻¹ : Circle) : ℂ) ^ 2 * x.2)) ⁻¹' O,
    hO.preimage (by fun_prop), fun y hy => ?_, fun T f m hm => ?_⟩
  · obtain ⟨w, hw, hwO⟩ := h1 y hy
    refine ⟨_, hw.smul hy ((v : ℂ) ^ 2), ?_⟩
    change (p y, ((v⁻¹ : Circle) : ℂ) ^ 2 * ((v : ℂ) ^ 2 * w)) ∈ O
    rwa [← mul_assoc, ← mul_pow, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_pow, one_mul]
  · refine (existsUnique_congr fun g => and_congr_right fun _ => and_congr_right fun _ => ?_).1
      (h2 T f (m.turn v⁻¹) fun t => ?_)
    · change c.coords.pullback g = (m.turn v⁻¹).restrict le_top ↔
        (c.coords.turn v).pullback g = m.restrict le_top
      rw [← PlanePoint.turn_pullback, PlanePoint.turn_eq_iff, PlanePoint.turn_restrict]
    · obtain ⟨w, hw, hwO⟩ := hm t
      exact ⟨_, hw.smul (U := ⊤) trivial _, hwO⟩

end PlaneChart

/-- An open piece of the plane over a superdomain, with all turned charts. -/
def turnedFamily {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)} (q : ℕ) (hD : ∀ x ∈ D, x.1 ∈ V) :
    EuclideanFamily (superDomain p q V) where
  total := planeDomain q D
  proj := planeProj q hD
  atlas := range (standardChart q D).turn
  isOpenEmbedding := by
    rintro _ ⟨v, rfl⟩
    exact ((planeFamily q hD).isOpenEmbedding _ rfl).turn v
  exists_chart y := ⟨_, ⟨1, rfl⟩, y.2⟩
  isometricAt := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ y hy -
    exact PlaneChart.isometricAt_turn _ _ v w hy

section Turned

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}

end Turned

section Turn

variable {p : ℕ} (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) (v : Circle)

/-- The map of the plane over a superdomain that sends `z` to `v² z` and `θ` to `v⁻¹ θ`. -/
def turnMap : Hom (wholePlane q V) (wholePlane q V) :=
  toWhole (wholeProj q V) ((standardPoint q _).turn v)

theorem wholeProj_comp_turnMap : (wholeProj q V).comp (turnMap q V v) = wholeProj q V :=
  (toWhole_spec _ _).1

theorem standardPoint_comp_turnMap :
    (standardPoint q _).comp (turnMap q V v) = (standardPoint q _).turn v :=
  (toWhole_spec _ _).2

/-- The rotation of the plane over a superdomain as an isometry, for any choice of charts. -/
def turnIsometry {A' : Set (Opens (wholePlane q V).space)} {hA' : ∀ y, ∃ U ∈ A', y ∈ U}
    {A : Set (Opens (wholePlane q V).space)} {hA : ∀ y, ∃ U ∈ A, y ∈ U} :
    EuclideanFamily.Isometry (.id _) (wholeFamily A' hA') (wholeFamily A hA) where
  map := turnMap q V v
  proj_comp := wholeProj_comp_turnMap q V v
  isometricAt := by
    rintro _ ⟨U', -, rfl⟩ _ ⟨U, -, rfl⟩ y hy hy'
    let W := U' ⊓ Opens.comap (turnMap q V v).toContinuousMap U
    have e := ((standardPoint q _).restrict_pullback_restrict (inf_le_right : W ≤ _)).trans
      (congrArg (fun m : PlanePoint _ ⊤ => m.restrict (le_top : W ≤ ⊤))
        (standardPoint_comp_turnMap q V v))
    have e' := (standardPoint q (wholeOpens V)).restrict_restrict le_top (inf_le_left : W ≤ U')
    have h := PlaneIsometry.sends_rotation (V := ⊤) (wholeProj q V) (fun _ _ => trivial) v
      ((standardPoint q (wholeOpens V)).restrict (le_top : W ≤ ⊤))
    rw [PlanePoint.turn_restrict] at h
    exact ⟨⊤, .rotation ⊤ v, W, inf_le_left, inf_le_right, fun _ _ => trivial, ⟨hy, hy'⟩,
      (iff_of_eq (congrArg₂ ((PlaneIsometry.rotation ⊤ v).Sends _ _) e' e)).mpr h⟩

end Turn

/-- The super Euclidean plane over the point, with its standard chart. -/
def plane : EuclideanFamily (superDomain 0 0 ⊤) := wholeFamily {⊤} fun _ => ⟨⊤, rfl, trivial⟩

end FurtherTheory

end
