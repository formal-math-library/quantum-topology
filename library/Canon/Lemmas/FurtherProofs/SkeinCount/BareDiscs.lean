/-
Discs with boundary on a Lagrangian cylinder, as bare maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscMaps

/-!
# Discs as bare maps

The discs `z ↦ (f z, 0, 0)` in `ℂ³` with boundary on the Lagrangian cylinder `{|z₁| = 1} × ℝ × ℝ`.
-/

open Set
open scoped Manifold ComplexConjugate

noncomputable section

namespace SkeinCount.DiscMaps

open Canon.Models.CayleyDisc

/-- A function on the disc that is not constant and has modulus one on the circle, as a bare map
along the first axis. -/
abbrev discMap (f : Surface → ℂ) (hf : Continuous f) (hb : ∀ p, ‖val p‖ = 1 → ‖f p‖ = 1)
    (hc : ∀ c, ∃ p, f p ≠ c) : BareMap cylinder where
  carrier := Surface
  toFun p := axis (f p)
  continuous_toFun := axis.continuous.comp hf
  mapsTo_boundary p hp := axis_mem_cylinder.2 (hb p ((mem_boundary_iff p).1 hp))
  isBare p := by
    obtain ⟨q, hq⟩ := hc (f p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
      fun h => hq (axis_injective h)⟩

/-- The disc `z ↦ (z, 0, 0)`. -/
abbrev disc : BareMap cylinder :=
  discMap val continuous_val (fun _ h => h) exists_val_ne

/-- The disc `z ↦ (-z, 0, 0)`. -/
abbrev turnedDisc : BareMap cylinder :=
  discMap (fun p => -val p) continuous_val.neg (fun _ h => (norm_neg _).trans h) fun c =>
    (exists_val_ne (-c)).imp fun _ h h' => h (neg_eq_iff_eq_neg.1 h')

/-- The disc `z ↦ (conj z, 0, 0)`. -/
abbrev conjDisc : BareMap cylinder :=
  discMap (fun p => conj (val p)) (Complex.continuous_conj.comp continuous_val)
    (fun _ h => (RCLike.norm_conj _).trans h) fun c =>
      (exists_val_ne (conj c)).imp fun _ h h' => h (by rw [← h', Complex.conj_conj])

/-- The disc `z ↦ (z, s, 0)`. -/
abbrev shiftedDisc (s : ℝ) : BareMap cylinder where
  carrier := Surface
  toFun p := axis (val p) + Pi.single 1 (s : ℂ)
  continuous_toFun := (axis.continuous.comp continuous_val).add continuous_const
  mapsTo_boundary p hp := by
    simpa [cylinder, axis] using (mem_boundary_iff p).1 hp
  isBare p := by
    obtain ⟨q, hq⟩ := exists_val_ne (val p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
      fun h => hq (axis_injective (add_right_cancel h))⟩

/-- The disc `z ↦ (s Re z, 0, 0)`, with boundary on `ℝ³`. -/
abbrev flatDisc {s : ℝ} (hs : s ≠ 0) : BareMap (range SkeinsOnBranes.Flat.real) where
  carrier := Surface
  toFun p := (s * (val p).re) • SkeinsOnBranes.Flat.real (EuclideanSpace.single 0 1)
  continuous_toFun :=
    (continuous_const.mul (Complex.continuous_re.comp continuous_val)).smul continuous_const
  mapsTo_boundary _ _ := ⟨_, map_smul SkeinsOnBranes.Flat.real _ _⟩
  isBare p := by
    obtain ⟨b, hb⟩ : ∃ b, (val (pole b)).re ≠ (val p).re := by
      by_contra! h
      have h1 := (h true).trans (h false).symm
      norm_num [val_pole, centre] at h1
    refine ⟨pole b, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
      fun h => hb ?_⟩
    have h1 := congrFun h 0
    simpa [SkeinsOnBranes.Flat.real_apply, hs] using h1

end SkeinCount.DiscMaps
