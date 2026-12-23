/-
The barycentric coordinates of a glued space raised to a power.
-/
import Canon.Ptolemy.Corners
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Powers of the coordinates of a glued space

Raising the barycentric coordinates of the points of a tetrahedron to a positive power, and scaling
their sum back to `1`, is a homeomorphism that keeps every face and commutes with relabelling the
corners.  So it gives a homeomorphism of every glued space, and of the complement of its vertices.

## Main definitions

* `FurtherTheory.power`: the map of the simplex.
* `FurtherTheory.powerComplement`: the homeomorphism of the complement of the vertices.
-/

noncomputable section

open Set Topology TetrahedralGluing

universe v

namespace FurtherTheory

lemma sum_rpow_pos (r : ℝ) (x : stdSimplex ℝ (Fin 4)) : 0 < ∑ j, x.1 j ^ r := by
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt
    (show ∑ _i : Fin 4, (0 : ℝ) < ∑ i, x.1 i by rw [x.2.2]; simp)
  exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (x.2.1 j) r)
    ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos hi r⟩

variable {r : ℝ} (hr : 0 < r)

/-- The coordinates of a point of the simplex raised to a positive power, with their sum scaled
back to `1`. -/
def power : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) where
  toFun x := ⟨fun i => x.1 i ^ r / ∑ j, x.1 j ^ r,
    fun i => div_nonneg (Real.rpow_nonneg (x.2.1 i) r) (sum_rpow_pos r x).le,
    by rw [← Finset.sum_div, div_self (sum_rpow_pos r x).ne']⟩
  continuous_toFun := by
    have hc : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 i ^ r := fun i =>
      ((continuous_apply i).comp continuous_subtype_val).rpow_const fun _ => Or.inr hr.le
    exact (continuous_pi fun i => (hc i).div (continuous_finsetSum _ fun j _ => hc j)
      fun x => (sum_rpow_pos r x).ne').subtype_mk _

/-- The inverse power undoes a power. -/
lemma power_power {s : ℝ} (hs : 0 < s) (h : r * s = 1) (x : stdSimplex ℝ (Fin 4)) :
    power hs (power hr x) = x := by
  have key : ∀ i, (power hr x).1 i ^ s = x.1 i / (∑ j, x.1 j ^ r) ^ s := fun i => by
    show (x.1 i ^ r / ∑ j, x.1 j ^ r) ^ s = _
    rw [Real.div_rpow (Real.rpow_nonneg (x.2.1 i) r) (sum_rpow_pos r x).le,
      ← Real.rpow_mul (x.2.1 i), h, Real.rpow_one]
  refine Subtype.ext (funext fun i => ?_)
  show (power hr x).1 i ^ s / ∑ j, (power hr x).1 j ^ s = _
  simp only [key]
  rw [← Finset.sum_div, x.2.2, div_div_div_cancel_right₀
    (Real.rpow_pos_of_pos (sum_rpow_pos r x) s).ne', div_one]

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- Raising the coordinates to a positive power respects the gluing. -/
def powerSpace : C(g.space, g.space) where
  toFun := Quot.map (fun z => (⟨z.1, power hr z.2⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
    fun x y ⟨a, ha, ht, hc⟩ => ⟨a, by
      show x.2.1 a ^ r / _ = 0
      rw [show x.2.1 a = 0 from ha, Real.zero_rpow hr.ne', zero_div], ht, fun c => by
      show y.2.1 (g.vertexMap (x.1, a) c) ^ r / ∑ j, y.2.1 j ^ r = x.2.1 c ^ r / ∑ j, x.2.1 j ^ r
      rw [show y.2.1 _ = x.2.1 c from hc c, ← Equiv.sum_comp (g.vertexMap (x.1, a))]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg (· ^ r) (hc j))⟩
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun t => continuous_sigmaMk.comp (power hr).continuous

/-- Raising the coordinates to a positive power, as a homeomorphism of a glued space. -/
def powerHomeo : g.space ≃ₜ g.space where
  toFun := powerSpace hr g
  invFun := powerSpace (inv_pos.2 hr) g
  left_inv p := Quot.inductionOn p fun z => congrArg (fun x => Quot.mk g.Glued ⟨z.1, x⟩)
    (power_power hr (inv_pos.2 hr) (mul_inv_cancel₀ hr.ne') z.2)
  right_inv p := Quot.inductionOn p fun z => congrArg (fun x => Quot.mk g.Glued ⟨z.1, x⟩)
    (power_power (inv_pos.2 hr) hr (inv_mul_cancel₀ hr.ne') z.2)
  continuous_toFun := (powerSpace hr g).continuous
  continuous_invFun := (powerSpace (inv_pos.2 hr) g).continuous

/-- Vertices are not moved. -/
lemma powerHomeo_of_mem {p : g.space} (hp : p ∈ g.idealVertices) : powerHomeo hr g p = p := by
  obtain ⟨⟨t, a⟩, rfl⟩ := hp
  refine congrArg (fun x => Quot.mk g.Glued ⟨t, x⟩) (Subtype.ext (funext fun i => ?_))
  show (Pi.single a 1 : Fin 4 → ℝ) i ^ r / ∑ j, (Pi.single a 1 : Fin 4 → ℝ) j ^ r = _
  have h : ∀ j, (Pi.single a 1 : Fin 4 → ℝ) j ^ r = (Pi.single a 1 : Fin 4 → ℝ) j := fun j => by
    rcases eq_or_ne j a with rfl | hj
    · simp
    · simp [hj, hr.ne']
  simp [h]

/-- The same homeomorphism on the complement of the vertices. -/
def powerComplement : ↥(g.idealVerticesᶜ) ≃ₜ ↥(g.idealVerticesᶜ) :=
  (powerHomeo hr g).subtype fun _ => not_congr ⟨fun h => (powerHomeo_of_mem hr g h).symm ▸ h,
    fun h => (powerHomeo hr g).injective (powerHomeo_of_mem hr g h) ▸ h⟩

end FurtherTheory

end
