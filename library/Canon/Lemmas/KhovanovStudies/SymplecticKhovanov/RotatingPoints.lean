/-
Points of the unit circle that turn together, and the maps that transport along them gives.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.SymplecticKhovanov.InvariantModels

/-!
# Turning points

A finite set of points of the unit circle turns with constant speed.  Rescaled transport follows
the points: at the time one it has multiplied by the angle of the whole turn, in the sense of the
turn.  For the three cube roots of one and a third of a turn this tells the turn from its inverse,
which half a turn of two points does not.

## Main results

* `KhovanovStudies.SymplecticKhovanov.isRescaledTransport_rotating`.
* `KhovanovStudies.SymplecticKhovanov.transport_rotating`: every transport ends at the turned point.
* `KhovanovStudies.SymplecticKhovanov.cubeRoots`: the three cube roots of one.
-/

open Set EmbeddedKahler SymplecticKhovanov.Models
open scoped ContDiff

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- Multiplication by `exp (i a s)`. -/
def spin (a s : ℝ) : ℂ := Complex.exp ((a * s : ℝ) * Complex.I)

theorem spin_ne_zero (a s : ℝ) : spin a s ≠ 0 := Complex.exp_ne_zero _

theorem spin_zero (a : ℝ) : spin a 0 = 1 := by simp [spin]

theorem norm_spin (a s : ℝ) : ‖spin a s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem contDiff_spin (a : ℝ) : ContDiff ℝ ∞ (spin a) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

/-- The points of `S` turning with the speed `a`. -/
def rotating (S : Set ℂ) (a s : ℝ) : Set ℂ := (fun z => z * spin a s) '' S

variable {S : Set ℂ} {a : ℝ}

theorem rotating_zero (S : Set ℂ) (a : ℝ) : rotating S a 0 = S := by simp [rotating, spin_zero]

theorem rotating_finite (hS : S.Finite) (a s : ℝ) : (rotating S a s).Finite := hS.image _

/-- The path of each point. -/
def spinning (a : ℝ) (y : ℂ) (s : ℝ) : ℂ := y * spin a (min s 1)

/-- The paths of the points are a rescaled transport, at every level above that of the circle. -/
theorem isRescaledTransport_rotating (hS : S.Finite) (hn : ∀ z ∈ S, ‖z‖ = 1) {c : ℝ} (hc : 1 ≤ c) :
    IsRescaledTransport (rotating S a) c 1 (spinning a) :=
  isRescaledTransport_image_mul hS (contDiff_spin a) (spin_zero a) (norm_spin a) (by linarith)
    fun z hz => by rw [hn z hz]; linarith

/-- Every rescaled transport of the points ends at the turned point. -/
theorem transport_rotating (hS : S.Finite) {c σ : ℝ} {U : ℂ → ℝ → ℂ}
    (h : IsRescaledTransport (rotating S a) c σ U) {y : ℂ} (hy : y ∈ S) :
    U y (1 + σ) = y * spin a 1 :=
  transport_image_mul hS (contDiff_spin a).continuous (spin_zero a) (norm_spin a) h hy

/-- Multiplication by a number is an exact symplectomorphism of a finite set that it permutes. -/
theorem isExactSymplectomorphism_mul (hS : S.Finite) {u : ℂ} (hu : u ≠ 0)
    (hm : (fun z => z * u) '' S = S) : IsExactSymplectomorphism S fun z => z * u := by
  refine ⟨isSymplecticSubmanifold_finite hS, (contDiff_id.mul contDiff_const).contDiffOn,
    ⟨fun z => z * u⁻¹, ⟨fun z _ => by field_simp, fun z _ => by field_simp⟩,
      (contDiff_id.mul contDiff_const).contDiffOn⟩,
    fun y _ v hv w _ => ?_, ⟨fun _ => 0, contDiffOn_const, fun y _ v hv => ?_⟩,
    mapsTo_iff_image_subset.2 hm.subset, (mul_left_injective₀ hu).injOn, hm.ge⟩
  all_goals
    rw [tangent_finite hS, Submodule.mem_bot] at hv
    simp [hv, symplecticForm, liouvilleForm]

/-- The angle of a third of a turn. -/
def thirdAngle : ℝ := 2 * Real.pi / 3

/-- The cube roots of one. -/
def cubeRoots : Set ℂ := {z | ∃ k : Fin 3, z = spin thirdAngle k}

theorem cubeRoots_finite : cubeRoots.Finite := by
  refine (finite_range fun k : Fin 3 => spin thirdAngle k).subset ?_
  rintro z ⟨k, rfl⟩
  exact ⟨k, rfl⟩

theorem norm_of_mem_cubeRoots {z : ℂ} (hz : z ∈ cubeRoots) : ‖z‖ = 1 := by
  obtain ⟨k, rfl⟩ := hz
  exact norm_spin _ _

theorem one_mem_cubeRoots : (1 : ℂ) ∈ cubeRoots := ⟨0, by simp [spin_zero]⟩

theorem spin_thirdAngle_pow_three : spin thirdAngle 1 ^ 3 = 1 := by
  rw [spin, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  simp [thirdAngle]
  ring

theorem spin_natCast (a : ℝ) (k : ℕ) : spin a k = spin a 1 ^ k := by
  rw [spin, spin, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem mem_cubeRoots_iff (z : ℂ) : z ∈ cubeRoots ↔ ∃ n : ℕ, z = spin thirdAngle 1 ^ n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, spin_natCast _ _⟩
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % 3, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    rw [spin_natCast, ← Nat.mod_add_div n 3, pow_add, pow_mul, spin_thirdAngle_pow_three]
    simp

/-- A turn by a third permutes them, in either sense. -/
theorem image_mul_cubeRoots :
    (fun z => z * spin thirdAngle 1) '' cubeRoots = cubeRoots ∧
      (fun z => z * (spin thirdAngle 1)⁻¹) '' cubeRoots = cubeRoots := by
  have h3 := spin_thirdAngle_pow_three
  have h0 := spin_ne_zero thirdAngle 1
  have hinv : (spin thirdAngle 1)⁻¹ = spin thirdAngle 1 ^ 2 := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, h3]
  rw [hinv]
  constructor <;> ext z <;> simp only [mem_image, mem_cubeRoots_iff]
  · refine ⟨fun ⟨w, ⟨n, hn⟩, hw⟩ => ⟨n + 1, by rw [← hw, hn, pow_succ]⟩,
      fun ⟨n, hn⟩ => ⟨_, ⟨n + 2, rfl⟩, by rw [hn, ← pow_succ, show n + 2 + 1 = n + 3 from rfl,
        pow_add, h3, mul_one]⟩⟩
  · refine ⟨fun ⟨w, ⟨n, hn⟩, hw⟩ => ⟨n + 2, by rw [← hw, hn, pow_add]⟩,
      fun ⟨n, hn⟩ => ⟨_, ⟨n + 1, rfl⟩, by rw [hn, ← pow_add, show n + 1 + 2 = n + 3 from rfl,
        pow_add, h3, mul_one]⟩⟩

/-- The third of a turn is not its inverse. -/
theorem spin_thirdAngle_ne_inv : spin thirdAngle 1 ≠ (spin thirdAngle 1)⁻¹ := by
  intro h
  have h2 : spin thirdAngle 1 ^ 2 = 1 := by
    rw [sq]
    conv_lhs => arg 2; rw [h]
    exact mul_inv_cancel₀ (spin_ne_zero _ _)
  have h1 : spin thirdAngle 1 = 1 := by
    have := spin_thirdAngle_pow_three
    rwa [pow_succ, h2, one_mul] at this
  have h4 := congrArg Complex.re h1
  rw [spin, Complex.exp_ofReal_mul_I_re, thirdAngle, mul_one, Complex.one_re] at h4
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three] at h4
  norm_num at h4

/-- The turning cube roots, run backwards, turn by a third the other way. -/
theorem rotating_cubeRoots_reverse (s : ℝ) :
    rotating cubeRoots thirdAngle (1 - s) = rotating cubeRoots (-thirdAngle) s := by
  have h : ∀ z : ℂ, z * spin thirdAngle (1 - s) =
      z * spin thirdAngle 1 * spin (-thirdAngle) s := fun z => by
    rw [mul_assoc, spin, spin, spin, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [rotating, rotating]
  conv_rhs => rw [← image_mul_cubeRoots.1, image_image]
  exact image_congr fun z _ => h z

theorem rotating_cubeRoots_one : rotating cubeRoots thirdAngle 1 = cubeRoots :=
  image_mul_cubeRoots.1

end KhovanovStudies.SymplecticKhovanov

end
