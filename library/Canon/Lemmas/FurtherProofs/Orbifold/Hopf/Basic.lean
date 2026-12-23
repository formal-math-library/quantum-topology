/-
Bundles over orbifolds which are given by two complex functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Hopf maps

Two complex functions on a manifold which have no common zeros, and whose zeros are simple, are a
map to the complement of the origin in the plane `ℂ × ℂ`.  It makes the manifold an orbifold on
which the square roots of both functions are smooth, with the angle `π` along their zeros.  The
trivial bundle of quaternions upstairs, in which a change of sign of the first root acts as
conjugation by `i` and one of the second root as conjugation by `j`, is a bundle over this orbifold.

If the map is the inclusion of the three-sphere, this is the flat bundle of the Hopf link.

## Main definitions

* `FurtherProofs.Orbifold.IsHopfMap I ψ`: the map.
* `FurtherProofs.Orbifold.IsRoot I ψ W r`: the square roots of the two functions.
* `FurtherProofs.Orbifold.IsHopfSpace I ψ`: the orbifold.
* `FurtherProofs.Orbifold.MetricFrame.IsOver T o`: metrics which belong to an orientation.
* `FurtherProofs.Orbifold.signTurn a b`: the action on the quaternions.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy F ψ U`: the bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- Two smooth complex functions without common zeros, the zeros of which are simple. -/
structure IsHopfMap (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (ψ : M → ℂ × ℂ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ ψ
  ne_zero (x : M) : ψ x ≠ 0
  surjective_fst {x : M} : (ψ x).1 = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => (ψ y).1) x)
  surjective_snd {x : M} : (ψ x).2 = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => (ψ y).2) x)

variable [FiniteDimensional ℝ E]

section Root

variable (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- The functions `r` are square roots of the functions `ψ` on the open set `W` of the manifold over
the orbifold. -/
structure IsRoot (ψ : X → ℂ × ℂ) (W : Set (Cover I X)) (r : Cover I X → ℂ × ℂ) : Prop where
  isOpen : IsOpen W
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞ r W
  sq_eq {y : Cover I X} : y ∈ W → ((r y).1 ^ 2, (r y).2 ^ 2) = ψ (proj y)

/-- The manifold `X` is an orbifold on which the square roots of the functions `ψ` are smooth. -/
structure IsHopfSpace [ChartedSpace H X] (ψ : X → ℂ × ℂ) : Prop where
  contMDiff_proj : ContMDiff I I ∞ (proj : Cover I X → X)
  mem_regular_iff {y : Cover I X} : y ∈ regular ↔ (ψ (proj y)).1 ≠ 0 ∧ (ψ (proj y)).2 ≠ 0
  exists_isRoot (y : Cover I X) : ∃ W r, y ∈ W ∧ IsRoot I ψ W r ∧ ∀ z ∈ W,
    Injective (mfderiv I (I.prod 𝓘(ℝ, ℂ × ℂ)) (fun z => (proj z, r z)) z)

end Root

/-- The frames of the orbifold are positive for the orientation `o` of the manifold. -/
def MetricFrame.IsOver {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {n : ℕ} (T : MetricFrame I M n)
    (o : Manifold.Orientation I M) : Prop :=
  ∃ h : finrank ℝ E = n, ∀ y ∈ (regular : Set (Cover I M)), Manifold.frameSign (o.toFun (proj y))
    (fun i => mfderiv I I proj y (T.cover.frame (Fin.cast h i) y)) = 1

/-- Two signs act on the quaternions: `-1` and `1` as the conjugation by `i`, and `1` and `-1` as
that by `j`. -/
private def signMap (a b : ℤˣ) (p : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨p.re, (b : ℤ) * p.imI, (a : ℤ) * p.imJ, (a : ℤ) * (b : ℤ) * p.imK⟩

section

variable (a b c d : ℤˣ) (p q : ℍ[ℝ])

@[simp] private theorem re_signMap : (signMap a b p).re = p.re := rfl

@[simp] private theorem imI_signMap : (signMap a b p).imI = (b : ℤ) * p.imI := rfl

@[simp] private theorem imJ_signMap : (signMap a b p).imJ = (a : ℤ) * p.imJ := rfl

@[simp] private theorem imK_signMap : (signMap a b p).imK = (a : ℤ) * (b : ℤ) * p.imK := rfl

private theorem signMap_signMap :
    signMap a b (signMap c d p) = signMap (a * c) (b * d) p := by
  ext <;> simp <;> ring

private theorem signMap_one : signMap 1 1 p = p := by
  ext <;> simp

/-- Two signs act on the quaternions: `-1` and `1` as the conjugation by `i`, and `1` and `-1` as
that by `j`. -/
def signTurn : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := signMap a b
  invFun := signMap a b
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' c p := by ext <;> simp [mul_left_comm]
  left_inv p := by simp [signMap_signMap, signMap_one]
  right_inv p := by simp [signMap_signMap, signMap_one]
  norm_map' p := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    show ‖signMap a b p‖ ^ 2 = ‖p‖ ^ 2
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;> simp

theorem signTurn_apply : signTurn a b p =
    ⟨p.re, (b : ℤ) * p.imI, (a : ℤ) * p.imJ, (a : ℤ) * (b : ℤ) * p.imK⟩ := rfl

theorem signTurn_map_mul : signTurn a b (p * q) = signTurn a b p * signTurn a b q := by
  show signMap a b (p * q) = signMap a b p * signMap a b q
  obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
    ext <;> simp <;> ring

theorem signTurn_signTurn : signTurn a b (signTurn c d p) = signTurn (a * c) (b * d) p :=
  signMap_signMap a b c d p

theorem signTurn_one : signTurn 1 1 = .refl ℝ ℍ[ℝ] := LinearIsometryEquiv.ext signMap_one

end

open scoped Classical in
/-- The sign of a square root: it is `1` for the principal root. -/
def rootSign (u : ℂ) : ℤˣ := if 0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im then 1 else -1

variable {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
  {T : MetricFrame I X n}

/-- The fibres of the bundle `F` are identified with the quaternions by `U`, and in terms of these
maps it is the bundle of the functions `ψ`: near each point over the orbifold there are square roots
`r` and smooth frames `V` of the fibres, which differ from `U` by the action of the signs of `r`. -/
structure QuaternionBundle.IsHopfBy (F : QuaternionBundle T) (ψ : X → ℂ × ℂ)
    (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  map_mul (x : X) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  exists_frame (x : X) : ∃ W r, ∃ V : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], lift x ∈ W ∧ IsRoot I ψ W r ∧
    (∀ p, ∀ y ∈ W, F.cover.IsSmoothAt (fun z => V z p) y) ∧
      ∀ y ∈ W, y ∈ insert (lift x) regular →
        V y = (signTurn (rootSign (r y).1) (rootSign (r y).2)).trans (U (proj y))

end FurtherProofs.Orbifold
