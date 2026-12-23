/-
The framed HOMFLYPT skein of a connected three-manifold from two relations and one unknot.
-/
import Canon.Lemmas.FurtherTheory.Homfly.SplitCircle
import Canon.Lemmas.Homfly.FramedSkein.Kink

/-!
# The relations of the framed HOMFLYPT skein of a connected three-manifold

By a kink, the switch and framing relations give the value of a circle in some ball beside a
non-empty link.  In a connected three-manifold all small circles beside the link have one isotopy
class.  So these two relations and the value of one small unknot are enough to define the skein.

## Main results

* `FurtherTheory.SplitCircle.exists_linearMap_iff`: the functions of links which extend to linear
  maps on the skein.
-/

open Set
open scoped Manifold ContDiff
open Skein Homfly

noncomputable section

namespace FurtherTheory.SplitCircle

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : E3 → M}
  [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M] {R : Type*} [CommRing R]
  {a z : Rˣ} {δ : R} {P : Type*} [AddCommGroup P] [Module R P] {f : OrientedLinkClass I M → P}

/-- In a connected three-manifold, at `z δ = a - a⁻¹` with `z` a unit, the switch and framing
relations and the value `δ` of one small unknot give the value `δ` of a small circle beside any
link. -/
theorem apply_circle_eq (hE : Module.finrank ℝ E = 3) (hδ : (z : R) * δ = (a : R) - ↑a⁻¹)
    (h₁ : ∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        (z : R) • f (OrientedLinkClass.mk bz hz))
    (h₂ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) =
        (a : R) • f (OrientedLinkClass.mk b hb))
    {φ₀ : E3 → M} (hφ₀ : IsOrientedBall o φ₀) (hO : IsBandFamily I (circleBand φ₀))
    (h₃ : f (OrientedLinkClass.mk (circleBand φ₀) hO) =
      δ • f (OrientedLinkClass.mk Fin.elim0 (IsBandFamily.of_fin_zero _)))
    (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b))
    (hb' : IsBandFamily I (Fin.append b (circleBand φ))) :
    f (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') =
      δ • f (OrientedLinkClass.mk b hb) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : b = Fin.elim0 := funext fun i => i.elim0
    have hd₀ : Disjoint (φ₀ '' standardBall) (bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M)) :=
      disjoint_right.2 fun x ⟨i, _⟩ => i.elim0
    rw [← h₃, mk_append_eq hE hb hφ hφ₀ hd hd₀]
    exact congrArg f (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.zero_add 1))
      fun i => by simp [Fin.elim0_append])
  · obtain ⟨b₁, φ₁, hb₁, hb₂, hcl, hφ₁, hd₁, h⟩ :=
      exists_smul_circle_beside_eq (o := o) hE f h₁ h₂ hb ⟨0, hn⟩
    rw [SameBeside.of_isotopic o hE (Quotient.exact hcl.symm) φ φ₁ hb' hb₂ hφ hφ₁ hd hd₁,
      ← one_smul R (f (OrientedLinkClass.mk (Fin.append b₁ _) hb₂)), ← Units.inv_mul z,
      ← smul_smul, h, smul_smul, ← hδ, ← mul_assoc, Units.inv_mul, one_mul]

/-- **The skein of a connected three-manifold from two relations and one unknot.**  At
`z δ = a - a⁻¹` with `z` a unit, a function of links extends to a linear map on the framed
HOMFLYPT skein if and only if it has the switch and framing relations and gives one small unknot
`δ` times the value of the empty link. -/
theorem exists_linearMap_iff (hE : Module.finrank ℝ E = 3)
    (hδ : (z : R) * δ = (a : R) - ↑a⁻¹) {φ₀ : E3 → M} (hφ₀ : IsOrientedBall o φ₀)
    (hO : IsBandFamily I (circleBand φ₀)) (f : OrientedLinkClass I M → P) :
    (∃ L : FramedSkein o (a : R) z δ →ₗ[R] P, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b), L (FramedSkein.mk o _ _ _ b hb) = f (OrientedLinkClass.mk b hb)) ↔
    (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        (z : R) • f (OrientedLinkClass.mk bz hz)) ∧
    (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) =
        (a : R) • f (OrientedLinkClass.mk b hb)) ∧
    f (OrientedLinkClass.mk (circleBand φ₀) hO) =
      δ • f (OrientedLinkClass.mk Fin.elim0 (IsBandFamily.of_fin_zero _)) := by
  constructor
  · rintro ⟨L, hL⟩
    have hd₀ : Disjoint (φ₀ '' standardBall) (bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M)) :=
      disjoint_right.2 fun x ⟨i, _⟩ => i.elim0
    refine ⟨fun n m bp bm bz hp hm hz h => ?_, fun n b k c hb hc h => ?_, ?_⟩
    · rw [← hL, ← hL, ← hL, ← map_sub, FramedSkein.mk_triple hp hm hz h, map_smul]
    · rw [← hL, ← hL, FramedSkein.mk_twist hb hc h, map_smul]
    · have h := FramedSkein.mk_circle (a := (a : R)) (z := z) (δ := δ) (IsBandFamily.of_fin_zero _)
        (isBandFamily_append (IsBandFamily.of_fin_zero _) hφ₀ hd₀) hφ₀ hd₀
      rw [← hL, ← hL, ← map_smul, ← h]
      exact congrArg L (FramedSkein.mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _
        (finCongr (Nat.zero_add 1)).symm fun i => by simp [Fin.elim0_append]))
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨FramedSkein.lift f h₁ h₂ fun n b φ hb hb' hφ hd =>
      apply_circle_eq hE hδ h₁ h₂ hφ₀ hO h₃ hb hφ hd hb',
      fun n b hb => FramedSkein.lift_mk ..⟩

end FurtherTheory.SplitCircle
