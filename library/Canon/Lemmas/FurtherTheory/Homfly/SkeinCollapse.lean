/-
The framed HOMFLYPT skein vanishes at scalars without a value of the unknot.
-/
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Scalars at which the framed HOMFLYPT skein is zero

A kink on a component of a link forces `z δ L = (a - a⁻¹) L`.  If the difference of the two factors
is invertible, every non-empty link is therefore zero; if `δ` is invertible too, so is the empty
link, because a small circle is `δ` times it.

## Main results

* `FurtherTheory.framedSkein_mk_eq_zero`: non-empty links are zero if `z δ - (a - a⁻¹)` is
  invertible.
* `FurtherTheory.subsingleton_framedSkein`: the skein is zero if `δ` is invertible too.
-/

namespace FurtherTheory

open scoped Manifold ContDiff
open Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R]

/-- A non-empty link is zero in the framed HOMFLYPT skein if `z δ - (a - a⁻¹)` is invertible. -/
theorem framedSkein_mk_eq_zero (hE : Module.finrank ℝ E = 3) {a : Rˣ} {z δ : R}
    (h : IsUnit (z * δ - ((a : R) - ↑a⁻¹))) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hn : 0 < n) : FramedSkein.mk o (a : R) z δ b hb = 0 := by
  obtain ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, hz⟩ :=
    FramedSkein.exists_smul_mk_circle_eq (o := o) (a := a) (z := z) (δ := δ) hE hb ⟨0, hn⟩
  rw [FramedSkein.mk_circle hb₁ hb₂ hφ hd, hcl, smul_smul, ← sub_eq_zero, ← sub_smul] at hz
  exact h.smul_eq_zero.1 hz

/-- The framed HOMFLYPT skein of a three-manifold with an interior point is zero if `δ` and
`z δ - (a - a⁻¹)` are invertible. -/
theorem subsingleton_framedSkein (hE : Module.finrank ℝ E = 3) {x : M} (hx : I.IsInteriorPoint x)
    {a : Rˣ} {z δ : R} (h : IsUnit (z * δ - ((a : R) - ↑a⁻¹))) (hδ : IsUnit δ) :
    Subsingleton (FramedSkein o (a : R) z δ) := by
  obtain ⟨φ, h1, h2, h3, -, -⟩ := exists_contMDiff_injective_preserves_disjoint o hE ∅ hx
    Filter.univ_mem
  have hc : IsBandFamily I (circleBand φ) := by
    have e : circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
        fun _ p => tiltedBand 0 p := by
      funext i p
      simp [circleBand, tiltedBand, flatRing]
    exact (e ▸ isBandFamily_tiltedBand 0 : IsBandFamily _
      (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))).comp_of_preserves
        h1 h2 h3
  have hd : Disjoint (φ '' standardBall) (bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M)) :=
    Set.disjoint_right.2 fun x ⟨i, _⟩ => i.elim0
  have h0 : IsBandFamily I (Fin.append Fin.elim0 (circleBand φ)) :=
    (IsBandFamily.of_fin_zero _).append hc (Set.disjoint_left.2 fun x ⟨i, _⟩ => i.elim0)
  have hempty : FramedSkein.mk o (a : R) z δ Fin.elim0 (IsBandFamily.of_fin_zero _) = 0 := by
    have hr := FramedSkein.mk_circle (o := o) (a := (a : R)) (z := z) (δ := δ)
      (IsBandFamily.of_fin_zero _) h0 ⟨h1, h3, h2.injOn⟩ hd
    rw [framedSkein_mk_eq_zero o hE h h0 (Nat.succ_pos _)] at hr
    exact hδ.smul_eq_zero.1 hr.symm
  have hid : (LinearMap.id : FramedSkein o (a : R) z δ →ₗ[R] FramedSkein o (a : R) z δ) = 0 :=
    FramedSkein.hom_ext fun n b hb => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : b = Fin.elim0 := funext fun i => i.elim0
        exact hempty
      · exact framedSkein_mk_eq_zero o hE h hb hn
  exact ⟨fun x y => (LinearMap.congr_fun hid x).trans (LinearMap.congr_fun hid y).symm⟩

end FurtherTheory
