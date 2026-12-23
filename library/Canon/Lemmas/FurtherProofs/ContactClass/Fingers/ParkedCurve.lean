/-
The isotopy that makes a closed curve near a page constant on slabs, with fingers at the nodes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Glue
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegMap

/-!
# Parked curves

A leg system with nodes is moved, without leaving the complement of the binding, to a curve whose
height is the phase of the nodes and that runs at each node along the legs close to the binding and
back.  The isotopy is a linear one in the coordinates angle, time and parameter of the leg map.
A strip along the curve goes along.

## Main definitions

* `FurtherProofs.ContactClass.parkedPlace`: the isotopy in these coordinates.
* `FurtherProofs.ContactClass.parkedCurve`: the isotopy, with the strip.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {Z : Set ℝ} {q : ℝ → M}
  {t Θ W : ℝ → ℝ} {m : ℕ} {b ρ : ℤ → ℝ} {r c K Ξ : ℝ}

/-- The angle, the time and the parameter of the curve at the time `a` of the isotopy, with the
strip along it: `p.1` is the parameter of the curve, `p.2` the width. -/
def parkedPlace (t Θ W : ℝ → ℝ) (b ρ : ℤ → ℝ) (K Ξ a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - a) * t p.1 + a * Θ p.1 + (1 - 2 * fingerBump b ρ p.1) * p.2,
    a * (K * (W p.1 + fingerRise b ρ p.1)),
    (1 - a) * p.1 + a * fingerFold b ρ p.1 - Ξ * fingerBump b ρ p.1 * deriv t p.1 * p.2)

/-- The isotopy that parks the fingers, with the strip. -/
def parkedCurve (H Φ : ℝ → M → M) (q : ℝ → M) (t Θ W : ℝ → ℝ) (b ρ : ℤ → ℝ) (K Ξ a : ℝ)
    (p : ℝ × ℝ) : M :=
  legMap H Φ q (parkedPlace t Θ W b ρ K Ξ a p)

/-- The isotopy is smooth in the coordinates. -/
theorem contDiff_parkedPlace (ht : ContDiff ℝ ∞ t) (hN : IsNodes t Z m b ρ Θ W) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => parkedPlace t Θ W b ρ K Ξ p.1 p.2 := by
  have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => f p.2.1 :=
    fun hf => hf.comp (contDiff_fst.comp contDiff_snd)
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := h1 contDiff_id
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hc := h1 hN.contDiff_bump
  exact ((((contDiff_const.sub ha).mul (h1 ht)).add (ha.mul (h1 hN.contDiff_phase))).add
    ((contDiff_const.sub (contDiff_const.mul hc)).mul hs)).prodMk
    ((ha.mul (contDiff_const.mul ((h1 hN.contDiff_depth).add (h1 hN.contDiff_rise)))).prodMk
      ((((contDiff_const.sub ha).mul hu).add (ha.mul (h1 hN.contDiff_fold))).sub
        (((contDiff_const.mul hc).mul (h1 (contDiff_infty_iff_deriv.1 ht).2)).mul hs)))

/-- The isotopy is smooth. -/
theorem contMDiff_parkedCurve (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q)
    (ht : ContDiff ℝ ∞ t) (hN : IsNodes t Z m b ρ Θ W) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
      fun p : ℝ × ℝ × ℝ => parkedCurve H Φ q t Θ W b ρ K Ξ p.1 p.2 :=
  (hΦ.contMDiff_legMap h hq).comp (contDiff_parkedPlace ht hN).contMDiff

omit [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The isotopy consists of closed curves. -/
theorem parkedCurve_add (hq : ∀ u, q (u + 2 * Real.pi) = q u)
    (ht : ∀ u, t (u + 2 * Real.pi) = t u) (hN : IsNodes t Z m b ρ Θ W) (a u s : ℝ) :
    parkedCurve H Φ q t Θ W b ρ K Ξ a (u + 2 * Real.pi, s) =
      parkedCurve H Φ q t Θ W b ρ K Ξ a (u, s) := by
  have h1 : deriv t (u + 2 * Real.pi) = deriv t u := by
    rw [← deriv_comp_add_const, show (fun x => t (x + 2 * Real.pi)) = t from funext ht]
  simp only [parkedCurve, parkedPlace, legMap, hN.bump_add, hN.fold_add, hN.rise_add, hN.depth_add,
    hN.phase_add, ht, h1]
  congr 2
  rw [← hq ((1 - a) * u + a * fingerFold b ρ u - _)]
  congr 1
  ring

end FurtherProofs.ContactClass
