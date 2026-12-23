/-
Odd tori in products with the flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusLine

/-!
# Odd tori in products with the flat torus

A line over the flat torus which is dual to one point is translated along a map of a manifold to the
torus, and multiplied with a line over the manifold.  The bundle over the product which belongs to
this line is odd over the fibres.  It is also odd over the product of the first circle of the torus
and a loop in the manifold along which the map goes round the second circle once.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.isOddTorus_fibre`: the fibres.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.isOddTorus_loop`: the loops.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A projection onto a line has a diagonal entry which is not zero. -/
theorem ProjectsOnto.exists_apply_ne_zero {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ}
    (h : ProjectsOnto Q s) : ∃ a, Q a a ≠ 0 := by
  by_contra! h1
  have h2 := h.sum_eq
  simp [← h.apply_eq, h1] at h2

theorem tensorLine_apply {m m' : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (P' : Matrix (Fin m') (Fin m') ℂ)
    (a b : Fin m) (a' b' : Fin m') :
    tensorLine P P' (finProdFinEquiv (a, a')) (finProdFinEquiv (b, b')) = P a b * P' a' b' := by
  simp [tensorLine]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {n : ℕ} {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) n}
  {F : QuaternionBundle T} {m : ℕ} {Q : B → Matrix (Fin m) (Fin m) ℂ}
  {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {x₀ : FlatTorus 2} {f : B → FlatTorus 2}

/-- The plane over the torus. -/
private theorem contMDiff_proj_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, X) (𝓡 2) ∞ fun x => FlatTorus.proj !₂[u x, v x] :=
  (FlatTorus.contMDiff_proj ∞).comp (contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [hu, hv]).contMDiff

/-- The periods of the torus. -/
private theorem proj_pair_eq {a b a' b' : ℝ} (ha : ∃ n : ℤ, a' = a + n) (hb : ∃ n : ℤ, b' = b + n) :
    FlatTorus.proj !₂[a', b'] = FlatTorus.proj !₂[a, b] := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  fin_cases i
  exacts [⟨-k, by simp⟩, ⟨-l, by simp⟩]

namespace QuaternionBundle.IsOfLine

variable (h : F.IsOfLine fun p => tensorLine (Q p.1) (g (p.2 + f p.1))) (hQ : IsLineField I Q)
  (hg : IsLineOf (𝓡 2) {x₀} g)
include h hQ hg

/-- **The fibres.** -/
theorem isOddTorus_fibre (x : B) : F.IsOddTorus fun z => (x, FlatTorus.proj !₂[z.1, z.2]) := by
  obtain ⟨s, hs⟩ := hQ.exists_projectsOnto x
  obtain ⟨a, ha⟩ := hs.exists_apply_ne_zero
  refine h.isOddTorus_of_isLineOf hg (contMDiff_const.prodMk (contMDiff_proj_pair contDiff_fst
      contDiff_snd)) (fun z => congrArg (Prod.mk x) (proj_pair_eq ⟨1, by simp⟩ ⟨0, by simp⟩))
    (fun z => congrArg (Prod.mk x) (proj_pair_eq ⟨0, by simp⟩ ⟨1, by simp⟩))
    (u := fun _ => Q x a a) (differentiable_const _) (fun _ => ha) (c := FlatTorus.lift (f x))
    (a := finProdFinEquiv (a, 0)) (b := finProdFinEquiv (a, 1)) (fun z => ?_) fun z => ?_ <;>
  · rw [tensorLine_apply, FlatTorus.proj_add, FlatTorus.proj_lift]

/-- **The loops** along which the line turns once. -/
theorem isOddTorus_loop {b : ℝ → B} (hb : ContMDiff 𝓘(ℝ) I ∞ b) (hb1 : Function.Periodic b 1)
    (hQb : ∀ t, Q (b t) = Q (b 0)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ t, χ (t + 1) = χ t + 1) (hf : ∀ t, f (b t) = FlatTorus.proj !₂[0, χ t]) (y : ℝ) :
    F.IsOddTorus fun z => (b z.1, FlatTorus.proj !₂[z.2, y]) := by
  obtain ⟨s, hs⟩ := hQ.exists_projectsOnto (b 0)
  obtain ⟨a, ha⟩ := hs.exists_apply_ne_zero
  let Φ (w : ℝ × (ℝ × ℝ)) : B × FlatTorus 2 :=
    (b w.2.1, FlatTorus.proj !₂[w.2.2, y + w.1 * (w.2.1 - χ w.2.1)])
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (I.prod (𝓡 2)) ∞ Φ :=
    (hb.comp (contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      (contMDiff_proj_pair (by fun_prop) (by fun_prop))
  obtain ⟨V, -, hV, -⟩ := h.exists_frameAlong hΦ
  have hl (w : ℝ) (z : ℝ × ℝ) : Φ (w, z + (1, 0)) = Φ (w, z) := by
    refine Prod.ext (hb1 z.1) (proj_pair_eq ⟨0, by simp⟩ ⟨0, ?_⟩)
    simp [hχ1]
  have hr (w : ℝ) (z : ℝ × ℝ) : Φ (w, z + (0, 1)) = Φ (w, z) :=
    Prod.ext (congrArg b (add_zero z.1)) (proj_pair_eq ⟨1, by simp⟩ ⟨0, by simp⟩)
  -- for the parameter one the line is linear
  have h1 : F.IsOddTorus fun z => Φ (1, z.swap) := by
    refine h.isOddTorus_of_isLineOf hg (hΦ.comp (contDiff_const.prodMk
        (contDiff_snd.prodMk contDiff_fst)).contMDiff) (fun z => hr 1 z.swap)
      (fun z => hl 1 z.swap) (u := fun _ => Q (b 0) a a) (differentiable_const _)
      (fun _ => ha) (c := !₂[0, y]) (a := finProdFinEquiv (a, 0)) (b := finProdFinEquiv (a, 1))
      (fun z => ?_) fun z => ?_ <;>
    · rw [tensorLine_apply, hQb, hf, ← FlatTorus.proj_add]
      congr 3
      ext i
      fin_cases i <;> simp
      ring
  simpa [Φ] using IsOddTorus.of_homotopy hV hΦ hl hr (w₀ := 1) h1.comp_swap 0

end QuaternionBundle.IsOfLine

end FurtherProofs.InstantonKnot
