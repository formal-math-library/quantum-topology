/-
Moving a link of the solid torus by flattened isotopies of the cylinder.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.FlatConjugate
import Canon.Lemmas.FurtherTheory.TangleClosure.TubeFamily

/-!
# Flattened isotopies move links

The conjugates of an isotopy of the cylinder that fixes the boundary by a flattening of the height
move every link of the open solid torus through such links.

## Main results

* `FurtherTheory.TangleClosure.IsTube.exists_conjugated`: the moved link.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi.Seam

variable {m : ℕ} {f : Fin m → ℝ → ℂ × ℝ}

/-- **The moved link.** -/
theorem IsTube.exists_conjugated (hf : IsTube f) {A : (ℂ × ℝ) × ℝ → ℂ × ℝ}
    (hA : IsFixingFamily A) (hA0 : ∀ x ∈ cylinder, A (x, 0) = x) {δ : ℝ} {θ η : ℝ → ℝ}
    (hθ : IsFlattening δ θ) (hη : ∀ y, η (θ y) = y) (hη' : ∀ y, θ (η y) = y)
    (hηs : ∀ y : ℝ, (∀ k : ℤ, y ≠ k) → ContDiffAt ℝ ∞ η y) :
    IsTube (fun j t => flatConj θ η (fun p => A (p, 1)) (f j t)) ∧
      ∀ L M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, IsTubeLift L f →
        IsTubeLift M (fun j t => flatConj θ η (fun p => A (p, 1)) (f j t)) →
        L.AnnularIsotopic M := by
  have hτ : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  set q : ℝ → Fin m → ℝ → ℂ × ℝ := fun u j t =>
    flatConj θ η (fun p => A (p, Real.smoothTransition u)) (f j t) with hq
  have hlt : ∀ u {p : ℂ × ℝ}, ‖p.1‖ < 1 →
      ‖(flatConj θ η (fun p => A (p, Real.smoothTransition u)) p).1‖ < 1 := fun u p hp =>
    (wrap_spec hA (hτ u) (p := (p.1, θ p.2)) hp).1
  have hqs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 j p.2 := fun j =>
    contDiff_iff_contDiffAt.2 fun p => ContDiffAt.comp (f := fun p : ℝ × ℝ => (p.1, f j p.2)) p
      (contDiffAt_flatConj hA hθ hη hη' hηs (x := (p.1, f j p.2)) (hf.norm_lt j p.2))
      (contDiff_fst.prodMk ((hf.contDiff j).comp contDiff_snd)).contDiffAt
  have hqs' : ∀ u j, ContDiff ℝ ∞ (q u j) := fun u j =>
    (hqs j).comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
  have htube : ∀ u, IsTube (q u) := fun u => by
    obtain ⟨g, hg, hinv⟩ := hA.exists_inverse (hτ u)
    have hgq : ∀ j t, flatConj θ η g (q u j t) = f j t := fun j t =>
      flatConj_flatConj hA hη hη' (hτ u) hinv.1 (hf.norm_lt j t)
    refine ⟨hqs' u, fun j t => hlt u (hf.norm_lt j t), fun j t => ?_, fun j t h0 => ?_,
      fun i j s t k hk => ?_⟩
    · obtain ⟨k, hk⟩ := hf.period j t
      exact ⟨k, by simp only [hq, hk, flatConj_add_int hθ hη hη']⟩
    · refine hf.deriv_ne_zero j t ?_
      have hgs : ContDiffAt ℝ ∞ (flatConj θ η g) (q u j t) :=
        (contDiffAt_flatConj hg hθ hη hη' hηs (x := ((0 : ℝ), q u j t))
          (hlt u (hf.norm_lt j t))).comp (f := fun p : ℂ × ℝ => ((0 : ℝ), p)) _
          (contDiff_const.prodMk contDiff_id).contDiffAt
      have h1 := (hgs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hqs' u j).differentiable (by simp) t).hasDerivAt
      rw [h0, map_zero, show flatConj θ η g ∘ q u j = f j from funext (hgq j)] at h1
      exact h1.deriv
    · refine hf.injective i j s t k ?_
      rw [← hgq i s, ← hgq j t, hk, flatConj_add_int hθ hη hη']
  have h1 : q 1 = fun j t => flatConj θ η (fun p => A (p, 1)) (f j t) := by
    simp only [hq, Real.smoothTransition.one]
  have h0 : q 0 = f := by
    funext j t
    have hp := hf.norm_lt j t
    have hw := wrap_spec hA (u := 0) ⟨le_rfl, zero_le_one⟩ (p := ((f j t).1, θ (f j t).2)) hp
    have hc := hA0 _ (mk_mem_cylinder hp
      ⟨Int.fract_nonneg (θ (f j t).2), (Int.fract_lt_one (θ (f j t).2)).le⟩)
    have hid : wrap (fun p => A (p, 0)) ((f j t).1, θ (f j t).2) = ((f j t).1, θ (f j t).2) := by
      refine Prod.ext ?_ ?_
      · simp only [wrap, hc]
      · simp only [wrap, hc, Int.fract_add_floor]
    simp only [hq, Real.smoothTransition.zero, flatConj, hid, hη]
  refine ⟨h1 ▸ htube 1, fun L M hL hM => annularIsotopic_of_isTube hqs htube ?_ ?_⟩
  · rwa [h0]
  · rwa [h1]

end TangleClosure

end FurtherTheory

end
