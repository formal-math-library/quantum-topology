/-
The grading of the skein algebra of the torus by first homology.
-/
import Canon.Homfly.MortonSamuelson
import Canon.Models.FurtherTheory.Homfly.HomologyGrading

/-!
# The homology class of a link on the torus

The skein algebra of the thickened torus is graded by the first homology of the torus.  Its part of
degree `(m, n)` is the span of the links whose class is `m` times that of the first circle and `n`
times that of the second.

## Main results

* `Homfly.circleEquiv_clsMap_of_hasDegree`: the class of a loop in the circle is its degree.
* `Homfly.TorusAlgebra.gradedPiece_eq_homologyPiece`: the two gradings agree.
-/

open FirstHomology FurtherTheory.SkeinHomology
open scoped Manifold ContDiff

noncomputable section

namespace Homfly

/-- The class of a loop in the circle is its degree. -/
theorem circleEquiv_clsMap_of_hasDegree {κ : C(Circle, Circle)} {k : ℤ}
    (h : HasDegree (fun s => κ (Circle.exp (2 * Real.pi * s))) k) :
    circleEquiv ℤ (clsMap ℤ κ) = k := by
  obtain ⟨L, hL, hLκ, hLk⟩ := h
  rw [clsMap_eq, circleEquiv_apply, circleDeg_cls]
  refine Winding.wn_eq _ (ℓ := fun t => L t) (by fun_prop) (fun t => hLκ _) ?_
  have := hLk 0
  simpa [sub_eq_iff_eq_add'] using this

/-- The class of a loop in the torus is the pair of its degrees around the two circles. -/
theorem clsMap_eq_of_hasDegree {κ : C(Circle, Torus)} {m n : ℤ}
    (hm : HasDegree (fun s => (κ (Circle.exp (2 * Real.pi * s))).1) m)
    (hn : HasDegree (fun s => (κ (Circle.exp (2 * Real.pi * s))).2) n) :
    clsMap ℤ κ = m • clsMap ℤ in1 + n • clsMap ℤ in2 := by
  rw [← deg_decomp ℤ (clsMap ℤ κ), deg1_apply, deg2_apply, H1map_clsMap, H1map_clsMap,
    circleEquiv_clsMap_of_hasDegree (κ := pr1.comp κ) hm,
    circleEquiv_clsMap_of_hasDegree (κ := pr2.comp κ) hn, ← H1map_in1_circPath,
    ← H1map_in2_circPath]
  exact congrArg₂ (· + ·) (int_smul_eq_zsmul _ m _) (int_smul_eq_zsmul _ n _)

/-- The classes of the two circles of the torus are independent. -/
theorem eq_of_smul_add_smul_eq {m n m' n' : ℤ}
    (h : m • clsMap ℤ in1 + n • clsMap ℤ in2 = m' • clsMap ℤ in1 + n' • clsMap ℤ in2) :
    m = m' ∧ n = n' := by
  have h1 := congrArg (deg1 ℤ) h
  have h2 := congrArg (deg2 ℤ) h
  simp only [clsMap, H1map_in1_circPath, H1map_in2_circPath, map_add, map_zsmul, deg1_mu, deg1_lam,
    deg2_mu, deg2_lam] at h1 h2
  simpa using And.intro h1 h2

namespace TorusAlgebra

variable {K : Type*} [Field K] (v s : Kˣ)

/-- **The skein algebra of the torus is graded by first homology.**  Its part of degree `n` is the
span of the links whose class in the first homology of the torus is `n.1` times the class of the
first circle and `n.2` times the class of the second. -/
theorem gradedPiece_eq_homologyPiece (n : ℤ × ℤ) : gradedPiece v s n =
    homologyPiece (Skein.thickenedOrientation Surface.torusOrientation) (↑v⁻¹ : K)
      ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) ContinuousMap.fst
      (n.1 • clsMap ℤ in1 + n.2 • clsMap ℤ in2) := by
  have key {m : ℕ} {b : Fin m → ℝ × ℝ → Torus × ℝ}
      (hb : Skein.IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
      {d : Fin m → ℤ × ℤ} (hd : ∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i).1 ∧
        HasDegree (fun u => (b i (u, 0)).1.2) (d i).2) :
      ∑ i, clsMap ℤ (ContinuousMap.fst.comp (hb.coreLoop i)) =
        (∑ i, d i).1 • clsMap ℤ in1 + (∑ i, d i).2 • clsMap ℤ in2 := by
    let F : ℤ × ℤ →+ H1 ℤ Torus :=
      (zmultiplesHom _ (clsMap ℤ in1)).coprod (zmultiplesHom _ (clsMap ℤ in2))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (map_sum F d Finset.univ).symm
    refine clsMap_eq_of_hasDegree ?_ ?_ <;>
      simp only [ContinuousMap.comp_apply, hb.coreLoop_exp]
    exacts [(hd i).1, (hd i).2]
  refine congrArg (Submodule.span K) (Set.ext fun P => ⟨?_, ?_⟩)
  · rintro ⟨m, b, hb, d, hd, rfl, rfl⟩
    exact ⟨m, b, hb, key hb hd, rfl⟩
  · rintro ⟨m, b, hb, h, rfl⟩
    choose d hd using fun i => exists_hasDegree_band (p := fun x => x.1.1)
      (continuous_fst.comp continuous_fst) hb i
    choose d' hd' using fun i => exists_hasDegree_band (p := fun x => x.1.2)
      (continuous_snd.comp continuous_fst) hb i
    have hdd : ∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i, d' i).1 ∧
      HasDegree (fun u => (b i (u, 0)).1.2) (d i, d' i).2 := fun i => ⟨hd i, hd' i⟩
    rw [key hb hdd] at h
    have := eq_of_smul_add_smul_eq h
    exact ⟨m, b, hb, _, hdd, Prod.ext this.1 this.2, rfl⟩

end TorusAlgebra

end Homfly
