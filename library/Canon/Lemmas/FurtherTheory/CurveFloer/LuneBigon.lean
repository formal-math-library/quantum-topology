/-
A lune tree gives an immersed bigon.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.LuneRealisation
import Canon.Lemmas.FurtherTheory.CurveFloer.LuneTree

/-!
# Immersed bigons from lune trees

The crossings of a transverse line of the plane with the axis form a walk on the axis; a lune tree
of this walk gives an immersion of the model bigon with the lower side along the axis and the upper
side along the line, inside every closed convex set that contains the piece of the line between
the two corners.

## Main results

* `FurtherTheory.CurveFloer.exists_immersedBigon_of_isLune`: the immersed bigon of a lune tree.
-/

open Complex Set FloerAnalysis.CPT
open BorderedFloer BorderedFloer.CurveFloer
open scoped ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

/-- A line of the real plane is a transverse line of the complex one. -/
theorem isTransverseLine_symm_equivRealProd {l : ℝ → ℝ × ℝ} (hl : ContDiff ℝ ∞ l)
    (hinj : Function.Injective l) (hd : ∀ t, deriv l t ≠ 0)
    (htr : ∀ t, (l t).2 = 0 → (deriv l t).2 ≠ 0) :
    IsTransverseLine (fun t => equivRealProdCLM.symm (l t)) := by
  have hderiv : ∀ t, deriv (fun t => equivRealProdCLM.symm (l t)) t =
      equivRealProdCLM.symm (deriv l t) := fun t =>
    (equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hl.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨equivRealProdCLM.symm.contDiff.comp hl, equivRealProdCLM.symm.injective.comp hinj,
    fun t => ?_, fun t ht => ?_⟩
  · rw [hderiv]
    simpa using hd t
  · rw [hderiv]
    simpa using htr t (by simpa using ht)

/-- An immersed lens of the complex plane read in the real one. -/
theorem cross_fderiv_equivRealProd {K : ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (ε : ℝ) (z : ℝ × ℝ) :
    cross (fderiv ℝ (fun q => ε • equivRealProdCLM (K (equivRealProdCLM.symm q))) z (1, 0))
        (fderiv ℝ (fun q => ε • equivRealProdCLM (K (equivRealProdCLM.symm q))) z (0, 1)) =
      ε ^ 2 * planeDet (fderiv ℝ K (equivRealProdCLM.symm z)) := by
  have h : HasFDerivAt (fun q => ε • equivRealProdCLM (K (equivRealProdCLM.symm q))) _ z :=
    (equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z
      ((hK.differentiable (by simp) _).hasFDerivAt.comp z
        equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)).const_smul ε
  have h1 : equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = 1 := by
    apply Complex.ext <;> simp
  have h2 : equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = I := by
    apply Complex.ext <;> simp
  rw [h.fderiv]
  simp [cross, planeDet, h1, h2]
  ring

variable {l : ℝ → ℝ × ℝ} {T : ℕ → ℝ} {side : ℕ → Bool} {i j : ℕ}

/-- A lune tree of the crossings of a transverse line with the axis gives an immersed bigon from
the first crossing to the last: its lower side runs along the axis, its upper side along the line,
and it lies in every closed convex set that contains the piece of the line between its corners. -/
theorem exists_immersedBigon_of_isLune (hl : IsTransverseLine fun t => equivRealProdCLM.symm (l t))
    (hW : IsCrossingWalk (fun t => equivRealProdCLM.symm (l t)) T side i j)
    (hT : IsLune (fun k => (l (T k)).1) (side i) i j) :
    ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = (l (T i)).1 ∧ φ 1 = (l (T j)).1 ∧ ψ (-1) = T i ∧ ψ 1 = T j ∧
      (∀ z ∈ lens, 0 < cross (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) ∧
        ∀ C : Set (ℝ × ℝ), Convex ℝ C → IsClosed C → l '' uIcc (T i) (T j) ⊆ C → f z ∈ C) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -lensHeight u) = (φ u, 0) ∧
        f (u, lensHeight u) = l (ψ u) := by
  obtain ⟨u, g, R, hM⟩ := hW.exists_model hl (by simpa using hT)
  -- the sign of the side of the lune
  set ε : ℝ := if side i then 1 else -1 with hε
  have hε2 : ε ^ 2 = 1 := by cases side i <;> simp [hε]
  have hℓ' : (if side i then fun t => equivRealProdCLM.symm (l t)
      else fun t => -equivRealProdCLM.symm (l t)) = fun t => equivRealProdCLM.symm (ε • l t) := by
    cases hb : side i <;> simp [hε, hb]
  rw [hℓ'] at hM
  have hℓT : IsTransverseLine fun t => equivRealProdCLM.symm (ε • l t) := by
    rw [← hℓ']
    cases side i
    exacts [hl.neg, hl]
  obtain ⟨K, φ, ψ, hK, hφ, hψ, hφs, hφt, hψs, hψt, hlens, hsides⟩ := hM.exists_immersedLens hℓT
  have hre : ∀ t, ε * (equivRealProdCLM.symm (ε • l t)).re = (l t).1 := fun t => by
    rw [sq] at hε2
    simp [← mul_assoc, hε2]
  refine ⟨fun q => ε • equivRealProdCLM (K (equivRealProdCLM.symm q)), fun x => ε * φ x, ψ,
    (equivRealProdCLM.contDiff.comp (hK.comp equivRealProdCLM.symm.contDiff)).const_smul ε,
    contDiff_const.mul hφ, hψ, by simp only [hφs, hre], by simp only [hφt, hre], hψs, hψt,
    fun z hz => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have hzC : equivRealProdCLM.symm z ∈ lensC := by
      simpa [lensC, lens] using hz
    refine ⟨?_, fun C hC hCcl hsub => ?_⟩
    · rw [cross_fderiv_equivRealProd hK, hε2, one_mul]
      exact (hlens _ hzC).1
    · refine (hlens _ hzC).2 ((fun v => ε • equivRealProdCLM v) ⁻¹' C) ?_ ?_ ?_
      · exact hC.linear_preimage (ε • equivRealProdCLM.toLinearEquiv.toLinearMap)
      · exact hCcl.preimage (by fun_prop)
      · rintro _ ⟨τ, hτ, rfl⟩
        refine hsub ⟨τ, hτ, ?_⟩
        rw [sq] at hε2
        simp [← mul_assoc, hε2]
  · have h : equivRealProdCLM.symm (x, -lensHeight x) = lensBot x := by
      apply Complex.ext <;> simp
    simp only [h, (hsides x hx).1]
    simp
  · have h : equivRealProdCLM.symm (x, lensHeight x) = lensTop x := by
      apply Complex.ext <;> simp
    rw [sq] at hε2
    simp only [h, (hsides x hx).2]
    simp [← mul_assoc, hε2]

end FurtherTheory.CurveFloer
