/-
Smooth fields on the double of a manifold along a level.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Lemmas.FurtherProofs.PropertyP.Double.TangentField

/-!
# Fields on a double

The double of the region where a function `f` is not negative consists of the points `(x, t)` with
`t ^ 2 = f x`.  Its smooth fields are obtained from two fields of the manifold.

## Main results

* `Manifold.RegularZero.exists_field`
-/

noncomputable section

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Manifold.RegularZero

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} (h : RegularZero n f)
include h

/-- Two smooth fields `X` and `W` of the manifold, of which the second is tangent to the levels of
the function, give the smooth field `(t X + W, Xf / 2)` of the double. -/
theorem exists_field {X W : (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M))
    (hWf : ∀ x, mvfderiv (𝓡 n) f x (W x) = 0) :
    ∃ Y : (p : h.Double) → TangentSpace (𝓡 n) p,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 n) h.Double)) ∧
      ∀ p, mfderiv (𝓡 n) (𝓡 n) h.proj p (Y p) = h.height p • X (h.proj p) + W (h.proj p) ∧
        mvfderiv (𝓡 n) h.height p (Y p) = mvfderiv (𝓡 n) f (h.proj p) (X (h.proj p)) / 2 := by
  let g : M → ℝ := fun x => mvfderiv (𝓡 n) f x (X x) / 2
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := (contMDiffOn_univ.1
    (contMDiffOn_mfderiv_apply_field h.contMDiff (contMDiffOn_univ.2 hX))).div_const 2
  have key : ∀ (V : (x : M) → TangentSpace (𝓡 n) x) (u : M → ℝ),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)).tangent ∞
        fun q => (⟨q, (V q.1, u q.1)⟩ : TangentBundle ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ)) := by
    intro V u hV hu
    refine contMDiff_equivTangentBundleProd_symm.comp ((hV.comp contMDiff_fst :
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n).tangent ∞
        fun q : M × ℝ => (⟨q.1, V q.1⟩ : TangentBundle (𝓡 n) M)).prodMk
      (?_ : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : M × ℝ => (⟨q.2, u q.1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)))
    refine fun q₀ => contMDiffAt_totalSpace.2 ⟨contMDiffAt_snd, ?_⟩
    refine ((hu.comp contMDiff_fst) q₀).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp only [trivializationAt_model_space_apply]
    rfl
  have hZ := ((contMDiff_snd (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ) (n := ∞)).smul_section
    (key X (fun _ => 0) hX contMDiff_const)).add_section (key W g hW hg)
  obtain ⟨Y, hY, hval⟩ := h.isRegularZeroSet.exists_tangentField hZ fun q hq l => by
    obtain rfl : l = 0 := Subsingleton.elim _ _
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mvfderiv (𝓡 n) f q.1
    have h1 : ∀ (x w : EuclideanSpace ℝ (Fin n)) (t : ℝ), L w = 0 →
        2 * t * (t • 0 + L x / 2) - L (t • x + w) = 0 := fun x w t hw => by
      rw [map_add, map_smul, hw, smul_zero, smul_eq_mul]
      ring
    exact (h.mfderiv_squareRootFun q (q.2 • (X q.1, 0) + (W q.1, g q.1))).trans
      (h1 (X q.1) (W q.1) q.2 (hWf q.1))
  refine ⟨Y, hY, fun p => ?_⟩
  have h1 : ((mfderiv (𝓡 n) (𝓡 n) h.proj p (Y p), mvfderiv (𝓡 n) h.height p (Y p)) :
      EuclideanSpace ℝ (Fin n) × ℝ) =
      h.height p • (X (h.proj p), 0) + (W (h.proj p), g (h.proj p)) :=
    (h.mfderiv_incl_apply p (Y p)).symm.trans (hval p)
  exact ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).trans
    ((congrArg (· + g (h.proj p)) (smul_zero (h.height p))).trans (zero_add _))⟩

end Manifold.RegularZero
