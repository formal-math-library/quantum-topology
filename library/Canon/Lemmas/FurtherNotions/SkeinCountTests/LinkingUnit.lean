/-
The powers `i ^ ν` of the total linking number satisfy the relations of the framed skein.
-/
import Canon.Homfly.FramedSkeinMap
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Powers of `i` as values of links

For `a = i` and `z = 2 i` the power `i ^ ν` of the total linking number `ν` satisfies the relations
of the framed skein of space.

## Main results

* `FurtherNotions.SkeinCountTests.exists_linkingUnit`: the values `i ^ ν`.
-/

noncomputable section

open Homfly Manifold.Orientation Skein
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

/-- The unit `i` of the Gaussian integers. -/
def gaussianI : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩

/-- Its powers in the complex numbers. -/
theorem toComplex_gaussianI_zpow (k : ℤ) :
    GaussianInt.toComplex ((gaussianI ^ k : GaussianIntˣ) : GaussianInt) = Complex.I ^ k := by
  have h : ((Units.map (GaussianInt.toComplex : GaussianInt →* ℂ) gaussianI : ℂˣ) : ℂ) =
      Complex.I := by
    simp [gaussianI, GaussianInt.toComplex_def]
  rw [← h, ← Units.val_zpow_eq_zpow_val, ← map_zpow]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → EuclideanSpace ℝ (Fin 3)}

/-- **The values `i ^ ν`** of the links, with `ν` the total linking number, satisfy the relations
for `a = i` and `z = 2 i`. -/
theorem exists_linkingUnit_eq (hj : ContMDiff I (𝓡 3) ∞ j) (hi : Function.Injective j)
    (ho : o.Preserves (euclidean 3) j) : ∃ g : OrientedLinkClass I M → GaussianIntˣ,
      (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
        (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
        IsFramedSkeinTriple o bp bm bz → (g (.mk bp hp) : GaussianInt) - g (.mk bm hm) =
          2 * gaussianI * g (.mk bz hz)) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M) (hb : IsBandFamily I b)
        (hc : IsBandFamily I (Function.update b k c)), IsFramingTwistAt o b k c →
        (g (.mk _ hc) : GaussianInt) = gaussianI * g (.mk b hb)) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
        (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ))),
        IsOrientedBall o φ → Disjoint (φ '' standardBall) (bandSet b) →
        (g (.mk _ hb') : GaussianInt) = g (.mk b hb)) ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (k : ℤ),
        totalLinkingIntegral (fun i p => j (b i p)) = 4 * Real.pi * k →
          g (.mk b hb) = gaussianI ^ k := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_linking_hom
  let Φ := Ψ.comp (FramedSkein.map Complex.I (2 * Complex.I) 1 hj hi ho)
  have hk {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (k : ℤ)
      (h : totalLinkingIntegral (fun i p => j (b i p)) = 4 * Real.pi * k) :
      Φ (FramedSkein.mk o _ _ _ b hb) = Complex.I ^ k :=
    (congrArg Ψ (FramedSkein.map_mk _ _ _ hj hi ho b hb)).trans
      (hΨ n _ (hb.comp_of_preserves hj hi ho) k h)
  have hΦ : ∀ c : OrientedLinkClass I M, ∃ k : ℤ, ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M}
      (hb : IsBandFamily I b), OrientedLinkClass.mk b hb = c →
        Φ (FramedSkein.mk o _ _ _ b hb) = Complex.I ^ k := fun c => by
    induction c using Quotient.inductionOn with
    | _ L =>
      obtain ⟨n, b, hb⟩ := L
      obtain ⟨k, h⟩ := (hb.comp_of_preserves hj hi ho).exists_int_totalLinkingIntegral
      exact ⟨k, fun _ h' => (congrArg Φ (FramedSkein.mk_congr o _ _ _ h')).trans (hk hb k h)⟩
  choose ν hν using hΦ
  have hg : ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b),
      GaussianInt.toComplex (gaussianI ^ ν (.mk b hb) : GaussianIntˣ) =
        Φ (FramedSkein.mk o _ _ _ b hb) := fun hb =>
    (toComplex_gaussianI_zpow _).trans (hν _ hb rfl).symm
  have hI : GaussianInt.toComplex gaussianI = Complex.I := by
    simpa using toComplex_gaussianI_zpow 1
  refine ⟨fun c => gaussianI ^ ν c, fun n m bp bm bz hp hm hz h => ?_,
    fun n b k c hb hc h => ?_, fun n b φ hb hb' hφ hd => ?_, fun n b hb k h => ?_⟩
  · refine GaussianInt.toComplex_injective ?_
    rw [map_sub, map_mul, map_mul, hg, hg, hg, hI, map_ofNat]
    exact (map_sub Φ _ _).symm.trans ((congrArg Φ (FramedSkein.mk_triple hp hm hz h)).trans
      (map_smul Φ _ _))
  · refine GaussianInt.toComplex_injective ?_
    rw [map_mul, hg, hg, hI]
    exact (congrArg Φ (FramedSkein.mk_twist hb hc h)).trans (map_smul Φ _ _)
  · refine GaussianInt.toComplex_injective ?_
    rw [hg, hg]
    exact (congrArg Φ (FramedSkein.mk_circle hb hb' hφ hd)).trans
      ((map_smul Φ _ _).trans (one_smul _ _))
  · refine Units.ext (GaussianInt.toComplex_injective ?_)
    rw [hg, hk hb k h, toComplex_gaussianI_zpow]

/-- **The values `i ^ ν`** of the links satisfy the relations for `a = i` and `z = 2 i`. -/
theorem exists_linkingUnit (hj : ContMDiff I (𝓡 3) ∞ j) (hi : Function.Injective j)
    (ho : o.Preserves (euclidean 3) j) : ∃ g : OrientedLinkClass I M → GaussianIntˣ,
      (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
        (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
        IsFramedSkeinTriple o bp bm bz → (g (.mk bp hp) : GaussianInt) - g (.mk bm hm) =
          2 * gaussianI * g (.mk bz hz)) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M) (hb : IsBandFamily I b)
        (hc : IsBandFamily I (Function.update b k c)), IsFramingTwistAt o b k c →
        (g (.mk _ hc) : GaussianInt) = gaussianI * g (.mk b hb)) ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
        (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ))),
        IsOrientedBall o φ → Disjoint (φ '' standardBall) (bandSet b) →
        (g (.mk _ hb') : GaussianInt) = g (.mk b hb) :=
  (exists_linkingUnit_eq hj hi ho).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end FurtherNotions.SkeinCountTests

end
