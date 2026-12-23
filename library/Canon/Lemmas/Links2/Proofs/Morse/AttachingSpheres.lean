import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.LinearIndex
import Canon.Lemmas.Links2.Morse.Trajectory
import Canon.Lemmas.Links2.Proofs.Morse.HessianIndex
import Canon.Published2.Morse.AttachingSpheres

/-!
# The attaching circles of the 2-handles

Let `X` be a pseudo-gradient of a Morse function `f` on a four-manifold.  In a level below the zeros
of index two, the proofs take the points whose orbits end at a zero at which `X` is linear with two
negative rates.  Officially the attaching circles are cut out of the level by the stable manifolds
of the critical points of `f` of index two.  They are the same for the fields which are linear at
their zeros, as they are in the proofs.

## Main results

* `Published2.Links.Morse.mem_stableManifold_iff`: stable manifolds and the flow.
* `Published2.Links.Morse.morseIndexB_eq_of_isLinearZero`: the indices agree.
* `Published2.Links.Morse.twoSet_eq`: the attaching circles agree.
-/

open Set Filter Canon HandleCalculus
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {p x : M}
  {i : ℕ}

/-- A linear zero of a pseudo-gradient of a Morse function has the official index of the critical
point. -/
theorem morseIndexB_eq_of_isLinearZero (hf : IsMorseFunction (𝓡 n) f) (hX : IsPseudoGradient f X)
    (hp : IsLinearZero X p i) : Manifold.morseIndexB (𝓡 n) f p = i := by
  obtain ⟨k, A, hk, rfl, hA⟩ := exists_index_eq hf hX hp
  rw [← hessianIndex_eq_morseIndexB f BoundarylessManifold.isInteriorPoint, hessianIndex,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares
      (w := fun l : Fin n => 2 * morseSign i (l : Fin n))
      ⟨⟨(A.trans (EuclideanSpace.equiv (Fin n) ℝ)).toLinearEquiv, fun u => ?_⟩⟩]
  · have : {l : Fin n | 2 * morseSign i l < 0} = {l : Fin n | (l : ℕ) < i} := by
      ext l
      simp only [morseSign, mem_ofPred_eq]
      split_ifs with h <;> simp [h]
    rw [this, show {l : Fin n | (l : ℕ) < i} = range (Fin.castLE hk) from Set.ext fun l =>
        ⟨fun h => ⟨⟨l, h⟩, rfl⟩, by rintro ⟨m, rfl⟩; exact m.2⟩,
      Set.ncard_range_of_injective (Fin.castLE_injective hk), Nat.card_fin]
  · refine Eq.trans ?_ (hA u).symm
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, morseForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change 2 * morseSign i l * (A u l * A u l) = _
    ring

/-- If `φ` is the flow of the field `X`, a point lies in the official stable manifold of `p` exactly
if its orbit tends to `p`. -/
theorem mem_stableManifold_iff [T2Space M]
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) :
    x ∈ Published2.Morse.stableManifold (I := 𝓡 n) X p ↔ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  refine ⟨?_, fun h =>
    ⟨fun t => φ t x, hφ.map_zero x, (hφ.isIntegralCurve x).isMIntegralCurveOn _, h⟩⟩
  rintro ⟨γ, hγ0, hγ, hlim⟩
  have h := Published2.Morse.eqOn_Ici_of_isMIntegralCurveOn (hX.of_le (by norm_cast)) hγ
    ((hφ.isIntegralCurve x).isMIntegralCurveOn _) (hγ0.trans (hφ.map_zero x).symm)
  exact hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => h ht)

section FourManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- For every pseudo-gradient of a Morse function the circles of the proofs are attaching circles:
they are those of the linear zeros. -/
theorem twoSet_subset (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (h : M → ℝ) :
    Cerf.twoSet X φ h ⊆ Published2.Morse.attachingSpheres (I := 𝓡 4) f X h 2 := by
  rintro x ⟨hx, q, hq, hlim⟩
  exact mem_iUnion₂.2 ⟨q, ⟨hq.field_eq_zero, morseIndexB_eq_of_isLinearZero hf hX hq⟩, hx,
    (mem_stableManifold_iff hX.contMDiff_field hφ).2 hlim⟩

/-- **The attaching circles of the 2-handles agree**, in every level, for the pseudo-gradients of
Morse functions which are linear at their zeros. -/
theorem twoSet_eq (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) (hφ : IsFlowOf φ X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (h : M → ℝ) :
    Cerf.twoSet X φ h = Published2.Morse.attachingSpheres (I := 𝓡 4) f X h 2 := by
  refine (twoSet_subset hf hX hφ h).antisymm fun x hx => ?_
  obtain ⟨q, ⟨hq, hi⟩, hx, hlim⟩ := mem_iUnion₂.1 hx
  obtain ⟨i, h'⟩ := hlin q hq
  rw [morseIndexB_eq_of_isLinearZero hf hX h'] at hi
  exact ⟨hx, q, hi ▸ h', (mem_stableManifold_iff hX.contMDiff_field hφ).1 hlim⟩

end FourManifold

end Published2.Links.Morse
