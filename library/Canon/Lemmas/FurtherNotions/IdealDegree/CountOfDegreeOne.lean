/-
The ideal simplices of a map of degree one cover almost every point once.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.GeometricCycle
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ClassVolume
import Canon.Lemmas.FurtherNotions.IdealDegree.CoveringFamily

/-!
# The ideal simplices of a map of degree one

Ideal tetrahedra glued by the group of an oriented hyperbolic manifold of finite volume cover almost
every point equally often, counted with signs, and their volume is this multiple of the volume of
the manifold. For the ideal simplices of an idealization of a continuous map of degree one to the
cusp compactification the number is one.

## Main results

* `FurtherNotions.IdealDegree.exists_ae_sum_signedCount_eq`
* `FurtherNotions.IdealDegree.exists_ae_coveringDegree_eq`
* `FurtherNotions.IdealDegree.ae_coveringDegree_eq_one`
-/

noncomputable section

open Finset Module Hyperbolic MeasureTheory Hyperbolic.CompleteStructure FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The signed count of an ideal simplex with different vertices, with the sign of its shape. -/
theorem signedCount_infinityVector (x : Fin 4 → OnePoint ℂ) (hx : Function.Injective x)
    (p : UpperHalfSpace) :
    signedCount S (infinityVector ∘ x) p = (SignType.sign (PreBloch.shape x hx).1.im : ℤ) *
      {γ : S.Γ | γ • p ∈ idealSimplex x}.ncard := by
  rw [signedCount, sign_det_infinityVector x hx, idealSimplex_eq_sector]

/-- The signed count of an ideal simplex with two equal vertices is zero. -/
theorem signedCount_infinityVector_of_not_injective {x : Fin 4 → OnePoint ℂ}
    (hx : ¬ Function.Injective x) (p : UpperHalfSpace) :
    signedCount S (infinityVector ∘ x) p = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
    simpa [Function.Injective] using hx
  rw [signedCount, AlternatingMap.map_eq_zero_of_eq _ (infinityVector ∘ x) (i := i) (j := j)
    (congrArg infinityVector hij) hne, sign_zero]
  exact zero_mul _

/-- Ideal tetrahedra that cover almost every point once have the volume of the manifold. -/
theorem blochWignerHom_eq_volume {ι : Type*} [Fintype ι] (ε : ι → ℤ) (x : ι → Fin 4 → OnePoint ℂ)
    (h : ∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = 1) :
    blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) = S.volume.toReal := by
  classical
  have e : ∀ {A : Type} [AddCommMonoid A] (f : ι → A),
      (∀ t, ¬ Function.Injective (x t) → f t = 0) →
      ∑ t, f t = ∑ t : {t // Function.Injective (x t)}, f t := fun f hf => by
    refine (Fintype.sum_subtype_add_sum_subtype (fun t => Function.Injective (x t)) f).symm.trans ?_
    rw [Fintype.sum_eq_zero (fun t : {t // ¬ Function.Injective (x t)} => f t) fun t => hf _ t.2,
      add_zero]
  have hx := fun t : {t // Function.Injective (x t)} => t.2
  rw [e _ fun t ht => by rw [PreBloch.tupleSymbol_of_not_injective ht, zsmul_zero],
    ← sum_blochWignerHom_eq_volume (fun t : {t // Function.Injective (x t)} => ε t) (fun t => x t)
      hx]
  · exact congrArg _ (sum_congr rfl fun t _ => by rw [PreBloch.tupleSymbol_of_injective t.2])
  · filter_upwards [h] with p hp
    rw [← hp, e _ fun t ht => by rw [signedCount_infinityVector_of_not_injective ht, mul_zero]]
    exact sum_congr rfl fun t _ => by rw [signedCount_infinityVector _ t.2, mul_assoc]

/-- **Glued ideal tetrahedra cover almost every point equally often**, and their volume is this
multiple of the volume of the manifold. -/
theorem exists_ae_sum_signedCount_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → UpperHalfSpace} :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∃ c : ℤ, (∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = c) ∧
      blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) = c * S.volume.toReal := by
  intro hglue
  obtain ⟨n, ε', pair', x', y', hpair', hsign', hglue', h1⟩ :=
    exists_glued_signedCount_eq_one hΓ h
  obtain ⟨k, k', key⟩ := exists_zsmul_signedCount_eq hΓ h ε pair hpair hsign x y ε' pair' hpair'
    hsign' x' y' hglue hglue'
  have hk : k' ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp, hp'⟩ := ((key 0 1 (by simp)).1.and h1).exists
    simp [hp'] at hp
  obtain ⟨h2, h3⟩ := key k' k (mul_comm _ _)
  obtain ⟨p₀, hp₀, hp₀'⟩ := (h2.and h1).exists
  refine ⟨∑ t, ε t * signedCount S (infinityVector ∘ x t) p₀, ?_, ?_⟩
  · filter_upwards [h2, h1] with p hp hp'
    exact mul_left_cancel₀ hk (by rw [hp, hp₀, hp', hp₀'])
  · have h4 := congrArg blochWignerHom h3
    rw [map_zsmul, map_zsmul, blochWignerHom_eq_volume ε' x' h1, zsmul_eq_mul, zsmul_eq_mul] at h4
    rw [hp₀', mul_one] at hp₀
    refine mul_left_cancel₀ (Int.cast_ne_zero.2 hk) (h4.trans ?_)
    rw [← mul_assoc, ← Int.cast_mul, hp₀]

/-- **The ideal simplices of an idealization cover almost every point equally often**, and their
volume is this multiple of the volume of the manifold. -/
theorem exists_ae_coveringDegree_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {K : OrderedGluing} {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    {f : K.Space → CuspCompactification S.Γ} (I : IdealizationData S.Γ K f) :
    ∃ c : ℤ, (∀ᵐ p : UpperHalfSpace, I.coveringDegree ε p = c) ∧
      blochWignerHom (∑ t, ε t • PreBloch.Group.symbol (I.shape t)) = c * S.volume.toReal := by
  obtain ⟨c, hc, hD⟩ := exists_ae_sum_signedCount_eq hΓ h K.partner_partner hε.2
    (x := I.point) (y := fun t i j => I.lift t (stdSimplex.edgeMiddle i j))
    (I.exists_glue_edgeMiddle hΓ)
  refine ⟨c, ?_, ?_⟩
  · filter_upwards [hc] with p hp
    rw [← hp]
    refine sum_congr rfl fun t _ => ?_
    rw [signedCount_infinityVector _ (I.distinct t), mul_assoc]
    rfl
  · rw [← hD]
    exact congrArg _ (sum_congr rfl fun t _ =>
      congrArg (ε t • ·) (PreBloch.tupleSymbol_of_injective (I.distinct t)).symm)

/-- **The ideal simplices of a map of degree one cover almost every point once.** -/
theorem ae_coveringDegree_eq_one (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume < ⊤) {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ)
    (I : IdealizationData S.Γ K φ) : ∀ᵐ p : UpperHalfSpace, I.coveringDegree ε p = 1 := by
  obtain ⟨c, hc, hD⟩ := exists_ae_coveringDegree_eq hΓ h hφ.isOrientation I
  rw [hφ.blochWignerHom_eq_volume hΓ h hvol I, eq_comm,
    mul_eq_right₀ (ENNReal.toReal_pos S.volume_ne_zero hvol.ne).ne', Int.cast_eq_one] at hD
  exact hD ▸ hc

end FurtherNotions.IdealDegree

end
