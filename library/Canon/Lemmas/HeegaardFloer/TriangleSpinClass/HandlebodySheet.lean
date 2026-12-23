/-
Sheets over the handlebodies of a Heegaard splitting.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.LevelFrame
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.SheetLift

/-!
# Sheets over the handlebodies of a Heegaard splitting

A three-manifold in a four-manifold, or a family of them, is a sheet over a handlebody of a Heegaard
splitting.  Where the gradient-like field of the splitting is a positive normal of the complex
tangencies it is the normal of the sheet.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_isSheet_upper`: the sheet of the upper handlebody.
* `FloerAnalysis.TriangleSpinClass.exists_isSheet_lower`: the sheet of the product of the lower
  handlebody with the interval.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer.IsGeneratorSpinClass FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {d : ℕ} {α β : Fin d → Circle → M}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

omit [T2Space M] [CompactSpace M] in
/-- The coordinates of a gradient-like field are continuous. -/
theorem continuous_field (hw : IsCompatibleField H₁ H₂ α β w)
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hL : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) : Continuous fun q => L q (w q) :=
  hL.comp hw.1.continuous

/-- **The sheet of the upper handlebody**, for a three-manifold in the boundary. -/
theorem exists_isSheet_upper (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    (ho : IsRightHanded o he) {j : M → X} (hj : IsBoundaryPiece j) {B : Set M} (hB : IsClosed B)
    (hn : ∀ q ∈ B, IsPositiveNormalAt o j S.J q (w q)) :
    ∃ (n : H₂ → ℝ × ℂ) (s : H₂ → ℂ × ℂ),
      IsSheet S (fun a : H₂ => j a) (fun a => sheetFrame e j a) n s ∧
        ∀ a : H₂, (a : M) ∈ B → n a = frameMap he a (w a) := by
  obtain ⟨G, hG, -⟩ := exists_lowerFlow (isCompatibleField_neg hw) ((union_comm _ _).trans hH)
  have hp : ∀ q, j q ∉ S.punctures := fun q hq =>
    disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (S.isInterior _ hq) (hj.2.2.2 q)
  have hJ : ∀ q v, S.J (j q) (S.J (j q) v) = -v := fun q =>
    (S.isAlmostComplex.2 0 ⟨le_rfl, zero_le_one⟩ (j q) (hp q)).1
  have hn' : ∀ q ∈ B, IsNormal (S.J (j q)) (sheetFrame e j q) (frameMap he q (w q)) := fun q hq =>
    isNormal_of_isPositiveNormalAt ho (hj.2.2.1 q) (hJ q) (hn q hq)
  have hu := continuous_field hw (continuous_frameMap he)
  exact exists_isSheet_below G hG (fun y => (continuous_sheetFrame he hj.1 y).comp
    continuous_subtype_val) (fun a => injective_sheetFrame he (hj.2.2.1 a)) (fun a => hp a)
    (hB.preimage continuous_subtype_val) (hu.comp continuous_subtype_val) fun a ha => hn' a ha

/-- **The sheet of the product of the lower handlebody with the interval**, for a family of
three-manifolds in the four-manifold. -/
theorem exists_isSheet_lower (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    (ho : IsRightHanded o he) {c : M × unitInterval → X}
    (hc : ∀ q ∈ H₁, ∀ t, ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c (q, t) ∧
      Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c (q, t)))
    (hp : ∀ q ∈ H₁, ∀ t, c (q, t) ∉ S.punctures) {A : Set (M × unitInterval)} (hA : IsClosed A)
    (hn : ∀ a ∈ A, a.1 ∈ H₁ → IsPositiveNormalAt o (fun p => c (p, a.2)) S.J a.1 (w a.1)) :
    ∃ (n : H₁ × unitInterval → ℝ × ℂ) (s : H₁ × unitInterval → ℂ × ℂ),
      IsSheet S (fun a : H₁ × unitInterval => c (a.1, a.2))
        (fun a => sheetFrame e (fun q => c (q, a.2)) a.1) n s ∧
        ∀ a : H₁ × unitInterval, ((a.1 : M), a.2) ∈ A → n a = frameMap he a.1 (w a.1) := by
  obtain ⟨F, hF, -⟩ := exists_lowerFlow hw hH
  have hi : Continuous fun a : H₁ × unitInterval => ((a.1 : M), a.2) := by fun_prop
  have hd : ∀ q ∈ H₁, ∀ t, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (fun p => c (p, t)) q) :=
    fun q hq t => by
      rw [mfderiv_level ((hc q hq t).1.mdifferentiableAt (by simp))]
      exact (hc q hq t).2.comp fun v w hvw => congrArg Prod.fst hvw
  have hJ : ∀ q ∈ H₁, ∀ t v, S.J (c (q, t)) (S.J (c (q, t)) v) = -v := fun q hq t =>
    (S.isAlmostComplex.2 0 ⟨le_rfl, zero_le_one⟩ (c (q, t)) (hp q hq t)).1
  have hn' : ∀ a ∈ A, a.1 ∈ H₁ → IsNormal (S.J (c (a.1, a.2)))
      (sheetFrame e (fun q => c (q, a.2)) a.1) (frameMap he a.1 (w a.1)) := fun a ha ha' =>
    isNormal_of_isPositiveNormalAt ho (hd a.1 ha' a.2) (hJ a.1 ha' a.2) (hn a ha ha')
  have hu := continuous_field hw (continuous_frameMap he)
  exact exists_isSheet_prod F hF (fun y => (continuousOn_sheetFrame he (Q := {a | a.1 ∈ H₁})
    (fun a ha => (hc a.1 ha a.2).1) y).comp_continuous hi fun a => a.1.2)
    (fun a => injective_sheetFrame he (hd a.1 a.1.2 a.2)) (fun a => hp a.1 a.1.2 a.2)
    (hA.preimage hi) (hu.comp (continuous_subtype_val.comp continuous_fst)) fun a ha =>
      hn' _ ha a.1.2

end FloerAnalysis.TriangleSpinClass

end
