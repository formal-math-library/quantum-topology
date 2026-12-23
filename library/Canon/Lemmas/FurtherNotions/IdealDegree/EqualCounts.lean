/-
The signed counts of glued ideal tetrahedra are proportional.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CycleValue
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.IdealCycle
import Canon.Lemmas.FurtherNotions.IdealDegree.Counting

/-!
# The signed counts of glued ideal tetrahedra

Ideal tetrahedra glued in pairs of triangles by the group of an oriented hyperbolic manifold of
finite volume cover almost every point a number of times, counted with signs. This signed count is
a value on a relative cycle of the manifold, as is the class of the tetrahedra in the pre-Bloch
group, and the relative cycles form an infinite cyclic group. So the signed counts and the classes
of two glued families are proportional, with the same factors.

## Main results

* `FurtherNotions.IdealDegree.exists_zsmul_signedCount_eq`
-/

noncomputable section

open Finset Module Hyperbolic Hyperbolic.SiteCells MeasureTheory SingularSubdivision
  Hyperbolic.CompleteStructure FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A matrix moves the null vector of a point at infinity to a multiple of that of its image. -/
theorem exists_congruence_infinityVector (A : SL(2, ℂ)) (w : OnePoint ℂ) :
    ∃ κ : ℝ, 0 < κ ∧
      congruence A (infinityVector w) = κ • infinityVector (moebiusAtInfinity A w) := by
  obtain ⟨κ, hκ, h⟩ := exists_smul_idealPointMatrix A w
  refine ⟨κ, hκ, (Function.LeftInverse.injective ofMatrix_toMatrix) ?_⟩
  rw [toMatrix_congruence, toMatrix_infinityVector, map_smul, toMatrix_infinityVector, h]
  rfl

/-- The group acts on Hermitian matrices by its matrices. -/
theorem linearAction_eq_congruence (hΓ : S.IsOriented) (γ : S.Γ) :
    S.linearAction hΓ γ = congruence ((lift hΓ).toFun γ) :=
  congruence_eq_of_moebius_eq
    ((MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec.trans (moebius_lift hΓ γ).symm)

/-- The group moves the null vector of a point at infinity to a multiple of that of its image. -/
theorem exists_smul_infinityVector (hΓ : S.IsOriented) (γ : S.Γ) (w : OnePoint ℂ) :
    letI := infinityAction hΓ
    ∃ κ : ℝ, 0 < κ ∧ S.linearAction hΓ γ (infinityVector w) = κ • infinityVector (γ • w) := by
  rw [linearAction_eq_congruence]
  exact exists_congruence_infinityVector _ w

/-- The signed count of an ideal simplex does not change when the group moves its vertices. -/
theorem signedCount_infinityVector_smul (hΓ : S.IsOriented) (γ : S.Γ) (x : Fin 4 → OnePoint ℂ) :
    letI := infinityAction hΓ
    signedCount S (infinityVector ∘ fun i => γ • x i) = signedCount S (infinityVector ∘ x) := by
  let _ := infinityAction hΓ
  choose κ hκ h using exists_smul_infinityVector hΓ γ
  exact signedCount_congr hΓ γ (fun i => hκ (x i)) fun i => h (x i)

/-- The signed count of an ideal simplex up to null sets, with the symbol of its shape. -/
def countSymbol (S : CompleteStructure X) (x : Fin 4 → OnePoint ℂ) :
    Filter.Germ (ae (volume : Measure UpperHalfSpace)) ℤ × PreBloch.Group :=
  (countGerm S (infinityVector ∘ x), PreBloch.tupleSymbol x)

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Glued ideal tetrahedra are proportional.** With integers that depend on the two families, the
signed counts and the classes in the pre-Bloch group of two glued families are proportional. -/
theorem exists_zsmul_signedCount_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {ι ι' : Type} [Fintype ι] [Fintype ι']
    (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4) (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (x : ι → Fin 4 → OnePoint ℂ) (y : ι → Fin 4 → Fin 4 → UpperHalfSpace)
    (ε' : ι' → ℤ) (pair' : ι' × Fin 4 → ι' × Fin 4) (hpair' : Function.Involutive pair')
    (hsign' : ∀ f, ε' (pair' f).1 * (-1) ^ ((pair' f).2 : ℕ) = -(ε' f.1 * (-1) ^ (f.2 : ℕ)))
    (x' : ι' → Fin 4 → OnePoint ℂ) (y' : ι' → Fin 4 → Fin 4 → UpperHalfSpace) :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x' f.1 (f.2.succAbove j) = x' (pair' f).1 ((pair' f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y' f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y' (pair' f).1 ((pair' f).2.succAbove i) ((pair' f).2.succAbove j)) →
    ∃ n n' : ℤ, ∀ c c' : ℤ, c * n = c' * n' →
      (∀ᵐ p : UpperHalfSpace, c * ∑ t, ε t * signedCount S (infinityVector ∘ x t) p =
        c' * ∑ t, ε' t * signedCount S (infinityVector ∘ x' t) p) ∧
      c • ∑ t, ε t • PreBloch.tupleSymbol (x t) = c' • ∑ t, ε' t • PreBloch.tupleSymbol (x' t) := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hglue hglue'
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_tupleValue hΓ (countSymbol S)
    (fun γ x => Prod.ext (congrArg Filter.Germ.ofFun (signedCount_infinityVector_smul hΓ γ x))
      (PreBloch.tupleSymbol_moebius ((lift hΓ).toFun γ) x))
    (fun x => by
      refine Prod.ext (congrArg Filter.Germ.ofFun (funext fun p => ?_))
        (PreBloch.tupleSymbol_of_not_injective fun h =>
          absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide))
      rw [signedCount, AlternatingMap.map_eq_zero_of_eq _ (infinityVector ∘ fun _ : Fin 4 => x)
        (i := 0) (j := 1) rfl (by decide), sign_zero]
      exact zero_mul _)
    (fun x => by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact sum_countGerm_eq_zero (x := infinityVector ∘ x) fun i =>
          infinityVector_mem_causal (x i)
      · rw [Prod.snd_sum]
        exact PreBloch.sum_tupleSymbol_eq_zero x)
  obtain ⟨z, hz, hzW⟩ := hW ε pair hpair hsign x y hglue
  obtain ⟨z', hz', hzW'⟩ := hW ε' pair' hpair' hsign' x' y' hglue'
  obtain ⟨n, n', key⟩ := h.exists_zsmul_value_eq hΓ W hWe hWb z z' hz hz'
  refine ⟨n, n', fun c c' hc => ?_⟩
  have h1 := key c c' hc
  rw [hzW, hzW'] at h1
  refine ⟨?_, ?_⟩
  · let Q := Filter.Germ.coeAddHom (M := ℤ) (ae (volume : Measure UpperHalfSpace))
    have e (c : ℤ) (f : UpperHalfSpace → ℤ) : c • Q f = Q fun p => c * f p := (map_zsmul Q c f).symm
    have h2 := congrArg Prod.fst h1
    rw [Prod.smul_fst, Prod.smul_fst, Prod.fst_sum, Prod.fst_sum] at h2
    exact Filter.Germ.coe_eq.1 ((((e c _).symm.trans (congrArg (c • ·)
      (sum_smul_countGerm ε fun t => infinityVector ∘ x t).symm)).trans h2).trans
        ((congrArg (c' • ·) (sum_smul_countGerm ε' fun t => infinityVector ∘ x' t)).trans (e c' _)))
  · have h2 := congrArg Prod.snd h1
    rwa [Prod.smul_snd, Prod.smul_snd, Prod.snd_sum, Prod.snd_sum] at h2

end FurtherNotions.IdealDegree

end
