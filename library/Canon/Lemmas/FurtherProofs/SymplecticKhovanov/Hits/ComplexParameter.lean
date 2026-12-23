/-
The sign of equations for a complex number and a vector.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.LocalSign

/-!
# Equations with a complex parameter

A family of linear equations for a pair of a complex number and a vector, in which the last two give
a multiple of the number, is compared with fixed coordinates of the vector and the number.

## Main results

* `SeidelSmith.bijective_prod_of_append`: when the equations are coordinates of a kernel.
* `SeidelSmith.exists_eventually_sign_append`: their sign in a continuous family.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace SeidelSmith

/-- Equations for a pair of a complex number and a vector, of which the last two give a multiple of
the number, are coordinates of the kernel if the other ones are for the number zero. -/
theorem bijective_prod_of_append {U L : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup L]
    [Module ℝ L] {n : ℕ} {D : ℂ × U →ₗ[ℝ] L} {E : ℂ × U →ₗ[ℝ] (Fin (n + 2) → ℝ)}
    {e : U → Fin n → ℝ} {μ : ℂ} (hμ : μ ≠ 0) (hs : ∀ z, ∃ v, D (0, v) = z)
    (hinj : ∀ v, D (0, v) = 0 → e v = 0 → v = 0) (hsurj : ∀ z, ∃ v, D (0, v) = 0 ∧ e v = z)
    (h0 : ∀ v, D (0, v) = 0 → E (0, v) = Fin.append (e v) 0)
    (h1 : ∀ a, E a (Fin.natAdd n 0) = (a.1 * μ).re ∧ E a (Fin.natAdd n 1) = (a.1 * μ).im) :
    Function.Bijective fun a => (D a, E a) := by
  refine ⟨(injective_iff_map_eq_zero (D.prod E)).2 fun a ha => ?_, fun z => ?_⟩
  · have hD : D a = 0 := congrArg Prod.fst ha
    have hE : E a = 0 := congrArg Prod.snd ha
    have h2 := h1 a
    rw [hE] at h2
    obtain ⟨t, v⟩ := a
    obtain rfl : t = 0 := (mul_eq_zero.1 (Complex.ext h2.1.symm h2.2.symm)).resolve_right hμ
    rw [h0 v hD] at hE
    rw [hinj v hD (funext fun i => by simpa using congrFun hE (Fin.castAdd 2 i)), Prod.mk_zero_zero]
  · set t : ℂ := ⟨z.2 (Fin.natAdd n 0), z.2 (Fin.natAdd n 1)⟩ / μ with ht
    obtain ⟨v, hv⟩ := hs (z.1 - D (t, 0))
    have hv' : D (t, v) = z.1 := by
      rw [show (t, v) = (t, 0) + (0, v) by simp, map_add, hv, add_sub_cancel]
    obtain ⟨w, hw, hwe⟩ := hsurj fun i => z.2 (Fin.castAdd 2 i) - E (t, v) (Fin.castAdd 2 i)
    have hsum : (t, v + w) = (t, v) + (0, w) := by simp
    refine ⟨(t, v + w), Prod.ext ?_ (funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)⟩
    · simp only [hsum, map_add, hv', hw, add_zero]
    · simp only [hsum, map_add, h0 w hw, hwe, Pi.add_apply, Fin.append_left, add_sub_cancel]
    · have h2 := h1 (t, v + w)
      rw [ht, div_mul_cancel₀ _ hμ] at h2
      fin_cases i
      exacts [h2.1, h2.2]

/-- The sign of the determinant of a matrix with a complex number as last block. -/
theorem sign_det_of_append {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {μ : ℂ} (hμ : μ ≠ 0)
    (hA : ∀ (z : Fin n → ℝ) (t : ℂ),
      A.mulVec (Fin.append z ![t.re, t.im]) (Fin.natAdd n 0) = (t * μ).re ∧
      A.mulVec (Fin.append z ![t.re, t.im]) (Fin.natAdd n 1) = (t * μ).im) :
    SignType.sign A.det =
      SignType.sign (A.submatrix (Fin.castAdd 2) (Fin.castAdd 2)).det := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hA
  have h0 : ∀ i j, A (Fin.natAdd n i) (Fin.castAdd 2 j) = 0 := fun i j => by
    have h := hA (Pi.single j 1) 0
    fin_cases i
    · simpa [Pi.single_apply] using h.1
    · simpa [Pi.single_apply] using h.2
  have h1 : A (Fin.natAdd n 0) (Fin.natAdd n 0) = μ.re ∧
      A (Fin.natAdd n 1) (Fin.natAdd n 0) = μ.im := by simpa using hA 0 1
  have h2 : A (Fin.natAdd n 0) (Fin.natAdd n 1) = -μ.im ∧
      A (Fin.natAdd n 1) (Fin.natAdd n 1) = μ.re := by simpa using hA 0 Complex.I
  have hblock : A.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (A.submatrix (Fin.castAdd 2) (Fin.castAdd 2))
        (A.submatrix (Fin.castAdd 2) (Fin.natAdd n)) 0 !![μ.re, -μ.im; μ.im, μ.re] := by
    ext (i | i) (j | j)
    · simp
    · simp
    · simp [h0]
    · fin_cases i <;> fin_cases j <;> simp [h1, h2]
  have hpos : 0 < μ.re * μ.re + μ.im * μ.im := Complex.normSq_pos.2 hμ
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_two_of, sign_mul, neg_mul, sub_neg_eq_add, sign_pos hpos, mul_one]

/-- If the last two of some equations for a pair are the number, the other ones complete the part
for the number zero to a bijection. -/
theorem bijective_snd_of_append {U L : Type*} {n : ℕ} {D : ℂ × U → L}
    {e : U → Fin n → ℝ} (h : Function.Bijective fun b : ℂ × U =>
      (D b, Fin.append (e b.2) ![b.1.re, b.1.im])) :
    Function.Bijective fun v => (D (0, v), e v) := by
  refine ⟨fun v w hvw => congrArg Prod.snd (h.1 (a₁ := (0, v)) (a₂ := (0, w)) (Prod.ext
    (Prod.ext_iff.1 hvw).1 (congrArg (Fin.append · _) (Prod.ext_iff.1 hvw).2))), fun z => ?_⟩
  obtain ⟨⟨t, v⟩, hb⟩ := h.2 (z.1, Fin.append z.2 ![0, 0])
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hb
  have h3 : ∀ i, ![t.re, t.im] i = ![(0 : ℝ), 0] i := fun i => by
    simpa using congrFun h2 (Fin.natAdd n i)
  obtain rfl : t = 0 := Complex.ext (h3 0) (h3 1)
  exact ⟨v, Prod.ext h1 (funext fun i => by simpa using congrFun h2 (Fin.castAdd 2 i))⟩

/-- **Equations with a complex parameter.**  Let equations for a pair of a number and a vector, of
which the last two give a multiple of the number, vary continuously with the map whose kernel they
describe.  Compared with fixed coordinates they have the sign of the other ones for the number
zero. -/
theorem exists_eventually_sign_append {T U L : Type*} [TopologicalSpace T] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {n : ℕ} {D : T → ℂ × U →L[ℝ] L} {E : T → ℂ × U →L[ℝ] (Fin (n + 2) → ℝ)} {t₀ : T}
    (hD : ContinuousAt D t₀) (hE : ContinuousAt E t₀) {e : U →L[ℝ] (Fin n → ℝ)} {l : U → Fin n → ℝ}
    {μ : ℂ} (hμ : μ ≠ 0) (he : Function.Bijective fun v => (D t₀ (0, v), e v))
    (hl : BijOn l {v | D t₀ (0, v) = 0} univ)
    (h0 : ∀ v, D t₀ (0, v) = 0 → E t₀ (0, v) = Fin.append (l v) 0)
    (h1 : ∀ a, E t₀ a (Fin.natAdd n 0) = (a.1 * μ).re ∧ E t₀ a (Fin.natAdd n 1) = (a.1 * μ).im) :
    ∃ A₀ : Matrix (Fin n) (Fin n) ℝ, (∀ v, D t₀ (0, v) = 0 → l v = A₀.mulVec (e v)) ∧
      ∀ᶠ t in 𝓝 t₀, (Function.Bijective fun v => (D t (0, v), e v)) ∧
        ∃ A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ,
          (SignType.sign A.det : ℤ) = SignType.sign A₀.det ∧
          ∀ b, D t b = 0 → E t b = A.mulVec (Fin.append (e b.2) ![b.1.re, b.1.im]) := by
  let f : ℂ × U →L[ℝ] (Fin (n + 2) → ℝ) := ContinuousLinearMap.pi <| Fin.addCases
    (fun i => ((ContinuousLinearMap.proj i).comp e).comp (ContinuousLinearMap.snd ℝ ℂ U))
    fun i => (![Complex.reCLM, Complex.imCLM] i).comp (ContinuousLinearMap.fst ℝ ℂ U)
  have hf : ∀ b, f b = Fin.append (e b.2) ![b.1.re, b.1.im] := fun b => funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [f]
    · fin_cases i <;> simp [f]
  have hs : ∀ z, ∃ v, D t₀ (0, v) = z := fun z => (he.2 (z, 0)).imp fun _ h => congrArg Prod.fst h
  have hl0 : l 0 = 0 := funext fun i => by
    have h2 := congrFun (h0 0 (map_zero _)) (Fin.castAdd 2 i)
    rw [Prod.mk_zero_zero, map_zero, Fin.append_left] at h2
    exact h2.symm
  have hbf : Function.Bijective fun b => (D t₀ b, f b) :=
    bijective_prod_of_append (D := (D t₀).toLinearMap) (E := f.toLinearMap) (e := e) one_ne_zero hs
      (fun v hv hev => he.1 (Prod.ext (hv.trans (map_zero _).symm) (hev.trans (map_zero e).symm)))
      (fun z => (he.2 (0, z)).imp fun v h => Prod.ext_iff.1 h) (fun v _ => (hf (0, v)).trans
        (congrArg (Fin.append (e v)) (funext fun i => by fin_cases i <;> simp)))
      fun a => ⟨by simp [hf], by simp [hf]⟩
  have hbE : Function.Bijective fun b => (D t₀ b, E t₀ b) :=
    bijective_prod_of_append (D := (D t₀).toLinearMap) (E := (E t₀).toLinearMap) hμ hs
      (fun v hv hlv => hl.injOn hv (map_zero _) (hlv.trans hl0.symm))
      (fun z => hl.surjOn (mem_univ z)) h0 h1
  obtain ⟨s, -, hev⟩ := exists_eventually_sign_det hD hE hbf hbE
  obtain ⟨-, A₁, rfl, hA₁⟩ := hev.self_of_nhds
  refine ⟨A₁.submatrix (Fin.castAdd 2) (Fin.castAdd 2), fun v hv => funext fun i => ?_, ?_⟩
  · have h2 := congrFun (hA₁ (0, v) hv) (Fin.castAdd 2 i)
    rw [h0 v hv, hf, Fin.append_left] at h2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_add] using h2
  rw [← sign_det_of_append hμ fun z t => ?_]
  · filter_upwards [hev] with t ⟨hb, A, hA, hAE⟩
    exact ⟨bijective_snd_of_append (by simpa only [hf] using hb), A, hA,
      fun b hb => (hAE b hb).trans (congrArg A.mulVec (hf b))⟩
  · obtain ⟨b, hb⟩ := hbf.2 (0, Fin.append z ![t.re, t.im])
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hb
    have h4 : ∀ i, ![b.1.re, b.1.im] i = ![t.re, t.im] i := fun i => by
      simpa [hf] using congrFun h3 (Fin.natAdd n i)
    obtain rfl : b.1 = t := Complex.ext (h4 0) (h4 1)
    have h5 : A₁.mulVec (Fin.append z ![b.1.re, b.1.im]) = E t₀ b := by
      rw [hA₁ b h2]
      exact congrArg _ h3.symm
    rw [h5]
    exact h1 b

end SeidelSmith
