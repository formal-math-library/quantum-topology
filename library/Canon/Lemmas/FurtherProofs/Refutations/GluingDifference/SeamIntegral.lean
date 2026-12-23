/-
Weighted sums of contractions along a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamConstant

/-!
# Weighted sums of contractions along a seam

The contraction along a seam is bilinear in the dependences on seam fields.  So if a weighted sum
of functionals of the first piece does not depend on seam fields, and those of the second piece
depend on them in the same way, the weighted sum of the contractions is the product of the values
without seam fields.

## Main results

* `FurtherProofs.exists_kernel_sum`: a weighted sum of kernels.
* `FurtherProofs.seamTerm_noPoints`: the term without seam fields.
* `FurtherProofs.sum_contraction_eq`: the weighted sum of contractions.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

section Kernels

variable {k : ℕ} {deg : Fin k → ℕ} {J X : Type}

/-- **A weighted sum of kernels** is a kernel of the weighted sum of the values. -/
theorem exists_kernel_sum (T : Finset J) (r : J → ℝ) (μ : J → SeamKernel G k)
    (fs : X → (Fin k → G.S) → List (HomForm (PowerVector n k))) (ψ : J → X → ℂ)
    (hμ : ∀ j ∈ T, IsBlockHomogeneous G (μ j) deg ∧ ∀ x,
      IsConfigurationIntegrable P.orientation G.seamOrientation (kernelIntegrand G (fs x) (μ j)) ∧
        ψ j x = configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fs x) (μ j))) :
    ∃ μs : SeamKernel G k, (IsBlockHomogeneous G μs deg ∧ ∀ x,
      IsConfigurationIntegrable P.orientation G.seamOrientation (kernelIntegrand G (fs x) μs) ∧
        ∑ j ∈ T, (r j : ℂ) * ψ j x = configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fs x) μs)) ∧
      ∀ κ x y w,
        kernelProduct G μs κ x y w = ∑ j ∈ T, (r j : ℂ) * kernelProduct G (μ j) κ x y w ∧
        kernelProduct G κ μs x y w = ∑ j ∈ T, (r j : ℂ) * kernelProduct G κ (μ j) x y w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h0 : ∀ (pre post : List (HomForm (PowerVector n k))) (q : ℕ)
        (v : Fin (0 * (n + 1) + k * n) → PowerVector n k),
        wedgeValue (pre ++ ⟨q, 0⟩ :: post) v = 0 := fun pre post q v =>
      wedgeValue_eq_zero_of_mem (q := q) (by simp) v
    have hz : ∀ x, kernelIntegrand G (fs x) ⟨∑ j, deg j, 0, 0⟩ = fun _ _ _ => (0 : ℂ) := fun x => by
      funext x' y w
      simp only [kernelIntegrand, Pi.zero_apply]
      rw [h0]
      simp
    refine ⟨⟨∑ j, deg j, 0, 0⟩, ⟨fun y c w => by simp, fun x => ?_⟩, fun κ x y w => ?_⟩
    · rw [hz]
      have e := configurationIntegral_finsetSum (∅ : Finset J)
        (fun j => kernelIntegrand G (fs x) (μ j)) fun j hj => ((hμ j hj).2 x).1
      simp only [Finset.sum_empty] at e
      exact ⟨e.1, Finset.sum_empty.trans e.2.symm⟩
    · simp only [kernelProduct, kernelIntegrand, Pi.zero_apply, List.cons_append, List.nil_append,
        Finset.sum_empty]
      have h1 := fun q p v => h0 [] p q v
      have h2 := fun q p v => h0 [p] [] q v
      simp only [List.cons_append, List.nil_append] at h1 h2
      simp [h1, h2]
  | insert j T hj ih =>
    obtain ⟨μs, ⟨h₁, h₂⟩, h₃⟩ := ih fun j' hj' => hμ j' (Finset.mem_insert_of_mem hj')
    obtain ⟨hb, hi⟩ := hμ j (Finset.mem_insert_self j T)
    obtain ⟨κs, k₁, k₂, k₃⟩ := exists_kernel_combination hb h₁ (r j) 1
    refine ⟨κs, ⟨k₁, fun x => ?_⟩, fun κ x y w => ?_⟩
    · obtain ⟨e₁, e₂⟩ := configurationIntegral_combination (G := G) (r j : ℂ) ((1 : ℝ) : ℂ)
        (hi x).1 (h₂ x).1
      rw [k₂]
      refine ⟨e₁, ?_⟩
      rw [e₂, Finset.sum_insert hj, (hi x).2, (h₂ x).2]
      simp
    · rw [(k₃ κ x y w).1, (k₃ κ x y w).2, (h₃ κ x y w).1, (h₃ κ x y w).2, Finset.sum_insert hj,
        Finset.sum_insert hj]
      simp

/-- Weighted sums of integrable forms on configurations of seam points. -/
theorem configurationIntegral_weightedSum (T : Finset J) (r : J → ℝ)
    (H : J → (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ)
    (hH : ∀ j ∈ T, IsConfigurationIntegrable P.orientation G.seamOrientation (H j)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (fun x y w => ∑ j ∈ T, (r j : ℂ) * H j x y w) ∧
      configurationIntegral P.orientation G.seamOrientation
          (fun x y w => ∑ j ∈ T, (r j : ℂ) * H j x y w) =
        ∑ j ∈ T, (r j : ℂ) * configurationIntegral P.orientation G.seamOrientation (H j) := by
  have h : ∀ j ∈ T, IsConfigurationIntegrable P.orientation G.seamOrientation
      (fun x y w => (r j : ℂ) * H j x y w) ∧
      configurationIntegral P.orientation G.seamOrientation (fun x y w => (r j : ℂ) * H j x y w) =
        r j * configurationIntegral P.orientation G.seamOrientation (H j) := fun j hj => by
    simpa using configurationIntegral_combination (r j : ℂ) 0 (hH j hj) (hH j hj)
  obtain ⟨h₁, h₂⟩ := configurationIntegral_finsetSum T (fun j x y w => (r j : ℂ) * H j x y w)
    fun j hj => (h j hj).1
  exact ⟨h₁, h₂.trans (Finset.sum_congr rfl fun j hj => (h j hj).2)⟩

end Kernels

/-- **The term without seam fields** is the product of the values. -/
theorem seamTerm_noPoints {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
    {c₂ : ResidualBases gf₂} {ι : Type} {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing} (hcon : SeamContractible G f₁ f₂)
    (a : List (c₁.gaugeData.variables ι).Point) (c : List (c₂.gaugeData.variables ι).Point)
    (i : Fin 0 → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ =
      (PowerSeries.coeff K₁ (f₁ a)).coeff e₁ * (PowerSeries.coeff K₂ (f₂ c)).coeff e₂ := by
  choose κ hκ using fun q => hcon.kernelB a i q K₁ e₁
  choose μ hμ using fun q => hcon.kernelA c i q K₂ e₂
  have h₁ := ((hκ default).2 fun r => r.elim0).2
  have h₂ := ((hμ default).2 fun r => r.elim0).2
  simp only [List.ofFn_zero, List.nil_append] at h₁ h₂
  rw [configurationIntegral_empty] at h₁ h₂
  rw [seamTerm_eq hκ hμ, configurationIntegral_empty, signedKernelSum, Fintype.sum_unique, h₁, h₂,
    QuantisationTheory.BVBFV.GluedState.kernelProduct_noPoints _ _ (fun _ => []) fun _ => rfl]
  simp [contractionSign, interleavingSign]
  congr 1 <;> congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _

section Terms

variable {T : Type} {gf₁ : T → GaugeFixing P₁} {c₁ : ∀ t, ResidualBases (gf₁ t)}
  {gf₂ : T → GaugeFixing P₂} {c₂ : ∀ t, ResidualBases (gf₂ t)} {ι : Type} {J : T → Type}
  [∀ t, Fintype (J t)] {f₁ : ∀ t, List ((c₁ t).gaugeData.variables ι).Point → StateRing}
  {f₂ : ∀ t, List ((c₂ t).gaugeData.variables ι).Point → StateRing}
  (hcon : ∀ t t', SeamContractible G (f₁ t) (f₂ t'))
  (A : Finset T) (r : T → ℝ) (s : ∀ t, J t → ℝ)
  (a : ∀ t, List ((c₁ t).gaugeData.variables ι).Point) {d : ℤ}
  (hd : ∀ t, ((c₁ t).gaugeData.variables ι).listDegree (a t) = d)
  (c : ∀ t, J t → List ((c₂ t).gaugeData.variables ι).Point)

include hcon hd in
/-- **Terms with seam fields cancel** in a weighted sum if the first dependences cancel and the
second ones agree. -/
theorem sum_seamTerm_eq_zero {k : ℕ} (i : Fin k → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ)
    (hleft : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)),
      ∑ t ∈ A, (r t : ℂ) • PowerSeries.coeff K₁
        (f₁ t (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ a t)) = 0)
    (hright : ∀ t ∈ A, ∀ t' ∈ A, ∀ (q : Fin k → Fin (n + 1))
      (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))),
      ∑ b, (s t b : ℂ) • PowerSeries.coeff K₂
          (f₂ t (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ c t b)) =
        ∑ b, (s t' b : ℂ) • PowerSeries.coeff K₂
          (f₂ t' (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ c t' b))) :
    ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) *
      seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K₁ K₂ e₁ e₂ = 0 := by
  classical
  obtain rfl | ⟨t₀, ht₀⟩ := A.eq_empty_or_nonempty
  · simp
  choose κ hκ using fun t q => (hcon t t).kernelB (a t) i q K₁ e₁
  choose μ hμ using fun t b q => (hcon t t).kernelA (c t b) i q K₂ e₂
  choose μs hμs hμp using fun t q => exists_kernel_sum Finset.univ (s t) (fun b => μ t b q) _ _
    fun b _ => hμ t b q
  choose κs hκs hκp using fun q => exists_kernel_sum A r (fun t => κ t q) _ _
    fun t _ => hκ t q
  let h : List ((c₂ t₀).gaugeData.variables ι).Point → StateRing := fun l =>
    ∑ b, (s t₀ b) • f₂ t₀ (l ++ c t₀ b)
  have hcoeff : ∀ {B : Type} (u : Finset B) (z : B → ℝ) (p : B → LaurentPolynomial ℂ) (e : ℤ),
      (∑ b ∈ u, (z b : ℂ) • p b).coeff e = ∑ b ∈ u, (z b : ℂ) * (p b).coeff e := by
    intro B u z p e
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp
  have hh : ∀ t ∈ A, ∀ q, IsSeamKernelA G h [] i q K₂ e₂ (μs t q) := fun t ht q =>
    ⟨(hμs t q).1, fun α => ⟨((hμs t q).2 α).1, by
      have e := congrArg (fun p : LaurentPolynomial ℂ => p.coeff e₂) (hright t₀ ht₀ t ht q α)
      simp only [hcoeff] at e
      rw [← ((hμs t q).2 α).2, ← e]
      simp only [h, List.append_nil, map_sum, PowerSeries.coeff_smul]
      rw [← hcoeff]
      simp⟩⟩
  have hi : ∀ t t' b, IsConfigurationIntegrable P.orientation G.seamOrientation
      (signedKernelSum G d (κ t) (μ t' b)) := fun t t' b => hd t ▸
    (hcon t t').integrable (a t) (c t' b) i K₁ K₂ e₁ e₂ _ _ (hκ t) (hμ t' b)
  have hT : ∀ t b, seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K₁ K₂ e₁ e₂ =
      configurationIntegral P.orientation G.seamOrientation
        (signedKernelSum G d (κ t) (μ t b)) := fun t b => hd t ▸ seamTerm_eq (hκ t) (hμ t b)
  have hmul : ∀ t ∈ A, (∑ b, (s t b : ℂ) * seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K₁ K₂ e₁ e₂) =
      configurationIntegral P.orientation G.seamOrientation
        (signedKernelSum G d (κ t) (μs t₀)) := fun t ht => by
    rw [configurationIntegral_signedKernelSum_eq d (hκ t) (hκ t) (hh t₀ ht₀) (hh t ht)]
    have e := configurationIntegral_weightedSum Finset.univ (s t)
      (fun b => signedKernelSum G d (κ t) (μ t b)) fun b _ => hi t t b
    rw [Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (hT t b), ← e.2]
    refine congrArg _ (funext fun x => funext fun y => funext fun v => ?_)
    simp only [signedKernelSum, hμp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
  have hint : ∀ t ∈ A, IsConfigurationIntegrable P.orientation G.seamOrientation
      (signedKernelSum G d (κ t) (μs t₀)) := fun t _ => by
    convert (configurationIntegral_weightedSum Finset.univ (s t₀)
      (fun b => signedKernelSum G d (κ t) (μ t₀ b)) fun b _ => hi t t₀ b).1 using 1
    funext x y v
    simp only [signedKernelSum, hμp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
  have hks : ∀ q, IsSeamKernelB G
      (fun _ => 0 : List ((c₁ t₀).gaugeData.variables ι).Point → StateRing) [] i q K₁ e₁ (κs q) :=
    fun q => ⟨(hκs q).1, fun β => ⟨((hκs q).2 β).1, by
      rw [← ((hκs q).2 β).2, ← hcoeff, hleft q β, map_zero]⟩⟩
  rw [Finset.sum_congr rfl fun t ht => congrArg (_ * ·) (hmul t ht),
    ← (configurationIntegral_weightedSum A r _ hint).2,
    ← configurationIntegral_signedKernelSum_eq_zero d (μ := μs t₀) hks fun q β => ?_]
  · refine congrArg _ (funext fun x => funext fun y => funext fun v => ?_)
    simp only [signedKernelSum, hκp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
  · exact map_zero _

include hcon hd in
/-- **The weighted sum of contractions** where the first dependences on seam fields cancel and the
second ones agree: it is the product of the values without seam fields. -/
theorem sum_contraction_eq [Fintype ι] {w : ∀ t, J t → StateRing}
    (hw : ∀ t b, IsCompositeSeamContraction G (f₁ t) (f₂ t) (a t) (c t b) (w t b)) (K : ℕ) (z : ℂ)
    (hleft : ∀ (k : ℕ) (i : Fin (k + 1) → ι), ∀ K' ≤ K, ∀ (q : Fin (k + 1) → Fin (n + 1))
      (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)),
      ∑ t ∈ A, (r t : ℂ) • PowerSeries.coeff K'
        (f₁ t (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ a t)) = 0)
    (hright : ∀ t ∈ A, ∀ t' ∈ A, ∀ (k : ℕ) (i : Fin (k + 1) → ι), ∀ K' ≤ K,
      ∀ (q : Fin (k + 1) → Fin (n + 1))
      (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))),
      ∑ b, (s t b : ℂ) • PowerSeries.coeff K'
          (f₂ t (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ c t b)) =
        ∑ b, (s t' b : ℂ) • PowerSeries.coeff K'
          (f₂ t' (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ c t' b)))
    (hval : ∀ t ∈ A, ∀ K' ≤ K, ∑ b, (s t b : ℂ) • PowerSeries.coeff K' (f₂ t (c t b)) =
      if K' = 0 then hbarMonomial z 0 else 0) :
    ∑ t ∈ A, (r t : ℂ) • ∑ b, (s t b : ℂ) • PowerSeries.coeff K (w t b) =
      z • ∑ t ∈ A, (r t : ℂ) • PowerSeries.coeff K (f₁ t (a t)) := by
  choose m hm using fun t => (hcon t t).vanish (a t) K
  have hcoeff : ∀ {B : Type} (u : Finset B) (z : B → ℝ) (p : B → LaurentPolynomial ℂ) (e : ℤ),
      (∑ b ∈ u, (z b : ℂ) • p b).coeff e = ∑ b ∈ u, (z b : ℂ) * (p b).coeff e := by
    intro B u z p e
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  have hfin : ∀ (k : ℕ) (i : Fin k → ι) (K' : ℕ) (t : T) (b : J t),
      (Function.support fun e₁ =>
        seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k)).Finite :=
    fun k i K' t b => finite_support_seamTerm (hcon t t) (a t) (c t b) i K' (K - K') _
  have hD : ∀ (k : ℕ) (i : Fin k → ι) (K' : ℕ),
      ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) * ∑ᶠ e₁ : ℤ,
        seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k) =
      ∑ᶠ e₁ : ℤ, ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) *
        seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k) := by
    intro k i K'
    have hb : ∀ t, ∑ b, (s t b : ℂ) * ∑ᶠ e₁ : ℤ,
        seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k) =
        ∑ᶠ e₁ : ℤ, ∑ b, (s t b : ℂ) *
          seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k) := fun t => by
      rw [finsum_sum_comm _ _ fun b _ => (hfin k i K' t b).subset fun _ h =>
        right_ne_zero_of_mul h]
      exact Finset.sum_congr rfl fun b _ => mul_finsum' _ _ (hfin k i K' t b)
    have hs : ∀ t, (Function.support fun e₁ => ∑ b, (s t b : ℂ) *
        seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k)).Finite := fun t =>
      (Set.finite_iUnion (hfin k i K' t)).subset fun e₁ h => by
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact Set.mem_iUnion.2 ⟨b, right_ne_zero_of_mul hb⟩
    rw [finsum_sum_comm _ _ fun t _ => (hs t).subset fun _ h => right_ne_zero_of_mul h]
    exact Finset.sum_congr rfl fun t _ => by rw [hb t, mul_finsum' _ _ (hs t)]
  have hL : (∑ t ∈ A, (r t : ℂ) • ∑ b, (s t b : ℂ) • PowerSeries.coeff K (w t b)).coeff e =
      ∑ k ∈ Finset.range (A.sup m + 1), (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
        ∑ i : Fin k → ι, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ, ∑ t ∈ A, (r t : ℂ) *
          ∑ b, (s t b : ℂ) *
            seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - k) := by
    have h : ∀ t ∈ A, (∑ b, (s t b : ℂ) • PowerSeries.coeff K (w t b)).coeff e =
        ∑ b, (s t b : ℂ) * contractionCoeff G (f₁ t) (f₂ t) (a t) (c t b) K e (A.sup m) :=
      fun t ht => (hcoeff _ _ _ _).trans <| Finset.sum_congr rfl fun b _ => congrArg _ <|
        coeff_eq_contractionCoeff (hcon t t) (hw t b)
          (VanishesBeyond.mono (hm t) (Finset.le_sup ht)) e
    have hswap : ∀ {B : Type} (u : Finset B) (X : ∀ t, J t → B → ℂ),
        ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) * ∑ k ∈ u, X t b k =
          ∑ k ∈ u, ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) * X t b k := fun u X => by
      simp only [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans Finset.sum_comm
    have hscale : ∀ (ν : ℂ) (X : ∀ t, J t → ℂ),
        ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) * (ν * X t b) =
          ν * ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) * X t b := fun ν X => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hcoeff, Finset.sum_congr rfl fun t ht => congrArg (_ * ·) (h t ht)]
    simp only [← hD, contractionCoeff, hswap, hscale]
  rw [hL, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => ?_, zero_add]
  · have hv : ∀ t ∈ A, ∀ K' ≤ K, ∀ e', ∑ b, (s t b : ℂ) *
        (PowerSeries.coeff K' (f₂ t (c t b))).coeff e' = if K' = 0 ∧ e' = 0 then z else 0 :=
      fun t ht K' hK' e' => by
        refine (hcoeff _ _ _ _).symm.trans ?_
        rw [hval t ht K' hK']
        by_cases h : K' = 0
        · simp [h, coeff_hbarMonomial]
        · simp [h]
    have hz : ∀ (i : Fin 0 → ι), ∀ K' ∈ Finset.range (K + 1), ∀ e₁ : ℤ,
        ∑ t ∈ A, (r t : ℂ) * ∑ b, (s t b : ℂ) *
          seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - (0 : ℕ)) =
        if K' = K ∧ e₁ = e then
          z * ∑ t ∈ A, (r t : ℂ) * (PowerSeries.coeff K (f₁ t (a t))).coeff e else 0 := by
      intro i K' hK' e₁
      have hK := Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')
      have h : ∀ t ∈ A, ∑ b, (s t b : ℂ) *
          seamTerm G (f₁ t) (f₂ t) (a t) (c t b) i K' (K - K') e₁ (e - e₁ - (0 : ℕ)) =
          (PowerSeries.coeff K' (f₁ t (a t))).coeff e₁ * if K' = K ∧ e₁ = e then z else 0 := by
        intro t ht
        have e₀ := hv t ht (K - K') (Nat.sub_le _ _) (e - e₁ - (0 : ℕ))
        have hP : (K - K' = 0 ∧ e - e₁ - (0 : ℕ) = 0) ↔ (K' = K ∧ e₁ = e) := by omega
        rw [if_congr hP rfl rfl] at e₀
        rw [← e₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [seamTerm_noPoints (hcon t t)]
        ring
      rw [Finset.sum_congr rfl fun t ht => congrArg (_ * ·) (h t ht)]
      split_ifs with h'
      · rw [h'.1, h'.2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      · simp
    rw [Fintype.sum_unique, Finset.sum_congr rfl fun K' hK' => finsum_congr (hz _ K' hK'),
      Finset.sum_eq_single K (fun K' _ h => by simp [h]) (by simp),
      finsum_eq_single _ e fun e₁ h => if_neg fun h' => h h'.2, if_pos ⟨rfl, rfl⟩, ← hcoeff]
    simp
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun K' hK' =>
      finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    have hK := Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')
    exact sum_seamTerm_eq_zero hcon A r s a hd c i K' (K - K') e₁ _ (hleft k i K' hK)
      fun t ht t' ht' => hright t ht t' ht' k i (K - K') (Nat.sub_le _ _)

end Terms

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
