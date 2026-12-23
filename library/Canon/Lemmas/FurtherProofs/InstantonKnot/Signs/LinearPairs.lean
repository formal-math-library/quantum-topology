/-
Coherent signs of complex linear operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Complex signs over a cylinder

Let a cylinder be cut in a complex linear way.  Then the complex signs of operators over it which
are almost complex linear are coherent.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsBoundedBy.beside`: common bounds of two ways of cutting.
* `FurtherProofs.InstantonKnot.isSignedLine_complexSigns`: **complex signs are coherent.**
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Beside

variable {E₁ F₁ E₂ F₂ E₁' F₁' E₂' F₂' E₁'' F₁'' E₂'' F₂'' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₁']
  [NormedSpace ℝ E₁'] [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] [NormedAddCommGroup E₂']
  [NormedSpace ℝ E₂'] [NormedAddCommGroup F₂'] [NormedSpace ℝ F₂'] [NormedAddCommGroup E₁'']
  [NormedSpace ℝ E₁''] [NormedAddCommGroup F₁''] [NormedSpace ℝ F₁''] [NormedAddCommGroup E₂'']
  [NormedSpace ℝ E₂''] [NormedAddCommGroup F₂''] [NormedSpace ℝ F₂'']

/-- Two ways of cutting side by side have common bounds. -/
theorem Pieces.IsBoundedBy.beside {P : Pieces E₁ F₁ (E₁' × E₁'') (F₁' × F₁'')}
    {Q : Pieces E₂ F₂ (E₂' × E₂'') (F₂' × F₂'')} {c : ℝ} (hP : P.IsBoundedBy c)
    (hQ : Q.IsBoundedBy c) (hc : 0 ≤ c) : (P.beside Q).IsBoundedBy c := by
  refine ⟨fun u => ?_, fun w => ?_, fun v => ?_, fun w => ?_⟩
  · have h1 := norm_prod_le_iff.1 ((hP.norm_cut u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) hc))
    have h2 := norm_prod_le_iff.1 ((hQ.norm_cut u.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le u) hc))
    exact max_le (max_le h1.1 h2.1) (max_le h1.2 h2.2)
  · have h1 := norm_prod_le_iff.1 ((hP.norm_cutF w.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le w) hc))
    have h2 := norm_prod_le_iff.1 ((hQ.norm_cutF w.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le w) hc))
    exact max_le (max_le h1.1 h2.1) (max_le h1.2 h2.2)
  · exact max_le ((hP.norm_glue _).trans (mul_le_mul_of_nonneg_left
      (max_le_max (norm_fst_le v.1) (norm_fst_le v.2)) hc)) ((hQ.norm_glue _).trans
        (mul_le_mul_of_nonneg_left (max_le_max (norm_snd_le v.1) (norm_snd_le v.2)) hc))
  · exact max_le ((hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left
      (max_le_max (norm_fst_le w.1) (norm_fst_le w.2)) hc)) ((hQ.norm_glueF _).trans
        (mul_le_mul_of_nonneg_left (max_le_max (norm_snd_le w.1) (norm_snd_le w.2)) hc))

end Beside

variable {ι 𝓛 : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)}

section Complex

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)

include hJ hJ'

/-- The complex sign of a complex linear operator. -/
theorem complexSigns_eq_one {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hp : Even p)
    (hq : Even q) (hS : S ∘L J.prodMap (pairI p) = J'.prodMap (pairI q) ∘L S)
    (hi : S.IsInvertible) : complexSigns J J' S = 1 :=
  complexOrientation_sign_eq_one hJ hJ' (D := fun _ : Unit => corner S) (fun _ => by
    have h1 : corner S ∘L J = J' ∘L corner S := ContinuousLinearMap.ext fun x => by
      have h1 := congrArg Prod.fst (DFunLike.congr_fun hS (x, 0))
      simpa [corner] using h1
    rw [PropertyP.IsAlmostComplex, h1, sub_self]
    exact zero_mem _) hp hq hi hS ()

/-- **Complex signs are coherent** if the cylinder is cut in a complex linear way. -/
theorem isSignedLine_complexSigns [l.NeBot] {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (hY : ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsComplex J J' (J.prodMap J) (J'.prodMap J'))
    (h𝒟 : ∀ s t, ∀ T ∈ 𝒟 s t, IsAlmostComplex J J' T) :
    IsSignedLine l Y 𝒟 fun _ _ => complexSigns J J' := by
  refine ⟨h, fun s t => (h s s t).exists.choose_spec.second.orients_complexSigns hJ hJ' (h𝒟 s t),
    fun r s t => ?_⟩
  filter_upwards [h r s t, hY] with i g hi p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  exact g.isExhausting.exists_complexSigns_eq hi (fun _ => hJ) (fun _ => hJ') hJ hJ' hJ hJ'
    (fun _ => h𝒟 r t) (h𝒟 r s) (h𝒟 s t) S₁ S₂ hS₁ hS₂ i₁ i₂

end Complex

end FurtherProofs.InstantonKnot
