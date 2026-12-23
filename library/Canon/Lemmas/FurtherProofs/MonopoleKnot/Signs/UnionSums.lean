/-
Signs of direct sums of operators over manifolds which change.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns.Glued
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionSums.Basic

/-!
# Direct sums over longer and longer necks

Two manifolds are joined along longer and longer necks.  For some limits at the ends the linearised
Seiberg-Witten equations are the direct sum of an operator on forms and a complex linear one on
spinors.  Complex signs multiply, so the signs of the sums multiply up to the same factors as those
of the forms.  These factors do not depend on the spin-c structure.

## Main results

* `FurtherProofs.InstantonKnot.MultipliesAlong.carried`: signs which multiply are carried to such
  signs.
* `FurtherProofs.InstantonKnot.MultipliesAlong.beside`: the signs of direct sums multiply.
* `FurtherProofs.InstantonKnot.MultipliesAlong.eventuallyEq_mul`: **the factor of direct sums** is
  the product of the factors of the summands.
-/

open Filter

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι}

section Whole

variable {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {E' F' E'' F'' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {P : ∀ i, Pieces (E i) (F i) (E' × E'') (F' × F'')} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
  {𝒟' : Set (E' →L[ℝ] F')} {𝒟'' : Set (E'' →L[ℝ] F'')}

variable {G H : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] {G' H' G'' H'' : Type*}
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [NormedAddCommGroup G''] [NormedSpace ℝ G''] [NormedAddCommGroup H''] [NormedSpace ℝ H'']
  {a : ∀ i, E i ≃L[ℝ] G i} {b : ∀ i, F i ≃L[ℝ] H i} {a' : E' ≃L[ℝ] G'} {b' : F' ≃L[ℝ] H'}
  {a'' : E'' ≃L[ℝ] G''} {b'' : F'' ≃L[ℝ] H''} {Q : ∀ i, Pieces (G i) (H i) (G' × G'') (H' × H'')}

/-- Operators which split are carried to such operators, also over manifolds which change. -/
private theorem IsExhausting.exists_isSplit_carried {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X' Y' : Type*}
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {P : ∀ i, Pieces (E i) (F i) X Y} {Q : ∀ i, Pieces (G i) (H i) X' Y'} {x : X ≃L[ℝ] X'}
    {y : Y ≃L[ℝ] Y'} (hP : IsExhausting l P) (hQ : IsExhausting l Q)
    (h : ∀ᶠ i in l, (P i).IsCarried (Q i) (a i) (b i) x y) :
    ∃ c > 0, ∀ᶠ i in l, ∀ {T S ε}, 0 ≤ ε → (P i).IsSplit T S ε →
      (Q i).IsSplit ((b i).toContinuousLinearMap ∘L T ∘L (a i).symm.toContinuousLinearMap)
        (y.toContinuousLinearMap ∘L S ∘L x.symm.toContinuousLinearMap) (c * ε) := by
  obtain ⟨c, hc1, hc, hPc⟩ := hP.exists_one_le (max ‖x.symm.toContinuousLinearMap‖
    ‖y.toContinuousLinearMap‖)
  obtain ⟨d, hd1, hcd, hQd⟩ := hQ.exists_one_le c
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hx := (le_max_left _ _).trans (hc.trans hcd)
  have hy := (le_max_right _ _).trans (hc.trans hcd)
  refine ⟨d * (d * (d * d)), by positivity, ?_⟩
  filter_upwards [h, hPc, hQd] with i hi hPi hQi T S ε hε hT
  replace hPi := hPi.mono hcd
  have ha : ‖(a i).symm.toContinuousLinearMap‖ ≤ d * (d * d) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 : (a i).symm u = (P i).glue (x.symm ((Q i).cut u)) := by
      rw [← hi.symm.cut, (P i).glue_cut]
    refine (congrArg norm h1).trans_le ((hPi.norm_glue _).trans ?_)
    rw [mul_assoc, mul_assoc]
    gcongr
    exact (x.symm.toContinuousLinearMap.le_of_opNorm_le hx _).trans
      (mul_le_mul_of_nonneg_left (hQi.norm_cut u) hd0.le)
  have hb : ‖(b i).toContinuousLinearMap‖ ≤ d * (d * d) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h1 : b i w = (Q i).glueF (y ((P i).cutF w)) := by rw [← hi.cutF, (Q i).glueF_cutF]
    refine (congrArg norm h1).trans_le ((hQi.norm_glueF _).trans ?_)
    rw [mul_assoc, mul_assoc]
    gcongr
    exact (y.toContinuousLinearMap.le_of_opNorm_le hy _).trans
      (mul_le_mul_of_nonneg_left (hPi.norm_cutF w) hd0.le)
  refine hT.carried hi hε (mul_le_mul hy ha (norm_nonneg _) hd0.le) ?_
  rw [mul_comm]
  exact mul_le_mul hx hb (norm_nonneg _) hd0.le

variable {χ : ι → ℤ} {σ : ∀ i, BorderFunction (E i) (F i)} {σ' : BorderFunction E' F'}
  {σ'' : BorderFunction E'' F''}

/-- **Signs which multiply** are carried to such signs. -/
theorem MultipliesAlong.carried [∀ i, CompleteSpace (G i)] [∀ i, CompleteSpace (H i)]
    [CompleteSpace G'] [CompleteSpace H'] [CompleteSpace G''] [CompleteSpace H'']
    (h : MultipliesAlong l P χ 𝒟 σ 𝒟' σ' 𝒟'' σ'') (hQ : IsExhausting l Q)
    (hP : ∀ᶠ i in l, (P i).IsCarried (Q i) (a i) (b i) (a'.prodCongr a'') (b'.prodCongr b'')) :
    MultipliesAlong l Q χ (fun i => carriedClass (a i) (b i) (𝒟 i))
      (fun i => (σ i).carried (a i) (b i)) (carriedClass a' b' 𝒟') (σ'.carried a' b')
        (carriedClass a'' b'' 𝒟'') (σ''.carried a'' b'') where
  isExhausting := hQ
  whole i := (h.whole i).carried
  first := h.first.carried
  second := h.second.carried
  exists_isSplit {T₁ T₂ ε} h₁ h₂ hε := by
    obtain ⟨c, hc, f⟩ := h.isExhausting.exists_isSplit_carried hQ hP
    filter_upwards [f, h.exists_isSplit h₁ h₂ (div_pos hε hc)] with i g ⟨T, hT, hs⟩
    refine ⟨_, comp_comp_mem_carriedClass hT, ?_⟩
    have h1 := g (div_pos hε hc).le hs
    rw [mul_div_cancel₀ ε hc.ne'] at h1
    convert h1 using 1
    ext x <;> simp
  orients i := (h.orients i).carried (h.whole i)
  orients_first := h.orients_first.carried h.first
  orients_second := h.orients_second.carried h.second
  exists_eq p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂ := by
    obtain ⟨c, hc, f⟩ := hQ.exists_isSplit_carried h.isExhausting (hP.mono fun i hi => hi.symm)
    obtain ⟨ε, hε, k⟩ := h.exists_eq (corner_carried_symm_mem h₁) (corner_carried_symm_mem h₂)
      (isInvertible_carried i₁) (isInvertible_carried i₂)
    refine ⟨ε / c, div_pos hε hc, ?_⟩
    filter_upwards [f, k, hP] with i f k hi T hT hs
    have h2 := f (div_pos hε hc).le hs
    rw [mul_div_cancel₀ ε hc.ne'] at h2
    refine Eq.trans (congrArg (fun S => σ i S) ?_) (k _ hT (by
      rw [corner_carried, corner_carried]
      exact h2))
    rw [carried_together]
    exact (hi.symm.glued_eq T (together S₁ S₂)).symm

end Whole

section Sum

variable {E₁ F₁ E₂ F₂ : ι → Type*} [∀ i, NormedAddCommGroup (E₁ i)] [∀ i, NormedSpace ℝ (E₁ i)]
  [∀ i, CompleteSpace (E₁ i)] [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)]
  [∀ i, CompleteSpace (F₁ i)] [∀ i, NormedAddCommGroup (E₂ i)] [∀ i, NormedSpace ℝ (E₂ i)]
  [∀ i, CompleteSpace (E₂ i)] [∀ i, NormedAddCommGroup (F₂ i)] [∀ i, NormedSpace ℝ (F₂ i)]
  [∀ i, CompleteSpace (F₂ i)] {E₁' F₁' E₂' F₂' E₁'' F₁'' E₂'' F₂'' : Type*}
  [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [CompleteSpace E₁'] [NormedAddCommGroup F₁']
  [NormedSpace ℝ F₁'] [CompleteSpace F₁'] [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂']
  [CompleteSpace E₂'] [NormedAddCommGroup F₂'] [NormedSpace ℝ F₂'] [CompleteSpace F₂']
  [NormedAddCommGroup E₁''] [NormedSpace ℝ E₁''] [CompleteSpace E₁''] [NormedAddCommGroup F₁'']
  [NormedSpace ℝ F₁''] [CompleteSpace F₁''] [NormedAddCommGroup E₂''] [NormedSpace ℝ E₂'']
  [CompleteSpace E₂''] [NormedAddCommGroup F₂''] [NormedSpace ℝ F₂''] [CompleteSpace F₂'']
  {P : ∀ i, Pieces (E₁ i) (F₁ i) (E₁' × E₁'') (F₁' × F₁'')}
  {Q : ∀ i, Pieces (E₂ i) (F₂ i) (E₂' × E₂'') (F₂' × F₂'')}
  {𝒟₁ : ∀ i, Set (E₁ i →L[ℝ] F₁ i)} {𝒟₁' : Set (E₁' →L[ℝ] F₁')} {𝒟₁'' : Set (E₁'' →L[ℝ] F₁'')}
  {𝒟₂ : ∀ i, Set (E₂ i →L[ℝ] F₂ i)} {𝒟₂' : Set (E₂' →L[ℝ] F₂')} {𝒟₂'' : Set (E₂'' →L[ℝ] F₂'')}
  {𝒟 : ∀ i, Set (E₁ i × E₂ i →L[ℝ] F₁ i × F₂ i)} {𝒟' : Set (E₁' × E₂' →L[ℝ] F₁' × F₂')}
  {𝒟'' : Set (E₁'' × E₂'' →L[ℝ] F₁'' × F₂'')} {σ₁ : ∀ i, BorderFunction (E₁ i) (F₁ i)}
  {σ₁' : BorderFunction E₁' F₁'} {σ₁'' : BorderFunction E₁'' F₁''}
  {σ₂ : ∀ i, BorderFunction (E₂ i) (F₂ i)} {σ₂' : BorderFunction E₂' F₂'}
  {σ₂'' : BorderFunction E₂'' F₂''} {σ : ∀ i, BorderFunction (E₁ i × E₂ i) (F₁ i × F₂ i)}
  {σ' : BorderFunction (E₁' × E₂') (F₁' × F₂')} {σ'' : BorderFunction (E₁'' × E₂'') (F₁'' × F₂'')}
  {χ₁ χ₂ : ι → ℤ}

/-- **The signs of direct sums multiply** if those of the summands do and the second summands have
even index. -/
theorem MultipliesAlong.beside (m₁ : MultipliesAlong l P χ₁ 𝒟₁ σ₁ 𝒟₁' σ₁' 𝒟₁'' σ₁'')
    (m₂ : MultipliesAlong l Q χ₂ 𝒟₂ σ₂ 𝒟₂' σ₂' 𝒟₂'' σ₂'')
    (h : IsGlueingAlong l (fun i => (P i).beside (Q i)) 𝒟 𝒟' 𝒟'')
    (hσ : ∀ i, IsSum (𝒟₁ i) (σ₁ i) (𝒟₂ i) (σ₂ i) (𝒟 i) (σ i)) (hσ' : IsSum 𝒟₁' σ₁' 𝒟₂' σ₂' 𝒟' σ')
    (hσ'' : IsSum 𝒟₁'' σ₁'' 𝒟₂'' σ₂'' 𝒟'' σ'') (e' : HasParity 𝒟₂' 0) (e'' : HasParity 𝒟₂'' 0) :
    MultipliesAlong l (fun i => (P i).beside (Q i)) (fun i => χ₁ i * χ₂ i) 𝒟 σ 𝒟' σ' 𝒟'' σ'' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := m₁.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := m₂.first.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := m₁.second.exists_isInvertible
  obtain ⟨p₄, q₄, S₄, hS₄, i₄⟩ := m₂.second.exists_isInvertible
  obtain ⟨ε, hε, f⟩ := ((m₁.hasGluedSigns hS₁ hS₃ i₁ i₃).beside (m₂.hasGluedSigns hS₂ hS₄ i₂ i₄)
    m₁.isExhausting m₂.isExhausting h.whole hσ i₁ i₂ i₃ i₄
      (ZMod.natCast_eq_zero_iff_even.1 (e' hS₂ i₂))
        (ZMod.natCast_eq_zero_iff_even.1 (e'' hS₄ i₄))).exists_eq
  refine h.multipliesAlong_of_pair (fun i => (hσ i).orients) hσ'.orients hσ''.orients
    (hσ'.corner_mem hS₁ hS₂) (hσ''.corner_mem hS₃ hS₄) (isInvertible_together i₁ i₂)
      (isInvertible_together i₃ i₄) hε (f.mono fun i hi T hT hs => (hi T hT hs).trans ?_)
  rw [hσ'.together_eq hS₁ hS₂ i₁ i₂, hσ''.together_eq hS₃ hS₄ i₃ i₄]
  ring

variable {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {E' F' E'' F'' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {X : ∀ i, Pieces (E i) (F i) (E' × E'') (F' × F'')} {a : ∀ i, E i ≃L[ℝ] E₁ i × E₂ i}
  {b : ∀ i, F i ≃L[ℝ] F₁ i × F₂ i} {a' : E' ≃L[ℝ] E₁' × E₂'} {b' : F' ≃L[ℝ] F₁' × F₂'}
  {a'' : E'' ≃L[ℝ] E₁'' × E₂''} {b'' : F'' ≃L[ℝ] F₁'' × F₂''} {𝒟₀ : ∀ i, Set (E i →L[ℝ] F i)}
  {𝒟₀' : Set (E' →L[ℝ] F')} {𝒟₀'' : Set (E'' →L[ℝ] F'')} {σ₀ : ∀ i, BorderFunction (E i) (F i)}
  {σ₀' : BorderFunction E' F'} {σ₀'' : BorderFunction E'' F''} {χ : ι → ℤ}

/-- **The factor of direct sums** is the product of the factors of the summands if the second
summands have even index. -/
theorem MultipliesAlong.eventuallyEq_mul (m : MultipliesAlong l X χ 𝒟₀ σ₀ 𝒟₀' σ₀' 𝒟₀'' σ₀'')
    (m₁ : MultipliesAlong l P χ₁ 𝒟₁ σ₁ 𝒟₁' σ₁' 𝒟₁'' σ₁'')
    (m₂ : MultipliesAlong l Q χ₂ 𝒟₂ σ₂ 𝒟₂' σ₂' 𝒟₂'' σ₂'')
    (hX : ∀ᶠ i in l, (X i).IsCarried ((P i).beside (Q i)) (a i) (b i) (a'.prodCongr a'')
      (b'.prodCongr b''))
    (hσ : ∀ i, IsSum (𝒟₁ i) (σ₁ i) (𝒟₂ i) (σ₂ i) (carriedClass (a i) (b i) (𝒟₀ i))
      ((σ₀ i).carried (a i) (b i)))
    (hσ' : IsSum 𝒟₁' σ₁' 𝒟₂' σ₂' (carriedClass a' b' 𝒟₀') (σ₀'.carried a' b'))
    (hσ'' : IsSum 𝒟₁'' σ₁'' 𝒟₂'' σ₂'' (carriedClass a'' b'' 𝒟₀'') (σ₀''.carried a'' b''))
    (e' : HasParity 𝒟₂' 0) (e'' : HasParity 𝒟₂'' 0) : χ =ᶠ[l] fun i => χ₁ i * χ₂ i :=
  have h := m.carried (m₁.isExhausting.beside m₂.isExhausting) hX
  h.eventuallyEq (m₁.beside m₂ h.toIsGlueingAlong hσ hσ' hσ'' e' e'')

end Sum

end FurtherProofs.InstantonKnot
