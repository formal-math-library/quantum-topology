/-
Signs of operators which are glued from three pieces in two orders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Recut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns

/-!
# Three pieces in two orders

Operators over manifolds which change are glued from three pieces.  The first two pieces may be
glued first, or the last two.  So the signs of three of the four steps determine the fourth.

## Main definition

* `FurtherProofs.InstantonKnot.IsRecutting`: the pieces fit together in two ways.

## Main result

* `FurtherProofs.InstantonKnot.IsRecutting.eventually_mul_eq_one`: the signs of the steps.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {G H : ι → κ → Type*}
  [∀ a b, NormedAddCommGroup (G a b)] [∀ a b, NormedSpace ℝ (G a b)]
  [∀ a b, NormedAddCommGroup (H a b)] [∀ a b, NormedSpace ℝ (H a b)] {E F : ι → Type*}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] {E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*}
  [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃] [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The manifolds are cut at the later place `b` by `A a b`, and then at the earlier place `a` by
`B a`.  The last two pieces are also those of `D a b`.  The operator `U` on them is small near the
earlier place. -/
def IsRecutting (l : Filter ι) (m : Filter κ)
    (A : ∀ a b, Pieces (G a b) (H a b) (E a × E₃) (F a × F₃))
    (B : ∀ a, Pieces (E a) (F a) (E₁ × E₂) (F₁ × F₂))
    (D : ι → κ → Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)) (U : E₂ × E₃ →L[ℝ] F₂ × F₃) : Prop :=
  ∃ c, ∀ ε > 0, ∀ᶠ a in l, ∀ᶠ b in m, (A a b).IsBoundedBy c ∧ (D a b).IsBoundedBy c ∧
    ∃ C : Pieces (G a b) (H a b) (E₁ × E₂₃) (F₁ × F₂₃), C.IsBoundedBy c ∧
      Pieces.IsRecut (A a b) (B a) C (D a b) ∧ ∀ v, ‖U ((D a b).cut (C.mixing v))‖ ≤ ε * ‖v‖

variable {A : ∀ a b, Pieces (G a b) (H a b) (E a × E₃) (F a × F₃)}
  {B : ∀ a, Pieces (E a) (F a) (E₁ × E₂) (F₁ × F₂)}
  {D : ι → κ → Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}

/-- The operators `U₂` and `U₃` on the last two pieces are small near the earlier place: `U₃` lives
on a part where the pieces are cut in the same way. -/
theorem isRecutting_prodMap {c : ℝ} {U₂ : E₂ →L[ℝ] F₂} {U₃ : E₃ →L[ℝ] F₃}
    (h : ∀ᶠ a in l, ∀ᶠ b in m, (A a b).IsBoundedBy c ∧ (D a b).IsBoundedBy c ∧
      ∃ C : Pieces (G a b) (H a b) (E₁ × E₂₃) (F₁ × F₂₃), C.IsBoundedBy c ∧
        Pieces.IsRecut (A a b) (B a) C (D a b) ∧ ∀ v, ((D a b).cut (C.mixing v)).1 =
          (B a).mixing (v.1, ((D a b).cut v.2).1) ∧ U₃ ((D a b).cut (C.mixing v)).2 = 0)
    (hU : ∀ ε > 0, ∀ᶠ a in l, ∀ v, ‖U₂ ((B a).mixing v)‖ ≤ ε * ‖v‖) :
    IsRecutting l m A B D (U₂.prodMap U₃) := by
  refine ⟨c, fun ε hε => ?_⟩
  filter_upwards [h, hU (ε / max 1 c) (by positivity)] with a ha ha'
  refine ha.mono fun b ⟨h1, h2, C, h3, h4, h5⟩ => ⟨h1, h2, C, h3, h4, fun v => ?_⟩
  have h6 : ‖(v.1, ((D a b).cut v.2).1)‖ ≤ max 1 c * ‖v‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)),
      (norm_fst_le _).trans ((h2.norm_cut _).trans (mul_le_mul (le_max_right _ _) (norm_snd_le v)
        (norm_nonneg _) (by positivity)))⟩
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · change ‖U₂ ((D a b).cut (C.mixing v)).1‖ ≤ _
    rw [(h5 v).1]
    exact (ha' _).trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by field_simp))
  · change ‖U₃ ((D a b).cut (C.mixing v)).2‖ ≤ _
    rw [(h5 v).2, norm_zero]
    positivity

variable {𝒟 : ∀ a b, Set (G a b →L[ℝ] H a b)}
  {𝒟₂₃ : Set (E₂₃ →L[ℝ] F₂₃)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₁₂ 𝒟₁₂' : ∀ a, Set (E a →L[ℝ] F a)}
  {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)} {𝒟₃ 𝒟₃' : Set (E₃ →L[ℝ] F₃)}
  {σ : ∀ a b, BorderFunction (G a b) (H a b)} {σ₂₃ : BorderFunction E₂₃ F₂₃}
  {σ₁ : BorderFunction E₁ F₁} {σ₁₂ σ₁₂' : ∀ a, BorderFunction (E a) (F a)}
  {σ₂ σ₂' : BorderFunction E₂ F₂} {σ₃ σ₃' : BorderFunction E₃ F₃} {χA χA' χD χD' : ι → κ → ℤ}
  {χB χB' : ι → ℤ}
  {T₂ T₂' : E₂ →L[ℝ] F₂} {T₃ T₃' : E₃ →L[ℝ] F₃} [∀ a b, CompleteSpace (G a b)]
  [∀ a b, CompleteSpace (H a b)] [∀ a, CompleteSpace (E a)] [∀ a, CompleteSpace (F a)]
  [CompleteSpace E₂₃] [CompleteSpace F₂₃] [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₂]
  [CompleteSpace E₃] [CompleteSpace F₃]

/-- The signs of the numbers of unknowns and equations. -/
private theorem neg_one_pow_mul {p₁ p₂ q₂ p₃ q₃ p₂' q₂' p₃' q₃' : ℕ}
    (h : p₂ + p₃ + (q₂ + q₃) ≡ p₂' + p₃' + (q₂' + q₃') [MOD 2]) :
    (-1 : ℤ) ^ ((p₁ + p₂) * (p₃ + q₃)) * (-1) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₂ * (p₃ + q₃)) *
      ((-1) ^ ((p₁ + p₂') * (p₃' + q₃')) * (-1) ^ (p₁ * (p₂' + q₂')) *
        (-1) ^ (p₂' * (p₃' + q₃'))) = 1 := by
  have h1 : Even (p₂ + p₃ + (q₂ + q₃) + (p₂' + p₃' + (q₂' + q₃'))) := by
    rw [Nat.even_iff]
    unfold Nat.ModEq at h
    omega
  simp only [← pow_add]
  refine Even.neg_one_pow ?_
  rw [show (p₁ + p₂) * (p₃ + q₃) + p₁ * (p₂ + q₂) + p₂ * (p₃ + q₃) + ((p₁ + p₂') * (p₃' + q₃') +
    p₁ * (p₂' + q₂') + p₂' * (p₃' + q₃')) = p₁ * (p₂ + p₃ + (q₂ + q₃) + (p₂' + p₃' + (q₂' + q₃'))) +
      2 * (p₂ * (p₃ + q₃) + p₂' * (p₃' + q₃')) by ring]
  exact (h1.mul_left p₁).add (even_two_mul _)

/-- **The signs of the steps** for two triples of operators with the same first piece. -/
theorem IsRecutting.eventually_mul_eq_one [l.NeBot] [m.NeBot]
    (h : IsRecutting l m A B D (T₂'.prodMap T₃' - T₂.prodMap T₃)) (hT₂ : T₂ ∈ 𝒟₂) (hT₃ : T₃ ∈ 𝒟₃)
    (hT₂' : T₂' ∈ 𝒟₂') (hT₃' : T₃' ∈ 𝒟₃')
    (hA : ∀ᶠ a in l, MultipliesAlong m (A a) (χA a) (𝒟 a) (σ a) (𝒟₁₂ a) (σ₁₂ a) 𝒟₃ σ₃)
    (hB : MultipliesAlong l B χB 𝒟₁₂ σ₁₂ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hD : ∀ᶠ a in l, MultipliesAlong m (D a) (χD a) (fun _ => 𝒟₂₃) (fun _ => σ₂₃) 𝒟₂ σ₂ 𝒟₃ σ₃)
    (hA' : ∀ᶠ a in l, MultipliesAlong m (A a) (χA' a) (𝒟 a) (σ a) (𝒟₁₂' a) (σ₁₂' a) 𝒟₃' σ₃')
    (hB' : MultipliesAlong l B χB' 𝒟₁₂' σ₁₂' 𝒟₁ σ₁ 𝒟₂' σ₂')
    (hD' : ∀ᶠ a in l,
      MultipliesAlong m (D a) (χD' a) (fun _ => 𝒟₂₃) (fun _ => σ₂₃) 𝒟₂' σ₂' 𝒟₃' σ₃') :
    ∀ᶠ a in l, ∀ᶠ b in m, χA a b * χB a * χD a b * (χA' a b * χB' a * χD' a b) = 1 := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := hB.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, rfl, i₂⟩ := hB.second.exists_corner_eq hT₂
  obtain ⟨p₂', q₂', S₂', rfl, i₂'⟩ := hB'.second.exists_corner_eq hT₂'
  obtain ⟨p₃, q₃, S₃, rfl, i₃⟩ := hA.exists.choose_spec.second.exists_corner_eq hT₃
  obtain ⟨p₃', q₃', S₃', rfl, i₃'⟩ := hA'.exists.choose_spec.second.exists_corner_eq hT₃'
  obtain ⟨c₁, hc₁⟩ := exists_isInvertibleBy i₁
  obtain ⟨c₂, hc₂⟩ := exists_isInvertibleBy i₂
  obtain ⟨c₃, hc₃⟩ := exists_isInvertibleBy i₃
  obtain ⟨c₄, hc₄⟩ := exists_isInvertibleBy i₂'
  obtain ⟨c₅, hc₅⟩ := exists_isInvertibleBy i₃'
  obtain ⟨c₆, hc₆⟩ := h
  obtain ⟨c, hc1, hmax, hc⟩ := hB.isExhausting.exists_one_le
    (max (max c₁ c₂) (max (max c₃ c₄) (max c₅ c₆)))
  simp only [max_le_iff] at hmax
  obtain ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩, m₅, m₆⟩ := hmax
  have hε : 0 < 1 / (10 ^ 11 * c ^ 39) := by positivity
  filter_upwards [hc, hc₆ _ hε, hB.eventually_exists hS₁ hT₂ i₁ i₂ hε,
    hB'.eventually_exists hS₁ hT₂' i₁ i₂' hε, hA, hA', hD, hD'] with a bB hC
      ⟨fB, T₁₂, hT₁₂, s₁₂, j, vB⟩ ⟨fB', T₁₂', hT₁₂', s₁₂', j', vB'⟩ hA hA' hD hD'
  have hX : corner ((B a).glued T₁₂ (together S₁ S₂)) = T₁₂ := Pieces.corner_glued
  have hX' : corner ((B a).glued T₁₂' (together S₁ S₂')) = T₁₂' := Pieces.corner_glued
  filter_upwards [hC, hA.eventually_exists (hX.symm ▸ hT₁₂) hT₃ j i₃ hε,
    hA'.eventually_exists (hX'.symm ▸ hT₁₂') hT₃' j' i₃' hε, hD.eventually_exists hT₂ hT₃ i₂ i₃ hε,
    hD'.eventually_exists hT₂' hT₃' i₂' i₃' hε] with b ⟨bA, bD, C, bC, hC, hmix⟩
      ⟨fA, T, hT, sA, kA, vA⟩ ⟨fA', T', hT', sA', kA', vA'⟩ ⟨fD, T₂₃, hT₂₃, sD, kD, vD⟩
        ⟨fD', T₂₃', hT₂₃', sD', kD', vD'⟩
  rw [hX] at sA
  rw [hX'] at sA'
  have h1 := hC.sign_glued (bA.mono m₆) bB (bC.mono m₆) (bD.mono m₆) hc1 hε.le
    (by field_simp; norm_num) ⟨s₁₂, sA, sD, fB, fA, fD⟩ ⟨s₁₂', sA', sD', fB', fA', fD'⟩
    (hc₁.mono m₁) (hc₂.mono m₂) (hc₃.mono m₃) (hc₄.mono m₄) (hc₅.mono m₅) hmix
    ((hA.whole b).sub_mem hT hT') ((hD.whole b).sub_mem hT₂₃ hT₂₃')
  have cD : corner ((D a b).glued T₂₃ (together S₂ S₃)) ∈ 𝒟₂₃ := by rwa [Pieces.corner_glued]
  have cD' : corner ((D a b).glued T₂₃' (together S₂' S₃')) ∈ 𝒟₂₃ := by rwa [Pieces.corner_glued]
  have h2 := (hD.orients b).mul_self cD kD
  have h2' := (hD.orients b).mul_self cD' kD'
  have hE := neg_one_pow_mul (p₁ := p₁) (p₂ := p₂) (p₂' := p₂') ((hD.whole b).modEq cD cD' kD kD')
  rw [← (hA.orients b).mul_eq_sign (by rwa [Pieces.corner_glued]) (by rwa [Pieces.corner_glued]) kA
    kA', ← (hD.orients b).mul_eq_sign cD cD' kD kD', vA, vA', vD, vD', vB, vB'] at h1
  rw [vD] at h2
  rw [vD'] at h2'
  have r₁ := hB.orients_first.mul_self hS₁ i₁
  have r₂ := hB.orients_second.mul_self hT₂ i₂
  have r₃ := hA.orients_second.mul_self hT₃ i₃
  have r₂' := hB'.orients_second.mul_self hT₂' i₂'
  have r₃' := hA'.orients_second.mul_self hT₃' i₃'
  generalize σ₁ S₁ = s, σ₂ S₂ = t, σ₃ S₃ = u, σ₂' S₂' = t', σ₃' S₃' = u' at *
  generalize (-1 : ℤ) ^ (p₂ * (p₃ + q₃)) = e, (-1 : ℤ) ^ (p₂' * (p₃' + q₃')) = e' at *
  linear_combination (e * (χD a b * (t * u)) * (e' * (χD' a b * (t' * u')))) * h1 +
    (e' * (χD' a b * (t' * u'))) ^ 2 * h2 + h2' -
    χA a b * χB a * χD a b * (χA' a b * χB' a * χD' a b) *
      (s ^ 2 * t ^ 2 * u ^ 2 * t' ^ 2 * u' ^ 2 * hE + t ^ 2 * u ^ 2 * t' ^ 2 * u' ^ 2 * r₁ +
        u ^ 2 * t' ^ 2 * u' ^ 2 * r₂ + t' ^ 2 * u' ^ 2 * r₃ + u' ^ 2 * r₂' + r₃')

end FurtherProofs.InstantonKnot
