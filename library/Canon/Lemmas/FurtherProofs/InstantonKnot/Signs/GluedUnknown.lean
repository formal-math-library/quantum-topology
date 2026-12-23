/-
Glued operators with an unknown which is determined by an equation on the other side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknown

/-!
# Glueing an equation and an unknown

Let an operator with one further equation be glued to an operator with one further unknown.  If the
unknown can only be positive where the further equation is, then the equation and the unknown can be
removed in the end.  This determines the sign of the glued operator.

## Main result

* `FurtherProofs.InstantonKnot.Multiplies.eventually_withForms_eq`: the sign of the glued
  operator.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- Glued operators have bounded inverses. -/
private theorem IsExhausting.exists_isInvertibleBy_glued {P : ι → Pieces E F E₁ F₁} {p q : ℕ}
    (hP : IsExhausting l P) {S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)} (hS : S.IsInvertible) :
    ∃ C, ∃ ε > 0, ∀ᶠ i in l, ∀ T, (P i).IsSplit T (corner S) ε →
      IsInvertibleBy ((P i).glued T S) C := by
  obtain ⟨c, hc⟩ := exists_isInvertibleBy hS
  obtain ⟨k, hk1, hck, hk⟩ := hP.exists_one_le c
  have hε : 0 < 1 / (4 * k ^ 2) := by positivity
  refine ⟨2 * k ^ 3, _, hε, ?_⟩
  filter_upwards [hk, hP.eventually_isFar S hε] with i hi hf T hT
  exact (hT.glued hf.norm_cutF_le hf.norm_cut_le hε.le hε.le).isInvertibleBy (hi.extend hk1)
    (hc.mono hck) hk1 (by positivity) (by field_simp; norm_num)

omit [CompleteSpace E] [CompleteSpace F] in
/-- The further equation comes first. -/
private theorem glued_together_apply (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) (T : E →L[ℝ] F)
    (L : E₁ →L[ℝ] F₁) (ℓ : E₁ →L[ℝ] Fin 1 → ℝ) {k : ℕ}
    (R : E₂ × (Fin 1 → ℝ) →L[ℝ] F₂ × (Fin k → ℝ)) (x : E) (a : Fin 0 → ℝ) (b : Fin 1 → ℝ) :
    P.glued T (together (withForms L ℓ) R) (x, append 0 1 (a, b)) =
      (T x + b 0 • P.glueF (0, (R (0, 1)).1),
        append 1 k (ℓ (P.cut x).1, (R ((P.cut x).2, b)).2)) := by
  have h1 : ((0, b) : E₂ × (Fin 1 → ℝ)) = b 0 • (0, 1) :=
    Prod.ext (smul_zero _).symm (funext fun i => by simp [Subsingleton.elim i 0])
  have h2 := together_apply (S₁ := withForms L ℓ) (S₂ := R) 0 a b
  have h3 := together_apply (S₁ := withForms L ℓ) (S₂ := R) (P.cut x) a b
  refine (P.glued_apply _ _ _).trans (Prod.ext ?_ ?_)
  swap
  · exact (congrArg Prod.snd h3 :)
  refine congrArg (T x + ·) ((congrArg (fun y => P.glueF y.1) h2).trans ?_)
  rw [← map_smul]
  refine congrArg P.glueF (Prod.ext ?_ ?_)
  · simp [withForms]
  · show (R (0, b)).1 = _
    rw [h1, map_smul]
    rfl

/-- **The sign of a glued operator** if the further unknown of the second operator is positive where
the further equation of the first operator is. -/
theorem Multiplies.eventually_withForms_eq {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂}
    (h : Multiplies l P 1 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hP : IsExhausting l P) (hσ : Orients 𝒟 σ)
    {L : E₁ →L[ℝ] F₁} {ℓ : E₁ →L[ℝ] Fin 1 → ℝ} (hL : L ∈ 𝒟₁) (hℓ : (withForms L ℓ).IsInvertible)
    {k : ℕ} {R : E₂ × (Fin 1 → ℝ) →L[ℝ] F₂ × (Fin k → ℝ)} (hR : corner R ∈ 𝒟₂)
    (hR' : R.IsInvertible) {T : ι → E →L[ℝ] F} (hT : ∀ i, T i ∈ 𝒟)
    (hs : IsSplitting l P T (L.prodMap (corner R)))
    (hpos : ∀ ε > 0, ∀ᶠ i in l, ∀ x, ∀ p ≤ (0 : ℝ),
      T i x + p • (P i).glueF (0, (R (0, 1)).1) = 0 → ℓ ((P i).cut x).1 0 ≤ ε * ‖x‖)
    {ℓ' : ι → E →L[ℝ] Fin k → ℝ}
    (hℓ' : ∀ i x, ℓ' i x = (R (((P i).cut x).2, 0)).2) :
    ∀ᶠ i in l, (withForms (T i) (ℓ' i)).IsInvertible ∧
      σ (withForms (T i) (ℓ' i)) = (-1) ^ k * (σ₁ (withForms L ℓ) * σ₂ R) := by
  have h0 := isInvertible_together hℓ hR'
  obtain ⟨ε₁, hε₁, h1⟩ := h (withForms L ℓ) R hL hR hℓ hR'
  obtain ⟨C, ε₂, hε₂, h2⟩ := hP.exists_isInvertibleBy_glued h0
  filter_upwards [h1, h2, hs _ (lt_min hε₁ hε₂), hpos (1 / (2 * |C| + 1)) (by positivity)] with i
    h1 h2 hs hpos
  have h3 := h1 (T i) (hT i) (hs.mono (min_le_left _ _))
  have h4 := h2 (T i) (by
    rw [corner_together]
    exact hs.mono (min_le_right _ _))
  have hn : 1 + k = k + 1 := add_comm 1 k
  obtain ⟨⟨x, p⟩, hz⟩ := h4.isInvertible.surjective (0, Pi.single (Fin.cast hn.symm 0) 1)
  obtain ⟨⟨a, b⟩, rfl⟩ := (append 0 1).surjective p
  have h5 := hz
  rw [glued_together_apply] at h5
  obtain ⟨h5, h6⟩ := Prod.mk.inj h5
  have h7 : ℓ ((P i).cut x).1 0 = 1 := by
    have h7 := congrFun h6 (Fin.castAdd k 0)
    rw [append_apply, Fin.append_left] at h7
    exact h7.trans (Pi.single_eq_same _ _)
  have h8 : 0 < b 0 := by
    by_contra! h8
    have h9 := hpos x (b 0) h8 h5
    have h10 : ‖x‖ ≤ |C| := by
      refine (norm_fst_le (x, append 0 1 (a, b))).trans ((h4.norm_le _).trans ?_)
      rw [hz, Prod.norm_mk, norm_zero, Pi.norm_single, norm_one, max_eq_right zero_le_one, mul_one]
      exact le_abs_self C
    rw [h7, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h9
    linarith [abs_nonneg C]
  have h9 : append 0 1 (a, b) (Fin.cast (zero_add 1).symm 0) = b 0 := Fin.append_right a b 0
  have h10 := hσ.withForms_eq (ℓ := ℓ' i) (zero_add 1) hn (by
    rw [Pieces.corner_glued]
    exact hT i) h4.isInvertible hz (h8.trans_eq h9.symm) fun x j => ?_
  · rw [Pieces.corner_glued, h3] at h10
    simpa using h10
  · have h11 := congrArg Prod.snd (glued_together_apply (P i) (T i) L ℓ R x 0 0)
    rw [show ((0 : Fin 0 → ℝ), (0 : Fin 1 → ℝ)) = 0 from rfl, map_zero] at h11
    rw [hℓ', show Fin.cast hn.symm j.succ = Fin.natAdd 1 j from Fin.ext (add_comm _ _)]
    exact (Fin.append_right _ _ j).symm.trans (congrFun h11 _).symm

end FurtherProofs.InstantonKnot
