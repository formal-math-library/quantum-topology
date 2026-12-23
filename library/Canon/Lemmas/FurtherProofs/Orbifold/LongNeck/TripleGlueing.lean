/-
Operators which are glued in one long neck after the other over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitOperator
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ThreePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CompactBorders

/-!
# Operators which are glued several times over orbifolds

Two pieces are joined in a long neck.  Invertible operators over the pieces are glued to an
invertible one.  Its bounds do not depend on the length of the neck, and it is known where its
further unknowns and equations live, so it can be glued again in another neck.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isFar_together`: further unknowns and equations before the
  neck.
* `FurtherProofs.Orbifold.LongNeck.livesIn_glued`: where those of a glued operator live.
* `FurtherProofs.Orbifold.LongNeck.isInvertibleBy_glued`: **glued operators are invertible**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsInvertibleBy Pieces append corner glued_zero_fst glued_zero_snd
  neckSlope neckSlope_nonneg together together_apply together_zero_snd)

section OneNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  [I.Boundaryless] [T2Space X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L]
  [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless] [T2Space L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [MeasurableSpace E'']
  [BorelSpace E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] [MeasurableSpace R] [BorelSpace R]
  [I''.Boundaryless] [T2Space R] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {F'' : MetricBundle T'' V} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p q p' q' : ℕ}
  {S' : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.jets × (Fin p' → ℝ) →L[ℝ] Lp W 2 T''.volume × (Fin q' → ℝ)} {K : Set L} {K' : Set R}

omit [I'.Boundaryless] [T2Space L] in
/-- The equations do not see what happens elsewhere. -/
private theorem LivesIn.snd_eq (h : LivesIn K S') {U : Set L}
    (hK : ∀ x ∈ K, x ∈ U) {J J' : F'.jets} (hJ : J - J' ∈ F'.supportedJets Uᶜ) :
    (S' (J, 0)).2 = (S' (J', 0)).2 := by
  have h1 := (h.mono hK).apply_eq_zero _ hJ
  rw [← sub_zero (0 : Fin p → ℝ), ← Prod.mk_sub_mk, map_sub, Prod.snd_sub] at h1
  exact sub_eq_zero.1 h1

section

variable {j : OpenPartialHomeomorph L X} {δ : ℝ} {χ : L → ℝ} {χ' : X → ℝ}
  (h : T'.IsSharedCutoff T j δ χ χ')

omit [T2Space X] [T2Space L] in
/-- Functions live where they do if they are cut off and carried to the other orbifold. -/
private theorem MetricFrame.IsSharedCutoff.cutLp_symm_eq_zero
    {f : Lp W 2 T'.volume} (hf : ∀ᵐ x ∂T'.volume, x ∉ K → f x = 0) :
    ∀ᵐ y ∂T.volume, y ∉ j '' K → h.symm.cutLp W f y = 0 := by
  filter_upwards [h.symm.coeFn_cutLp f, h.symm.toIsIdentification.ae_comp hf] with y h1 h2 hy
  rw [h1]
  by_cases hyj : y ∈ j.target
  · rw [h2 hyj fun hK => hy ⟨_, hK, j.right_inv hyj⟩, smul_zero]
  · rw [h.symm.eq_zero hyj, zero_smul]

omit [T2Space X] in
/-- The same for sections which vanish on a set. -/
private theorem MetricFrame.IsSharedCutoff.cutJets_mem
    (hF : F'.IsIdentification F j) {J : F.jets} (hJ : J ∈ F.supportedJets (j '' K)ᶜ) :
    h.cutJets hF J ∈ F'.supportedJets Kᶜ := by
  rw [MetricBundle.mem_supportedJets, h.jetValue_cutJets]
  filter_upwards [h.coeFn_cutLp (F.jetValue J), h.coeFn_jetGradient_cutJets hF J,
    h.toIsIdentification.ae_comp hJ] with x h1 h2 h3 hx
  rw [h1, h2]
  by_cases hxj : x ∈ j.source
  · obtain ⟨h4, h5⟩ := h3 hxj (not_not.2 ⟨x, not_not.1 hx, rfl⟩)
    rw [h4, h5, smul_zero, smul_zero, map_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · rw [h.eq_zero hxj, h.tensorDeriv_eq_zero hxj, zero_smul, zero_smul]
    exact ⟨rfl, by simp⟩

end

namespace LongNeck

variable (Z : LongNeck T' s T'' s' T r) (hL : F'.IsIdentification F Z.left)
  (hR : F''.IsIdentification F Z.right)

/-- Functions which live before the neck do not change when they are glued and cut off. -/
private theorem cutF_glueF_eq {w : Lp W 2 T'.volume × Lp W 2 T''.volume}
    (hw : ∀ᵐ x ∂T'.volume, x ∉ {x | s x < r / 2} → w.1 x = 0)
    (hw' : ∀ᵐ x ∂T''.volume, x ∉ {x | s' x < r / 2} → w.2 x = 0) :
    (Z.pieces W hL hR).cutF ((Z.pieces W hL hR).glueF w) = w := by
  have h1 (x) (hx : s x < r / 2) := (Z.eventuallyEq_one hx).self_of_nhds
  have h1' (x) (hx : s' x < r / 2) := (Z.swap.eventuallyEq_one hx).self_of_nhds
  refine Prod.ext ?_ ?_
  · refine (map_add (Z.isSharedCutoff.cutLp W) _ _).trans (Eq.trans (congrArg₂ (· + ·)
      (Z.isSharedCutoff.cutLp_cutLp_symm h1 hw) (Z.swap.isSharedCutoff.cutLp_cutLp_symm_eq_zero
        Z.isSharedCutoff (fun y => (add_comm _ _).trans (Z.neckLeft_sq_add y)) h1' hw')) ?_)
    exact add_zero _
  · refine (map_add (Z.swap.isSharedCutoff.cutLp W) _ _).trans (Eq.trans (congrArg₂ (· + ·)
      (Z.isSharedCutoff.cutLp_cutLp_symm_eq_zero Z.swap.isSharedCutoff Z.neckLeft_sq_add h1 hw)
        (Z.swap.isSharedCutoff.cutLp_cutLp_symm h1' hw')) ?_)
    exact zero_add _

/-- Glueing and cutting does not change sections before the neck. -/
private theorem cut_glue_fst_sub_mem (v : F'.jets × F''.jets) :
    ((Z.pieces W hL hR).cut ((Z.pieces W hL hR).glue v)).1 - v.1 ∈
      F'.supportedJets {x | s x < r / 2}ᶜ := by
  have h := Z.swap.cut_glue_sub_mem' (W := W) hR hL v.swap
  rwa [Z.pieces_swap W] at h

variable (hS' : LivesIn K S') (hS'' : LivesIn K' S'') (hK : ∀ x ∈ K, s x < r / 2)
  (hK' : ∀ x ∈ K', s' x < r / 2)
include hS' hS'' hK hK'

/-- Further unknowns which live before the neck do not see the place of the cut. -/
private theorem cutF_glueF_together (u : Fin (p + p') → ℝ) :
    (Z.pieces W hL hR).cutF ((Z.pieces W hL hR).glueF (together S' S'' (0, u)).1) =
      (together S' S'' (0, u)).1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p p').surjective u
  rw [together_apply]
  exact Z.cutF_glueF_eq hL hR ((hS'.ae_eq_zero a).mono fun x h hx => h fun hxK => hx (hK x hxK))
    ((hS''.ae_eq_zero b).mono fun x h hx => h fun hxK => hx (hK' x hxK))

/-- Further equations which live before the neck do not see the place of the cut. -/
private theorem together_cut_glue (v : F'.jets × F''.jets) :
    (together S' S'' ((Z.pieces W hL hR).cut ((Z.pieces W hL hR).glue v), 0)).2 =
      (together S' S'' (v, 0)).2 := by
  rw [together_zero_snd, together_zero_snd]
  exact congrArg (append q q') (Prod.ext (hS'.snd_eq hK (Z.cut_glue_fst_sub_mem hL hR v))
    (hS''.snd_eq hK' (Z.cut_glue_sub_mem' hL hR v)))

/-- Further unknowns and equations which live before the neck do not see the place of the cut. -/
theorem isFar_together : (Z.pieces W hL hR).IsFar (together S' S'') 0 where
  norm_cutF_le u := by
    rw [Z.cutF_glueF_together hL hR hS' hS'' hK hK', sub_self, norm_zero, zero_mul]
  norm_cut_le v := by
    rw [Z.together_cut_glue hL hR hS' hS'' hK hK', sub_self, norm_zero, zero_mul]

omit hK hK'

/-- The further unknowns of a glued operator live where they do on the halves. -/
private theorem glued_ae_eq_zero (D : F.jets →L[ℝ] Lp W 2 T.volume) (u : Fin (p + p') → ℝ) :
    ∀ᵐ y ∂T.volume, y ∉ Z.left '' K ∪ Z.right '' K' →
      ((Z.pieces W hL hR).glued D (together S' S'') (0, u)).1 y = 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p p').surjective u
  rw [glued_zero_fst]
  filter_upwards [Lp.coeFn_add (Z.isSharedCutoff.symm.cutLp W (S' (0, a)).1)
    (Z.swap.isSharedCutoff.symm.cutLp W (S'' (0, b)).1),
    Z.isSharedCutoff.cutLp_symm_eq_zero (hS'.ae_eq_zero a),
    Z.swap.isSharedCutoff.cutLp_symm_eq_zero (hS''.ae_eq_zero b)] with y h2 h3 h4 hy
  exact h2.trans (by rw [Pi.add_apply, h3 fun h => hy (.inl h), h4 fun h => hy (.inr h), add_zero])

/-- The further unknowns and equations of a glued operator live where they do on the halves. -/
theorem livesIn_glued (D : F.jets →L[ℝ] Lp W 2 T.volume) :
    LivesIn (Z.left '' K ∪ Z.right '' K') ((Z.pieces W hL hR).glued D (together S' S'')) where
  ae_eq_zero := Z.glued_ae_eq_zero hL hR hS' hS'' D
  apply_eq_zero J hJ := by
    have h1 := Z.isSharedCutoff.cutJets_mem hL
      (MetricBundle.supportedJets_mono (compl_subset_compl.2 subset_union_left) hJ)
    have h2 := Z.swap.isSharedCutoff.cutJets_mem hR
      (MetricBundle.supportedJets_mono (compl_subset_compl.2 subset_union_right) hJ)
    rw [glued_zero_snd]
    exact (congrArg (append q q') (Prod.ext (hS'.apply_eq_zero _ h1)
      (hS''.apply_eq_zero _ h2))).trans (map_zero _)

end LongNeck

end OneNeck

namespace LongNeck

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  [I.Boundaryless] [T2Space X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L]
  [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless] [T2Space L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [MeasurableSpace E'']
  [BorelSpace E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] [MeasurableSpace R] [BorelSpace R]
  [I''.Boundaryless] [T2Space R] {T : MetricFrame I X 4} {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r c : ℝ} {Z : LongNeck T' s T'' s' T r}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {P : Family F Λ} {P' : Family F' Λ'} {P'' : Family F'' Λ''} {π : Λ →L[ℝ] Λ'} {π' : Λ →L[ℝ] Λ''}
  {ϖ : Φ →L[ℝ] Φ'} {ϖ' : Φ →L[ℝ] Φ''} {d : Λ → (X → FormSpace) → Φ} {d' : Λ' → (L → FormSpace) → Φ'}
  {d'' : Λ'' → (R → FormSpace) → Φ''} {p q p' q' : ℕ}
  {S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume ×
    (Fin q' → ℝ)} {K : Set L} {K' : Set R}

/-- **Operators which are glued in a long neck are invertible.**  The length only depends on the
bounds of the operators on the halves. -/
theorem isInvertibleBy_glued (h' : Z.IsHalfProblem (P.problem d) (P'.problem d') π ϖ)
    (h'' : Z.swap.IsHalfProblem (P.problem d) (P''.problem d'') π' ϖ')
    (hP' : (P'.problem d').IsSlicewise s) (hP'' : (P''.problem d'').IsSlicewise s')
    (hC : ∃ C, F.imaginaryForms.IsEmbedded C) (hC' : ∃ C, F'.imaginaryForms.IsEmbedded C)
    (hC'' : ∃ C, F''.imaginaryForms.IsEmbedded C) {A : X → FormSpace} {A' : L → FormSpace}
    {A'' : R → FormSpace} (hA : F.theory.IsField A) (hA' : F'.theory.IsField A')
    (hA'' : F''.theory.IsField A'') (hAA' : ∀ x, s x < 7 / 4 * r → A (Z.left x) = A' x)
    (hAA'' : ∀ x, s' x < 7 / 4 * r → A (Z.right x) = A'' x) {m : Λ}
    (hS' : corner S' = P'.operator (π m) A') (hS'' : corner S'' = P''.operator (π' m) A'')
    (hi' : IsInvertibleBy S' c) (hi'' : IsInvertibleBy S'' c) (hl' : LivesIn K S')
    (hl'' : LivesIn K' S'') (hK : ∀ x ∈ K, s x < r / 2) (hK' : ∀ x ∈ K', s' x < r / 2)
    (hc : 4 ≤ c) (hr : 8 * neckSlope ≤ r) (hcr : 640 * c ^ 2 * neckSlope * symbolBound ≤ r) :
    IsInvertibleBy ((Z.pieces (ImaginaryForm 4) h'.isIdentification_imaginaryForms
      h''.isIdentification_imaginaryForms).glued (P.operator m A) (together S' S''))
        (2 * c ^ 3) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I' L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I'' R
  have hr0 := Z.pos
  have h0 := mul_nonneg neckSlope_nonneg symbolBound_nonneg
  have hε : 0 ≤ 160 * neckSlope * symbolBound / r := div_nonneg (by linarith) hr0.le
  have h1 := isSplit_operator (ε := 160 * neckSlope * symbolBound / r) h' h'' hP' hP'' hC hC' hC''
    hA hA' hA'' hAA' hAA'' m hr (div_mul_cancel₀ _ hr0.ne').ge
  rw [← hS', ← hS''] at h1
  have h2 := Z.isFar_together (W := ImaginaryForm 4) h'.isIdentification_imaginaryForms
    h''.isIdentification_imaginaryForms hl' hl'' hK hK'
  refine h1.isInvertibleBy_together ⟨fun u => (h2.norm_cutF_le u).trans ?_,
    fun v => (h2.norm_cut_le v).trans ?_⟩ ((Z.isBoundedBy_pieces
      (by linarith [neckSlope_nonneg])).mono hc) hi' hi'' (by linarith) hε ?_
  · exact mul_le_mul_of_nonneg_right hε (norm_nonneg u)
  · exact mul_le_mul_of_nonneg_right hε (norm_nonneg v)
  · rw [mul_div_assoc', div_le_one hr0]
    linarith

end Family

end LongNeck

end FurtherProofs.Orbifold
