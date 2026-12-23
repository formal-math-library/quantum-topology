/-
Coupled operators which agree with known ones on a part of the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerParts

/-!
# Coupled operators which agree on a part of the slice

Two copies of coupled static operators become complex linear beside each other, and all inverses are
bounded.  Other ones agree with them on the parts of the slices where the couplings are, up to small
errors, and elsewhere they have a large mass.  Then these become complex linear beside each other as
well.

## Main definition

* `FurtherProofs.InstantonKnot.CoupledEnd.AgreesOff`: coupled operators which agree on a part of
  the slice.

## Main result

* `FurtherProofs.InstantonKnot.AreBoundedEnds.arePartnerPaths`: **they become complex linear.**
-/

open AffineMap (lineMap_apply_module')
open ContinuousLinearMap (adjoint)
open MeasureTheory

open private norm_termSum_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners
open private norm_coupling_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
open private norm_sq_blockTerm from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerParts
open private greenOperator_const_apply from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Patches

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

section Near

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K δ : ℝ}

/-- Operators stay bounded below if their terms change little. -/
private theorem norm_le_two_mul {R : PathOperator E} {β γ : E →L[ℝ] E}
    (h : ∀ f, ‖R f‖ ≤ K * ‖greenOperator R (.const ℝ β) f‖) (hK : 0 ≤ K) (hβ : ‖β - γ‖ ≤ δ)
    (hδ : 2 * K * δ ≤ 1) (f : SquarePaths E) :
    ‖R f‖ ≤ 2 * K * ‖greenOperator R (.const ℝ γ) f‖ := by
  have h1 : greenOperator R (.const ℝ β) f =
      greenOperator R (.const ℝ γ) f + (β - γ).compLpL 2 volume (R f) := by
    rw [greenOperator_const_apply, greenOperator_const_apply, add_assoc, ← add_compLpL_apply,
      add_sub_cancel]
  have h2 : ‖(β - γ).compLpL 2 volume (R f)‖ ≤ δ * ‖R f‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.norm_compLpL_le _).trans hβ) _
  have h3 := (h f).trans (mul_le_mul_of_nonneg_left
    ((congrArg norm h1).trans_le ((norm_add_le _ _).trans (add_le_add_right h2 _))) hK)
  have h4 := mul_le_mul_of_nonneg_right hδ (norm_nonneg (R f))
  linarith

/-- The complex linear parts of near terms are near. -/
private theorem norm_linearTerm_sub_le {J C β γ : E →L[ℝ] E} (hJ : ‖J‖ ≤ 1) (z : unitInterval) :
    ‖linearTerm J C z β - linearTerm J C z γ‖ ≤ ‖β - γ‖ := by
  have h1 : linearTerm J C z β - linearTerm J C z γ =
      (1 - z / 2 : ℝ) • (β - γ) - (z / 2 : ℝ) • (J ∘L (β - γ) ∘L J) := by
    rw [linearTerm, linearTerm, lineMap_apply_module', lineMap_apply_module', conjugateTerm,
      conjugateTerm, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    module
  have h2 : ‖J ∘L (β - γ) ∘L J‖ ≤ ‖β - γ‖ := by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
    have h3 := mul_le_mul hJ (mul_le_mul_of_nonneg_left hJ (norm_nonneg (β - γ)))
      (by positivity) zero_le_one
    linarith
  have h3 : 0 ≤ (z / 2 : ℝ) := div_nonneg z.2.1 two_pos.le
  have h4 : 0 ≤ (1 - z / 2 : ℝ) := by linarith [z.2.2]
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h3, Real.norm_of_nonneg h4]
  linarith [mul_le_mul_of_nonneg_left h2 h3]

end Near

variable {H S S₀ H' S' S₀' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [CompleteSpace S₀] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] [NormedAddCommGroup S₀'] [InnerProductSpace ℝ S₀'] [CompleteSpace S₀']

/-- The coupled operators with the limits `s₀` and `s₀.changed Z γ` agree where `θ` is zero: there
the maps `X` and `Z` are inverse to each other.  The couplings are there, too, up to errors of the
size `ε`, and elsewhere the operator with the term `γ` has a large mass. -/
structure CoupledEnd.AgreesOff (G : PathOperator S) (G₀ : PathOperator S₀) (X : S →L[ℝ] S₀)
    (Z : S₀ →L[ℝ] S) (θ γ : S →L[ℝ] S) (s₀ : CoupledEnd H S₀) (c ε : ℝ) : Prop where
  agreeOff : AgreeOff G G₀ X θ (adjoint γ) (adjoint s₀.β₂) c ε
  exists_fst : ∃ n, X ∘L Z ∘L n = n ∧ θ ∘L Z ∘L n = 0 ∧ ‖s₀.n - n‖ ≤ ε
  exists_snd : ∃ n', adjoint n' ∘L X = adjoint (Z ∘L n') ∧ ‖s₀.n' - n'‖ ≤ ε
  norm_le_one : ‖θ‖ ≤ 1
  norm_le : ‖X‖ ≤ c ∧ ‖Z‖ ≤ c

variable {R : PathOperator H} {R' : PathOperator H'} {G : PathOperator S} {G₀ : PathOperator S₀}
  {G' : PathOperator S'} {G₀' : PathOperator S₀'} {X : S →L[ℝ] S₀} {X' : S' →L[ℝ] S₀'}
  {Z : S₀ →L[ℝ] S} {Z' : S₀' →L[ℝ] S'} {θ γ : S →L[ℝ] S} {θ' γ' : S' →L[ℝ] S'}
  {s₀ : CoupledEnd H S₀} {s₀' : CoupledEnd H' S₀'} {a b c ε e K κ : ℝ}
  {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'}
  {J₀ C₀ : Copies H S₀ H' S₀' →L[ℝ] Copies H S₀ H' S₀'}

private theorem norm_le_one_of_adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {J : E →L[ℝ] E} (h : J ∘L J = -.id ℝ E) (h' : adjoint J = -J) : ‖J‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h1 : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h2 : J (J x) = -x := DFunLike.congr_fun h x
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, h', neg_apply, h2,
      neg_neg, real_inner_self_eq_norm_sq]
  rw [one_mul, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1]

private theorem norm_blockTerm_le {E E' F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {A : E →L[ℝ] F} {A' : E' →L[ℝ] F'}
    (h : ‖A‖ ≤ c) (h' : ‖A'‖ ≤ c) : ‖blockTerm A 0 0 A'‖ ≤ c := by
  have hc := (norm_nonneg A).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_blockTerm, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add, ← mul_pow, ← mul_pow]
  gcongr
  exacts [A.le_of_opNorm_le h _, A'.le_of_opNorm_le h' _]

omit [CompleteSpace S₀] in
/-- Couplings are zero where `θ` is not zero. -/
private theorem comp_smul_coupling {n n' : H →L[ℝ] S₀} (h : θ ∘L Z ∘L n = 0) (κ : ℝ) :
    termSum 0 θ ∘L (κ • coupling (Z ∘L n) (Z ∘L n')) = 0 := by
  refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
  change θ (κ • (Z ∘L n) x.fst) = 0
  rw [map_smul, ← ContinuousLinearMap.comp_apply, h]
  exact smul_zero _

/-- Limits with near couplings are near. -/
private theorem norm_path_sub_le {s t : CoupledEnd H S} (h₁ : s.β₁ = t.β₁) (h₂ : s.β₂ = t.β₂)
    {δ : ℝ} (hκ : |κ| ≤ K) (hn : ‖s.n - t.n‖ ≤ δ) (hn' : ‖s.n' - t.n'‖ ≤ δ) (z : unitInterval) :
    ‖s.path κ z - t.path κ z‖ ≤ 2 * K * δ := by
  have h1 : s.path κ z - t.path κ z = (z * κ : ℝ) • coupling (s.n - t.n) (s.n' - t.n') := by
    refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change s.β₁ x.fst + (z * κ : ℝ) • -adjoint s.n' x.snd -
        (t.β₁ x.fst + (z * κ : ℝ) • -adjoint t.n' x.snd) =
          (z * κ : ℝ) • -adjoint (s.n' - t.n') x.snd
      rw [h₁, map_sub, sub_apply]
      module
    · change adjoint s.β₂ x.snd + (z * κ : ℝ) • s.n x.fst -
        (adjoint t.β₂ x.snd + (z * κ : ℝ) • t.n x.fst) = (z * κ : ℝ) • (s.n - t.n) x.fst
      rw [h₂, sub_apply]
      module
  have h2 : ‖(z * κ : ℝ)‖ ≤ K := by
    rw [norm_mul, Real.norm_of_nonneg z.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.2.2).trans hκ
  rw [h1, norm_smul]
  refine (mul_le_mul h2 ((norm_coupling_le _ _).trans (add_le_add hn hn')) (norm_nonneg _)
    ((norm_nonneg _).trans h2)).trans_eq (by ring)

/-- **Near couplings**: the inverses are still bounded. -/
private theorem AreBoundedEnds.of_norm_sub_le {L δ : ℝ} {s t : CoupledEnd H S}
    {s' t' : CoupledEnd H' S'} (h : AreBoundedEnds L R G R' G' J C κ s s') (h₁ : s.β₁ = t.β₁)
    (h₂ : s.β₂ = t.β₂) (h₁' : s'.β₁ = t'.β₁) (h₂' : s'.β₂ = t'.β₂) (hn : ‖s.n - t.n‖ ≤ δ)
    (hn' : ‖s.n' - t.n'‖ ≤ δ) (hm : ‖s'.n - t'.n‖ ≤ δ) (hm' : ‖s'.n' - t'.n'‖ ≤ δ) (hJ : ‖J‖ ≤ 1)
    (hκ : |κ| ≤ K) (hL : 0 ≤ L) (hδ : 4 * L * K * δ ≤ 1) :
    AreBoundedEnds (2 * L) R G R' G' J C κ t t' := by
  have h3 := norm_path_sub_le (κ := κ) h₁ h₂ hκ hn hn'
  have h4 := norm_path_sub_le (κ := κ) h₁' h₂' hκ hm hm'
  have h5 : 2 * L * (2 * K * δ) ≤ 1 := by linarith
  refine ⟨fun z => norm_le_two_mul (h.norm_le_fst z) hL (h3 z) h5,
    fun z => norm_le_two_mul (h.norm_le_snd z) hL (h4 z) h5, fun z =>
      norm_le_two_mul (h.norm_le_linearTerm z) hL ((norm_linearTerm_sub_le hJ z).trans ?_) h5⟩
  have h6 : termSum (s.path κ 1) (s'.path κ 1) - termSum (t.path κ 1) (t'.path κ 1) =
      termSum (s.path κ 1 - t.path κ 1) (s'.path κ 1 - t'.path κ 1) := rfl
  exact (congrArg norm h6).trans_le (norm_termSum_le (h3 1) (h4 1))

private theorem numbers (hc : 1 ≤ c) (hK : 0 ≤ K) (hε₀ : 0 ≤ ε)
    (hε : 16 * c ^ 3 * (K + 1) ^ 2 * ε ≤ 1) : 4 * K * K * ε ≤ 1 ∧
      4 * c * (c * (2 * K) + 1) * ε ≤ 1 ∧ 4 * (2 * c * (2 * K) * c + 1) * K * (c * ε) ≤ 1 := by
  have h1 : 1 ≤ c ^ 3 := one_le_pow₀ hc
  have h2 : c ≤ c ^ 3 := le_self_pow₀ hc (by norm_num)
  have h3 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)
  have h4 (x : ℝ) (hx : x ≤ 16 * c ^ 3 * (K + 1) ^ 2) : x * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hε₀).trans hε
  refine ⟨h4 _ ?_, h4 _ ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (K + 1))]
  · nlinarith [mul_le_mul_of_nonneg_right h3 hK, mul_nonneg (zero_le_one.trans h1) (sq_nonneg K),
      mul_nonneg (zero_le_one.trans h1) hK]
  · rw [← mul_assoc]
    refine h4 _ ?_
    nlinarith [mul_le_mul_of_nonneg_right h2 hK, mul_nonneg (zero_le_one.trans h1) (sq_nonneg K),
      mul_nonneg (zero_le_one.trans h1) hK]

/-- **Coupled operators which agree with known ones** where the couplings are become complex linear
beside each other. -/
theorem AreBoundedEnds.arePartnerPaths (hs : AreBoundedEnds K R G₀ R' G₀' J₀ C₀ κ s₀ s₀')
    (h : s₀.AgreesOff G G₀ X Z θ γ c ε) (h' : s₀'.AgreesOff G' G₀' X' Z' θ' γ' c ε) (ha : a ≠ 0)
    (hb : b ≠ 0) (hR : IsStatic a R) (hR' : IsStatic a R') (hG : IsStatic b G) (hG' : IsStatic b G')
    (hG₀ : IsStatic b G₀) (hG₀' : IsStatic b G₀') (hJ : IsCopiesStructure R G R' G' J C)
    (hJ₀ : IsCopiesStructure R G₀ R' G₀' J₀ C₀)
    (hi : (greenOperator R (.const ℝ s₀.β₁)).IsInvertible)
    (hi' : (greenOperator R' (.const ℝ s₀'.β₁)).IsInvertible)
    (hγ : (greenOperator G (.const ℝ (adjoint γ))).IsInvertible)
    (hγ' : (greenOperator G' (.const ℝ (adjoint γ'))).IsInvertible)
    (hXJ : J₀ ∘L blockTerm (blockTerm (.id ℝ H) 0 0 X) 0 0 (blockTerm (.id ℝ H') 0 0 X') =
      blockTerm (blockTerm (.id ℝ H) 0 0 X) 0 0 (blockTerm (.id ℝ H') 0 0 X') ∘L J)
    (hθJ : termSum (termSum 0 θ) (termSum 0 θ') ∘L J = J ∘L termSum (termSum 0 θ) (termSum 0 θ'))
    (he₀ : 0 ≤ e) (he : ∀ x, ‖termSum (termSum 0 θ) (termSum 0 θ')
      ((termSum (termSum s₀.β₁ (adjoint γ)) (termSum s₀'.β₁ (adjoint γ')) - conjugateTerm J C
        (termSum (termSum s₀.β₁ (adjoint γ)) (termSum s₀'.β₁ (adjoint γ')))) x)‖ ≤
          e * ‖termSum (termSum 0 θ) (termSum 0 θ') x‖)
    (hK : 0 ≤ K) (hκ : |κ| ≤ K) (hc : 1 ≤ c) (hε₀ : 0 ≤ ε) (hεe : ε * e ≤ 1)
    (hε : 16 * c ^ 3 * (K + 1) ^ 2 * ε ≤ 1) :
    ArePartnerPaths (greenSum R G) (greenSum R' G') J C ((s₀.changed Z γ).path κ)
      ((s₀'.changed Z' γ').path κ) := by
  have hc₀ := zero_le_one.trans hc
  obtain ⟨n, hn, hnθ, hnε⟩ := h.exists_fst
  obtain ⟨n', hn', hnε'⟩ := h.exists_snd
  obtain ⟨m, hm, hmθ, hmε⟩ := h'.exists_fst
  obtain ⟨m', hm', hmε'⟩ := h'.exists_snd
  let t : CoupledEnd H S₀ := { s₀ with n := n, n' := n' }
  let t' : CoupledEnd H' S₀' := { s₀' with n := m, n' := m' }
  -- the numbers
  obtain ⟨e1, e2, e3⟩ := numbers hc hK hε₀ hε
  have hJ1 := norm_le_one_of_adjoint_eq hJ.comp_self hJ.adjoint_eq
  have hJ₀1 := norm_le_one_of_adjoint_eq hJ₀.comp_self hJ₀.adjoint_eq
  have hMJ (x) : ‖termSum (termSum 0 θ) (termSum 0 θ') (J x)‖ ≤
      ‖termSum (termSum 0 θ) (termSum 0 θ') x‖ := by
    have h2 : termSum (termSum 0 θ) (termSum 0 θ') (J x) =
      J (termSum (termSum 0 θ) (termSum 0 θ') x) := DFunLike.congr_fun hθJ x
    rw [h2]
    exact (J.le_of_opNorm_le hJ1 _).trans_eq (one_mul _)
  -- couplings which agree
  have h1 : AreBoundedEnds (2 * K) R G₀ R' G₀' J₀ C₀ κ t t' :=
    hs.of_norm_sub_le rfl rfl rfl rfl hnε hnε' hmε hmε' hJ₀1 hκ hK e1
  have h2 (z) := h.agreeOff.coupled (s := t.changed Z γ) (s₀ := t) hc hε₀ R rfl hn hn' hnθ κ z
  have h3 (z) := h'.agreeOff.coupled (s := t'.changed Z' γ') (s₀ := t') hc hε₀ R' rfl hm hm' hmθ κ z
  have hX : ‖blockTerm (.id ℝ H) 0 0 X‖ ≤ c :=
    norm_blockTerm_le (ContinuousLinearMap.norm_id_le.trans hc) h.norm_le.1
  have hX' : ‖blockTerm (.id ℝ H') 0 0 X'‖ ≤ c :=
    norm_blockTerm_le (ContinuousLinearMap.norm_id_le.trans hc) h'.norm_le.1
  have hθ : ‖termSum (0 : H →L[ℝ] H) θ‖ ≤ 1 :=
    norm_termSum_le (norm_zero.trans_le zero_le_one) h.norm_le_one
  have hθ' : ‖termSum (0 : H' →L[ℝ] H') θ'‖ ≤ 1 :=
    norm_termSum_le (norm_zero.trans_le zero_le_one) h'.norm_le_one
  have h4 : AreBoundedEnds (2 * c * (2 * K) * c + 1) R G R' G' J C κ (t.changed Z γ)
      (t'.changed Z' γ') := by
    refine ⟨fun z f => ?_, fun z f => ?_, fun z f => ?_⟩
    · exact ((h2 z).norm_apply_le hc₀ (by positivity) hε₀ hθ (h1.norm_le_fst z) (by linarith)
        f).trans (by gcongr)
    · exact ((h3 z).norm_apply_le hc₀ (by positivity) hε₀ hθ' (h1.norm_le_snd z) (by linarith)
        f).trans (by gcongr)
    · refine (((h2 1).sum (h3 1) hc₀ hε₀).norm_apply_le_linearTerm
        (denseRange_greenSum (denseRange_greenSum (hR.denseRange ha) (hG.denseRange hb))
          (denseRange_greenSum (hR'.denseRange ha) (hG'.denseRange hb)))
        (injective_greenSum (injective_greenSum (hR.injective ha) (hG₀.injective hb))
          (injective_greenSum (hR'.injective ha) (hG₀'.injective hb)))
        (hJ.isComplexFor ha hb hR hG hR' hG') (hJ₀.isComplexFor ha hb hR hG₀ hR' hG₀') hXJ hc₀
        (by positivity) hε₀ (norm_termSum_le hθ hθ') hMJ hJ₀1 (fun x => ?_) he₀ hεe
        (h1.norm_le_linearTerm z) e2 f).trans ?_
      · have h5 : termSum ((t.changed Z γ).path κ 1) ((t'.changed Z' γ').path κ 1) =
            termSum (termSum s₀.β₁ (adjoint γ)) (termSum s₀'.β₁ (adjoint γ')) +
              termSum (κ • coupling (Z ∘L n) (Z ∘L n')) (κ • coupling (Z' ∘L m) (Z' ∘L m')) := by
          rw [CoupledEnd.path_one, CoupledEnd.path_one]
          rfl
        rw [h5, apply_sub_conjugateTerm_add hMJ]
        · exact he x
        · exact ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 <| Prod.ext
            (DFunLike.congr_fun (comp_smul_coupling hnθ κ) x.fst)
            (DFunLike.congr_fun (comp_smul_coupling hmθ κ) x.snd)
      · have h5 := norm_blockTerm_le hX hX'
        gcongr
  -- the given couplings
  have h5 {E F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {A : F →L[ℝ] F'}
      {k l : E →L[ℝ] F} (hA : ‖A‖ ≤ c) (h : ‖l - k‖ ≤ ε) : ‖A ∘L k - A ∘L l‖ ≤ c * ε := by
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA (norm_sub_rev l k ▸ h) (norm_nonneg _) hc₀)
  have h6 : AreBoundedEnds (2 * (2 * c * (2 * K) * c + 1)) R G R' G' J C κ (s₀.changed Z γ)
      (s₀'.changed Z' γ') :=
    h4.of_norm_sub_le rfl rfl rfl rfl (h5 h.norm_le.2 hnε) (h5 h.norm_le.2 hnε')
      (h5 h'.norm_le.2 hmε) (h5 h'.norm_le.2 hmε') hJ1 hκ (by positivity) e3
  have h7 {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {R : PathOperator E} {β : E →L[ℝ] E}
      (h : (greenOperator R (.const ℝ (adjoint β))).IsInvertible) :
      (greenOperator (adjoint R) (.const ℝ β)).IsInvertible := by
    have h8 := isInvertible_greenOperator_adjoint h
    rwa [adjointTerm_const, ContinuousLinearMap.adjoint_adjoint] at h8
  have h8 := AreBoundedEnds.arePartnerPaths_path (K := 2 * (2 * c * (2 * K) * c + 1)) (κ := κ)
    (R₁ := R) (R₁' := R') (R₂ := adjoint G) (R₂' := adjoint G') (J := J) (C := C)
    (s := s₀.changed Z γ) (s' := s₀'.changed Z' γ')
  simp only [ContinuousLinearMap.adjoint_adjoint] at h8
  exact h8 h6 (hJ.isComplexFor ha hb hR hG hR' hG') hi (h7 hγ) hi' (h7 hγ')

end FurtherProofs.InstantonKnot
