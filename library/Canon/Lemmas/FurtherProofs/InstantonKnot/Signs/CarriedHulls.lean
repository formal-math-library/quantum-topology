/-
Comparable and glued operators are carried along isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Isomorphisms and classes of operators

Isomorphisms of the unknowns and of the values carry the operators which are comparable to those of
a class to such operators.  If they respect the places of the cuts up to errors which tend to zero,
they also carry glued operators to glued operators.

## Main results

* `FurtherProofs.InstantonKnot.hull_carriedClass`: comparable operators.
* `FurtherProofs.InstantonKnot.IsGlueing.nearlyCarried`: **glued operators.**
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' G H G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup H'] [NormedSpace ℝ H']

section Classes

variable (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (𝒟 : Set (E →L[ℝ] F))

/-- All operators which are comparable are carried along. -/
theorem hull_carriedClass : hull (carriedClass a b 𝒟) = carriedClass a b (hull 𝒟) := by
  refine Set.ext fun T => ⟨?_, ?_⟩
  · rintro ⟨T₀, h₀, h⟩
    refine ⟨_, h₀, ?_⟩
    convert comp_mem_approximable b.symm.toContinuousLinearMap
      (mem_approximable_comp h a.toContinuousLinearMap) using 1
    ext x
    simp
  · rintro ⟨T₀, h₀, h⟩
    refine ⟨_, comp_comp_mem_carriedClass h₀, ?_⟩
    convert comp_mem_approximable b.toContinuousLinearMap
      (mem_approximable_comp h a.symm.toContinuousLinearMap) using 1
    ext x
    simp

/-- Classes which are carried forth and back. -/
theorem carriedClass_symm_carriedClass :
    carriedClass a.symm b.symm (carriedClass a b 𝒟) = 𝒟 := by
  refine Set.ext fun T => iff_of_eq (congrArg (· ∈ 𝒟) ?_)
  ext x
  simp

/-- Signs which are carried back and forth. -/
theorem BorderFunction.carried_symm_carried (σ : BorderFunction G H) :
    (σ.carried a.symm b.symm).carried a b = σ :=
  congrArg BorderFunction.mk (funext fun _ => funext fun _ => funext fun S =>
    congrArg σ.toFun (InstantonKnot.carried_symm_carried (a := a.symm) (b := b.symm) S))

end Classes

section Glueing

variable {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H}

/-- Operators which split do so after isomorphisms which nearly respect the cuts. -/
private theorem Pieces.IsSplit.nearlyCarried {a' : E' ≃L[ℝ] G'} {b' : F' ≃L[ℝ] H'}
    {P : Pieces E F E' F'} {Q : Pieces G H G' H'} {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} {c ε : ℝ}
    (h : P.IsSplit T S ε) (hQ : P.IsNearlyCarried Q a b a' b' ε) (hP : P.IsBoundedBy c) (hc : 1 ≤ c)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hS : ‖S‖ ≤ c)
    (hS' : ‖b'.toContinuousLinearMap ∘L S ∘L a'.symm.toContinuousLinearMap‖ ≤ c)
    (ha : ‖a.symm.toContinuousLinearMap‖ ≤ c) (hb : ‖b.toContinuousLinearMap‖ ≤ c)
    (ha' : ‖a'.symm.toContinuousLinearMap‖ ≤ c) (hb' : ‖b'.toContinuousLinearMap‖ ≤ c) :
    Q.IsSplit (b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap)
      (b'.toContinuousLinearMap ∘L S ∘L a'.symm.toContinuousLinearMap) (4 * c ^ 6 * ε) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hpow (m n : ℕ) (hm : m ≤ n) (r : ℝ) (hr : 0 ≤ r) : c ^ m * r ≤ c ^ n * r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hm) hr
  have hT (x) : ‖T x‖ ≤ 2 * c ^ 3 * ‖x‖ := by
    have h1 := h.comm_glue (P.cut x)
    rw [P.glue_cut] at h1
    have h2 := hP.norm_cut x
    have h3 := (hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left
      ((S.le_of_opNorm_le hS (P.cut x)).trans (mul_le_mul_of_nonneg_left h2 hc0)) hc0)
    have h4 := mul_le_mul hε h2 (norm_nonneg _) zero_le_one
    linarith [norm_le_norm_sub_add (T x) (P.glueF (S (P.cut x))),
      hpow 1 3 (by simp) _ (norm_nonneg x)]
  refine ⟨fun u => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := a.surjective u
    have h1 := ContinuousLinearMap.le_of_opNorm_le_of_le _ hS' (hQ.norm_cut_sub_le x)
    have h2 := b'.toContinuousLinearMap.le_of_opNorm_le_of_le hb' (h.comm_cut x)
    have h3 := (hQ.norm_cutF_sub_le (T x)).trans (mul_le_mul_of_nonneg_left (hT x) hε0)
    have h4 := a.symm.toContinuousLinearMap.le_of_opNorm_le ha (a x)
    have h5 : b' (S (a'.symm (Q.cut (a x)))) - Q.cutF (b (T (a.symm (a x)))) =
        b' (S (a'.symm (Q.cut (a x) - a' (P.cut x)))) + b' (S (P.cut x) - P.cutF (T x)) -
          (Q.cutF (b (T x)) - b' (P.cutF (T x))) := by
      simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
      abel
    refine (congrArg norm h5).trans_le ((norm_sub_le_of_le (norm_add_le_of_le h1 h2) h3).trans ?_)
    rw [ContinuousLinearEquiv.coe_coe, a.symm_apply_apply] at h4
    linarith [hpow 1 3 (by simp) _ (mul_nonneg hε0 (norm_nonneg x)),
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hε0 (by positivity : 0 ≤ 4 * c ^ 3)),
      hpow 4 6 (by simp) _ (mul_nonneg hε0 (norm_nonneg (a x)))]
  · obtain ⟨y, rfl⟩ := a'.surjective v
    have h1 := a.symm.toContinuousLinearMap.le_of_opNorm_le_of_le ha (hQ.norm_glue_sub_le y)
    have h2 := b.toContinuousLinearMap.le_of_opNorm_le_of_le hb ((hT _).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity)))
    have h3 := b.toContinuousLinearMap.le_of_opNorm_le_of_le hb (h.comm_glue y)
    have h4 := (hQ.norm_glueF_sub_le (S y)).trans (mul_le_mul_of_nonneg_left
      (S.le_of_opNorm_le hS y) hε0)
    have h5 := a'.symm.toContinuousLinearMap.le_of_opNorm_le ha' (a' y)
    have h6 : b (T (a.symm (Q.glue (a' y)))) - Q.glueF (b' (S (a'.symm (a' y)))) =
        b (T (a.symm (Q.glue (a' y) - a (P.glue y)))) + b (T (P.glue y) - P.glueF (S y)) -
          (Q.glueF (b' (S y)) - b (P.glueF (S y))) := by
      simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
      abel
    refine (congrArg norm h6).trans_le ((norm_sub_le_of_le (norm_add_le_of_le h2 h3) h4).trans ?_)
    rw [ContinuousLinearEquiv.coe_coe, a'.symm_apply_apply] at h5
    linarith [hpow 1 5 (by simp) _ (mul_nonneg hε0 (norm_nonneg y)),
      mul_le_mul_of_nonneg_left h5 (mul_nonneg hε0 (by positivity : 0 ≤ 4 * c ^ 5))]

/-- **Glued operators** are carried to glued operators. -/
theorem IsGlueing.nearlyCarried {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ ι : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] {a₁ : E₁ ≃L[ℝ] G₁}
    {b₁ : F₁ ≃L[ℝ] H₁} {a₂ : E₂ ≃L[ℝ] G₂} {b₂ : F₂ ≃L[ℝ] H₂} {l : Filter ι}
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {Q : ι → Pieces G H (G₁ × G₂) (H₁ × H₂)}
    {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
    (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hQ : IsExhausting l Q)
    (hPQ : ∀ η > 0, ∀ᶠ i in l,
      (P i).IsNearlyCarried (Q i) a b (a₁.prodCongr a₂) (b₁.prodCongr b₂) η) :
    IsGlueing l Q (carriedClass a b 𝒟) (carriedClass a₁ b₁ 𝒟₁) (carriedClass a₂ b₂ 𝒟₂) where
  isExhausting := hQ
  whole := h.whole.carried
  first := h.first.carried
  second := h.second.carried
  exists_isSplit {T₁ T₂ ε} hT₁ hT₂ hε := by
    have h1 : (b₁.prodCongr b₂).toContinuousLinearMap ∘L
        (b₁.symm.toContinuousLinearMap ∘L T₁ ∘L a₁.toContinuousLinearMap).prodMap
          (b₂.symm.toContinuousLinearMap ∘L T₂ ∘L a₂.toContinuousLinearMap) ∘L
            (a₁.prodCongr a₂).symm.toContinuousLinearMap = T₁.prodMap T₂ := by
      ext x <;> simp
    obtain ⟨S, h0⟩ : ∃ S, (b₁.symm.toContinuousLinearMap ∘L T₁ ∘L a₁.toContinuousLinearMap).prodMap
      (b₂.symm.toContinuousLinearMap ∘L T₂ ∘L a₂.toContinuousLinearMap) = S := ⟨_, rfl⟩
    obtain ⟨c, hc, hm, hP⟩ := h.isExhausting.exists_one_le (max (max ‖S‖ ‖T₁.prodMap T₂‖)
      (max (max ‖a.symm.toContinuousLinearMap‖ ‖b.toContinuousLinearMap‖)
        (max ‖(a₁.prodCongr a₂).symm.toContinuousLinearMap‖
          ‖(b₁.prodCongr b₂).toContinuousLinearMap‖)))
    simp only [max_le_iff] at hm
    obtain ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩, m₅, m₆⟩ := hm
    have hδ : 0 < min 1 (ε / (4 * c ^ 6)) := lt_min one_pos (by positivity)
    filter_upwards [h.exists_isSplit hT₁ hT₂ hδ, hPQ _ hδ, hP] with i ⟨T, hT, hs⟩ hi hb
    refine ⟨_, comp_comp_mem_carriedClass hT, ?_⟩
    rw [← h1, h0] at m₂ ⊢
    rw [h0] at hs
    refine (hs.nearlyCarried hi hb hc hδ.le (min_le_left _ _) m₁ m₂ m₃ m₄ m₅ m₆).mono ?_
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _

end Glueing

end FurtherProofs.InstantonKnot
