/-
The added unknowns and equations of an operator on a marked half plane as linear maps.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# Borders as linear maps

The added right-hand sides of an operator on a marked half plane are elements of `L⁴`, and the
added equations are continuous linear functions of the sections.  So the operator is invertible if
and only if a matrix of continuous linear maps is.

## Main definitions

* `ScaledHalfPlane.BorderedOperator.IsBorder P s l`: the elements `s` and the linear functions `l`.
* `ScaledHalfPlane.BorderedOperator.reindex P u q`: other indices of the border.

## Main results

* `ScaledHalfPlane.forall_sections`: closed conditions on sections.
* `ScaledHalfPlane.BorderedOperator.IsAdmissible.exists_isBorder`,
  `ScaledHalfPlane.BorderedOperator.IsBorder.isInvertible_iff`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- A closed condition on sections that holds for the jets of test maps holds for all sections. -/
theorem forall_sections {p : sections X w F → Prop} (hp : IsClosed {ξ | p ξ})
    (h : ∀ (ξ : sections X w F) v, IsTest X F v → ξ =ᵐ[area X w] jet X v → p ξ)
    (ξ : sections X w F) : p ξ := by
  have hc : IsClosed {ξ | ξ ∈ sections X w F} := Submodule.isClosed_topologicalClosure _
  have hi : {ξ | ∃ h : ξ ∈ sections X w F, p ⟨ξ, h⟩} = Subtype.val '' {ξ | p ξ} := by
    ext ξ
    simp
  obtain ⟨_, h'⟩ := forall_mem_sections (F := F) (p := fun ξ => ∃ h : ξ ∈ sections X w F, p ⟨ξ, h⟩)
    (hi ▸ hc.isClosedEmbedding_subtypeVal.isClosedMap _ hp) (fun ξ v hv hξ =>
      have hm : ξ ∈ sections X w F :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, hξ⟩)
      ⟨hm, h ⟨ξ, hm⟩ v hv hξ⟩) ξ ξ.2
  exact h'

/-- The values of a test map are bounded by its norm as a section. -/
theorem exists_norm_test_le (d N : ℕ) (C : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : Finset ℂ) (w : ℂ → ℝ),
    IsMarking X → X.card ≤ N → IsWeight X C w → ∀ (F : ℝ → Submodule ℝ (Fin d → ℂ)) v,
      IsTest X F v → ∀ ξ : sections X w F, ξ =ᵐ[area X w] jet X v → ∀ z ∈ upperHalf \ X,
        w z * ‖v z‖ ≤ c * ‖ξ‖ := by
  obtain ⟨c, hc, h⟩ := exists_evaluation d N C
  refine ⟨c, hc, fun X w hX hN hw F v hv ξ hξ z hz => ?_⟩
  obtain ⟨E, hE, h'⟩ := h X w hX hN hw F z hz
  rw [← h' ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset)
    (hξ.mono fun z hz => congrArg Prod.fst hz)]
  calc w z * ‖E ξ‖ ≤ w z * (‖E‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (E.le_opNorm ξ) (hw.pos z hz).le
    _ = w z * ‖E‖ * ‖ξ‖ := by ring
    _ ≤ c * ‖ξ‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)

namespace BorderedOperator

variable {U Q U' Q' : Type*} {N : ℕ} {C M : ℝ} {P : BorderedOperator d U Q}

/-- The added right-hand sides as elements of `L⁴` and the added equations as linear functions. -/
structure IsBorder (P : BorderedOperator d U Q) (s : U → Lp (Fin d → ℂ) 4 (area P.marks P.weight))
    (l : Q → sections P.marks P.weight P.boundary →L[ℝ] ℝ) : Prop where
  coeFn : ∀ j, s j =ᵐ[area P.marks P.weight] fun z => scale P.marks z • P.vector j z
  apply : ∀ v, IsTest P.marks P.boundary v → ∀ ξ : sections P.marks P.weight P.boundary,
    ξ =ᵐ[area P.marks P.weight] jet P.marks v → ∀ i, l i ξ = (P.form i).sum fun z ℓ => ℓ (v z)

theorem IsAdmissible.nonneg (hP : P.IsAdmissible N C) : 0 ≤ C := by
  have hI : Complex.I ∈ upperHalf \ P.marks :=
    ⟨by simp [upperHalf], fun h => by simpa using! (hP.isMarking.2 _ h).trans_lt one_pos⟩
  exact (mul_nonneg (scale_pos hP.isMarking.1 hI.2).le (norm_nonneg _)).trans
    (hP.norm_term_le _ hI)

/-- Admissible operators have a border. -/
theorem IsAdmissible.exists_isBorder (hP : P.IsAdmissible N C) : ∃ s l, P.IsBorder s l := by
  have hs (j) : MemLp (fun z => scale P.marks z • P.vector j z) 4 (area P.marks P.weight) :=
    ⟨(aestronglyMeasurable_of_continuousOn (X := P.marks) ((continuousOn_scale hP.isMarking).smul
      (hP.continuousOn_vector j))).mono_ac (area_absolutelyContinuous _ _),
      (hP.eLpNorm_vector_le j).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨c, -, hc⟩ := exists_evaluation d N C
  have hE (z : ℂ) : ∃ E : sections P.marks P.weight P.boundary →L[ℝ] Fin d → ℂ,
      z ∈ upperHalf \ P.marks → ∀ v, IsTest P.marks P.boundary v →
        ∀ ξ : sections P.marks P.weight P.boundary,
          ξ =ᵐ[area P.marks P.weight] jet P.marks v → E ξ = v z := by
    by_cases hz : z ∈ upperHalf \ P.marks
    · obtain ⟨E, -, hE⟩ := hc _ _ hP.isMarking hP.card_le hP.isWeight P.boundary z hz
      exact ⟨E, fun _ v hv ξ hξ => hE ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset)
        (hξ.mono fun z hz => congrArg Prod.fst hz)⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose E hE using hE
  refine ⟨fun j => (hs j).toLp, fun i => (P.form i).sum fun z ℓ => ℓ.comp (E z),
    fun j => (hs j).coeFn_toLp, fun v hv ξ hξ i => ?_⟩
  rw [Finsupp.sum, sum_apply]
  exact Finset.sum_congr rfl fun z hz => congrArg _ (hE z (hP.form_mem i z hz) v hv ξ hξ)

variable {s : U → Lp (Fin d → ℂ) 4 (area P.marks P.weight)}
  {l : Q → sections P.marks P.weight P.boundary →L[ℝ] ℝ}

theorem IsBorder.norm_le (h : P.IsBorder s l) (hP : P.IsAdmissible N C) (j : U) : ‖s j‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_congr_ae (h.coeFn j)]
  exact ENNReal.toReal_le_of_le_ofReal hP.nonneg (hP.eLpNorm_vector_le j)

variable [Fintype U] [Fintype Q]

/-- **Invertible operators** as matrices of linear maps. -/
theorem IsBorder.isInvertible_iff (h : P.IsBorder s l) :
    P.IsInvertible M ↔ ∃ e : (sections P.marks P.weight P.boundary × (U → ℝ)) ≃L[ℝ]
        Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ),
      ‖(e.symm : Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) →L[ℝ]
        sections P.marks P.weight P.boundary × (U → ℝ))‖ ≤ M ∧
      ∀ x, e x = (operator P.marks P.weight P.boundary P.term x.1 + ∑ j, x.2 j • s j,
        fun i => l i x.1) := by
  have hs (x : sections P.marks P.weight P.boundary × (U → ℝ)) :
      operator P.marks P.weight P.boundary P.term x.1 + ∑ j, x.2 j • s j
        =ᵐ[area P.marks P.weight] fun z =>
          operator P.marks P.weight P.boundary P.term x.1 z +
            scale P.marks z • ∑ j, x.2 j • P.vector j z := by
    filter_upwards [Lp.coeFn_add (operator P.marks P.weight P.boundary P.term x.1)
      (∑ j, x.2 j • s j), Lp.coeFn_finsetSum Finset.univ fun j => x.2 j • s j,
      eventually_all.2 fun j => Lp.coeFn_smul (x.2 j) (s j), eventually_all.2 h.coeFn]
      with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, Finset.smul_sum]
    simp only [h₃, h₄, Pi.smul_apply, smul_comm (x.2 _) (scale P.marks z)]
  constructor
  · rintro ⟨e, he, h₁, h₂⟩
    refine ⟨e, he, fun x => Prod.ext (Lp.ext ((h₁ x).trans (hs x).symm)) (funext fun i => ?_)⟩
    exact forall_sections (p := fun ξ => (e (ξ, x.2)).2 i = l i ξ)
      (isClosed_eq (by fun_prop) (by fun_prop))
      (fun ξ v hv hξ => (h₂ v hv ξ hξ x.2 i).trans (h.apply v hv ξ hξ i).symm) x.1
  · rintro ⟨e, he, h'⟩
    exact ⟨e, he, fun x => (h' x).symm ▸ hs x, fun v hv ξ hξ y i =>
      (h' (ξ, y)).symm ▸ h.apply v hv ξ hξ i⟩

section Reindex

variable [Fintype U'] [Fintype Q']

/-- Other coordinates of the added unknowns and equations. -/
theorem exists_equiv_prod {W Y A A' B B' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] (a : A' ≃ₗᵢ[ℝ] A) (b : B ≃ₗᵢ[ℝ] B')
    (e : (W × A) ≃L[ℝ] Y × B) (he : ‖(e.symm : Y × B →L[ℝ] W × A)‖ ≤ M) :
    ∃ e' : (W × A') ≃L[ℝ] Y × B', ‖(e'.symm : Y × B' →L[ℝ] W × A')‖ ≤ M ∧
      ∀ x, e' x = ((e (x.1, a x.2)).1, b (e (x.1, a x.2)).2) := by
  refine ⟨((ContinuousLinearEquiv.refl ℝ W).prodCongr a.toContinuousLinearEquiv).trans
    (e.trans ((ContinuousLinearEquiv.refl ℝ Y).prodCongr b.toContinuousLinearEquiv)),
    ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans he) fun y => ?_, fun x => rfl⟩
  have h := ContinuousLinearMap.le_of_opNorm_le _ he (y.1, b.symm y.2)
  have h₁ : ‖(y.1, b.symm y.2)‖ = ‖y‖ := by rw [Prod.norm_mk, b.symm.norm_map, Prod.norm_def]
  have h₂ : ‖((e.symm (y.1, b.symm y.2)).1, a.symm (e.symm (y.1, b.symm y.2)).2)‖ =
      ‖e.symm (y.1, b.symm y.2)‖ := by rw [Prod.norm_mk, a.symm.norm_map, Prod.norm_def]
  exact h₂.trans_le (h.trans_eq (by rw [h₁]))

/-- The same operator with other indices of the added unknowns and equations. -/
abbrev reindex (P : BorderedOperator d U Q) (u : U' ≃ U) (q : Q' ≃ Q) : BorderedOperator d U' Q' :=
  ⟨P.marks, P.weight, P.boundary, P.term, P.vector ∘ u, P.form ∘ q⟩

omit [Fintype U] [Fintype Q] [Fintype U'] [Fintype Q'] in
theorem IsAdmissible.reindex (hP : P.IsAdmissible N C) (u : U' ≃ U) (q : Q' ≃ Q) :
    (P.reindex u q).IsAdmissible N C :=
  ⟨hP.1, hP.2, hP.3, hP.4, hP.5, fun j => hP.6 (u j), fun j => hP.7 (u j), fun i => hP.8 (q i),
    fun i => hP.9 (q i)⟩

/-- Functions on two sets of indices. -/
private def funIsometry (u : U' ≃ U) : (U' → ℝ) ≃ₗᵢ[ℝ] (U → ℝ) :=
  ⟨LinearEquiv.funCongrLeft ℝ ℝ u.symm, fun x => le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm x (u.symm j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      (congrArg (fun j => ‖x j‖) (u.symm_apply_apply j)).symm.trans_le
        (norm_le_pi_norm (x ∘ u.symm) (u j)))⟩

theorem IsInvertible.reindex (hP : P.IsInvertible M) (u : U' ≃ U) (q : Q' ≃ Q) :
    (P.reindex u q).IsInvertible M := by
  obtain ⟨e, he, h₁, h₂⟩ := hP
  obtain ⟨e', he', h⟩ := exists_equiv_prod (funIsometry u) (funIsometry q.symm) e he
  refine ⟨e', he', fun x => ?_, fun v hv ξ hξ y i => ?_⟩
  · rw [h]
    refine (h₁ _).trans (.of_forall fun z => congrArg₂ (· + scale P.marks z • ·) rfl ?_)
    exact (Equiv.sum_comp u _).symm.trans (Finset.sum_congr rfl fun j _ =>
      congrArg (fun i => x.2 i • P.vector (u j) z) (u.symm_apply_apply j))
  · rw [h]
    exact h₂ v hv ξ hξ _ (q i)

end Reindex

section Blocks

variable {ι : Type*} {V S : ι → Type*} [Fintype ι] [∀ k, Fintype (V k)] [∀ k, Fintype (S k)]

/-- Functions of two variables. -/
private def curryIsometry : ((Σ k, V k) → ℝ) ≃ₗᵢ[ℝ] ∀ k, V k → ℝ :=
  ⟨LinearEquiv.piCurry ℝ fun _ _ => ℝ, fun x => le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm x ⟨k, j⟩)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p =>
      (norm_le_pi_norm (fun j => x ⟨p.1, j⟩) p.2).trans
        (norm_le_pi_norm (fun k j => x ⟨k, j⟩) p.1))⟩

/-- An operator whose border has blocks. -/
theorem IsBorder.isInvertible_of_blocks {R : BorderedOperator d (Σ k, V k) (Σ k, S k)}
    {s : (Σ k, V k) → Lp (Fin d → ℂ) 4 (area R.marks R.weight)}
    {l : (Σ k, S k) → sections R.marks R.weight R.boundary →L[ℝ] ℝ} (h : R.IsBorder s l)
    (e : (sections R.marks R.weight R.boundary × ∀ k, V k → ℝ) ≃L[ℝ]
      Lp (Fin d → ℂ) 4 (area R.marks R.weight) × ∀ k, S k → ℝ)
    (he : ‖(e.symm : Lp (Fin d → ℂ) 4 (area R.marks R.weight) × (∀ k, S k → ℝ) →L[ℝ]
      sections R.marks R.weight R.boundary × ∀ k, V k → ℝ)‖ ≤ M)
    (h' : ∀ x, e x = (operator R.marks R.weight R.boundary R.term x.1 +
      ∑ k, ∑ j, x.2 k j • s ⟨k, j⟩, fun k i => l ⟨k, i⟩ x.1)) : R.IsInvertible M := by
  obtain ⟨e', he', h''⟩ := exists_equiv_prod curryIsometry curryIsometry.symm e he
  refine h.isInvertible_iff.2 ⟨e', he', fun x => ?_⟩
  rw [h'', h', Fintype.sum_sigma]
  rfl

end Blocks

end BorderedOperator

end ScaledHalfPlane

end
