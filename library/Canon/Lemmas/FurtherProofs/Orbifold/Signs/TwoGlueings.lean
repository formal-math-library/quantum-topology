/-
An operator which is glued in two ways.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns

/-!
# An operator which is glued in two ways

An operator over a four-orbifold with cylindrical ends is glued from an operator with other limits
and an operator over a cylinder.  If it is glued in this way for two lists of ends, both glueings
give its signs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreLabelSigns.exists_glued`: **the signs of an
  operator which is glued in two ways.**
-/

open Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot (AgreeNear BorderFunction ImaginaryForm IsExhausting IsSplitting
  Multiplies Pieces corner corner_together endClass isInvertible_together together)

noncomputable section

namespace FurtherProofs.Orbifold

section Abstract

variable {ι E F E₁ F₁ E₀ F₀ E' F' : Type*} {l : Filter ι} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {p q : ℕ}
  {S₁ : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin 0 → ℝ)} {S₂ : E₀ × (Fin p → ℝ) →L[ℝ] F₀ × (Fin q → ℝ)}
  {S₂' : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)} [l.NeBot] {P : ι → Pieces E F (E₁ × E₀) (F₁ × F₀)}
  {P' : ι → Pieces E F (E₁ × E') (F₁ × F')} {𝒟 𝒟' : Set (E →L[ℝ] F)} {𝒟₁ 𝒟₁' : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : Set (E₀ →L[ℝ] F₀)} {𝒟₂' : Set (E' →L[ℝ] F')} {σ σ' : BorderFunction E F}
  {σ₁ σ₁' : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₀ F₀} {σ₂' : BorderFunction E' F'}
  {χ χ' : ℤ}

/-- The signs of an operator which is glued in two ways. -/
private theorem exists_sign_eq [CompleteSpace E] [CompleteSpace F] (hP : IsExhausting l P)
    (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (h' : Multiplies l P' χ' 𝒟' σ' 𝒟₁' σ₁' 𝒟₂' σ₂')
    (h₁ : corner S₁ ∈ 𝒟₁) (h₁' : corner S₁ ∈ 𝒟₁') (h₂ : corner S₂ ∈ 𝒟₂) (h₂' : corner S₂' ∈ 𝒟₂')
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) (i₂' : S₂'.IsInvertible)
    (hT : ∀ ε > 0, ∀ᶠ i in l, ∃ T ∈ 𝒟, T ∈ 𝒟' ∧
      (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε ∧
        (P' i).IsSplit T ((corner S₁).prodMap (corner S₂')) ε)
    (hS : ∀ i T, (P i).glued T (together S₁ S₂) = (P' i).glued T (together S₁ S₂')) :
    ∃ S : E × (Fin (0 + p) → ℝ) →L[ℝ] F × (Fin (0 + q) → ℝ), S.IsInvertible ∧ corner S ∈ 𝒟 ∧
      corner S ∈ 𝒟' ∧ σ S = χ * (σ₁ S₁ * σ₂ S₂) ∧ σ' S = χ' * (σ₁' S₁ * σ₂' S₂') := by
  obtain ⟨ε₁, hε₁, f₁⟩ := h S₁ S₂ h₁ h₂ i₁ i₂
  obtain ⟨ε₂, hε₂, f₂⟩ := h' S₁ S₂' h₁' h₂' i₁ i₂'
  obtain ⟨ε₃, hε₃, f₃⟩ := hP.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  obtain ⟨i, f₁, f₂, f₃, T, hT, hT', s, s'⟩ := (f₁.and (f₂.and (f₃.and
    (hT (min ε₁ (min ε₂ ε₃)) (lt_min hε₁ (lt_min hε₂ hε₃)))))).exists
  refine ⟨(P i).glued T (together S₁ S₂), f₃ T ?_, by rwa [Pieces.corner_glued],
    by rwa [Pieces.corner_glued], (f₁ T hT (s.mono (min_le_left _ _))).trans (by simp), ?_⟩
  · rw [corner_together]
    exact s.mono ((min_le_right _ _).trans (min_le_right _ _))
  · rw [hS]
    exact (f₂ T hT' (s'.mono ((min_le_right _ _).trans (min_le_left _ _)))).trans (by simp)

omit [l.NeBot] in
/-- An attached operator splits. -/
private theorem eventually_isSplit {P : ι → Pieces E F (E × E₀) (F × F₀)} {K : E →L[ℝ] F}
    {K₀ K₂ : E₀ →L[ℝ] F₀} (hP : IsExhausting l P)
    (hK : IsSplitting l P (fun _ => K) (K.prodMap K₀)) (h : AgreeNear l P K₂ K₀)
    (h' : ∀ δ > 0, ∀ᶠ a in l, ∀ v,
      ‖(P a).cutF ((P a).glueF (0, (K₂ - K₀) v)) - (0, (K₂ - K₀) v)‖ ≤ δ * ‖v‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in l, (P a).IsSplit (K + (P a).attach (K₂ - K₀)) (K.prodMap K₂) δ := by
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hη : 0 < δ / (2 * (2 * c)) := by positivity
  filter_upwards [hK _ (half_pos hδ), h _ hη, h' _ hη, hc] with a h1 h2 h3 ha
  have h4 := h1.add (ha.isSplit_attach hc0.le hη.le h2 h3)
  have h5 : K.prodMap K₀ + (0 : E →L[ℝ] F).prodMap (K₂ - K₀) = K.prodMap K₂ :=
    ContinuousLinearMap.ext fun v => Prod.ext (add_zero _) (add_sub_cancel _ _)
  have h6 : c * (δ / (2 * (2 * c))) = δ / 4 := by field_simp; norm_num
  exact (h5 ▸ h4).mono (by linarith)

end Abstract

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

open SliceDatum (Label)

/-- An operator over the cylinder is attached to the end `k`. -/
private theorem eventually_attach_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} {W : F.Ends N ε} {v : ∀ k, (N k).UnitForm} (hN : ∀ k, (N k).term.IsRegular)
    {x : ∀ k, Label (v k)} {k : κ} {t : Label (v k)}
    {K : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hK : K ∈ W.labelClass x 1)
    {K₂ : (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (hK₂ : K₂ ∈ (N k).lines (ε k) (x k).term t.term) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in atTop, K + (W.pieces k a).attach (K₂ - (N k).line (.const ℝ (x k).term)) ∈
        W.labelClass (update x k t) 1 ∧
      (W.pieces k a).IsSplit (K + (W.pieces k a).attach (K₂ - (N k).line (.const ℝ (x k).term)))
        (K.prodMap K₂) δ := by
  have h₀ := W.hasCylinder_line k (β := fun s : Label (v k) => s.term)
    (SliceDatum.Label.isInvertible_line (hN k))
  rw [QuaternionBundle.Ends.labelClass_one] at hK
  have hK' : K ∈ endClass atTop W.pieces F.principalPart fun k =>
    (N k).line (.const ℝ (x k).term) := hK
  have h1 : ∀ᶠ a in atTop, K + (W.pieces k a).attach (K₂ - (N k).line (.const ℝ (x k).term)) ∈
      W.labelClass (update x k t) 1 := by
    rw [QuaternionBundle.Ends.labelClass_one]
    exact W.areEndCuts.eventually_add_attach_mem (K := fun k (s : Label (v k)) =>
      (N k).line (.const ℝ s.term)) (D := F.principalPart) h₀ hK' hK₂
  exact h1.and (eventually_isSplit (W.areEndCuts.isExhausting k) (hK'.2 k) (h₀.agreeNear hK₂)
    (h₀.eventually_norm_sub_le hK₂) hδ)

section Families

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {W : F.Ends N ε}
  {W' : F.Ends N' ε'} {v : ∀ k, (N k).UnitForm} {v' : ∀ k, (N' k).UnitForm}
  (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular) {x : ∀ k, Label (v k)}
  {x' : ∀ k, Label (v' k)} {k : κ} {k' : κ'} {t : Label (v k)} {t' : Label (v' k')}

include hN hN'

/-- **An operator which is glued from operators over cylinders** at the ends of two families. -/
theorem QuaternionBundle.Ends.AreLabelSigns.exists_glued {σ₀ σ₀' χ χ' σ σ'}
    (hσ : W.AreLabelSigns σ₀ χ σ) (hσ' : W'.AreLabelSigns σ₀' χ' σ') {p q : ℕ}
    {S₁ : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ)}
    {S : (N k).bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume × (Fin q → ℝ)}
    {S' : (N' k').bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N' k').frame.cylinder.volume × (Fin q → ℝ)}
    (h₁ : corner S₁ ∈ W.labelClass x 1) (h₁' : corner S₁ ∈ W'.labelClass x' 1)
    (h₂ : corner S ∈ (N k).lines (ε k) (x k).term t.term)
    (h₂' : corner S' ∈ (N' k').lines (ε' k') (x' k').term t'.term)
    (i₁ : S₁.IsInvertible) (i₂ : S.IsInvertible) (i₂' : S'.IsInvertible)
    (h : ∀ a, (W.pieces k a).attach (corner S - (N k).line (.const ℝ (x k).term)) =
      (W'.pieces k' a).attach (corner S' - (N' k').line (.const ℝ (x' k').term)))
    (h' : ∀ a R, (W.pieces k a).glued R (together S₁ S) =
      (W'.pieces k' a).glued R (together S₁ S')) :
    ∃ R : F.imaginaryForms.jets × (Fin (0 + p) → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (0 + q) → ℝ), R.IsInvertible ∧
        corner R ∈ W.labelClass (update x k t) 1 ∧ corner R ∈ W'.labelClass (update x' k' t') 1 ∧
        σ (update x k t) 1 R = χ x k t * (σ x 1 S₁ * σ₀ k (x k) t S) ∧
        σ' (update x' k' t') 1 R = χ' x' k' t' * (σ' x' 1 S₁ * σ₀' k' (x' k') t' S') := by
  refine exists_sign_eq (W.areEndCuts.isExhausting k) (hσ.multiplies x k t 1)
    (hσ'.multiplies x' k' t' 1) h₁ h₁' h₂ h₂' i₁ i₂ i₂' (fun δ hδ => ?_) h'
  filter_upwards [eventually_attach_mem hN h₁ h₂ hδ, eventually_attach_mem hN' h₁' h₂' hδ]
    with a h1 h2
  rw [← h] at h2
  exact ⟨_, h1.1, h2.1, h1.2, h2.2⟩

end Families

end FurtherProofs.Orbifold
