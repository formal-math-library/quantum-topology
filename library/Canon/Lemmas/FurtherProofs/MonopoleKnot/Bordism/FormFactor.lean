/-
The factors of the orientations of one-forms over bordisms with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndHulls
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.BordismSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FormFactor

/-!
# The factors of one-forms for bordisms

A bordism consists of two others, which are joined along longer and longer necks.  The orientation
of the operators on one-forms over the bordism is the product of those over the parts, up to a
factor for each neck.  These factors are the same for all spin-c structures.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.exists_forall_multipliesAlong_forms`: **the factors**.
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X₁ : Bordism Y Y'}
  {i : OpenPartialHomeomorph X₁.Space X.Space}

/-- The orientation of the operators on one-forms over a bordism which is diffeomorphic to `X`. -/
private theorem exists_forms (hi : X₁.IsDiffeomorphism X i) : ∃ o : FormSigns X₁.frame,
    o.operators = X₁.forms.operators ∧ X.forms.AgreesAlong o i 1 := by
  obtain ⟨K, hK⟩ := hi.exists_isEquivalence
    (MetricFrame.isIdentification_refl_iff.2 rfl : X₁.frame.IsIdentification X₁.frame _)
    (MetricFrame.isIdentification_refl_iff.2 rfl : X.frame.IsIdentification X.frame _) ℝ
  obtain ⟨r, hr, h1, h2⟩ := hi.exists_map_eq
  have h3 (k) (p : ℝ × (Sum.elim Y Y' k).metricSlice.Slice)
      (hp : r < Sum.elim (fun _ => -1) (fun _ => 1) k * p.1) :
      i (X₁.lateEnds.map k p) = X.lateEnds.map k p := by
    rcases k with k | k
    · have h4 : r < -1 * p.1 := hp
      rw [X₁.lateEnds_map_inl k p, X.lateEnds_map_inl k p]
      exact h1 k _ (by linarith)
    · have h4 : r < 1 * p.1 := hp
      rw [X₁.lateEnds_map_inr k p, X.lateEnds_map_inr k p]
      exact h2 k _ (by linarith)
  obtain ⟨c, hc⟩ := FormSigns.exists_agreesAlong_of_formClass X.lateEnds.isEndSystem hK
    X₁.lateEnds.isEndSystem (σ := fun k => .refl (Sum.elim Y Y' k).metricSlice.Slice)
    (fun k => MetricFrame.isIdentification_refl_iff.2 rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) h3 operators_forms (o' := X₁.forms) (operators_forms.trans
      (congrArg _ (funext fun k => (MetricFrame.FormTerm.pull_refl _ _).symm)))
  exact ⟨c • X₁.forms, rfl, Int.units_mul_self c ▸ hc.smul c⟩

variable {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- It is that over the models of the bordism. -/
private theorem agreesAlong_refl (hi : X₁.IsDiffeomorphism X i) {o : FormSigns X₁.frame}
    (ho : o.operators = X₁.forms.operators) (ho' : X.forms.AgreesAlong o i 1) (M : X₁.Model N N') :
    o.AgreesAlong (modelForms hi M) (.refl X₁.Space) 1 := by
  have h1 := agreesAlong_modelForms X₁.isInnerDiffeomorphism_refl.toIsDiffeomorphism M
  have h2 := agreesAlong_modelForms hi M
  obtain ⟨K, hK⟩ := h1.exists_isEquivalence
  obtain ⟨c, hc⟩ := FormSigns.exists_agreesAlong hK (o := o) (o' := modelForms hi M)
    fun {G a b} hab D hD => by
      rw [operators_modelForms,
        ← operators_modelForms X₁.isInnerDiffeomorphism_refl.toIsDiffeomorphism M]
      exact h1.comp_comp_mem (hK.isIsometry_comap G) hab D (ho ▸ hD)
  have h3 := ho'.trans hc (by simpa using h2.exists_isEquivalence)
  rw [OpenPartialHomeomorph.refl_trans, mul_one] at h3
  rwa [h3.unique h2] at hc

variable {a a' b b' : ℕ} {V : Fin a → FramedSlice} {V' : Fin a' → FramedSlice}
  {W : Fin b → FramedSlice} {W' : Fin b' → FramedSlice} {L : Bordism V V'} {R : Bordism W W'}
  {t : L.Space → ℝ} {t' : R.Space → ℝ}

/-- **One choice of the factors** by which the orientations of the operators on one-forms multiply
along longer and longer necks, for all spin-c structures and subsequences. -/
theorem exists_forall_multipliesAlong_forms {X₁ : ℕ → Bordism Y Y'}
    {i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space}
    (hi : ∀ n, (X₁ n).IsDiffeomorphism X (i n))
    (Z₀ : ∀ n : ℕ, LongNeck L.frame t R.frame t' (X₁ n).frame (n + 1)) :
    ∃ ρ : ℕ → ℤ, (∀ n, ρ n * ρ n = 1) ∧ ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
      ∀ {N₁ : ∀ i, (V i).FloerData} {N₁' : ∀ i, (V' i).FloerData} {N₂ : ∀ i, (W i).FloerData}
        {N₂' : ∀ i, (W' i).FloerData} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
        {M₁ : L.Model N₁ N₁'} {M₂ : R.Model N₂ N₂'} {M : ∀ n, (X₁ (ψ n)).Model N N'}
        {Z : ∀ n, LongNeck M₁.frame t M₂.frame t' (M n).frame (ψ n + 1)},
      (∀ n, (Z n).left = (Z₀ (ψ n)).left ∧ (Z n).right = (Z₀ (ψ n)).right) →
      IsGlueingAlong atTop (fun n => (Z n).formPieces)
        (fun n => (modelForms (hi (ψ n)) (M n)).operators 1)
        ((modelForms L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁).operators 1)
        ((modelForms R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂).operators 1) →
      MultipliesAlong atTop (fun n => (Z n).formPieces) (fun n => ρ (ψ n))
        (fun n => (modelForms (hi (ψ n)) (M n)).operators 1)
        (fun n => (modelForms (hi (ψ n)) (M n)).sign 1)
        ((modelForms L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁).operators 1)
        ((modelForms L.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₁).sign 1)
        ((modelForms R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂).operators 1)
        ((modelForms R.isInnerDiffeomorphism_refl.toIsDiffeomorphism M₂).sign 1) := by
  choose o ho ho' using fun n => exists_forms (hi n)
  obtain ⟨ρ, hρ, key⟩ := FormSigns.exists_forall_multipliesAlong L.forms R.forms o
    (fun n => by
      rw [ho, operators_forms]
      exact (X₁ n).lateEnds.isEndSystem.hull_endClass _ _)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) Z₀
  exact ⟨ρ, hρ, fun {ψ} hψ {_ _ _ _ _ _ M₁ M₂ M Z} hZ h => key hψ.tendsto_atTop
    M₁.isIdentification M₂.isIdentification (fun n => (M n).isIdentification) hZ
    (agreesAlong_modelForms _ M₁) (agreesAlong_modelForms _ M₂)
    (fun n => agreesAlong_refl (hi (ψ n)) (ho _) (ho' _) (M n)) h⟩

end FurtherProofs.MonopoleKnot.Bordism
