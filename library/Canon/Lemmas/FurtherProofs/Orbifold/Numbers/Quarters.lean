/-
The sections over the quotient of a manifold by two commuting involutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.Halves

/-!
# Sections with two signs

Let two commuting involutions act on a closed manifold. Each section over the manifold is the sum of
four sections which the involutions keep up to signs, one for each pair of signs. Sections with
different signs are orthogonal.

## Main results

* `FurtherProofs.Orbifold.SmoothSection.inner_eq_zero_of_move`: even and odd sections.
* `FurtherProofs.Orbifold.SmoothSection.exists_eq_add_add`: the four sections as images of
  sections over the quotient.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SmoothSection

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [OrbifoldSpace I X]
  [CompactSpace (Cover I X)] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {s : Finset (Move I X)}

omit [CompactSpace X] in
/-- **Even and odd sections are orthogonal.** -/
theorem inner_eq_zero_of_move {m : Move I X} (hm : (move m).source = univ)
    (hmm : ∀ y, move m (move m y) = y) {u v : InstantonKnot.SmoothSection F.cover}
    (hu : ∀ y ∈ regular, u (move m y) = u y) (hv : ∀ y ∈ regular, v (move m y) = -v y) :
    ⟪u, v⟫ = 0 := by
  have hm' (y : Cover I X) : y ∈ (move m).source := hm.symm ▸ mem_univ y
  have hsymm (y : Cover I X) : (move m).symm y = move m y := by
    conv_lhs => rw [← hmm y, (move m).left_inv (hm' _)]
  have ht : (move m).target = univ := eq_univ_of_forall fun y => hmm y ▸ (move m).map_source (hm' _)
  let e := (move m).restrOpen regular isOpen_regular
  have h1 : e.source = regular := by simp [e, hm]
  have h2 : e.target = regular := by
    ext y
    simp [e, ht, hsymm, move_mem_regular_iff m (hm' y)]
  have h3 : T.cover.volume.restrict (regular : Set (Cover I X)) = T.cover.volume :=
    Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular).mono fun _ => not_not.1)
  have h4 := (T.isIdentification_move m).integral_comp (f := fun y => ⟪u y, v y⟫)
    (u.isSmooth.contMDiff_inner v.isSmooth).continuous.aestronglyMeasurable
  have h5 : ∫ y in e.source, ⟪u (move m y), v (move m y)⟫ ∂T.cover.volume =
      -∫ y in regular, ⟪u y, v y⟫ ∂T.cover.volume := by
    rw [h1, ← integral_neg]
    refine setIntegral_congr_fun isOpen_regular.measurableSet fun y hy => ?_
    simp only [hu y hy, hv y hy, inner_neg_right]
  have h6 : -∫ y in regular, ⟪u y, v y⟫ ∂T.cover.volume =
      ∫ y in regular, ⟪u y, v y⟫ ∂T.cover.volume := h5.symm.trans (h4.trans (by rw [h2]))
  rw [InstantonKnot.SmoothSection.inner_def, ← h3]
  exact self_eq_neg.1 h6.symm

/-- **The sections over the quotient by two commuting involutions**: each section is the sum of
sections with the four pairs of signs, and these are the images of invariant sections under maps
that change one sign each. -/
theorem exists_eq_add_add (hs : IsUniformized (univ : Set (Cover I X)) s) {e σ τ ρ : Move I X}
    (he : ∀ y, move e y = y) (hes : ∀ k ∈ s, k = e ∨ k = σ ∨ k = τ ∨ k = ρ)
    (hσ : (move σ).source = univ) (hτ : (move τ).source = univ)
    (hσσ : ∀ y, move σ (move σ y) = y) (hττ : ∀ y, move τ (move τ y) = y)
    (hστ : ∀ y, move σ (move τ y) = move ρ y) (hτσ : ∀ y, move τ (move σ y) = move ρ y)
    {U W : InstantonKnot.SmoothSection F.cover ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection F.cover}
    (hUσ : ∀ u (c : ℝ), ∀ y ∈ regular, U u (move σ y) = c • U u y → u (move σ y) = -c • u y)
    (hUτ : ∀ u (c : ℝ), ∀ y ∈ regular, U u (move τ y) = c • U u y → u (move τ y) = c • u y)
    (hWσ : ∀ u (c : ℝ), ∀ y ∈ regular, W u (move σ y) = c • W u y → u (move σ y) = c • u y)
    (hWτ : ∀ u (c : ℝ), ∀ y ∈ regular, W u (move τ y) = c • W u y → u (move τ y) = -c • u y)
    (u : InstantonKnot.SmoothSection F.cover) :
    ∃ a b c d, u = pull F a + U (pull F b) + W (pull F c + U (pull F d)) := by
  have hσ' {y : Cover I X} (hy : y ∈ regular) : move σ y ∈ regular :=
    (move_mem_regular_iff σ (hσ.symm ▸ mem_univ y)).2 hy
  have hτ' {y : Cover I X} (hy : y ∈ regular) : move τ y ∈ regular :=
    (move_mem_regular_iff τ (hτ.symm ▸ mem_univ y)).2 hy
  -- invariant sections
  have hp {w : InstantonKnot.SmoothSection F.cover} (h : ∀ y ∈ regular, w (move σ y) = w y)
      (h' : ∀ y ∈ regular, w (move τ y) = w y) : ∃ v, pull F v = w :=
    exists_pull_eq hs fun k hk y hy => by
      obtain rfl | rfl | rfl | rfl := hes k hk
      exacts [congrArg w (he y), h y hy, h' y hy,
        (congrArg w (hστ y)).symm.trans ((h _ (hτ' hy)).trans (h' y hy))]
  -- the part of a section with a given sign
  let p {m : Move I X} (hm : (move m).source = univ) (c : ℝ)
      (w : InstantonKnot.SmoothSection F.cover) : InstantonKnot.SmoothSection F.cover :=
    (2⁻¹ : ℝ) • (w + c • moved hm w)
  have hadd {m : Move I X} (hm : (move m).source = univ) (w : InstantonKnot.SmoothSection F.cover) :
      p hm 1 w + p hm (-1) w = w := by
    simp only [p, one_smul, neg_smul, ← smul_add, ← sub_eq_add_neg, add_add_sub_cancel]
    rw [← two_smul ℝ w, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have happ {m : Move I X} (hm : (move m).source = univ) (c : ℝ)
      (w : InstantonKnot.SmoothSection F.cover) {y : Cover I X} (hy : y ∈ regular) :
      p hm c w y = (2⁻¹ : ℝ) • (w y + c • w (move m y)) := by
    rw [← moved_apply hm w hy]
    rfl
  have hself {m : Move I X} (hm : (move m).source = univ) (hmm : ∀ y, move m (move m y) = y)
      {c : ℝ} (hc : c * c = 1) (w : InstantonKnot.SmoothSection F.cover) {y : Cover I X}
      (hy : y ∈ regular) : p hm c w (move m y) = c • p hm c w y := by
    rw [happ hm c w ((move_mem_regular_iff m (hm.symm ▸ mem_univ y)).2 hy), happ hm c w hy, hmm,
      smul_comm c, smul_add c, smul_smul c c, hc, one_smul, add_comm]
  have hother (c d : ℝ) {w : InstantonKnot.SmoothSection F.cover}
      (hw : ∀ y ∈ regular, w (move σ y) = c • w y) {y : Cover I X} (hy : y ∈ regular) :
      p hτ d w (move σ y) = c • p hτ d w y := by
    rw [happ hτ d w (hσ' hy), happ hτ d w hy, hw y hy, (hτσ y).trans (hστ y).symm, hw _ (hτ' hy)]
    module
  have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
  let v (c : ℝ) := p hσ c u
  have hv {c : ℝ} (hc : c * c = 1) (y : Cover I X) (hy : y ∈ regular) :
      v c (move σ y) = c • v c y := hself hσ hσσ hc u hy
  have hw {c : ℝ} (hc : c * c = 1) (d : ℝ) (y : Cover I X) (hy : y ∈ regular) :
      p hτ d (v c) (move σ y) = c • p hτ d (v c) y := hother c d (hv hc) hy
  have hw' (c : ℝ) {d : ℝ} (hd : d * d = 1) (y : Cover I X) (hy : y ∈ regular) :
      p hτ d (v c) (move τ y) = d • p hτ d (v c) y := hself hτ hττ hd (v c) hy
  obtain ⟨a, ha⟩ := hp (w := p hτ 1 (v 1)) (fun y hy => by simpa using hw (one_mul 1) 1 y hy)
    fun y hy => by simpa using hw' 1 (one_mul 1) y hy
  obtain ⟨b, hb⟩ := hp (w := U.symm (p hτ 1 (v (-1))))
    (fun y hy => by simpa using hUσ _ (-1) y hy (by simpa using hw h1 1 y hy))
    fun y hy => by simpa using hUτ _ 1 y hy (by simpa using hw' (-1) (one_mul 1) y hy)
  obtain ⟨c, hc⟩ := hp (w := W.symm (p hτ (-1) (v 1)))
    (fun y hy => by simpa using hWσ _ 1 y hy (by simpa using hw (one_mul 1) (-1) y hy))
    fun y hy => by simpa using hWτ _ (-1) y hy (by simpa using hw' 1 h1 y hy)
  obtain ⟨d, hd⟩ := hp (w := U.symm (W.symm (p hτ (-1) (v (-1)))))
    (fun y hy => by simpa using hUσ _ (-1) y hy (by
      simpa using hWσ _ (-1) y hy (by simpa using hw h1 (-1) y hy)))
    fun y hy => by simpa using hUτ _ 1 y hy (by
      simpa using hWτ _ (-1) y hy (by simpa using hw' (-1) h1 y hy))
  refine ⟨a, b, c, d, ?_⟩
  rw [ha, hb, hc, hd, U.apply_symm_apply, U.apply_symm_apply, map_add, W.apply_symm_apply,
    W.apply_symm_apply, add_add_add_comm, hadd hτ, hadd hτ, hadd hσ]

end FurtherProofs.Orbifold.SmoothSection
