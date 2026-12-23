import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.BordismMove

/-!
# The half of a bordism over the ends of an interval

## Main results

* `FurtherNotions.notMem_Icc_of_notMem_Ioo`: if the half of a bordism has no points inside an interval,
  it has none at its ends either.
-/

open Bundle Set Topology Filter HigherBord

noncomputable section

namespace FurtherNotions

variable {n d r : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0}

/-- If the half of a bordism has no points inside an interval, it has none at its ends either. -/
theorem notMem_Icc_of_notMem_Ioo (h : GraphInf.IsTransverse σ.I σ.graphInf) {i : Fin d}
    {j : Fin (k i + 1)} (hI : ∀ y ∈ bordismPoints σ.toPBordSimplex, 0 ≤ wallCoord r d y →
      y.2 i ∉ Ioo ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0)))
    {y : (Fin r → ℝ) × (Fin d → ℝ)} (hy : y ∈ bordismPoints σ.toPBordSimplex)
    (h0 : 0 ≤ wallCoord r d y) :
    y.2 i ∉ Icc ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0)) := by
  intro hyI
  obtain ⟨m, hm⟩ := exists_between ((σ.I i).lt j (ExtSimplex.vertex 0))
  -- a tangent vector into the interval, and into the half-space
  obtain ⟨v, hv, hv0, hvi⟩ : ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y,
      (wallCoord r d y = 0 → 0 < wallCoord r d v) ∧ heightCoord r i v = m - y.2 i := by
    obtain ⟨v, hv, hvw⟩ := exists_mem_tangentSpace_snd_eq hy j hyI.1 hyI.2 fun _ => m - y.2 i
    have hvi : heightCoord r i v = m - y.2 i := hvw i le_rfl
    by_cases hL : wallCoord r d y = 0
    · obtain ⟨u, hu, hu1, hui⟩ := exists_wallCoord_eq_one h hy hL j hyI.1 hyI.2
      exact ⟨v + (1 - wallCoord r d v) • u, add_mem hv (Submodule.smul_mem _ _ hu), fun _ => by
        simp [hu1], by simp [hui, hvi]⟩
    · exact ⟨v, hv, fun h => (hL h).elim, hvi⟩
  obtain ⟨c, F, -, hF⟩ := σ.isSubmanifold_base y hy
  rw [tangentSpace_eq_ker hF hy] at hv
  obtain ⟨γ, hγ, hγ0, hγN⟩ := hF.exists_curve hy hv
  have hslope (f : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ) :
      Tendsto (fun t => t⁻¹ * (f (γ t) - f y)) (𝓝[>] 0) (𝓝 (f v)) := by
    have h₁ := (hasDerivAt_iff_tendsto_slope_zero.1 (f.hasFDerivAt.comp_hasDerivAt 0 hγ)).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun t ht => ne_of_gt ht)
    simpa [hγ0] using h₁
  have hwall : ∀ᶠ t in 𝓝[>] 0, 0 ≤ wallCoord r d (γ t) := by
    obtain hL | hL := h0.eq_or_lt
    · filter_upwards [(hslope (wallCoord r d)).eventually (lt_mem_nhds (hv0 hL.symm)),
        self_mem_nhdsWithin] with t ht ht0
      rw [← hL, sub_zero] at ht
      exact (pos_of_mul_pos_right ht (inv_pos.2 ht0).le).le
    · have h₁ := ((wallCoord r d).continuous.continuousAt.comp hγ.continuousAt).eventually
        (lt_mem_nhds (a := 0) (by simpa [hγ0] using hL))
      exact (h₁.filter_mono nhdsWithin_le_nhds).mono fun t ht => le_of_lt ht
  have hheight := ((hslope (heightCoord r i)).const_add (y.2 i)).eventually
    (Ioo_mem_nhds (by rw [hvi]; linarith [hm.1] : (σ.I i).a j (ExtSimplex.vertex 0) < _)
      (by rw [hvi]; linarith [hm.2] : _ < (σ.I i).b j (ExtSimplex.vertex 0)))
  obtain ⟨t, ht, ht', htN, ht0, ht1⟩ := (hwall.and (hheight.and ((hγN.filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)))).exists
  refine hI (γ t) htN ht ?_
  have h₁ : (γ t).2 i = (1 - t) * y.2 i + t * (y.2 i + t⁻¹ * ((γ t).2 i - y.2 i)) := by
    field_simp
    ring
  have h₂ : y.2 i + t⁻¹ * ((γ t).2 i - y.2 i) ∈ Ioo ((σ.I i).a j (ExtSimplex.vertex 0))
    ((σ.I i).b j (ExtSimplex.vertex 0)) := ht'
  rw [h₁]
  constructor
  · nlinarith [h₂.1, hyI.1]
  · nlinarith [h₂.2, hyI.2]

end FurtherNotions
