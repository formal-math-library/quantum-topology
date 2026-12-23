/-
Even cables of flat framed links.
-/
import Canon.Lemmas.LinkPoly.ChebyshevCoeff
import Canon.Lemmas.FurtherNotions.FlatCrossing.FlatCable
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThreadRadical

/-!
# Even cables of flat framed links

For an odd theory every framed link is, modulo the radical, a combination of cables with an even
number of strands on every component.  So a framed link that is flat in tubes is a combination of
flat framed links with even numbers of strips.

## Main results

* `FurtherNotions.PointAction.mk_mem_radical_sup_span_even`
-/

open scoped Manifold ContDiff
open Function FurtherNotions.FlatCrossing Polynomial Set Skein

noncomputable section

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {A : ℂˣ}

/-- **Even numbers of strips.**  For an odd theory a flat framed link is, modulo the radical, a
combination of flat framed links with even numbers of strips in all tubes. -/
theorem mk_mem_radical_sup_span_even {k : ℕ} (hk : 1 ≤ k)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * k + 1))) {ι : Type*} [Finite ι] {D : Set ℂ}
    (hD : IsOpen D) {B a m r : ℝ} (ha : a < B) {e : ι → ℂ × ℝ → M}
    (he : IsTubes I (D ×ˢ Ioo (-B) B) e) (hr : 0 < r)
    (hmD : ∀ u ∈ Icc (m - r) (m + r), (u : ℂ) ∈ D) {N : ι → ℕ} {J : FramedLink I M}
    (hJ : IsFlat D e a m r N J) :
    SkeinModule.mk o ℂ A J ∈ QuantumRep.radical o A ⊔ Submodule.span ℂ
      {x | ∃ (N' : ι → ℕ) (J' : FramedLink I M), (∀ i, Even (N' i)) ∧ IsFlat D e a m r N' J' ∧
        (J' : Set M) ⊆ (J : Set M) ∪ ⋃ i, e i '' (D ×ˢ Ioo (-B) B) ∧
        SkeinModule.mk o ℂ A J' = x} := by
  obtain ⟨n, b, hb, hJb, h⟩ := (isFlat_iff.1 hJ).exists_cables (p := m - r) (q := m + r)
    (fun i k => div_pos hr (by have := k.pos; positivity)) (fun i k l => cablePlace_add_lt hr)
    fun i k => cablePlace_mem hr k
  have h1 := threadFamily_sub_mem_radical_of_odd (o := o) hb hk hA
  rw [thread_X o A hb J hJb] at h1
  rw [← sub_add_cancel (SkeinModule.mk o ℂ A J)
    (threadFamily o A (fun _ => Chebyshev.S ℂ (2 * (k : ℤ) - 2)) b)]
  refine Submodule.add_mem_sup h1 (Submodule.sum_mem _ fun κ hκ => Submodule.smul_mem _ _ ?_)
  obtain ⟨N', x', w', hN', hw', hx', hxp', hflat⟩ := h κ
  obtain ⟨C, J', -, hCD, hmove, hJ'⟩ :=
    hflat.exists_isFlat hD ha he hmD hw' hx' hxp' hr le_rfl le_rfl
  have hκe : ∀ c, Even (κ c) := fun c => by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    refine mem_support_iff.1 (Fintype.mem_piFinset.1 hκ c) ?_
    have h2 := LinkPoly.coeff_chebyshevS_eq_zero_of_odd (2 * k - 2) (κ c)
      (by rw [Nat.odd_iff] at hodd ⊢; omega)
    rw [show 2 * (k : ℤ) - 2 = ((2 * k - 2 : ℕ) : ℤ) by omega,
      ← Chebyshev.map_S (Int.castRingHom ℂ), coeff_map, h2, map_zero]
  refine Submodule.subset_span ⟨N', J', hN' hκe, hJ', fun y hy => ?_, ?_⟩
  · rcases hmove.1 hy with h | h
    · exact Or.inl (hJb ▸ coe_cable_subset b κ h)
    · exact Or.inr (iUnion_mono (fun i => image_mono hCD) h)
  · exact (SkeinModule.mk_eq_of_isotopic o ℂ A (hmove.2 ∅ _ _ (by simp) (by simp) (by simp))).symm

end FurtherNotions.PointAction
