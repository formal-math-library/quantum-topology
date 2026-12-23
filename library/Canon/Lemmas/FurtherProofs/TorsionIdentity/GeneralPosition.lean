/-
A knot is moved off the core of a tube by an isotopy of the manifold.
-/
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.Knot.CoreGeneralPosition

/-!
# General position by an isotopy

`Knot.Tube.exists_diffeomorph_core_mem_complement` moves a knot off the core of a tube by a
diffeomorphism.  The diffeomorphism ends an isotopy, so in a lens space it keeps the exponents of
all loops.

## Main results

* `FurtherProofs.TorsionIdentity.exists_homotopy_core_mem_complement`: the isotopy.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TorsionIdentity

open Knot

/-- **A knot is moved off a knot by an isotopy.** -/
theorem exists_homotopy_core_mem_complement {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {K : Link (𝓡 3) M 1} (T : Tube K) (C : Link (𝓡 3) M 1) (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (F : ℝ × M → M), oM.Preserves oM Ψ ∧ Continuous F ∧
      (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = Ψ x) ∧ ∀ t, Ψ (C 0 t) ∈ K.complement := by
  have hπ := Real.two_pi_pos
  obtain ⟨Φ, hΦ, hΦ0, -, hoff⟩ := Manifold.exists_isotopy_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) (N := (univ : Set M)) (n := 2)
    (q := fun _ => T 0)
    (W := ![Ioo (-Real.pi) Real.pi ×ˢ univ, Ioo 0 (2 * Real.pi) ×ˢ univ])
    (L := ![Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) ×ˢ {0},
      Icc (Real.pi / 3) (5 * Real.pi / 3) ×ˢ {0}])
    (σ := fun _ t => (t, 0))
    (fun j => by fin_cases j <;> exact isOpen_Ioo.prod isOpen_univ)
    (fun _ z _ => T.isLocalDiffeomorphAt_self 0 z)
    (fun j => by fin_cases j <;> exact T.injOn_Ioo_prod_univ 0 (by linarith))
    (fun _ => subset_univ _)
    (fun j => by fin_cases j <;> exact isCompact_Icc.prod isCompact_singleton)
    (fun j => by
      fin_cases j <;> rintro ⟨t, w⟩ ⟨⟨h, h'⟩, -⟩ <;>
        refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only at h h' ⊢ <;> linarith)
    (fun _ => contDiff_id.prodMk contDiff_const)
    (fun j => by fin_cases j <;> rintro ⟨t, w⟩ ⟨-, rfl⟩ <;> exact ⟨t, rfl⟩)
    (ι := Fin 1) C.isCompact_carrier.isClosed (c := fun i => C i) (D := fun _ => univ)
    (fun _ => isOpen_univ) (fun i => (C.contMDiff i).contMDiffOn)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨i, by rwa [image_univ]⟩)
  refine ⟨(Φ 1).symm, fun p => Φ (1 - p.1) ((Φ 1).symm p.2), ?_, ?_, fun x => ?_, fun x => ?_,
    fun t h => ?_⟩
  · exact (oM.preserves_of_diffeomorph_family Φ hΦ hΦ0 1).of_inverse
      (Φ 1).apply_symm_apply ((Φ 1).contMDiff.mdifferentiable (by simp))
      ((Φ 1).symm.contMDiff.mdifferentiable (by simp))
  · exact hΦ.continuous.comp ((continuous_const.sub continuous_fst).prodMk
      ((Φ 1).symm.continuous.comp continuous_snd))
  · simp
  · simp [hΦ0]
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    obtain rfl := Subsingleton.elim i 0
    -- the point of the core in one of the two arcs
    set s' := toIcoMod hπ (-(2 * Real.pi / 3)) s
    have hs' := toIcoMod_mem_Ico hπ (-(2 * Real.pi / 3)) s
    have he : K 0 s = T 0 (s', 0) := by
      rw [← T.core, T.apply_eq_iff]
      refine ⟨rfl, rfl, toIcoDiv hπ (-(2 * Real.pi / 3)) s, ?_⟩
      have h := toIcoMod_add_toIcoDiv_zsmul hπ (-(2 * Real.pi / 3)) s
      rw [zsmul_eq_mul] at h
      linarith
    have hC : Φ 1 (T 0 (s', 0)) ∈ C.carrier := by
      rw [← he, hs, (Φ 1).apply_symm_apply]
      exact mem_iUnion.2 ⟨0, t, rfl⟩
    rcases le_or_gt s' (2 * Real.pi / 3) with h | h
    · exact hoff 0 (s', 0) ⟨⟨hs'.1, h⟩, rfl⟩ hC
    · exact hoff 1 (s', 0) ⟨⟨by linarith, by linarith [hs'.2]⟩, rfl⟩ hC

end FurtherProofs.TorsionIdentity

end
