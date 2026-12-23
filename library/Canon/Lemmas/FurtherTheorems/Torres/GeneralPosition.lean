/-
A link is moved off another link by a diffeomorphism of the manifold.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition

/-!
# General position of two links

In an oriented 3-manifold a link is moved off a link with a tube by an orientation preserving
diffeomorphism: each component with a tube is the union of two arcs, the arcs are pushed off the
other link by an isotopy, and the end of the isotopy is inverted.

## Main results

* `FurtherTheorems.Torres.exists_diffeomorph_mem_complement`: the diffeomorphism.
-/

open Set
open scoped Manifold ContDiff
open Knot

noncomputable section

namespace FurtherTheorems.Torres

/-- **A link is moved off a link.** -/
theorem exists_diffeomorph_mem_complement {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k n : ℕ}
    {K : Link (𝓡 3) M k} (T : Tube K) (C : Link (𝓡 3) M n) (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧ ∀ j t, Ψ (C j t) ∈ K.complement := by
  have hπ := Real.two_pi_pos
  let W : Fin 2 → Set (ℝ × ℂ) :=
    ![Ioo (-Real.pi) Real.pi ×ˢ univ, Ioo 0 (2 * Real.pi) ×ˢ univ]
  let A : Fin 2 → Set (ℝ × ℂ) := ![Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) ×ˢ {0},
    Icc (Real.pi / 3) (5 * Real.pi / 3) ×ˢ {0}]
  have hW : ∀ s, IsOpen (W s) := fun s => by fin_cases s <;> exact isOpen_Ioo.prod isOpen_univ
  have hinj : ∀ i s, InjOn (T i) (W s) := fun i s => by
    fin_cases s <;> exact T.injOn_Ioo_prod_univ i (by linarith)
  have hA : ∀ s, IsCompact (A s) := fun s => by
    fin_cases s <;> exact isCompact_Icc.prod isCompact_singleton
  have hAW : ∀ s, A s ⊆ W s := fun s => by
    fin_cases s <;> rintro ⟨t, w⟩ ⟨⟨h, h'⟩, -⟩ <;>
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only at h h' ⊢ <;> linarith
  have hAr : ∀ s, A s ⊆ range fun t : ℝ => (t, (0 : ℂ)) := fun s => by
    fin_cases s <;> rintro ⟨t, w⟩ ⟨-, rfl⟩ <;> exact ⟨t, rfl⟩
  obtain ⟨Φ, hΦ, hΦ0, -, hoff⟩ := Manifold.exists_isotopy_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) (N := (univ : Set M)) (n := k * 2)
    (q := fun j => T (finProdFinEquiv.symm j).1) (W := fun j => W (finProdFinEquiv.symm j).2)
    (L := fun j => A (finProdFinEquiv.symm j).2) (σ := fun _ t => (t, 0))
    (fun j => hW _) (fun _ z _ => T.isLocalDiffeomorphAt_self _ z) (fun j => hinj _ _)
    (fun _ => subset_univ _) (fun j => hA _) (fun j => hAW _)
    (fun _ => contDiff_id.prodMk contDiff_const) (fun j => hAr _)
    (ι := Fin n) C.isCompact_carrier.isClosed (c := fun i => C i) (D := fun _ => univ)
    (fun _ => isOpen_univ) (fun i => (C.contMDiff i).contMDiffOn)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨i, by rwa [image_univ]⟩)
  have hoff' : ∀ i s, ∀ z ∈ A s, Φ 1 (T i z) ∉ C.carrier := fun i s z hz => by
    have h := hoff (finProdFinEquiv (i, s)) z
    simp only [Equiv.symm_apply_apply] at h
    exact h hz
  have hmoved : ∀ i t, Φ 1 (K i t) ∉ C.carrier := by
    intro i t
    set s := toIcoMod hπ (-(2 * Real.pi / 3)) t
    have hs := toIcoMod_mem_Ico hπ (-(2 * Real.pi / 3)) t
    have he : K i t = T i (s, 0) := by
      rw [← T.core, T.apply_eq_iff]
      refine ⟨rfl, rfl, toIcoDiv hπ (-(2 * Real.pi / 3)) t, ?_⟩
      have h := toIcoMod_add_toIcoDiv_zsmul hπ (-(2 * Real.pi / 3)) t
      rw [zsmul_eq_mul] at h
      linarith
    rw [he]
    rcases le_or_gt s (2 * Real.pi / 3) with h | h
    · exact hoff' i 0 (s, 0) ⟨⟨hs.1, h⟩, rfl⟩
    · exact hoff' i 1 (s, 0) ⟨⟨by linarith, by linarith [hs.2]⟩, rfl⟩
  refine ⟨(Φ 1).symm, ?_, fun j t h => ?_⟩
  · exact (oM.preserves_of_diffeomorph_family Φ hΦ hΦ0 1).of_inverse
      (Φ 1).apply_symm_apply ((Φ 1).contMDiff.mdifferentiable (by simp))
      ((Φ 1).symm.contMDiff.mdifferentiable (by simp))
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    refine hmoved i s ?_
    rw [hs, (Φ 1).apply_symm_apply]
    exact mem_iUnion.2 ⟨j, t, rfl⟩

end FurtherTheorems.Torres
