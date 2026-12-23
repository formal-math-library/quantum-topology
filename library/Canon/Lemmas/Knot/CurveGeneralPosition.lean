/-
Curves are moved off a link by a diffeomorphism of the manifold.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition

/-!
# General position of curves and a link

In an oriented 3-manifold a closed union of countably many smooth curves is moved off a link with
a tube by an orientation preserving diffeomorphism.  For a knot and the components of a link this
is `Knot.Tube.exists_diffeomorph_core_mem_complement`.

## Main results

* `Knot.Tube.exists_diffeomorph_forall_mem_complement`: the diffeomorphism.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Curves are moved off a link.** -/
theorem exists_diffeomorph_forall_mem_complement [T2Space M] {m : ℕ} {K : Link (𝓡 3) M m}
    (T : Tube K) {ι : Type*} [Countable ι] {c : ι → ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i)) (hcl : IsClosed (⋃ i, range (c i)))
    (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧ ∀ i t, Ψ (c i t) ∈ K.complement := by
  have hπ := Real.two_pi_pos
  let e : Fin (m * 2) ≃ Fin m × Fin 2 := finProdFinEquiv.symm
  -- the two halves of a component and the parts of its tube around them
  let W : Fin 2 → Set (ℝ × ℂ) := ![Ioo (-Real.pi) Real.pi ×ˢ univ, Ioo 0 (2 * Real.pi) ×ˢ univ]
  let P : Fin 2 → Set (ℝ × ℂ) := ![Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) ×ˢ {0},
    Icc (Real.pi / 3) (5 * Real.pi / 3) ×ˢ {0}]
  have hW : ∀ j, IsOpen (W j) := fun j => by fin_cases j <;> exact isOpen_Ioo.prod isOpen_univ
  have hP : ∀ j, IsCompact (P j) := fun j => by
    fin_cases j <;> exact isCompact_Icc.prod isCompact_singleton
  have hPW : ∀ j, P j ⊆ W j := fun j => by
    fin_cases j <;> rintro ⟨t, w⟩ ⟨⟨h, h'⟩, -⟩ <;>
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only at h h' ⊢ <;> linarith
  have hPσ : ∀ j, P j ⊆ range fun t : ℝ => (t, (0 : ℂ)) := fun j => by
    fin_cases j <;> rintro ⟨t, w⟩ ⟨-, rfl⟩ <;> exact ⟨t, rfl⟩
  have hinj : ∀ i j, InjOn (T i) (W j) := fun i j => by
    fin_cases j <;> exact T.injOn_Ioo_prod_univ i (by linarith)
  obtain ⟨Φ, hΦ, hΦ0, -, hoff⟩ := Manifold.exists_isotopy_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) (N := (univ : Set M)) (n := m * 2)
    (q := fun j => T (e j).1) (W := fun j => W (e j).2) (L := fun j => P (e j).2)
    (σ := fun _ t => (t, 0)) (fun _ => hW _) (fun _ z _ => T.isLocalDiffeomorphAt_self _ z)
    (fun _ => hinj _ _) (fun _ => subset_univ _) (fun _ => hP _) (fun _ => hPW _)
    (fun _ => contDiff_id.prodMk contDiff_const) (fun _ => hPσ _) hcl (c := c)
    (D := fun _ => univ) (fun _ => isOpen_univ) (fun i => (hc i).contMDiffOn)
    (fun x hx => by simpa only [image_univ] using hx.1)
  have hoff' : ∀ i j, ∀ z ∈ P j, Φ 1 (T i z) ∉ ⋃ i, range (c i) := fun i j z hz => by
    have h := hoff (e.symm (i, j)) z
    simp only [e.apply_symm_apply] at h
    exact h hz
  have hmoved : ∀ i t, Φ 1 (K i t) ∉ ⋃ i, range (c i) := by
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

end Knot.Tube

end
