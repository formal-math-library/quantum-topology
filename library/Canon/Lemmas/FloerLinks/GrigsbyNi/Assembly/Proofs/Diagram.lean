/-
Lemmas only: diagrams of a closure serve every annular link with the same image.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.Reorient
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SphereCarrier

/-!
# Annular links with one image

Two annular links with the same image differ by a renumbering, reversals and changes of parameter,
and the changes of parameter are undone inside the image.  So the second link has a diagram with
the homology ranks of a diagram of the first.

## Main results

* `FloerLinks.GrigsbyNi.exists_reorient_annularIsotopic_of_carrier_eq`
* `FloerLinks.GrigsbyNi.exists_isDiagramOf_of_carrier_eq`
-/

noncomputable section

open Set Module Knot Diagram
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- **Annular links with one image are annularly isotopic after reversals.** -/
theorem exists_reorient_annularIsotopic_of_carrier_eq {m : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsAnnular)
    (h : L.carrier = L'.carrier) :
    ∃ ε : Fin m → Bool, (L.reorient ε).AnnularIsotopic L' := by
  obtain ⟨σ, hσ⟩ := Link.exists_perm_range_subset_of_carrier_eq L L' h
  choose φ hφ hφe using fun i =>
    Link.exists_contDiff_lift_of_range_subset (L.contDiff (σ i)) (L.periodic (σ i))
      (L.deriv_ne_zero (σ i)) (fun _ _ e => (L.injective e).2) (L'.contDiff i) (hσ i)
  set ε : Fin m → Bool := fun a => decide (deriv (φ (σ.symm a)) 0 < 0) with hε
  set M := (L.reorient ε).reindex σ with hM
  have hMv : ∀ i t, M i t = L (σ i) (Link.flip (ε (σ i)) t) := fun i t => by
    rw [hM, Link.reindex_apply, Link.reorient_apply]
  have hrange : ∀ i, range (L' i) ⊆ range (M i) := by
    rintro i _ ⟨t, rfl⟩
    exact ⟨Link.flip (ε (σ i)) (φ i t), by rw [hMv, Link.flip_flip, hφe]⟩
  have hd : ∀ i, HasDerivAt (L' i) (deriv (φ i) 0 • deriv (L (σ i)) (φ i 0)) 0 := fun i => by
    rw [show (L' i : ℝ → EuclideanSpace ℝ (Fin 3)) = L (σ i) ∘ φ i from funext (hφe i)]
    exact (((L.contDiff (σ i)).differentiable (by simp)) _).hasDerivAt.scomp 0
      (((hφ i).differentiable (by simp)) 0).hasDerivAt
  have hne : ∀ i, deriv (φ i) 0 ≠ 0 := fun i h0 => L'.deriv_ne_zero i 0 <| by
    rw [(hd i).deriv, h0, zero_smul]
  have hdir : ∀ i, ∃ s t, L' i s = M i t ∧ ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (M i) t :=
    fun i => by
    rcases lt_or_gt_of_ne (hne i) with hneg | hpos
    · have hMi : (M i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => L (σ i) (-t) := funext fun t => by
        rw [hMv]
        simp [hε, hneg, Link.flip]
      refine ⟨0, -φ i 0, ?_, -deriv (φ i) 0, neg_pos.2 hneg, ?_⟩
      · rw [hMi, hφe]
        simp
      · rw [hMi, deriv_comp_neg, (hd i).deriv]
        simp
    · have hMi : (M i : ℝ → EuclideanSpace ℝ (Fin 3)) = L (σ i) := funext fun t => by
        rw [hMv]
        simp [hε, hpos.le.not_gt, Link.flip]
      exact ⟨0, φ i 0, by rw [hMi, hφe], deriv (φ i) 0, hpos, by rw [hMi, (hd i).deriv]⟩
  choose ψ hψ hψpos hψper hψe using fun i =>
    Link.exists_reparam_of_range_subset (M.contDiff i) (M.periodic i) (M.deriv_ne_zero i)
      (fun _ _ e => (M.injective e).2) (L'.contDiff i) (L'.periodic i) (L'.deriv_ne_zero i)
      (fun _ _ e => (L'.injective e).2) (hrange i) (hdir i)
  set st := Real.smoothTransition with hst
  set g : ℝ → Fin m → ℝ → ℝ := fun u i t => (1 - st u) * t + st u * ψ i t with hg
  have hgd : ∀ u i, ContDiff ℝ ∞ (g u i) := fun u i =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hψ i))
  have hgpos : ∀ u i t, 0 < deriv (g u i) t := fun u i t => by
    have h1 : HasDerivAt (g u i) ((1 - st u) * 1 + st u * deriv (ψ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        (((hψ i).differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [h1.deriv]
    rcases (Real.smoothTransition.le_one u).lt_or_eq with hlt | he
    · nlinarith [Real.smoothTransition.nonneg u, hψpos i t]
    · rw [hst, he]
      linarith [hψpos i t]
  have hgper : ∀ u i t, g u i (t + 2 * Real.pi) = g u i t + 2 * Real.pi := fun u i t => by
    simp only [hg, hψper]
    ring
  refine ⟨ε, σ, fun u => M.reparam (g u) (hgd u) (hgpos u) (hgper u), fun i => ?_, ?_, ?_,
    fun u i t => ?_⟩
  · refine (M.contMDiff i).comp ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hψ i).comp contDiff_snd))).contMDiff
  · ext i t
    simp [hg, hst, hM]
  · ext i t
    simp [hg, hst, hψe i t]
  · rw [Link.reparam_apply, hMv]
    exact hL (σ i) _

/-- **A diagram serves every annular link with the same image**, up to the homology ranks. -/
theorem exists_isDiagramOf_of_carrier_eq {m : ℕ} {A : AnnularPD} {o : A.toPD.Orientation}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hA : A.IsDiagramOf o L) (hL : L.IsAnnular)
    (h : L.carrier = L'.carrier) :
    ∃ (A' : AnnularPD) (o' : A'.toPD.Orientation), A'.IsDiagramOf o' L' ∧
      ∀ (K : Type) [Field K] (d : ℤ), finrank K (KhovanovB.skhWeightPiece K A' d) =
        finrank K (KhovanovB.skhWeightPiece K A d) := by
  obtain ⟨ε, hiso⟩ := exists_reorient_annularIsotopic_of_carrier_eq hL h
  obtain ⟨A₁, o₁, ⟨K, P, hK, hP, hpres⟩, hrank⟩ := Seam.exists_isDiagramOf_reorient hA ε
  exact ⟨A₁, o₁, ⟨K, P, hiso.symm.trans hK, hP, hpres⟩, hrank⟩

end FloerLinks.GrigsbyNi

end
