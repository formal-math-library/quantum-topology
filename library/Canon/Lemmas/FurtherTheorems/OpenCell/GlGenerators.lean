/-
Generators of the general linear group over the complex numbers.
-/
import Canon.Lemmas.FurtherTheorems.OpenCell.GlPoints

/-!
# Generators of `GL_N`

The subgroups of the simple roots and of their opposites and the diagonal matrices with one entry
other than one generate `GL_N` over the complex numbers.

## Main result

* `FurtherTheorems.PuncturedSurface.OpenCell.generalLinearGroup_induction`: these generate `GL_N`.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius

namespace FurtherTheorems.PuncturedSurface.OpenCell

variable {N : ℕ}

/-- The diagonal matrices with unit entries. -/
def diagonalUnit {S : Type*} [CommRing S] : (Fin N → Sˣ) →* GL (Fin N) S :=
  (Units.map (Matrix.diagonalRingHom (Fin N) S).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : Fin N => S)).symm.toMonoidHom

/-- **The simple root subgroups and the coordinate tori generate `GL_N`.** -/
theorem generalLinearGroup_induction (Γ : Submonoid (GL (Fin N) ℂ))
    (hdiag : ∀ (i : Fin N) (s : ℂˣ) (g : GL (Fin N) ℂ),
      g.1 = Matrix.diagonal (Pi.mulSingle i (s : ℂ)) → g ∈ Γ)
    (he : ∀ (p : Fin (N - 1)) (s : ℂ) (g : GL (Fin N) ℂ),
      g.1 = Matrix.transvection (lowIndex N p) (highIndex N p) s → g ∈ Γ)
    (hf : ∀ (p : Fin (N - 1)) (s : ℂ) (g : GL (Fin N) ℂ),
      g.1 = Matrix.transvection (highIndex N p) (lowIndex N p) s → g ∈ Γ) (g : GL (Fin N) ℂ) :
    g ∈ Γ := by
  let P : Set (Matrix (Fin N) (Fin N) ℂ) := {A | ∃ g ∈ Γ, g.1 = A}
  have hmul : ∀ A ∈ P, ∀ B ∈ P, A * B ∈ P := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    exact ⟨g * h, mul_mem hg hh, rfl⟩
  have hP : ∀ {i j : Fin N} {s : ℂ}, i ≠ j → (∀ g : GL (Fin N) ℂ,
      g.1 = Matrix.transvection i j s → g ∈ Γ) → Matrix.transvection i j s ∈ P := fun hij h =>
    ⟨_, h (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection _ _ _)
      ((Matrix.det_transvection_of_ne _ _ hij _).trans_ne one_ne_zero)) rfl, rfl⟩
  have hne : ∀ p : Fin (N - 1), lowIndex N p ≠ highIndex N p := fun p => by simp [Fin.ext_iff]
  have hT : ∀ t : Fin N → ℂ, (∀ i, t i ≠ 0) → Matrix.diagonal t ∈ P := fun t ht => by
    have h : (fun i => Units.mk0 (t i) (ht i)) ∈ Γ.comap diagonalUnit :=
      Submonoid.pi_mem_of_mulSingle_mem _ fun i => hdiag i _ _ (congrArg Matrix.diagonal
        (funext fun k => Pi.apply_mulSingle (fun _ => Units.val) (fun _ => rfl) i _ k))
    exact ⟨_, h, rfl⟩
  have ht : ∀ (i j : Fin N) (s : ℂ),
      (Matrix.transvection i j s).transpose = Matrix.transvection j i s := fun i j s => by
    simp [Matrix.transvection]
  have hup : ∀ {i j : Fin N}, i < j → ∀ s, Matrix.transvection i j s ∈ P := fun hij s =>
    mem_of_blockTriangular P hmul hT (fun p s => hP (hne p) (he p s))
      (Matrix.blockTriangular_transvection hij.le s)
      (Matrix.det_transvection_of_ne _ _ hij.ne s ▸ isUnit_one)
  have hlow : ∀ {i j : Fin N}, j < i → ∀ s, Matrix.transvection i j s ∈ P := fun hij s =>
    ht _ _ s ▸ mem_of_blockTriangular {A | A.transpose ∈ P}
      (fun A hA B hB => Set.mem_ofPred.2 (Matrix.transpose_mul A B ▸ hmul _ hB _ hA))
      (fun t h => Set.mem_ofPred.2 (Matrix.diagonal_transpose t ▸ hT t h))
      (fun p s => Set.mem_ofPred.2 (ht _ _ s ▸ hP (hne p).symm (hf p s)))
      (Matrix.blockTriangular_transvection hij.le s)
      (Matrix.det_transvection_of_ne _ _ hij.ne s ▸ isUnit_one)
  obtain ⟨g', hg', h⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero (· ∈ P) g.1
    g.det_ne_zero (fun t ht => hT t fun i => by
      rw [Matrix.det_diagonal] at ht
      exact Finset.prod_ne_zero_iff.1 ht i (Finset.mem_univ i))
    (fun t => (lt_or_gt_of_ne t.hij).elim (fun h => hup h _) fun h => hlow h _)
    fun A B _ _ hA hB => hmul A hA B hB
  exact Units.ext h ▸ hg'

end FurtherTheorems.PuncturedSurface.OpenCell

end
