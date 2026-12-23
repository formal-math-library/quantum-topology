/-
Augmentations of the knot algebra of a mirror image.
-/
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.NgDGA.Markov
import Canon.Lemmas.NgDGA.Relabel

/-!
# Augmentations and mirror images

When the strands of a braid are numbered backwards, its twist becomes that of the mirror image,
conjugated by the half twist, and the weights for `U = V = 1` those of `μ⁻¹`.  So the knot algebra
of a knot with the variables `λ` and `μ` has an augmentation exactly when that of the mirror image
with the variables `λ` and `μ⁻¹` has one.

* `KnotContact.isAugmentablePoint_mirror_iff`
-/

noncomputable section

namespace KnotContact

open NgDGA Braid Matrix

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ]
  [Fintype κ]

/-- Augmentations carry over when the strands are renumbered and the weights scaled. -/
theorem Augmentable.relabel {w : Weight R ι} {w' : Weight R κ} {t : Twist R ι}
    (h : Augmentable w t) (e : ι ≃ κ) (c : R) (hα : ∀ i j, i ≠ j → w'.α (e i) (e j) = c * w.α i j)
    (hβ : ∀ i j, i ≠ j → w'.β (e i) (e j) = c * w.β i j) (hδ : w'.δ = c * w.δ)
    (hγ : w'.γ = c * w.γ) : Augmentable w' (t.relabel e) := by
  obtain ⟨ε, hε⟩ := h
  let F : CordAlg R ι →ₐ[R] CordAlg R κ := rename R (pairMap e)
  let G : CordAlg R κ →ₐ[R] CordAlg R ι := rename R (pairMap e.symm)
  have hGF (x : CordAlg R ι) : G (F x) = x := by
    have h : G.comp F = AlgHom.id R _ := by
      ext x
      simp [F, G, pairMap]
    exact DFunLike.congr_fun h x
  have hM (M : Matrix ι ι (CordAlg R ι)) :
      ((M.map F).submatrix e.symm e.symm).map (ε.comp G) = (M.map ε).submatrix e.symm e.symm := by
    ext i j
    simp [hGF]
  have hW {α : ι → ι → R} {α' : κ → κ → R} {δ δ' : R}
      (hα : ∀ i j, i ≠ j → α' (e i) (e j) = c * α i j) (hδ : δ' = c * δ) :
      (weighted α' δ' (FreeAlgebra.ι R)).map (ε.comp G) =
        c • ((weighted α δ (FreeAlgebra.ι R)).map ε).submatrix e.symm e.symm := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    by_cases hij : i = j
    · subst hij
      simp [hδ]
    · simp [weighted_ne _ _ _ hij, weighted_ne _ _ _ (e.injective.ne hij), hα i j hij, G, pairMap,
        mul_assoc]
  refine ⟨ε.comp G, ?_, ?_, ?_⟩
  · ext x
    have h := DFunLike.congr_fun hε.fix (G (FreeAlgebra.ι R x))
    simp only [AlgHom.comp_apply] at h
    simp only [Twist.relabel, Function.comp_apply, AlgHom.comp_apply]
    exact (congrArg ε (hGF _)).trans h
  · rw [Weight.mH, Weight.mA, hW hβ hγ, hW hα hδ, Twist.relabel, hM, Matrix.mul_smul,
      submatrix_mul_equiv, ← Weight.mH, ← Weight.mA, hε.left]
  · rw [Weight.mH, Weight.mA, hW hβ hγ, hW hα hδ, Twist.relabel, hM, Matrix.smul_mul,
      submatrix_mul_equiv, ← Weight.mH, ← Weight.mA, hε.right]

/-- When the strands are numbered backwards, the twist of a braid becomes that of the mirror image,
conjugated by the half twist. -/
theorem relabel_rev_braidTwist {n : ℕ} (β : BraidGroup n) :
    (braidTwist R n β : Twist R (Fin n)).relabel Fin.revPerm =
      braidTwist R n (garside n * BraidGroup.mirror n β * (garside n)⁻¹) := by
  have hσ (i : Fin (n - 1)) : garside n * BraidGroup.σ i * (garside n)⁻¹ = BraidGroup.σ i.rev := by
    rw [garside_mul_σ, mul_inv_cancel_right]
  induction β using braid_induction with
  | h1 => simp [Twist.relabel_one]
  | hmul a b ha hb =>
    rw [map_mul, Units.val_mul, Twist.relabel_mul, ha, hb, ← Units.val_mul, ← map_mul]
    congr 2
    simp [mul_assoc]
  | hσ i =>
    have h : garside n * BraidGroup.mirror n (BraidGroup.σ i) * (garside n)⁻¹ =
        (BraidGroup.σ i.rev)⁻¹ := by
      rw [BraidGroup.mirror_σ, ← hσ]
      group
    rw [h, braidTwist_σ, braidTwist_σ_inv, Twist.relabel_swapTwist]
    exact swapTwist_congr (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)) _ _
  | hσ' i =>
    have h : garside n * BraidGroup.mirror n (BraidGroup.σ i)⁻¹ * (garside n)⁻¹ =
        BraidGroup.σ i.rev := by
      rw [map_inv, BraidGroup.mirror_σ, inv_inv, hσ]
    rw [h, braidTwist_σ, braidTwist_σ_inv, Twist.relabel_swapTwist]
    exact swapTwist_congr (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)) _ _

/-- The exponent sum of the mirror image. -/
theorem exponentSum_mirror {n : ℕ} (β : BraidGroup n) :
    BraidGroup.exponentSum n (BraidGroup.mirror n β) = (BraidGroup.exponentSum n β)⁻¹ := by
  have h : (BraidGroup.exponentSum n).comp (BraidGroup.mirror n) = (BraidGroup.exponentSum n)⁻¹ :=
    BraidGroup.hom_ext fun i => by simp
  exact DFunLike.congr_fun h β

/-- For `U = V = 1` the mirror image has the same scaling by the longitude, with `μ⁻¹` for `μ`. -/
theorem longitudeScale_mirror {n : ℕ} (β : BraidGroup n) (lam μ : Rˣ) :
    longitudeScale lam μ⁻¹ 1 1 (BraidGroup.mirror n β) = longitudeScale lam μ 1 1 β := by
  ext i
  simp [longitudeScale, exponentSum_mirror]

/-- One direction of `isAugmentablePoint_mirror_iff`. -/
private theorem isAugmentablePoint_mirror {n : ℕ} {β : BraidGroup n}
    (hβ : ∀ x y, (BraidGroup.toPerm n β).SameCycle x y) {lam μ : Rˣ}
    (h : IsAugmentablePoint lam μ 1 1 β) :
    IsAugmentablePoint lam μ⁻¹ 1 1 (BraidGroup.mirror n β) := by
  have hlt {i j : Fin n} (hij : i ≠ j) : j < i ↔ ¬ i < j := by omega
  have h1 := Augmentable.relabel
    (w' := augWeight ((μ⁻¹ : Rˣ) : R) ((1 : Rˣ) : R) ((1 : Rˣ) : R) n) h Fin.revPerm
    (-((μ⁻¹ : Rˣ) : R))
    (fun i j hij => by by_cases h : i < j <;> simp [augWeight, h, hlt hij])
    (fun i j hij => by by_cases h : i < j <;> simp [augWeight, h, hlt hij])
    (by simp [augWeight, mul_sub]; ring) (by simp [augWeight, mul_sub]; ring)
  rw [Twist.relabel_mul, Twist.relabel_scaleTwist, relabel_rev_braidTwist] at h1
  have h2 := h1.conj_braid (garside n)
  rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul] at h2
  refine h2.of_prod_eq (by simpa using hβ) ?_
  rw [longitudeScale_mirror]
  exact (Equiv.prod_comp _ _).trans (Equiv.prod_comp (Equiv.symm Fin.revPerm) _)

/-- **Mirror images.**  The knot algebra of a braid that closes to a knot is augmentable at `λ`, `μ`
and `U = V = 1` exactly when that of the mirror image is at `λ`, `μ⁻¹` and `U = V = 1`. -/
theorem isAugmentablePoint_mirror_iff {n : ℕ} {β : BraidGroup n}
    (hβ : ∀ x y, (BraidGroup.toPerm n β).SameCycle x y) (lam μ : Rˣ) :
    IsAugmentablePoint lam μ⁻¹ 1 1 (BraidGroup.mirror n β) ↔ IsAugmentablePoint lam μ 1 1 β := by
  refine ⟨fun h => ?_, isAugmentablePoint_mirror hβ⟩
  have h' := isAugmentablePoint_mirror (by simpa using hβ) h
  simpa [BraidGroup.mirror_mirror] using h'

end KnotContact
