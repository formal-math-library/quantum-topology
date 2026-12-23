/-
Gaussian elimination in the complex of the pieces of a graded differential module.
-/
import Canon.Lemmas.Homology.MatchingSplitting
import Canon.Lemmas.Homology.Pieces
import Canon.Published.Homology.EliminationEquiv
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Gaussian elimination in a complex of pieces

Let `M` be a module with an endomorphism `d` and a cancellation in the sense of
`MatchingSplitting.IsCancellation`: two projections `pU`, `pV` and an inverse `ψ` of the block of
`d` from the part `U` to the part `V`.  If these maps respect a grading of `M` by pieces `P i`,
then they give a Gaussian elimination, in the sense of `Published.Homology.GaussianElimination`,
on the cochain complex of the pieces.  This file constructs it and computes its homotopy
equivalence and the differential that it leaves.

## Main definitions and results

* `Published.Links.PieceElimination.elimination`: the Gaussian elimination.
* `Published.Links.PieceElimination.homotopyEquiv_hom_apply`: the map to the complex that remains
  sends `x` to the component of `x - d (ψ x)` in the third part.
* `Published.Links.PieceElimination.homotopyEquiv_inv_apply`: the map back sends `w` to
  `w - ψ (d w)`.
* `Published.Links.PieceElimination.reducedComplex_d_apply`: the differential that remains sends
  `w` to the component of `d (w - ψ (d w))` in the third part.
-/

open CategoryTheory Limits MatchingSplitting ModuleComplex

noncomputable section

namespace Published.Links.PieceElimination

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The elements of the piece `P i` that the projection `p` fixes. -/
def part (P : ℤ → Submodule R M) (p : M →ₗ[R] M) (i : ℤ) : Submodule R M :=
  P i ⊓ LinearMap.eqLocus p LinearMap.id

section Parts

variable {P : ℤ → Submodule R M} {p q : M →ₗ[R] M} {i : ℤ}

/-- The inclusion of the elements fixed by `p` into the piece `P i`. -/
def partIncl (P : ℤ → Submodule R M) (p : M →ₗ[R] M) (i : ℤ) :
    ModuleCat.of R (part P p i) ⟶ ModuleCat.of R (P i) :=
  ModuleCat.ofHom (Submodule.inclusion inf_le_left)

/-- The projection `p`, from the piece `P i` onto the elements that `p` fixes. -/
def partProj (hp : ∀ i, ∀ x ∈ P i, p x ∈ P i) (hpp : ∀ x, p (p x) = p x) (i : ℤ) :
    ModuleCat.of R (P i) ⟶ ModuleCat.of R (part P p i) :=
  ModuleCat.ofHom ((p ∘ₗ (P i).subtype).codRestrict _ fun x => ⟨hp i x x.2, hpp x⟩)

theorem partIncl_partProj (hp : ∀ i, ∀ x ∈ P i, p x ∈ P i) (hpp : ∀ x, p (p x) = p x) (i : ℤ) :
    partIncl P p i ≫ partProj hp hpp i = 𝟙 _ := by
  ext x
  exact x.2.2

theorem partIncl_partProj_of_eq_zero (hq : ∀ i, ∀ x ∈ P i, q x ∈ P i)
    (hqq : ∀ x, q (q x) = q x) (h : ∀ x, q (p x) = 0) (i : ℤ) :
    partIncl P p i ≫ partProj hq hqq i = 0 := by
  ext x
  exact (congrArg q x.2.2.symm).trans (h x)

end Parts

section Elimination

variable {P : ℤ → Submodule R M} {d pU pV ψ p₁ p₂ : M →ₗ[R] M}
  (h : IsCancellation d pU pV ψ) (hg : IsGraded P d pU pV ψ p₁ p₂)

/-- The complex of the pieces of a module with a graded cancellation. -/
abbrev pieces : CochainComplex (ModuleCat.{v} R) ℤ :=
  ofPieces d P hg.d_mem fun _ x _ => h.sq x

include h in
theorem pW_pV (x : M) : pW pU pV (pV x) = 0 := by
  rw [pW_apply, h.pU_pV, h.idemV, sub_zero, sub_self]

/-- The splitting of a piece into the parts `U`, `V` and `W` of a cancellation. -/
def split (i : ℤ) : ModuleCat.of R (P i) ≅ ModuleCat.of R (part P pU i) ⊞
    ModuleCat.of R (part P pV i) ⊞ ModuleCat.of R (part P (pW pU pV) i) where
  hom := biprod.lift (partProj hg.pU_mem h.idemU i)
    (biprod.lift (partProj hg.pV_mem h.idemV i) (partProj (fun i _ => hg.pW_mem i) h.pW_pW i))
  inv := biprod.desc (partIncl P pU i) (biprod.desc (partIncl P pV i) (partIncl P (pW pU pV) i))
  hom_inv_id := by
    rw [biprod.lift_desc, biprod.lift_desc]
    ext x
    change pU x.1 + (pV x.1 + pW pU pV x.1) = x.1
    rw [pW_apply]
    abel
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ (biprod.hom_ext' _ _ ?_ ?_)
    · refine biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_)
      · simp [partIncl_partProj]
      · simp [partIncl_partProj_of_eq_zero _ _ h.pV_pU]
      · simp [partIncl_partProj_of_eq_zero _ _ h.pW_pU]
    · refine biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_)
      · simp [partIncl_partProj_of_eq_zero _ _ h.pU_pV]
      · simp [partIncl_partProj]
      · simp [partIncl_partProj_of_eq_zero _ _ (pW_pV h)]
    · refine biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_)
      · simp [partIncl_partProj_of_eq_zero _ _ h.pU_pW]
      · simp [partIncl_partProj_of_eq_zero _ _ h.pV_pW]
      · simp [partIncl_partProj]

/-- The inverse `ψ` of the block of `d`, from the part `V` of a piece to the part `U` of the piece
before. -/
def backward {i j : ℤ} (hij : i + 1 = j) :
    ModuleCat.of R (part P pV j) ⟶ ModuleCat.of R (part P pU i) :=
  ModuleCat.ofHom ((ψ ∘ₗ (part P pV j).subtype).codRestrict _ fun x =>
    ⟨hg.ψ_mem i x (hij ▸ x.2.1), h.ψ_mem x⟩)

/-- The component of the differential from the part `U` of one piece to the part `V` of the
next. -/
def forward (i j : ℤ) : ModuleCat.of R (part P pU i) ⟶ ModuleCat.of R (part P pV j) :=
  partIncl P pU i ≫ ModuleCat.ofHom (pieceMap d P hg.d_mem i j) ≫ partProj hg.pV_mem h.idemV j

theorem forward_eq (i j : ℤ) : biprod.inl ≫ (split h hg i).inv ≫
    ModuleCat.ofHom (pieceMap d P hg.d_mem i j) ≫ (split h hg j).hom ≫ biprod.snd ≫ biprod.fst =
      forward h hg i j := by
  simp [split, forward]

theorem forward_backward {i j : ℤ} (hij : i + 1 = j) :
    forward h hg i j ≫ backward h hg hij = 𝟙 _ := by
  ext x
  change ψ (pV (pieceMap d P hg.d_mem i j _ : P j).1) = x.1
  rw [pieceMap_apply _ _ _ hij, h.ψ_pV]
  exact (congrArg (fun y => ψ (d y)) x.2.2.symm).trans ((h.ψ_d x.1).trans x.2.2)

theorem backward_forward {i j : ℤ} (hij : i + 1 = j) :
    backward h hg hij ≫ forward h hg i j = 𝟙 _ := by
  ext x
  change pV (pieceMap d P hg.d_mem i j _ : P j).1 = x.1
  rw [pieceMap_apply _ _ _ hij]
  exact (h.d_ψ x.1).trans x.2.2

/-- **The Gaussian elimination of a graded cancellation**, on the complex of the pieces of the
module: the elements of the part `U` cancel against those of the part `V`. -/
def elimination : Published.Homology.GaussianElimination (pieces h hg) where
  source i := ModuleCat.of R (part P pU i)
  target i := ModuleCat.of R (part P pV i)
  rest i := ModuleCat.of R (part P (pW pU pV) i)
  split := split h hg
  isIso i j hij := ⟨backward h hg hij,
    (congrArg (· ≫ _) (forward_eq h hg i j)).trans (forward_backward h hg hij),
    (congrArg (_ ≫ ·) (forward_eq h hg i j)).trans (backward_forward h hg hij)⟩
  isZero_source i hi := (hi (i + 1) rfl).elim
  isZero_target j hj := (hj (j - 1) (sub_add_cancel j 1)).elim

theorem elimination_phiInv {i j : ℤ} (hij : i + 1 = j) :
    (elimination h hg).phiInv i j = backward h hg hij := by
  have h1 : (elimination h hg).phi i j = forward h hg i j := forward_eq h hg i j
  have h2 : IsIso ((elimination h hg).phi i j) := (elimination h hg).isIso i j hij
  rw [Published.Homology.GaussianElimination.phiInv, dif_pos h2]
  exact IsIso.inv_eq_of_hom_inv_id (by rw [h1]; exact forward_backward h hg hij)

theorem elimination_projRest (i : ℤ) : (elimination h hg).projRest i =
    partProj (fun i _ => hg.pW_mem i) h.pW_pW i := by
  change (split h hg i).hom ≫ biprod.snd ≫ biprod.snd = _
  simp [split]

theorem elimination_projTarget (i : ℤ) :
    (elimination h hg).projTarget i = partProj hg.pV_mem h.idemV i := by
  change (split h hg i).hom ≫ biprod.snd ≫ biprod.fst = _
  simp [split]

theorem elimination_inclRest (i : ℤ) :
    (elimination h hg).inclRest i = partIncl P (pW pU pV) i := by
  change biprod.inr ≫ biprod.inr ≫ (split h hg i).inv = _
  simp [split]

theorem elimination_inclSource (i : ℤ) :
    (elimination h hg).inclSource i = partIncl P pU i := by
  change biprod.inl ≫ (split h hg i).inv = _
  simp [split]

/-- **The map to the complex that remains** sends `x` to the component of `x - d (ψ x)` in the
third part. -/
theorem homotopyEquiv_hom_apply (i : ℤ) (x : P i) :
    (part P (pW pU pV) i).subtype (((elimination h hg).homotopyEquiv.hom.f i).hom x) =
      pW pU pV (x.1 - d (ψ x.1)) := by
  have hi : i - 1 + 1 = i := sub_add_cancel i 1
  have h1 := (elimination h hg).contraction_proj (i := i - 1) (j := i) hi
  rw [elimination_phiInv h hg hi, Published.Homology.GaussianElimination.mu_eq,
    elimination_projRest, elimination_projTarget, elimination_inclSource] at h1
  have h2 := congrArg (fun f => (part P (pW pU pV) i).subtype (f.hom x)) h1
  refine h2.trans ((congrArg (fun y => pW pU pV x.1 - pW pU pV y)
    (pieceMap_apply d P hg.d_mem hi ⟨ψ (pV x.1), hg.ψ_mem' i (hg.pV_mem i _ x.2)⟩)).trans ?_)
  rw [map_sub]
  exact congrArg (fun y => pW pU pV x.1 - pW pU pV (d y)) (h.ψ_pV x.1)

/-- **The map from the complex that remains** sends `w` to `w - ψ (d w)`. -/
theorem homotopyEquiv_inv_apply (i : ℤ) (w : part P (pW pU pV) i) :
    (P i).subtype (((elimination h hg).homotopyEquiv.inv.f i).hom w) = w.1 - ψ (d w.1) := by
  have h1 := (elimination h hg).contraction_incl (i := i) (j := i + 1) rfl
  rw [elimination_phiInv h hg rfl, Published.Homology.GaussianElimination.lam_eq,
    elimination_projTarget, elimination_inclRest, elimination_inclSource] at h1
  have h2 := congrArg (fun f => (P i).subtype (f.hom w)) h1
  refine h2.trans ((congrArg (fun y => w.1 - ψ (pV y))
    (pieceMap_apply d P hg.d_mem rfl ⟨w.1, w.2.1⟩)).trans ?_)
  rw [h.ψ_pV]

/-- **The differential that remains** sends `w` to the component of `d (w - ψ (d w))` in the third
part. -/
theorem reducedComplex_d_apply {i j : ℤ} (hij : i + 1 = j) (w : part P (pW pU pV) i) :
    (part P (pW pU pV) j).subtype (((elimination h hg).reducedComplex.d i j).hom w) =
      pW pU pV (d (w.1 - ψ (d w.1))) := by
  have h1 := congrArg (fun f => (part P (pW pU pV) j).subtype (f.hom w))
    ((elimination h hg).contraction_diff i j)
  refine h1.symm.trans ((homotopyEquiv_hom_apply h hg j (((pieces h hg).d i j).hom
    (((elimination h hg).homotopyEquiv.inv.f i).hom w))).trans ?_)
  have h2 := (ofPieces_d_apply d P hg.d_mem (fun _ x _ => h.sq x) hij
    (((elimination h hg).homotopyEquiv.inv.f i).hom w)).trans
      (congrArg d (homotopyEquiv_inv_apply h hg i w))
  have h3 : ψ (d (w.1 - ψ (d w.1))) = 0 := by
    rw [← h.ψ_pV, map_sub, map_sub, h.d_ψ, sub_self, map_zero]
  refine (congrArg (fun y => pW pU pV (y - d (ψ y))) h2).trans ?_
  simp only [h3, map_zero, sub_zero]

end Elimination

end Published.Links.PieceElimination
