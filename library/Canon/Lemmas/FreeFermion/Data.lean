import Canon.Lemmas.FreeFermion.Symm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Hamiltonians and pairs of Hamiltonians

Invertible Hermitian matrix functions on a space with involutions, equivariant for a representation
of symmetry data, and pairs of them agreeing on a subset, with sum, pullback and renaming of
indices.
-/

namespace FreeFermion

open Matrix

/-- A gapped Hamiltonian for the representation `R`: a continuous function to invertible Hermitian
matrices intertwining the generator `i` between `x` and `τ i x`. -/
structure IsHam {G : Symm} {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [TopologicalSpace X]
    (R : Rep G n) (τ : G.ι → C(X, X)) (H : X → Matrix n n ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous H
  /-- The values are Hermitian. -/
  herm : ∀ x, (H x).IsHermitian
  /-- The values are invertible. -/
  unit : ∀ x, IsUnit (H x)
  /-- The symmetry. -/
  equiv : ∀ i x, EquivAt R i (H x) (H (τ i x))

namespace IsHam

variable {G : Symm} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  {R : Rep G n} {S : Rep G m} {τ : G.ι → C(X, X)} {τ' : G.ι → C(X', X')} {H : X → Matrix n n ℂ}

/-- Pullback along an equivariant map. -/
lemma comp (h : IsHam R τ H) (f : C(X', X)) (hf : ∀ i x, f (τ' i x) = τ i (f x)) :
    IsHam R τ' fun x => H (f x) where
  continuous := h.continuous.comp f.continuous
  herm x := h.herm _
  unit x := h.unit _
  equiv i x := by rw [hf]; exact h.equiv i _

/-- Renaming the indices. -/
lemma reindex (h : IsHam R τ H) (e : m ≃ n) :
    IsHam (R.reindex e) τ fun x => (H x).submatrix e e where
  continuous := h.continuous.matrix_submatrix e e
  herm x := (h.herm x).submatrix e
  unit x := (isUnit_submatrix_equiv e e).2 (h.unit x)
  equiv i x := by
    have := congrArg (fun A => A.submatrix e e) (h.equiv i x)
    simp only [EquivAt, Rep.reindex, cj_submatrix, submatrix_mul_equiv] at this ⊢
    rw [this, submatrix_smul, Pi.smul_apply]; simp

/-- Direct sums. -/
lemma sum (h : IsHam R τ H) {K : X → Matrix m m ℂ} (k : IsHam S τ K) :
    IsHam (R.sum S) τ fun x => fromBlocks (H x) 0 0 (K x) where
  continuous := h.continuous.matrix_fromBlocks continuous_const continuous_const k.continuous
  herm x := (h.herm x).fromBlocks (by simp) (k.herm x)
  unit x := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
    exact ((isUnit_iff_isUnit_det _).1 (h.unit x)).mul ((isUnit_iff_isUnit_det _).1 (k.unit x))
  equiv i x := by
    simpa [EquivAt, Rep.sum, cj_fromBlocks, fromBlocks_multiply, fromBlocks_smul] using
      And.intro (h.equiv i x) (k.equiv i x)

/-- Transport along intertwining isometries. -/
lemma restrict (h : IsHam R τ H) (W : Matrix n m ℂ) (hW : Wᴴ * W = 1)
    (hU : ∀ i, W * S.U i = R.U i * cj (G.anti i) W) {K : X → Matrix m m ℂ}
    (hK : ∀ x, W * K x = H x * W) : IsHam S τ K where
  continuous := by
    rw [show K = fun x => Wᴴ * H x * W from funext fun x => eq_compression hW (hK x)]
    exact (continuous_const.matrix_mul h.continuous).matrix_mul continuous_const
  herm x := isHermitian_of_intertwine hW (hK x) (h.herm x)
  unit x := isUnit_of_intertwine hW (hK x) (h.unit x)
  equiv i x := (h.equiv i x).restrict hW (hU i) (hK x) (hK _)

end IsHam

/-- Two Hamiltonians for the same representation on `ℂ^n`, equal on `Y`. -/
structure Data (G : Symm) {X : Type} [TopologicalSpace X] (τ : G.ι → C(X, X)) (Y : Set X)
    (n : Type) [Fintype n] [DecidableEq n] where
  /-- The representation. -/
  rep : Rep G n
  /-- The Hamiltonian. -/
  H : X → Matrix n n ℂ
  /-- The reference Hamiltonian. -/
  H₀ : X → Matrix n n ℂ
  /-- The Hamiltonian is gapped and symmetric. -/
  ham : IsHam rep τ H
  /-- So is the reference. -/
  ham₀ : IsHam rep τ H₀
  /-- They agree on `Y`. -/
  eqOn : Set.EqOn H H₀ Y

namespace Data

variable {G : Symm} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {τ : G.ι → C(X, X)}
  {τ' : G.ι → C(X', X')} {Y : Set X} {Y' : Set X'} {n m : Type} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- Renaming the indices. -/
@[simps]
def reindex (d : Data G τ Y n) (e : m ≃ n) : Data G τ Y m where
  rep := d.rep.reindex e
  H x := (d.H x).submatrix e e
  H₀ x := (d.H₀ x).submatrix e e
  ham := d.ham.reindex e
  ham₀ := d.ham₀.reindex e
  eqOn x hx := by simp [d.eqOn hx]

/-- Direct sum. -/
@[simps]
def sum (d : Data G τ Y n) (d' : Data G τ Y m) : Data G τ Y (n ⊕ m) where
  rep := d.rep.sum d'.rep
  H x := fromBlocks (d.H x) 0 0 (d'.H x)
  H₀ x := fromBlocks (d.H₀ x) 0 0 (d'.H₀ x)
  ham := d.ham.sum d'.ham
  ham₀ := d.ham₀.sum d'.ham₀
  eqOn x hx := by simp [d.eqOn hx, d'.eqOn hx]

/-- An equivariant map of pairs of spaces. -/
structure IsMap (τ' : G.ι → C(X', X')) (Y' : Set X') (τ : G.ι → C(X, X)) (Y : Set X)
    (f : C(X', X)) : Prop where
  /-- Equivariance. -/
  comm : ∀ i x, f (τ' i x) = τ i (f x)
  /-- The subset goes into the subset. -/
  mapsTo : Set.MapsTo f Y' Y

/-- Pullback along an equivariant map of pairs. -/
@[simps]
def comap (d : Data G τ Y n) (f : C(X', X)) (hf : IsMap τ' Y' τ Y f) : Data G τ' Y' n where
  rep := d.rep
  H x := d.H (f x)
  H₀ x := d.H₀ (f x)
  ham := d.ham.comp f hf.comm
  ham₀ := d.ham₀.comp f hf.comm
  eqOn _ hx := d.eqOn (hf.mapsTo hx)

/-- The two Hamiltonians exchanged. -/
@[simps]
def swap (d : Data G τ Y n) : Data G τ Y n :=
  ⟨d.rep, d.H₀, d.H, d.ham₀, d.ham, d.eqOn.symm⟩

/-- Two pairs are isomorphic if a unitary intertwines the representations and both Hamiltonians. -/
structure IsIso (d : Data G τ Y n) (d' : Data G τ Y m) (W : Matrix n m ℂ) : Prop where
  /-- An isometry. -/
  isometry : Wᴴ * W = 1
  /-- A coisometry. -/
  coisometry : W * Wᴴ = 1
  /-- It intertwines the generators. -/
  rep : ∀ i, W * d'.rep.U i = d.rep.U i * cj (G.anti i) W
  /-- It intertwines the Hamiltonians. -/
  ham : ∀ x, W * d'.H x = d.H x * W
  /-- It intertwines the references. -/
  ham₀ : ∀ x, W * d'.H₀ x = d.H₀ x * W

/-- Isomorphisms compose. -/
lemma IsIso.trans {k : Type} [Fintype k] [DecidableEq k] {d : Data G τ Y n} {d' : Data G τ Y m}
    {d'' : Data G τ Y k} {W : Matrix n m ℂ} {V : Matrix m k ℂ} (h : IsIso d d' W)
    (h' : IsIso d' d'' V) : IsIso d d'' (W * V) where
  isometry := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h.isometry, Matrix.one_mul,
      h'.isometry]
  coisometry := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, h'.coisometry, Matrix.one_mul,
      h.coisometry]
  rep i := by
    rw [Matrix.mul_assoc, h'.rep, ← Matrix.mul_assoc, h.rep, cj_mul, Matrix.mul_assoc]
  ham x := by rw [Matrix.mul_assoc, h'.ham, ← Matrix.mul_assoc, h.ham, Matrix.mul_assoc]
  ham₀ x := by rw [Matrix.mul_assoc, h'.ham₀, ← Matrix.mul_assoc, h.ham₀, Matrix.mul_assoc]

/-- The inverse of an isomorphism. -/
lemma IsIso.symm {d : Data G τ Y n} {d' : Data G τ Y m} {W : Matrix n m ℂ} (h : IsIso d d' W) :
    IsIso d' d Wᴴ := by
  have key : ∀ {A : Matrix m m ℂ} {B : Matrix n n ℂ} {W' : Matrix n m ℂ}, W' * W'ᴴ = 1 →
      W * A = B * W' → Wᴴ * B = A * W'ᴴ := fun {A B W'} hc hh =>
    calc Wᴴ * B = Wᴴ * (B * W') * W'ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hc, Matrix.mul_one]
      _ = _ := by rw [← hh, ← Matrix.mul_assoc, h.isometry, Matrix.one_mul]
  refine ⟨by simpa using h.coisometry, by simpa using h.isometry, fun i => ?_,
    fun x => key h.coisometry (h.ham x), fun x => key h.coisometry (h.ham₀ x)⟩
  rw [cj_conjTranspose]
  exact key (by rw [← cj_conjTranspose, ← cj_mul, h.coisometry, cj_one]) (h.rep i)

/-- A renamed pair is isomorphic to the pair. -/
lemma isIso_reindex (d : Data G τ Y n) (e : m ≃ n) :
    IsIso d (d.reindex e) ((1 : Matrix n n ℂ).submatrix id e) where
  isometry := by
    rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.one_mul, submatrix_one_equiv]
  coisometry := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  rep i := by
    rw [cj_submatrix, cj_one]
    simp only [reindex_rep, Rep.reindex]
    rw [submatrix_mul_equiv, Matrix.one_mul]
    ext a b; simp [Matrix.mul_apply, Matrix.one_apply]
  ham x := by
    simp only [reindex_H]
    rw [submatrix_mul_equiv, Matrix.one_mul]
    ext a b; simp [Matrix.mul_apply, Matrix.one_apply]
  ham₀ x := by
    simp only [reindex_H₀]
    rw [submatrix_mul_equiv, Matrix.one_mul]
    ext a b; simp [Matrix.mul_apply, Matrix.one_apply]

end Data

end FreeFermion
