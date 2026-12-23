import Canon.Lemmas.FreeFermion.PointInvariant
import Canon.Lemmas.FreeFermion.FlatContinuous
import Canon.Lemmas.FreeFermion.Double
import Mathlib.Topology.Compactness.Compact

/-!
# Fields of projections

For symmetry data all of whose generators commute with the Hamiltonian, a symmetric field of
projections is the same as a flattened Hamiltonian. This file has the projection onto a subspace
of `ℂ^n`, its continuity, symmetric fields of projections, their isomorphisms, and the fact that
nearby fields are isomorphic.

## Main definitions

* `FreeFermion.projTo`: the orthogonal projection onto a subspace.
* `FreeFermion.ProjField`: a symmetric field of projections.
* `FreeFermion.ProjField.Iso`: an isomorphism of the ranges.
-/

namespace FreeFermion

open Matrix Filter
open scoped unitInterval Topology

variable {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-! ### Projections onto subspaces -/

omit [DecidableEq n] in
/-- The Gram matrix of injective columns is invertible. -/
theorem isUnit_gram {A : Matrix n k ℂ} (hA : ∀ v, A *ᵥ v = 0 → v = 0) : IsUnit (Aᴴ * A) :=
  isUnit_of_injective fun v hv => hA v <| by
    open ComplexOrder in
    refine dotProduct_star_self_eq_zero.1 ?_
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hv, dotProduct_zero]

/-- The projection onto the span of injective columns. -/
noncomputable def gramProj (A : Matrix n k ℂ) : Matrix n n ℂ := A * (Aᴴ * A)⁻¹ * Aᴴ

omit [DecidableEq n] in
theorem isHermitian_gramProj (A : Matrix n k ℂ) : (gramProj A).IsHermitian :=
  isHermitian_mul_mul_conjTranspose A (isHermitian_conjTranspose_mul_self A).inv

omit [DecidableEq n] in
theorem gramProj_mul_self {A : Matrix n k ℂ} (hA : ∀ v, A *ᵥ v = 0 → v = 0) :
    gramProj A * A = A := by
  rw [gramProj, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_gram hA)), Matrix.mul_one]

omit [DecidableEq n] in
theorem gramProj_idem {A : Matrix n k ℂ} (hA : ∀ v, A *ᵥ v = 0 → v = 0) :
    gramProj A * gramProj A = gramProj A := by
  conv_lhs => arg 2; rw [gramProj]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gramProj_mul_self hA]
  rfl

/-- An orthogonal projection onto `S`. -/
structure IsProjTo (P : Matrix n n ℂ) (S : Submodule ℂ (n → ℂ)) : Prop where
  /-- Hermitian. -/
  herm : P.IsHermitian
  /-- Idempotent. -/
  idem : P * P = P
  /-- The fixed vectors are the subspace. -/
  fixed : ∀ v, P *ᵥ v = v ↔ v ∈ S

namespace IsProjTo

variable {P Q : Matrix n n ℂ} {S : Submodule ℂ (n → ℂ)}

omit [DecidableEq n] in
theorem mulVec_mem (h : IsProjTo P S) (v : n → ℂ) : P *ᵥ v ∈ S :=
  (h.fixed _).1 (by rw [mulVec_mulVec, h.idem])

/-- Orthogonal projections onto the same subspace are equal. -/
theorem unique (h : IsProjTo P S) (h' : IsProjTo Q S) : P = Q := by
  have e : ∀ {A B : Matrix n n ℂ}, IsProjTo A S → IsProjTo B S → A * B = B := fun {A B} hA hB =>
    Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec]
      exact (hA.fixed _).2 (hB.mulVec_mem _)
  rw [← e h' h]
  calc Q * P = (P * Q)ᴴ := by rw [conjTranspose_mul, h.herm.eq, h'.herm.eq]
    _ = Q := by rw [e h h', h'.herm.eq]

end IsProjTo

omit [DecidableEq n] in
/-- The span of injective columns is the range of their projection. -/
theorem isProjTo_gramProj {A : Matrix n k ℂ} (hA : ∀ v, A *ᵥ v = 0 → v = 0) :
    IsProjTo (gramProj A) (LinearMap.range A.mulVecLin) := by
  refine ⟨isHermitian_gramProj A, gramProj_idem hA, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · exact ⟨((Aᴴ * A)⁻¹ * Aᴴ) *ᵥ v, by
      rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc]; exact hv⟩
  · rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, gramProj_mul_self hA]

omit [DecidableEq n] in
/-- Every subspace has an orthogonal projection. -/
theorem exists_isProjTo (S : Submodule ℂ (n → ℂ)) : ∃ P, IsProjTo P S := by
  classical
  let b := Module.finBasis ℂ S
  let A : Matrix n (Fin (Module.finrank ℂ S)) ℂ := Matrix.of fun i j => (b j : n → ℂ) i
  have hA : ∀ v, A *ᵥ v = S.subtype (b.equivFun.symm v) := fun v => by
    ext i
    simp [A, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
  have hinj : ∀ v, A *ᵥ v = 0 → v = 0 := fun v hv => by
    rw [hA] at hv
    exact b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext hv)
  have hr : LinearMap.range A.mulVecLin = S := by
    ext v
    refine ⟨fun ⟨w, hw⟩ => hw ▸ ?_, fun hv => ⟨b.equivFun ⟨v, hv⟩, ?_⟩⟩
    · rw [mulVecLin_apply, hA]; exact Subtype.property _
    · rw [mulVecLin_apply, hA, LinearEquiv.symm_apply_apply]; rfl
  exact ⟨_, hr ▸ isProjTo_gramProj hinj⟩

/-- The orthogonal projection onto a subspace. -/
noncomputable def projTo (S : Submodule ℂ (n → ℂ)) : Matrix n n ℂ := (exists_isProjTo S).choose

omit [DecidableEq n] in
theorem isProjTo_projTo (S : Submodule ℂ (n → ℂ)) : IsProjTo (projTo S) S :=
  (exists_isProjTo S).choose_spec

omit [DecidableEq n] in
/-- The projection onto continuously varying injective columns is continuous. -/
theorem continuousOn_gramProj {Z : Type*} [TopologicalSpace Z] {U : Set Z} {A : Z → Matrix n k ℂ}
    (hc : ContinuousOn A U) (hA : ∀ z ∈ U, ∀ v, A z *ᵥ v = 0 → v = 0) :
    ContinuousOn (fun z => gramProj (A z)) U := by
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  have hinv : Continuous fun z : U => ((A z)ᴴ * A z)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (x := z) (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
        (hc.matrix_conjTranspose.matrix_mul hc).continuousAt
    have hne : ((A z)ᴴ * A z).det ≠ 0 :=
      ((isUnit_iff_isUnit_det _).1 (isUnit_gram (hA z z.2))).ne_zero
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hne
  exact (hc.matrix_mul hinv).matrix_mul hc.matrix_conjTranspose

/-! ### Symmetric fields of projections -/

variable {G : Symm} {X : Type} [TopologicalSpace X]

/-- A continuous symmetric field of orthogonal projections. -/
structure ProjField (R : Rep G n) (τ : G.ι → C(X, X)) (P : X → Matrix n n ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous P
  /-- Hermitian. -/
  herm : ∀ x, (P x).IsHermitian
  /-- Idempotent. -/
  idem : ∀ x, P x * P x = P x
  /-- Symmetric. -/
  equiv : ∀ i x, R.U i * cj (G.anti i) (P x) = P (τ i x) * R.U i

namespace ProjField

variable {R : Rep G n} {S : Rep G m} {τ : G.ι → C(X, X)} {P : X → Matrix n n ℂ}
  {Q : X → Matrix m m ℂ}

/-- The flattened Hamiltonian of a field of projections. -/
theorem isHam (h : ProjField R τ P) (hc : ∀ i, G.c i = 1) :
    IsHam R τ fun x => (2 : ℂ) • P x - 1 := by
  refine ⟨(h.continuous.const_smul (2 : ℂ)).sub (continuous_const (y := (1 : Matrix n n ℂ))),
    fun x => ?_, fun x => ?_, fun i x => ?_⟩
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, (h.herm x).eq, conjTranspose_one]
    simp
  · have e : ((2 : ℂ) • P x - 1) * ((2 : ℂ) • P x - 1) = 1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_smul_comm, h.idem,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      module
    exact ⟨⟨_, _, e, e⟩, rfl⟩
  · rw [EquivAt, hc, sgn_one, one_smul, cj_sub, cj_one, Matrix.mul_sub, Matrix.mul_one, cj_smul,
      Matrix.mul_smul, h.equiv, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    cases G.anti i <;> simp [Complex.conj_ofNat]

/-- The constant Hamiltonian `-1`. -/
theorem isHam_neg_one (R : Rep G n) (τ : G.ι → C(X, X)) (hc : ∀ i, G.c i = 1) :
    IsHam R τ fun _ => (-1 : Matrix n n ℂ) :=
  ⟨continuous_const, fun _ => isHermitian_one.neg, fun _ => isUnit_one.neg, fun i _ => by
    rw [EquivAt, hc, sgn_one, one_smul, cj_neg, cj_one, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, Matrix.one_mul]⟩

/-- The pair of a field of projections and the empty field. -/
noncomputable def data (h : ProjField R τ P) (hc : ∀ i, G.c i = 1) : Data G τ (∅ : Set X) n where
  rep := R
  H x := (2 : ℂ) • P x - 1
  H₀ _ := -1
  ham := h.isHam hc
  ham₀ := isHam_neg_one R τ hc
  eqOn _ hx := hx.elim

/-- The sum of two fields of projections. -/
theorem sum (h : ProjField R τ P) (h' : ProjField S τ Q) :
    ProjField (R.sum S) τ fun x => fromBlocks (P x) 0 0 (Q x) where
  continuous := h.continuous.matrix_fromBlocks continuous_const continuous_const h'.continuous
  herm x := (h.herm x).fromBlocks (by simp) (h'.herm x)
  idem x := by simp [fromBlocks_multiply, h.idem, h'.idem]
  equiv i x := by simp [Rep.sum, cj_fromBlocks, fromBlocks_multiply, h.equiv, h'.equiv]

/-- The positive part of a Hamiltonian. -/
theorem of_isHam {H : X → Matrix n n ℂ} (h : IsHam R τ H) (hc : ∀ i, G.c i = 1) :
    ProjField R τ fun x => (1 / 2 : ℂ) • (flat (H x) + 1) where
  continuous := ((continuous_flat_comp h.continuous h.herm h.unit).add
    (continuous_const (y := (1 : Matrix n n ℂ)))).const_smul (1 / 2 : ℂ)
  herm x := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, (isHermitian_flat (h.herm x)).eq,
      conjTranspose_one]
    simp
  idem x := by
    rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      flat_mul_flat (h.herm x) (h.unit x), Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
    module
  equiv i x := by
    have := equivAt_flat (h.herm x) (h.herm _) (h.equiv i x)
    rw [EquivAt, hc, sgn_one, one_smul] at this
    rw [cj_smul, cj_add, cj_one, Matrix.mul_smul, Matrix.mul_add, this, Matrix.mul_one,
      Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
    cases G.anti i <;> simp [Complex.conj_ofNat]

/-- An isomorphism between the ranges of two fields of projections. -/
structure Iso (R : Rep G n) (S : Rep G m) (τ : G.ι → C(X, X)) (P : X → Matrix n n ℂ)
    (Q : X → Matrix m m ℂ) (A : X → Matrix m n ℂ) (B : X → Matrix n m ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous A
  /-- Continuity of the inverse. -/
  continuous_inv : Continuous B
  /-- It starts in the first range and ends in the second. -/
  range : ∀ x, Q x * A x = A x ∧ A x * P x = A x
  /-- So does the inverse, reversed. -/
  range_inv : ∀ x, P x * B x = B x ∧ B x * Q x = B x
  /-- A left inverse. -/
  left : ∀ x, B x * A x = P x
  /-- A right inverse. -/
  right : ∀ x, A x * B x = Q x
  /-- Symmetry. -/
  equiv : ∀ i x, S.U i * cj (G.anti i) (A x) = A (τ i x) * R.U i
  /-- Symmetry of the inverse. -/
  equiv_inv : ∀ i x, R.U i * cj (G.anti i) (B x) = B (τ i x) * S.U i

/-- The inverse of an isomorphism. -/
theorem Iso.symm {A : X → Matrix m n ℂ} {B : X → Matrix n m ℂ} (h : Iso R S τ P Q A B) :
    Iso S R τ Q P B A :=
  ⟨h.continuous_inv, h.continuous, h.range_inv, h.range, h.right, h.left, h.equiv_inv, h.equiv⟩

/-- Intertwining unitaries carry fields to isomorphic fields. -/
theorem iso_of_intertwine (h : ProjField R τ P) (h' : ProjField S τ Q) {W : Matrix n m ℂ}
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) (hU : ∀ i, W * S.U i = R.U i * cj (G.anti i) W)
    (hP : ∀ x, W * Q x = P x * W) :
    Iso S R τ Q P (fun x => P x * W) fun x => Q x * Wᴴ := by
  have hQ : ∀ x, Wᴴ * P x = Q x * Wᴴ := fun x => by
    calc Wᴴ * P x = Wᴴ * (P x * W) * Wᴴ := by
          rw [Matrix.mul_assoc Wᴴ (P x * W), Matrix.mul_assoc (P x), hW', Matrix.mul_one]
      _ = _ := by rw [← hP, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have hU' : ∀ i, Wᴴ * R.U i = S.U i * cj (G.anti i) Wᴴ := fun i => by
    calc Wᴴ * R.U i = Wᴴ * (R.U i * cj (G.anti i) W) * cj (G.anti i) Wᴴ := by
          rw [Matrix.mul_assoc Wᴴ (R.U i * _), Matrix.mul_assoc (R.U i), ← cj_mul, hW', cj_one,
            Matrix.mul_one]
      _ = _ := by rw [← hU, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  refine ⟨h.continuous.matrix_mul continuous_const, h'.continuous.matrix_mul continuous_const,
    fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [← Matrix.mul_assoc, h.idem]
  · rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, h.idem]
  · rw [← Matrix.mul_assoc, h'.idem]
  · rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, h'.idem]
  · rw [← hP x, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, h'.idem]
  · rw [← hQ x, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, h.idem]
  · rw [cj_mul, ← Matrix.mul_assoc, h.equiv, Matrix.mul_assoc, ← hU, Matrix.mul_assoc]
  · rw [cj_mul, ← Matrix.mul_assoc, h'.equiv, Matrix.mul_assoc, ← hU', Matrix.mul_assoc]

/-- Two fields are isomorphic if one plus the other's complement is invertible everywhere. -/
theorem iso_of_isUnit {Q : X → Matrix n n ℂ} (h : ProjField R τ P) (h' : ProjField R τ Q)
    (hu : ∀ x, IsUnit (Q x * P x + (1 - Q x) * (1 - P x))) :
    ∃ A B, Iso R R τ P Q A B := by
  set g := fun x => Q x * P x + (1 - Q x) * (1 - P x) with hg
  have hgc : Continuous g := (h'.continuous.matrix_mul h.continuous).add
    ((continuous_const.sub h'.continuous).matrix_mul (continuous_const.sub h.continuous))
  have hgP : ∀ x, g x * P x = Q x * P x ∧ Q x * g x = Q x * P x := fun x => by
    have e1 : (1 - P x) * P x = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, h.idem, sub_self]
    have e2 : Q x * (1 - Q x) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h'.idem, sub_self]
    simp only [hg]
    constructor
    · rw [Matrix.add_mul, Matrix.mul_assoc, h.idem, Matrix.mul_assoc, e1, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_add, ← Matrix.mul_assoc, h'.idem, ← Matrix.mul_assoc, e2, Matrix.zero_mul,
        add_zero]
  have hl : ∀ x, (g x)⁻¹ * g x = 1 := fun x =>
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hu x))
  have hr : ∀ x, g x * (g x)⁻¹ = 1 := fun x =>
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hu x))
  have hgi : Continuous fun x => (g x)⁻¹ := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 (hu x)).ne_zero)) hgc.continuousAt
  have hgU : ∀ i x, R.U i * cj (G.anti i) (g x) = g (τ i x) * R.U i := fun i x => by
    have e : ∀ {F : X → Matrix n n ℂ}, ProjField R τ F →
        R.U i * cj (G.anti i) (1 - F x) = (1 - F (τ i x)) * R.U i := fun hF => by
      rw [cj_sub, cj_one, Matrix.mul_sub, hF.equiv, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    simp only [hg]
    rw [cj_add, cj_mul, cj_mul, Matrix.mul_add, ← Matrix.mul_assoc, h'.equiv, Matrix.mul_assoc,
      h.equiv, ← Matrix.mul_assoc (R.U i), e h', Matrix.mul_assoc, e h, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hgiU : ∀ i x, R.U i * cj (G.anti i) (g x)⁻¹ = (g (τ i x))⁻¹ * R.U i := fun i x => by
    calc R.U i * cj (G.anti i) (g x)⁻¹
        = (g (τ i x))⁻¹ * (g (τ i x) * R.U i) * cj (G.anti i) (g x)⁻¹ := by
          rw [← Matrix.mul_assoc (g (τ i x))⁻¹, hl, Matrix.one_mul]
      _ = (g (τ i x))⁻¹ * R.U i * cj (G.anti i) (g x * (g x)⁻¹) := by
          rw [← hgU, cj_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr, cj_one, Matrix.mul_one]
  refine ⟨fun x => Q x * P x, fun x => P x * (g x)⁻¹ * Q x,
    h'.continuous.matrix_mul h.continuous,
    (h.continuous.matrix_mul hgi).matrix_mul h'.continuous, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩,
    fun x => ?_, fun x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [← Matrix.mul_assoc, h'.idem]
  · rw [Matrix.mul_assoc, h.idem]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.idem]
  · rw [Matrix.mul_assoc, h'.idem]
  · rw [Matrix.mul_assoc (P x * (g x)⁻¹), ← Matrix.mul_assoc (Q x), h'.idem, ← (hgP x).1,
      Matrix.mul_assoc (P x), ← Matrix.mul_assoc ((g x)⁻¹), hl, Matrix.one_mul, h.idem]
  · have e : Q x * P x * (P x * (g x)⁻¹ * Q x) = Q x * P x * (g x)⁻¹ * Q x := by
      simp only [← Matrix.mul_assoc, Matrix.mul_assoc (Q x) (P x) (P x), h.idem]
    rw [e, ← (hgP x).2, Matrix.mul_assoc (Q x), hr, Matrix.mul_one, h'.idem]
  · rw [cj_mul, ← Matrix.mul_assoc, h'.equiv, Matrix.mul_assoc, h.equiv, Matrix.mul_assoc]
  · rw [cj_mul, cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.equiv, Matrix.mul_assoc _ (R.U i),
      hgiU, ← Matrix.mul_assoc, Matrix.mul_assoc _ (R.U i), h'.equiv, ← Matrix.mul_assoc]

/-- Along a path of fields on a compact space nearby fields are isomorphic. -/
theorem eventually_iso [CompactSpace X] {P : I → X → Matrix n n ℂ}
    (hc : Continuous fun p : I × X => P p.1 p.2) (h : ∀ t, ProjField R τ (P t)) (s : I) :
    ∀ᶠ t in 𝓝 s, ∃ A B, Iso R R τ (P t) (P s) A B := by
  have ev : ∀ᶠ t in 𝓝 s, ∀ x ∈ (Set.univ : Set X),
      IsUnit (P s x * P t x + (1 - P s x) * (1 - P t x)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hs : Continuous fun p : I × X => P s p.2 :=
      (h s).continuous.comp continuous_snd
    have hF : Continuous fun p : I × X =>
        (P s p.2 * P p.1 p.2 + (1 - P s p.2) * (1 - P p.1 p.2)).det :=
      ((hs.matrix_mul hc).add
        ((continuous_const.sub hs).matrix_mul (continuous_const.sub hc))).matrix_det
    have h0 : (P s x * P s x + (1 - P s x) * (1 - P s x)).det ≠ 0 := by
      simp [Matrix.sub_mul, Matrix.mul_sub, (h s).idem]
    filter_upwards [(hF.tendsto (s, x)).eventually (isOpen_ne.mem_nhds h0)] with p hp
    exact (isUnit_iff_isUnit_det _).2 (Ne.isUnit hp)
  exact ev.mono fun t ht => iso_of_isUnit (h t) (h s) fun x => ht x trivial

end ProjField

end FreeFermion
