/-
The middle coefficient for a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Algebra

/-!
# Dimensions for a surface of genus two

The homology of the product of a surface of genus two with the circle is the sum of six common
generalised eigenspaces, which the degrees modulo eight turn.  So the dimension of each parity
depends on two of them only.

## Main results

* `InstantonKnot.finrank_jointEigenspace_inf_eq`: the degrees keep the dimensions.
* `InstantonKnot.finrank_eq_of_hasValues_two`: the dimensions of invariant subspaces.
-/

open Set Module InstantonFloer.Admissible
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The dimension of an invariant subspace is the sum of those of its generalised eigenspaces. -/
theorem finrank_eq_sum_inf_maxGenEigenspace {f : End ℂ V} {E : Submodule ℂ V}
    (hE : ∀ x ∈ E, f x ∈ E) {s : Finset ℂ} (hs : ∀ z, E ⊓ f.maxGenEigenspace z ≠ ⊥ → z ∈ s) :
    finrank ℂ E = ∑ z ∈ s, finrank ℂ ↥(E ⊓ f.maxGenEigenspace z) := by
  have h1 : iSupIndep fun z => E ⊓ f.maxGenEigenspace z :=
    f.independent_maxGenEigenspace.mono fun _ => inf_le_right
  have h2 : E = ⨆ z ∈ s, E ⊓ f.maxGenEigenspace z := by
    refine le_antisymm ?_ (iSup₂_le fun _ _ => inf_le_left)
    conv_lhs => rw [Submodule.eq_iSup_inf_genEigenspace ⊤ hE (End.iSup_maxGenEigenspace_eq_top f)]
    refine iSup_le fun z => ?_
    by_cases hz : E ⊓ f.maxGenEigenspace z = ⊥
    · exact hz.le.trans bot_le
    · exact le_iSup₂_of_le z (hs z hz) le_rfl
  have h3 (t : Finset ℂ) : finrank ℂ ↥(⨆ z ∈ t, E ⊓ f.maxGenEigenspace z) =
      ∑ z ∈ t, finrank ℂ ↥(E ⊓ f.maxGenEigenspace z) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert z t hz ih =>
      have h4 : Disjoint (E ⊓ f.maxGenEigenspace z) (⨆ w ∈ t, E ⊓ f.maxGenEigenspace w) :=
        h1.disjoint_biSup (y := t) hz
      have h5 := Submodule.finrank_sup_add_finrank_inf_eq (E ⊓ f.maxGenEigenspace z)
        (⨆ w ∈ t, E ⊓ f.maxGenEigenspace w)
      rw [h4.eq_bot, finrank_bot, add_zero] at h5
      rw [Finset.iSup_insert, h5, ih, Finset.sum_insert hz]
  exact (congrArg (fun S : Submodule ℂ V => finrank ℂ S) h2).trans (h3 s)

omit [FiniteDimensional ℂ V] in
/-- The degrees turn the common generalised eigenspaces. -/
private theorem apply_mem_jointEigenspace {R P : End ℂ V} {T : V ≃ₗ[ℂ] V}
    (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hT' : ∀ x, T (P x) = -P (T x)) {z p : ℂ} {x : V}
    (hx : x ∈ jointEigenspace R P z p) : T x ∈ jointEigenspace R P (-Complex.I * z) (-p) := by
  have h1 := mem_maxGenEigenspace_smul (-Complex.I) (apply_mem_maxGenEigenspace
    (a := (T : V →ₗ[ℂ] V)) (S := Complex.I • R) hT hx.1)
  have h2 := mem_maxGenEigenspace_smul (-1) (apply_mem_maxGenEigenspace
    (a := (T : V →ₗ[ℂ] V)) (S := -P) hT' hx.2)
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
  rw [neg_one_smul, neg_neg, neg_one_mul] at h2
  exact ⟨h1, h2⟩

/-- The degrees turn the common generalised eigenspaces in a subspace which they keep. -/
theorem finrank_jointEigenspace_inf_eq {R P : End ℂ V} {T : V ≃ₗ[ℂ] V}
    (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hT' : ∀ x, T (P x) = -P (T x)) {E : Submodule ℂ V}
    (hE : ∀ x ∈ E, T x ∈ E) (z p : ℂ) :
    finrank ℂ ↥(jointEigenspace R P (-Complex.I * z) (-p) ⊓ E) =
      finrank ℂ ↥(jointEigenspace R P z p ⊓ E) := by
  have hle (z p : ℂ) : finrank ℂ ↥(jointEigenspace R P z p ⊓ E) ≤
      finrank ℂ ↥(jointEigenspace R P (-Complex.I * z) (-p) ⊓ E) := by
    rw [← T.finrank_map_eq]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun x hx =>
      ⟨apply_mem_jointEigenspace hT hT' hx.1, hE x hx.2⟩)
  refine le_antisymm ((hle _ _).trans ((hle _ _).trans ((hle _ _).trans_eq ?_))) (hle z p)
  rw [neg_neg, neg_neg, show -Complex.I * (-Complex.I * (-Complex.I * (-Complex.I * z))) = z by
    linear_combination (Complex.I * Complex.I - 1) * z * Complex.I_mul_I]

/-- **Subspaces for a surface of genus two.**  A subspace that the operators and the degrees keep
has six parts, of two dimensions. -/
theorem finrank_eq_of_hasValues_two {R P : End ℂ V} (h : Commute R P) (hv : HasValues R P 2)
    {T : V ≃ₗ[ℂ] V} (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hT' : ∀ x, T (P x) = -P (T x))
    {E : Submodule ℂ V} (hR : ∀ x ∈ E, R x ∈ E) (hP : ∀ x ∈ E, P x ∈ E) (hE : ∀ x ∈ E, T x ∈ E) :
    finrank ℂ E = 2 * finrank ℂ ↥(jointEigenspace R P 0 2 ⊓ E) +
      4 * finrank ℂ ↥(jointEigenspace R P 2 2 ⊓ E) := by
  have h1 (p : ℂ) {s : Finset ℂ} (hs : ∀ z, jointEigenspace R P z p ≠ ⊥ → z ∈ s) :
      finrank ℂ ↥(E ⊓ End.maxGenEigenspace P p) =
        ∑ z ∈ s, finrank ℂ ↥(jointEigenspace R P z p ⊓ E) := by
    have h2 (z : ℂ) : E ⊓ End.maxGenEigenspace P p ⊓ End.maxGenEigenspace R z =
        jointEigenspace R P z p ⊓ E := by
      rw [jointEigenspace, inf_assoc, inf_comm, inf_comm (End.maxGenEigenspace P p)]
    rw [finrank_eq_sum_inf_maxGenEigenspace (f := R) (E := E ⊓ End.maxGenEigenspace P p) (s := s)
      (fun x hx => ⟨hR x hx.1, End.mapsTo_maxGenEigenspace_of_comm h.symm p hx.2⟩)
      fun z hz => hs z fun h3 => hz (by rw [h2, h3, bot_inf_eq])]
    exact Finset.sum_congr rfl fun z _ => by rw [h2]
  have hk {k : ℤ} (hk : |k| < (2 : ℕ)) : k = 0 ∨ k = 1 ∨ k = -1 := by
    rw [abs_lt] at hk
    omega
  have h2 := h1 2 (s := {0, 2, -2}) fun z hz => by
    obtain ⟨k, hk', ⟨rfl, -⟩ | ⟨-, h2⟩⟩ := hv z 2 hz
    · obtain rfl | rfl | rfl := hk hk' <;> simp
    · norm_num at h2
  have h3 := h1 (-2) (s := {0, -(2 * Complex.I), 2 * Complex.I}) fun z hz => by
    obtain ⟨k, hk', ⟨-, h3⟩ | ⟨rfl, -⟩⟩ := hv z (-2) hz
    · norm_num at h3
    · obtain rfl | rfl | rfl := hk hk' <;> simp
  have h4 := finrank_eq_sum_inf_maxGenEigenspace hP (s := {2, -2}) fun p hp => by
    obtain ⟨z, hz⟩ := exists_jointEigenspace_ne_bot h fun h4 => hp (by rw [h4, inf_bot_eq])
    obtain ⟨k, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hv z p hz <;> simp
  have h0 (f : ℂ → ℕ) : ∑ z ∈ {0, 2, -2}, f z = f 0 + (f 2 + f (-2)) ∧
      ∑ z ∈ {0, -(2 * Complex.I), 2 * Complex.I}, f z =
        f 0 + (f (-(2 * Complex.I)) + f (2 * Complex.I)) := by
    constructor <;> rw [Finset.sum_insert, Finset.sum_pair] <;> simp [Complex.ext_iff] <;> norm_num
  rw [Finset.sum_pair (by norm_num), h2, h3, (h0 _).1, (h0 _).2] at h4
  have h5 := finrank_jointEigenspace_inf_eq hT hT' hE
  have h6 := h5 0 2
  have h7 := h5 2 2
  have h8 := h5 (-(2 * Complex.I)) (-2)
  have h9 := h5 (-2) 2
  rw [mul_zero] at h6
  rw [neg_neg] at h8
  rw [show -Complex.I * 2 = -(2 * Complex.I) by ring] at h7
  rw [show -Complex.I * -(2 * Complex.I) = -2 by linear_combination 2 * Complex.I_mul_I] at h8
  rw [show -Complex.I * -2 = 2 * Complex.I by ring] at h9
  omega

end FurtherProofs.InstantonKnot
