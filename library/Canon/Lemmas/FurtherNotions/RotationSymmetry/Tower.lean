import Canon.Lemmas.SymmetryType.SignKernel

/-!
# Stabilizations of symmetry types of rotations

If the matrices of a symmetry type have determinant one, so have those of all groups of a
stabilization: a matrix of determinant `-1` is, up to a rotation, one that fixes the first basis
vector, and so it would come from one dimension below. In dimension one a homomorphism to `O(1)` is
either onto or trivial; when it is trivial, the stabilizer of the auxiliary direction is the whole
kernel of the sign, and the inclusion of its Thom spectrum is a weak equivalence.

## Main results

* `FurtherNotions.RotationSymmetry.det_ρ_eq_one`: all matrices have determinant one.
* `FurtherNotions.RotationSymmetry.weakEquivalences_lowerToKernel`: in dimension one the inclusion of
  the stabilizer into the kernel of the sign is an equivalence.
-/

open Matrix CategoryTheory StiefelThom SymmetryType SymmetryType.Stabilization

namespace FurtherNotions.RotationSymmetry

/-- The reflection in the last coordinate has determinant `-1`. -/
theorem det_lastReflection (n : ℕ) :
    (lastReflection (n + 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = -1 := by
  refine (det_diagonal).trans ?_
  rw [Fin.prod_univ_castSucc]
  simp [Fin.is_lt, Nat.ne_of_lt]

section Determinant

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The matrices of a stabilization have determinant one if those of the symmetry type have. -/
theorem det_ρ_eq_one (hS : ∀ h, (S.ρ h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1) (k : ℕ) :
    ∀ g : T.group k, (T.ρ k g : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ).det = 1 := by
  induction k with
  | zero =>
    intro g
    obtain ⟨h, rfl⟩ := T.equiv.surjective g
    exact (congrArg (fun A : orthogonalGroup (Fin (m + 1)) ℝ => A.1.det) (T.ρ_equiv h)).trans (hS h)
  | succ k ih =>
    intro g
    have hg : (T.ρ (k + 1) g).1.det * (T.ρ (k + 1) g).1.det = 1 := by
      have h := congrArg Matrix.det ((mem_orthogonalGroup_iff _ ℝ).1 (T.ρ (k + 1) g).2)
      rwa [det_mul, det_transpose, det_one] at h
    refine (mul_self_eq_one_iff.1 hg).resolve_right fun hneg => ?_
    have e : m + k + 1 = m + 1 + k := by omega
    obtain ⟨A, hA⟩ : ∃ A : orthogonalGroup (Fin (m + 1 + k)) ℝ, A.1.det = -1 :=
      e ▸ ⟨lastReflection (m + k + 1), det_lastReflection (m + k)⟩
    let W := orthogonalGroup.succEmbedding (m + 1 + k) A
    obtain ⟨h, hh⟩ := T.exists_ρ_eq_of_det_eq_one (k + 1) (W * (T.ρ (k + 1) g)⁻¹) (by
      refine (det_mul _ _).trans ?_
      refine (congrArg₂ (· * ·) ((orthogonalGroup.det_succEmbedding A).trans hA)
        ((det_transpose (T.ρ (k + 1) g).1).trans hneg)).trans ?_
      norm_num)
    obtain ⟨x, ⟨-, hx⟩, -⟩ := T.existsUnique_incl_eq k (h * g) A (by
      rw [map_mul, hh, inv_mul_cancel_right])
    have := ih x
    rw [hx, hA] at this
    norm_num at this

end Determinant

section DimensionOne

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (0 + 1) H}

/-- In dimension one the homomorphism to `O(1)` is onto or its matrices have determinant one. -/
theorem det_eq_one_of_not_surjective (hS : ¬ Function.Surjective S.ρ) (h : H) :
    (S.ρ h : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ).det = 1 := by
  have hd : ∀ A : orthogonalGroup (Fin (0 + 1)) ℝ, A.1.det = 1 ∨ A.1.det = -1 := fun A => by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff _ ℝ).1 A.2)
    rw [det_mul, det_transpose, det_one] at h
    exact mul_self_eq_one_iff.1 h
  have he : ∀ A B : orthogonalGroup (Fin (0 + 1)) ℝ, A.1.det = B.1.det → A = B := fun A B h => by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
    exact (det_fin_one A.1).symm.trans (h.trans (det_fin_one B.1))
  refine (hd _).resolve_right fun hneg => hS fun A => ?_
  rcases hd A with hA | hA
  · exact ⟨1, he _ _ ((congrArg (fun B : orthogonalGroup (Fin (0 + 1)) ℝ => B.1.det)
      (map_one S.ρ)).trans (det_one.trans hA.symm))⟩
  · exact ⟨h, he _ _ (hneg.trans hA.symm)⟩

variable (T : S.Stabilization) (hS : ∀ h, (S.ρ h : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ).det = 1)
include hS

/-- For rotations in dimension one the matrix of an element of the kernel of the sign is `1`. -/
theorem extendedHom_snd_eq_one (g : T.signKernel 0) : (T.extendedHom 0 g.1).2 = 1 := by
  have h := det_ρ_eq_one T hS 3 (T.extendedFst 0 g.1)
  have hg : (T.extendedHom 0 g.1).1 = 1 := g.2
  rw [T.ρ_extendedFst, coe_signBlock] at h
  have h' := (det_blockDiagThree _ _).symm.trans h
  rw [hg, Units.val_one, Int.cast_one, one_pow, mul_one] at h'
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
  exact (det_fin_one _).symm.trans (h'.trans (one_apply_eq _).symm)

/-- For rotations in dimension one the kernel of the sign is the stabilizer of the auxiliary
direction. -/
def kernelToLower : T.signKernel 0 →ₜ* T.lowerGroup 0 where
  toFun g := ⟨g.1, g.2, by
    rw [extendedHom_snd_eq_one T hS g]
    exact supportedBelow_one _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- For rotations in dimension one the inclusion of the Thom spectrum of the stabilizer of the
auxiliary direction into that of the kernel of the sign is a weak equivalence. -/
theorem weakEquivalences_lowerToKernel :
    SequentialSpectrum.weakEquivalences (T.lowerToKernel 0) := by
  let G := T.lowerGroup 0
  let i := (T.lowerKernelIncl 0).toMonoidHom
  let r := (kernelToLower T hS).toMonoidHom
  let ρ₁ : G →* orthogonalGroup (Fin (0 + 1 + 0)) ℝ := (T.signKernelRep 0).toMonoidHom.comp i
  have h : 0 + 0 ≤ 0 + 1 + 0 := by omega
  let A := spectrumExtend (P := MilnorJoin G) (φ := MonoidHom.id G) (ρ' := ρ₁) true h
    (T.coe_signKernelRep_lowerKernelIncl 0) (f := id) (fun _ _ => rfl) continuous_id
  let B := spectrumMap (n := 0 + 1 + 0) (P := MilnorJoin G) (P' := MilnorJoin (T.signKernel 0))
    (φ := i) (ρ := ρ₁) (ρ' := (T.signKernelRep 0).toMonoidHom) (fun _ => rfl)
    (f := MilnorJoin.mapFun i) (fun γ p => MilnorJoin.mapFun_smul i γ p)
    (MilnorJoin.continuous_mapFun (T.lowerKernelIncl 0).continuous_toFun) true
  have hA : SequentialSpectrum.weakEquivalences A :=
    weakEquivalences_spectrumExtend_id (by omega) h (T.coe_signKernelRep_lowerKernelIncl 0)
  have hB : SequentialSpectrum.weakEquivalences B :=
    weakEquivalences_spectrumMap_of_join (MonoidHom.id G) (fun _ _ => rfl) (MonoidHom.id _)
      (fun _ _ => rfl) (φ := i) (ψ := r) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun γ p => MilnorJoin.mapFun_smul i γ p)
      (MilnorJoin.continuous_mapFun (T.lowerKernelIncl 0).continuous_toFun)
      (g := MilnorJoin.mapFun r) (fun γ p => MilnorJoin.mapFun_smul r γ p)
      (MilnorJoin.continuous_mapFun (kernelToLower T hS).continuous_toFun) true
  have e : T.lowerToKernel 0 = A ≫ B := SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [e]
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _ hA hB

end DimensionOne

end FurtherNotions.RotationSymmetry
