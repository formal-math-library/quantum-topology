/-
Invariant mixed tensors of the special linear group.
-/
import Canon.Lemmas.InvariantTheory.SpecialLinearInvariants
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Invariant mixed tensors of the special linear group

A tensor with the places `ι` upstairs and `κ` downstairs, `card ι = card κ + k N`, becomes an
endomorphism of the tensor power indexed by `ι` on multiplying by `k` determinant tensors, and
the special linear group then acts by conjugation.  So by Schur–Weyl duality an invariant one is
a combination of the tensors that join the places of `κ` to places of `ι` and put determinants on
the others, also modulo a stable subspace.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_mixedVolume_lift`: the first fundamental theorem,
  modulo a subspace.
-/

namespace GarsideBaxter.MooreTachikawa

open Matrix Function InvariantTheory
open scoped ComplexOrder

variable {N k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The tensor joining the places of `κ` to places of `ι`, with determinants on the others. -/
noncomputable def mixedVolume (e : κ ⊕ Fin k × Fin N ≃ ι) :
    Matrix (ι → Fin N) (κ → Fin N) ℂ :=
  of fun i j => (if i ∘ e ∘ Sum.inl = j then 1 else 0) *
    volumePower (Equiv.refl (Fin k × Fin N)) (i ∘ e ∘ Sum.inr)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Splitting the places along an equivalence. -/
theorem sum_split (e : κ ⊕ Fin k × Fin N ≃ ι) [Fintype (ι → Fin N)] [Fintype (κ → Fin N)]
    (F : (κ → Fin N) → (Fin k × Fin N → Fin N) → ℂ) :
    ∑ i : ι → Fin N, F (i ∘ e ∘ Sum.inl) (i ∘ e ∘ Sum.inr) = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow κ _ _)) _ _ fun i => rfl

/-- The tensor powers pass through the mixed tensors up to powers of the determinant. -/
theorem piPower_mul_mixedVolume (e : κ ⊕ Fin k × Fin N ≃ ι) (g : Matrix (Fin N) (Fin N) ℂ) :
    piPower ι g * mixedVolume e = g.det ^ k • (mixedVolume e * piPower κ g) := by
  ext i j
  have hv : ∑ b, (∏ p, g (i (e (.inr p))) (b p)) * volumePower (Equiv.refl (Fin k × Fin N)) b =
      g.det ^ k * volumePower (Equiv.refl (Fin k × Fin N)) (i ∘ e ∘ Sum.inr) := by
    have h := congrFun (volumePower_vecMul (Equiv.refl (Fin k × Fin N)) gᵀ) (i ∘ e ∘ Sum.inr)
    simpa [vecMul, dotProduct, piPower, piProd, mul_comm] using h
  have hl : (piPower ι g * mixedVolume e) i j =
      (∏ x, g (i (e (.inl x))) (j x)) *
        ∑ b, (∏ p, g (i (e (.inr p))) (b p)) * volumePower (Equiv.refl (Fin k × Fin N)) b := by
    rw [mul_apply, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i' _ => ?_).trans ((sum_split e fun a b =>
      (if a = j then 1 else 0) * ((∏ x, g (i (e (.inl x))) (a x)) *
        ((∏ p, g (i (e (.inr p))) (b p)) *
          volumePower (Equiv.refl (Fin k × Fin N)) b))).trans ?_)
    · simp only [piPower, piProd, mixedVolume, of_apply]
      rw [← e.prod_comp, Fintype.prod_sum_type]
      simp only [Function.comp_apply]
      ring
    · simp
  rw [hl, hv, Matrix.smul_apply, mul_apply, Finset.sum_eq_single (i ∘ e ∘ Sum.inl)
    (fun a _ ha => by simp [mixedVolume, Ne.symm ha]) (by simp)]
  simp only [mixedVolume, piPower, piProd, of_apply, if_true, one_mul, smul_eq_mul,
    Function.comp_apply]
  ring

/-- The mixed tensors have orthogonal columns of one positive length. -/
theorem transpose_mul_mixedVolume (e : κ ⊕ Fin k × Fin N ≃ ι) :
    (mixedVolume e)ᵀ * mixedVolume e =
      (volumePower (Equiv.refl (Fin k × Fin N)) ⬝ᵥ volumePower (Equiv.refl _)) • 1 := by
  ext a b
  rw [mul_apply]
  simp only [transpose_apply, mixedVolume, of_apply]
  refine (sum_split e fun u w => (if u = a then (1 : ℂ) else 0) * volumePower (Equiv.refl _) w *
    ((if u = b then 1 else 0) * volumePower (Equiv.refl _) w)).trans ?_
  by_cases h : a = b
  · subst h; simp [dotProduct]
  · simp only [Matrix.smul_apply, one_apply_ne h, smul_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u = a <;> simp [hu, h]

/-- The determinant tensors have positive length. -/
theorem volumePower_dotProduct_ne_zero :
    volumePower (Equiv.refl (Fin k × Fin N)) ⬝ᵥ volumePower (Equiv.refl _) ≠ 0 := by
  set v := volumePower (Equiv.refl (Fin k × Fin N))
  have hreal : star v = v := funext fun j => by
    simp only [v, volumePower, Pi.star_apply, star_prod, levi]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← det_conjTranspose, ← det_transpose]
    congr 1
    ext a b
    simp [one_apply, apply_ite, eq_comm]
  rw [← congrArg (· ⬝ᵥ v) hreal]
  intro h
  have := congrFun (dotProduct_star_self_eq_zero.1 h) Prod.snd
  simp only [v, volumePower, Equiv.refl_apply, levi, Pi.zero_apply, Finset.prod_const,
    Finset.card_univ] at this
  rw [show (fun t : Fin N => t) = id from rfl, submatrix_id_id, det_one, one_pow] at this
  exact one_ne_zero this

/-- Multiplying by a mixed tensor turns the action of a matrix of determinant one and of its
multiples into conjugation. -/
theorem tensorPower_conj_mul_transpose (e : κ ⊕ Fin k × Fin N ≃ ι) {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g.det = 1) {l : ℂ} (hl : l ≠ 0) (w : Matrix (ι → Fin N) (κ → Fin N) ℂ) :
    tensorPower ι (l • g) * (w * (mixedVolume e)ᵀ) * tensorPower ι (l • g)⁻¹ =
      piPower ι g * w * piPower κ g⁻¹ * (mixedVolume e)ᵀ := by
  have hgi : (l • g)⁻¹ = l⁻¹ • g⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hl, one_smul,
      nonsing_inv_mul _ (by simp [hg])]
  have hU := congrArg Matrix.transpose (piPower_mul_mixedVolume e (g⁻¹)ᵀ)
  rw [transpose_mul, transpose_smul, transpose_mul, det_transpose, det_nonsing_inv, hg,
    Ring.inverse_one, one_pow, one_smul] at hU
  change piPower ι (l • g) * (w * (mixedVolume e)ᵀ) * piPower ι (l • g)⁻¹ = _
  rw [hgi, piPower_smul, piPower_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← mul_pow, inv_mul_cancel₀ hl, one_pow, one_smul]
  simp only [Matrix.mul_assoc]
  exact congrArg (fun M => piPower ι g * (w * M)) hU

/-- Modulo a stable subspace, families of invariant mixed tensors are families of combinations of
the mixed tensors of the equivalences. -/
theorem exists_mixedVolume_lift [NeZero N] {S : Type} (e : κ ⊕ Fin k × Fin N ≃ ι)
    (Kr : Submodule ℂ (S → Matrix (ι → Fin N) (κ → Fin N) ℂ))
    (hKr : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → ∀ w ∈ Kr,
      (fun s => piPower ι g * w s * piPower κ g⁻¹) ∈ Kr)
    {v : S → Matrix (ι → Fin N) (κ → Fin N) ℂ}
    (hv : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 →
      (fun s => piPower ι g * v s * piPower κ g⁻¹) - v ∈ Kr) :
    ∃ w, w - v ∈ Kr ∧ ∀ s, w s ∈ Submodule.span ℂ
      (Set.range (mixedVolume : (κ ⊕ Fin k × Fin N ≃ ι) → _)) := by
  set U := mixedVolume e
  set c := volumePower (Equiv.refl (Fin k × Fin N)) ⬝ᵥ volumePower (Equiv.refl _)
  have hc : c ≠ 0 := volumePower_dotProduct_ne_zero
  let J : (S → Matrix (ι → Fin N) (κ → Fin N) ℂ) →ₗ[ℂ]
      (S → Matrix (ι → Fin N) (ι → Fin N) ℂ) :=
    LinearMap.pi fun s => mulRightLinearMap (ι → Fin N) ℂ Uᵀ ∘ₗ LinearMap.proj s
  have hJ : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det ≠ 0 →
      ∃ g₁ : Matrix (Fin N) (Fin N) ℂ, g₁.det = 1 ∧ ∀ w,
        (fun s => tensorPower ι g * J w s * tensorPower ι g⁻¹) =
          J fun s => piPower ι g₁ * w s * piPower κ g₁⁻¹ := by
    intro g hg
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq g.det (NeZero.pos N)
    have hl0 : l ≠ 0 := by rintro rfl; exact hg (by rw [← hl, zero_pow (NeZero.ne N)])
    have h₁ : (l⁻¹ • g).det = 1 := by simp [← hl, inv_pow, hl0]
    refine ⟨l⁻¹ • g, h₁, fun w => funext fun s => ?_⟩
    have h := tensorPower_conj_mul_transpose e h₁ hl0 (w s)
    rw [smul_smul, mul_inv_cancel₀ hl0, one_smul] at h
    exact h
  obtain ⟨z, hz, hperm⟩ := exists_perm_lift (Kr.map J)
    (fun g hg z hz => by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hz
      obtain ⟨g₁, h₁, h⟩ := hJ g hg
      rw [h]
      exact Submodule.mem_map_of_mem (hKr g₁ h₁ u hu))
    (v := J v) (fun g hg => by
      obtain ⟨g₁, h₁, h⟩ := hJ g hg
      rw [h, ← map_sub]
      exact Submodule.mem_map_of_mem (hv g₁ h₁))
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.1 hz
  have hback : ∀ (w : S → Matrix (ι → Fin N) (κ → Fin N) ℂ) s, J w s * U = c • w s := by
    intro w s
    change w s * Uᵀ * U = _
    rw [Matrix.mul_assoc, transpose_mul_mixedVolume, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨v + u, by simpa using hu, fun s => ?_⟩
  have hs : z s * U = c • (v + u) s := by
    rw [← hback, map_add, he, add_sub_cancel]
  have hmem : z s * U ∈ Submodule.span ℂ
      (Set.range (mixedVolume : (κ ⊕ Fin k × Fin N ≃ ι) → _)) := by
    have hp := hperm s
    generalize z s = M at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, rfl⟩ := hx
      refine Submodule.subset_span ⟨e.trans σ, ?_⟩
      ext i j
      exact ((permMatrix_mulVec σ (fun i => U i j) i).trans rfl).symm
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ r hx
  rw [show (v + u) s = c⁻¹ • (z s * U) by rw [hs, inv_smul_smul₀ hc]]
  exact Submodule.smul_mem _ _ hmem

section Evaluation

variable [NeZero N] {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The value of a mixed tensor of the coefficients `w` on the products `m`. -/
noncomputable def tensorPairing (m : Matrix (ι → Fin N) (κ → Fin N) A) :
    Matrix (ι → Fin N) (κ → Fin N) ℂ →ₗ[ℂ] A :=
  ∑ i, ∑ j, (entryLinearMap ℂ ℂ i j).smulRight (m i j)

omit [NeZero N] in
/-- The pairing is the sum of the products of entries. -/
theorem tensorPairing_apply (m : Matrix (ι → Fin N) (κ → Fin N) A)
    (w : Matrix (ι → Fin N) (κ → Fin N) ℂ) : tensorPairing m w = ∑ i, ∑ j, w i j • m i j := by
  simp [tensorPairing]

/-- The first fundamental theorem: an invariant combination of products that transform as a mixed
tensor is a combination of their contractions. -/
theorem mem_span_contraction (c : Matrix (Fin N) (Fin N) ℂ → A →ₐ[ℂ] A)
    (m : Matrix (ι → Fin N) (κ → Fin N) A)
    (hm : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → m.map (c g) =
      (piPower ι g).map (algebraMap ℂ A) * m * (piPower κ g⁻¹).map (algebraMap ℂ A))
    (e : κ ⊕ Fin k × Fin N ≃ ι) {x : A} (hx : x ∈ LinearMap.range (tensorPairing m))
    (hfix : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → c g x = x) :
    x ∈ Submodule.span ℂ (Set.range fun σ : κ ⊕ Fin k × Fin N ≃ ι =>
      tensorPairing m (mixedVolume σ)) := by
  obtain ⟨v, rfl⟩ := hx
  have hc : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → ∀ w,
      c gᵀ (tensorPairing m w) = tensorPairing m (piPower ι g * w * piPower κ g⁻¹) := by
    intro g hg w
    have h := hm gᵀ (by rw [det_transpose, hg])
    rw [tensorPairing_apply, tensorPairing_apply, map_sum]
    simp only [map_sum, map_smul]
    calc ∑ i, ∑ j, w i j • c gᵀ (m i j)
        = ((w.map (algebraMap ℂ A))ᵀ * m.map (c gᵀ)).trace := by
          rw [Finset.sum_comm]
          simp [Matrix.trace, mul_apply, Algebra.smul_def]
      _ = (((piPower ι g * w * piPower κ g⁻¹).map (algebraMap ℂ A))ᵀ * m).trace := by
          rw [h, show piPower ι gᵀ = (piPower ι g)ᵀ from rfl, ← transpose_nonsing_inv,
            show piPower κ g⁻¹ᵀ = (piPower κ g⁻¹)ᵀ from rfl, Matrix.map_mul, Matrix.map_mul,
            transpose_mul, transpose_mul, ← transpose_map, ← transpose_map]
          simp only [Matrix.mul_assoc]
          rw [trace_mul_comm ((piPower κ g⁻¹)ᵀ.map (algebraMap ℂ A))]
          simp only [Matrix.mul_assoc]
          rfl
      _ = _ := by
          generalize piPower ι g * w * piPower κ g⁻¹ = u
          rw [Finset.sum_comm]
          simp [Matrix.trace, mul_apply, Algebra.smul_def]
  obtain ⟨w, hw, hmem⟩ := exists_mixedVolume_lift (S := Unit) e
    ((LinearMap.ker (tensorPairing m)).comap (LinearMap.proj ()))
    (fun g hg w hw => by
      simp only [Submodule.mem_comap, LinearMap.proj_apply, LinearMap.mem_ker] at hw ⊢
      rw [← hc g hg, hw, map_zero])
    (v := fun _ => v) (fun g hg => by
      simp only [Submodule.mem_comap, LinearMap.proj_apply, LinearMap.mem_ker,
        map_sub, sub_eq_zero]
      rw [← hc g hg, hfix _ (by rw [det_transpose, hg])])
  simp only [Submodule.mem_comap, LinearMap.proj_apply, Pi.sub_apply,
    LinearMap.sub_mem_ker_iff] at hw
  rw [← hw]
  have hmap := Submodule.mem_map_of_mem (f := tensorPairing m) (hmem ())
  rwa [Submodule.map_span, ← Set.range_comp] at hmap

end Evaluation

end GarsideBaxter.MooreTachikawa
