/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RelativeClass

/-!
# Split exactness of equivariant `K_0` for two split quotients

Let an algebra `R` have two quotients `S` and `T`, both split by multiplicative equivariant
sections, the first of which is scalar on the section of the second.  Then the classes over the
common ideal of rank zero map injectively onto the classes over `R` that vanish over `S` and
over `T`.  No norms are needed, as the sections lift intertwiners.

## Main results

* `KTheory.exists_conj_pad_of_idemClass_eq`: equal classes on one index type are conjugate after
  padding.
* `KTheory.IsSplitPair.exists_map_eq`: the classes that vanish on both quotients come from the
  ideal.
* `KTheory.IsSplitPair.eq_zero_of_map_eq_zero`: classes of rank zero of the ideal map injectively.
-/

open Matrix

namespace KTheory

section Pad

variable {G : Type*} [Group G] {ι R S : Type*} [Semiring R] [Semiring S]

/-- An idempotent with a free block of size `m` and a zero block of the same total size. -/
def padMatrix (m : ℕ) (e : Matrix ι ι R) :
    Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) R :=
  fromBlocks (fromBlocks e 0 0 1) 0 0 0

/-- The representation of a padded idempotent. -/
def padRep [Fintype ι] [DecidableEq ι] {m : ℕ} (ρ : G →* Matrix ι ι ℂ)
    (θ : G →* Matrix (Fin m) (Fin m) ℂ) :
    G →* Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ℂ :=
  blockRep (blockRep ρ θ) (blockRep ρ θ)

/-- The padded idempotent is mapped entrywise. -/
theorem padMatrix_map (m : ℕ) (e : Matrix ι ι R) {F : Type*} [FunLike F R S]
    [RingHomClass F R S] (f : F) : (padMatrix m e).map f = padMatrix m (e.map f) := by
  simp [padMatrix, fromBlocks_map, Matrix.map_one]

/-- A padded idempotent is idempotent. -/
theorem isIdempotentElem_padMatrix [Fintype ι] (m : ℕ) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) : IsIdempotentElem (padMatrix m e) := by
  classical
  exact isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
    IsIdempotentElem.zero

/-- A padded representation is continuous. -/
theorem continuous_padRep [TopologicalSpace G] [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ρ : G →* Matrix ι ι ℂ} {θ : G →* Matrix (Fin m) (Fin m) ℂ} (hρ : Continuous ρ)
    (hθ : Continuous θ) : Continuous (padRep ρ θ) :=
  continuous_blockRep (continuous_blockRep hρ hθ) (continuous_blockRep hρ hθ)

variable [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix ι ι ℂ}

/-- A padded idempotent is fixed by the padded representation. -/
theorem Intertwines.pad {e : Matrix ι ι R} (heq : Intertwines σ ρ ρ e) {m : ℕ}
    (θ : G →* Matrix (Fin m) (Fin m) ℂ) :
    Intertwines σ (padRep ρ θ) (padRep ρ θ) (padMatrix m e) :=
  (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
    intertwines_zero intertwines_zero intertwines_zero

end Pad

section Classes

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Ring R] [Algebra ℂ R]
  {σ : G →* (R →ₐ[ℂ] R)} {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ}

/-- Padding adds the class of a free module. -/
theorem idemClass_padMatrix (hρ : Continuous ρ) {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) {m : ℕ} {θ : G →* Matrix (Fin m) (Fin m) ℂ} (hθ : Continuous θ) :
    idemClass σ (padRep ρ θ) (continuous_padRep hρ hθ) (padMatrix m e)
        (isIdempotentElem_padMatrix m he) (heq.pad θ) =
      idemClass σ ρ hρ e he heq + idemClass σ θ hθ 1 IsIdempotentElem.one intertwines_one := by
  rw [← idemClass_fromBlocks hρ hθ he IsIdempotentElem.one heq intertwines_one]
  exact idemClass_congr _ _ _ _ _ _ (idemEquiv_fromBlocks_zero
    (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one))

/-- **Equal classes of idempotents on one index type are conjugate after padding.** -/
theorem exists_conj_pad_of_idemClass_eq (hρ : Continuous ρ) {e d : Matrix ι ι R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (heq : Intertwines σ ρ ρ e)
    (hdq : Intertwines σ ρ ρ d)
    (h : idemClass σ ρ hρ e he heq = idemClass σ ρ hρ d hd hdq) :
    ∃ (m : ℕ) (θ : G →* Matrix (Fin m) (Fin m) ℂ) (_ : Continuous θ)
      (w w' : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) R),
      Intertwines σ (padRep ρ θ) (padRep ρ θ) w ∧ Intertwines σ (padRep ρ θ) (padRep ρ θ) w' ∧
        w' * w = 1 ∧ w * w' = 1 ∧ w * padMatrix m e = padMatrix m d * w := by
  obtain ⟨S, hS⟩ := exists_sum_equivalent_of_eq h
  have hN : ∀ {c : Matrix ι ι R} (hc : IsIdempotentElem c) (hcq : Intertwines σ ρ ρ c),
      IdemEquiv σ (blockRep ρ S.rep) (fromBlocks c 0 0 S.matrix)
        (blockRep (numbered σ ρ hρ c hc hcq).rep S.rep)
        (fromBlocks (numbered σ ρ hρ c hc hcq).matrix 0 0 S.matrix) := fun hc hcq =>
    (idemEquiv_numbered σ hρ hc hcq).fromBlocks
      (IdemEquiv.refl S.isIdempotentElem S.equivariant)
  have hst : IdemEquiv σ (blockRep ρ S.rep) (fromBlocks e 0 0 S.matrix)
      (blockRep ρ S.rep) (fromBlocks d 0 0 S.matrix) :=
    ((hN he heq).trans (isIdempotentElem_fromBlocks he S.isIdempotentElem)
      (isIdempotentElem_fromBlocks (numbered σ ρ hρ d hd hdq).isIdempotentElem
        S.isIdempotentElem) hS).trans (isIdempotentElem_fromBlocks he S.isIdempotentElem)
      (isIdempotentElem_fromBlocks hd S.isIdempotentElem) (hN hd hdq).symm
  obtain ⟨w, w', hw, hw', h₁, h₂, hc⟩ := exists_conj_of_idemEquiv
    (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
    (isIdempotentElem_fromBlocks hd IsIdempotentElem.one)
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (hdq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (idemEquiv_free_of_sum he hd S.isIdempotentElem heq hdq S.equivariant hst)
  exact ⟨S.rank, S.rep, S.continuous_rep, w, w', hw, hw', h₁, h₂, hc⟩

/-- An invertible intertwiner conjugates a fixed idempotent to one of the same class. -/
theorem exists_idemClass_conj (hρ : Continuous ρ) {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) {w w' : Matrix ι ι R} (hw : Intertwines σ ρ ρ w)
    (hw' : Intertwines σ ρ ρ w') (h₁ : w' * w = 1) (h₂ : w * w' = 1) :
    ∃ (he' : IsIdempotentElem (w * e * w')) (heq' : Intertwines σ ρ ρ (w * e * w')),
      idemClass σ ρ hρ (w * e * w') he' heq' = idemClass σ ρ hρ e he heq := by
  have he' : IsIdempotentElem (w * e * w') := by
    show w * e * w' * (w * e * w') = w * e * w'
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc w' w, h₁, Matrix.one_mul, ← Matrix.mul_assoc e e, he.eq]
  refine ⟨he', (hw.mul heq).mul hw', (idemClass_congr _ _ _ _ _ _ ?_).symm⟩
  refine IdemEquiv.of_conj hw hw' h₁ h₂ he heq ?_
  rw [Matrix.mul_assoc (w * e), h₁, Matrix.mul_one]

/-- **Every class is that of an idempotent minus that of a scalar one on the same index
type.** -/
theorem exists_eq_idemClass_sub_scalar (x : equivariantK0 σ) :
    ∃ (n m : ℕ) (ρ : G →* Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) (hρ : Continuous ρ)
      (e : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R) (he : IsIdempotentElem e)
      (heq : Intertwines σ ρ ρ e) (e₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
      (_ : IsIdempotentElem e₀) (_ : ∀ g, ρ g * e₀ = e₀ * ρ g)
      (hd : IsIdempotentElem (e₀.map (algebraMap ℂ R)))
      (hdq : Intertwines σ ρ ρ (e₀.map (algebraMap ℂ R))),
      x = idemClass σ ρ hρ e he heq - idemClass σ ρ hρ _ hd hdq := by
  obtain ⟨n, m, ρ, hρ, e, he, heq, π, hπ, hx⟩ := exists_eq_idemClass_sub_free x
  let e₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := fromBlocks 0 0 0 1
  have hmap : e₀.map (algebraMap ℂ R) = fromBlocks 0 0 0 1 := by
    simp [e₀, fromBlocks_map, Matrix.map_one]
  have he₀ : IsIdempotentElem e₀ :=
    isIdempotentElem_fromBlocks IsIdempotentElem.zero IsIdempotentElem.one
  have hcomm : ∀ g, blockRep ρ π g * e₀ = e₀ * blockRep ρ π g := fun g => by
    simp [e₀, fromBlocks_multiply]
  have hd : IsIdempotentElem (e₀.map (algebraMap ℂ R)) := by
    rw [hmap]
    exact isIdempotentElem_fromBlocks IsIdempotentElem.zero IsIdempotentElem.one
  refine ⟨n, m, blockRep ρ π, continuous_blockRep hρ hπ, fromBlocks e 0 0 0,
    isIdempotentElem_fromBlocks he IsIdempotentElem.zero,
    heq.fromBlocks intertwines_zero intertwines_zero intertwines_zero, e₀, he₀, hcomm, hd,
    intertwines_map_algebraMap hcomm, hx.trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · exact (idemClass_congr _ _ _ _ _ _ (idemEquiv_fromBlocks_zero he heq)).symm
  · refine (idemClass_congr _ _ _ _ _ _ ?_).symm
    rw [hmap]
    exact (idemEquiv_swap (σ := σ) IsIdempotentElem.zero intertwines_zero IsIdempotentElem.one
      intertwines_one).trans (isIdempotentElem_fromBlocks IsIdempotentElem.zero
        IsIdempotentElem.one) IsIdempotentElem.one
      (idemEquiv_fromBlocks_zero IsIdempotentElem.one intertwines_one)

end Classes

section Steps

variable {G : Type*} [Group G] {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {σR : G →* (R →ₐ[ℂ] R)} {σS : G →* (S →ₐ[ℂ] S)} {ι : Type*}

/-- A map of algebras keeps a complex matrix. -/
theorem map_map_algebraMap (f : R →ₐ[ℂ] S) (M : Matrix ι ι ℂ) :
    (M.map (algebraMap ℂ R)).map f = M.map (algebraMap ℂ S) :=
  Matrix.ext fun _ _ => f.commutes _

variable [Fintype ι] [DecidableEq ι]

/-- A map of algebras takes mutually inverse matrices to mutually inverse matrices. -/
theorem map_matrix_mul_eq_one {v v' : Matrix ι ι R} (h : v' * v = 1) (f : R →ₐ[ℂ] S) :
    v'.map f * v.map f = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f)]

variable {ρ : G →* Matrix ι ι ℂ} {e : Matrix ι ι R} {e₀ : Matrix ι ι ℂ}

/-- A matrix is an intertwiner when its image under an injective map is one. -/
theorem Intertwines.of_map {M : Matrix ι ι R} (f : R →ₐ[ℂ] S) (hf : Function.Injective f)
    (hfe : ∀ g x, f (σR g x) = σS g (f x)) (h : Intertwines σS ρ ρ (M.map f)) :
    Intertwines σR ρ ρ M := fun g => by
  refine Matrix.map_injective hf ?_
  have hσ : (M.map (σR g)).map f = (M.map f).map (σS g) := by
    ext a b
    exact hfe g _
  simp only [Matrix.map_mul, hσ, map_map_algebraMap]
  exact h g

/-- The intertwiner that conjugates a lift of a scalar idempotent to it can be chosen to be one
over a quotient with a section. -/
theorem exists_conj_map_eq_one {p : R →ₐ[ℂ] S} {s : S →ₐ[ℂ] R}
    (hp : ∀ g r, p (σR g r) = σS g (p r)) (hs : ∀ g x, s (σS g x) = σR g (s x))
    (hps : ∀ x, p (s x) = x) {w w' : Matrix ι ι R} (hw : Intertwines σR ρ ρ w)
    (hw' : Intertwines σR ρ ρ w') (h₁ : w' * w = 1) (h₂ : w * w' = 1)
    (hpe : e.map p = e₀.map (algebraMap ℂ S))
    (hconj : w * e = e₀.map (algebraMap ℂ R) * w) :
    ∃ v v' : Matrix ι ι R, Intertwines σR ρ ρ v ∧ Intertwines σR ρ ρ v' ∧ v' * v = 1 ∧
      v * v' = 1 ∧ v * e = e₀.map (algebraMap ℂ R) * v ∧ v.map p = 1 ∧ v'.map p = 1 ∧
        v = (w'.map p).map s * w ∧ v' = w' * (w.map p).map s := by
  have k₁ := map_matrix_mul_eq_one h₁ p
  have k₂ := map_matrix_mul_eq_one h₂ p
  have a₁ := map_matrix_mul_eq_one k₁ s
  have a₂ := map_matrix_mul_eq_one k₂ s
  have hps' : ∀ M : Matrix ι ι S, (M.map s).map p = M := fun M => Matrix.ext fun _ _ => hps _
  refine ⟨(w'.map p).map s * w, w' * (w.map p).map s,
    ((hw'.map_algHom p hp).map_algHom s hs).mul hw,
    hw'.mul ((hw.map_algHom p hp).map_algHom s hs), ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((w.map p).map s), a₂, Matrix.one_mul, h₁]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc w, h₂, Matrix.one_mul, a₁]
  · have hwp : w.map p * e₀.map (algebraMap ℂ S) = e₀.map (algebraMap ℂ S) * w.map p := by
      have h' := congrArg (fun M : Matrix ι ι R => M.map p) hconj
      simp only [Matrix.map_mul, map_map_algebraMap, hpe] at h'
      exact h'
    have hcp : w'.map p * e₀.map (algebraMap ℂ S) = e₀.map (algebraMap ℂ S) * w'.map p := by
      calc w'.map p * e₀.map (algebraMap ℂ S)
          = w'.map p * (e₀.map (algebraMap ℂ S) * w.map p) * w'.map p := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, k₂, Matrix.mul_one]
        _ = e₀.map (algebraMap ℂ S) * w'.map p := by
            rw [← hwp, ← Matrix.mul_assoc, k₁, Matrix.one_mul]
    have h' := congrArg (fun M : Matrix ι ι S => M.map s) hcp
    simp only [Matrix.map_mul, map_map_algebraMap] at h'
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, h', Matrix.mul_assoc]
  · rw [Matrix.map_mul, hps', k₁]
  · rw [Matrix.map_mul, hps', k₁]

variable [TopologicalSpace G]

/-- An idempotent with the class of a scalar one over a quotient with a section is conjugate,
after padding, to one that is scalar over the quotient. -/
theorem exists_conj_section {p : R →ₐ[ℂ] S} {s : S →ₐ[ℂ] R}
    (hp : ∀ g r, p (σR g r) = σS g (p r)) (hs : ∀ g x, s (σS g x) = σR g (s x))
    (hps : ∀ x, p (s x) = x) (hρ : Continuous ρ) (he : IsIdempotentElem e)
    (heq : Intertwines σR ρ ρ e) (hd : IsIdempotentElem (e₀.map (algebraMap ℂ R)))
    (hdq : Intertwines σR ρ ρ (e₀.map (algebraMap ℂ R)))
    (h : equivariantK0.map p hp
      (idemClass σR ρ hρ e he heq - idemClass σR ρ hρ _ hd hdq) = 0) :
    ∃ (m : ℕ) (θ : G →* Matrix (Fin m) (Fin m) ℂ) (hθ : Continuous θ)
      (w w' : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) S)
      (he' : IsIdempotentElem (w.map s * padMatrix m e * w'.map s))
      (heq' : Intertwines σR (padRep ρ θ) (padRep ρ θ) (w.map s * padMatrix m e * w'.map s))
      (hd' : IsIdempotentElem ((padMatrix m e₀).map (algebraMap ℂ R)))
      (hdq' : Intertwines σR (padRep ρ θ) (padRep ρ θ)
        ((padMatrix m e₀).map (algebraMap ℂ R))),
      w' * w = 1 ∧ w * w' = 1 ∧
        w * padMatrix m (e.map p) = (padMatrix m e₀).map (algebraMap ℂ S) * w ∧
        (w.map s * padMatrix m e * w'.map s).map p = (padMatrix m e₀).map (algebraMap ℂ S) ∧
        idemClass σR ρ hρ e he heq - idemClass σR ρ hρ _ hd hdq =
          idemClass σR _ (continuous_padRep hρ hθ) _ he' heq' -
            idemClass σR _ (continuous_padRep hρ hθ) _ hd' hdq' := by
  rw [map_sub, map_idemClass, map_idemClass, sub_eq_zero] at h
  obtain ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, hconj⟩ :=
    exists_conj_pad_of_idemClass_eq hρ _ _ _ _ h
  rw [map_map_algebraMap, ← padMatrix_map m e₀] at hconj
  obtain ⟨he', heq', hcl⟩ := exists_idemClass_conj (continuous_padRep hρ hθ)
    (isIdempotentElem_padMatrix m he) (heq.pad θ) (hw.map_algHom s hs) (hw'.map_algHom s hs)
    (map_matrix_mul_eq_one h₁ s) (map_matrix_mul_eq_one h₂ s)
  have hM := padMatrix_map m e₀ (algebraMap ℂ R)
  refine ⟨m, θ, hθ, w, w', he', heq', hM ▸ isIdempotentElem_padMatrix m hd,
    hM ▸ hdq.pad θ, h₁, h₂, hconj, ?_, ?_⟩
  · have hps' : ∀ M : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) S,
        (M.map s).map p = M := fun M => Matrix.ext fun _ _ => hps _
    rw [Matrix.map_mul, Matrix.map_mul, hps', hps', padMatrix_map, hconj, Matrix.mul_assoc, h₂,
      Matrix.mul_one]
  · rw [hcl, idemClass_of_eq _ _ (isIdempotentElem_padMatrix m hd) _ (hdq.pad θ) hM,
      idemClass_padMatrix hρ he heq hθ, idemClass_padMatrix hρ hd hdq hθ]
    abel

end Steps

/-- The data of two split quotients `p` and `q` of `R` with the ideal that both send to the
scalars: the hypotheses of split exactness. -/
structure IsSplitPair {G R S T J : Type*} [Group G] [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    [Ring T] [Algebra ℂ T] [Ring J] [Algebra ℂ J] (σR : G →* (R →ₐ[ℂ] R))
    (σS : G →* (S →ₐ[ℂ] S)) (σT : G →* (T →ₐ[ℂ] T)) (σJ : G →* (J →ₐ[ℂ] J))
    (p : R →ₐ[ℂ] S) (q : R →ₐ[ℂ] T) (s : S →ₐ[ℂ] R) (t : T →ₐ[ℂ] R) (i : J →ₐ[ℂ] R)
    (εS : S →ₐ[ℂ] ℂ) (εT : T →ₐ[ℂ] ℂ) (εJ : J →ₐ[ℂ] ℂ) : Prop where
  /-- The first quotient is equivariant. -/
  map_left : ∀ g r, p (σR g r) = σS g (p r)
  /-- The second quotient is equivariant. -/
  map_right : ∀ g r, q (σR g r) = σT g (q r)
  /-- The first section is equivariant. -/
  map_secLeft : ∀ g x, s (σS g x) = σR g (s x)
  /-- The second section is equivariant. -/
  map_secRight : ∀ g x, t (σT g x) = σR g (t x)
  /-- The inclusion is equivariant. -/
  map_incl : ∀ g x, i (σJ g x) = σR g (i x)
  /-- The augmentation of the ideal is invariant. -/
  map_aug : ∀ g x, εJ (σJ g x) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (εJ x)
  /-- The first section splits the first quotient. -/
  left_secLeft : ∀ x, p (s x) = x
  /-- The second section splits the second quotient. -/
  right_secRight : ∀ x, q (t x) = x
  /-- The second section is scalar over the first quotient. -/
  left_secRight : ∀ x, p (t x) = algebraMap ℂ S (εT x)
  /-- The two augmentations agree. -/
  aug_comm : ∀ r, εS (p r) = εT (q r)
  /-- The ideal is scalar over the first quotient. -/
  left_incl : ∀ x, p (i x) = algebraMap ℂ S (εJ x)
  /-- The ideal is scalar over the second quotient. -/
  right_incl : ∀ x, q (i x) = algebraMap ℂ T (εJ x)
  /-- The inclusion is injective. -/
  injective : Function.Injective i
  /-- The common kernel is the ideal. -/
  exists_incl_eq : ∀ r c, p r = algebraMap ℂ S c → q r = algebraMap ℂ T c → ∃ x, i x = r

namespace IsSplitPair

variable {G R S T J : Type*} [Group G] [TopologicalSpace G] [Ring R] [Algebra ℂ R] [Ring S]
  [Algebra ℂ S] [Ring T] [Algebra ℂ T] [Ring J] [Algebra ℂ J] {σR : G →* (R →ₐ[ℂ] R)}
  {σS : G →* (S →ₐ[ℂ] S)} {σT : G →* (T →ₐ[ℂ] T)} {σJ : G →* (J →ₐ[ℂ] J)}
  {p : R →ₐ[ℂ] S} {q : R →ₐ[ℂ] T} {s : S →ₐ[ℂ] R} {t : T →ₐ[ℂ] R} {i : J →ₐ[ℂ] R}
  {εS : S →ₐ[ℂ] ℂ} {εT : T →ₐ[ℂ] ℂ} {εJ : J →ₐ[ℂ] ℂ}

omit [TopologicalSpace G] in
/-- A matrix over `R` that both quotients send to one complex matrix comes from the ideal. -/
theorem exists_matrix_map_eq (h : IsSplitPair σR σS σT σJ p q s t i εS εT εJ) {κ : Type*}
    {M : Matrix κ κ R} {M₀ : Matrix κ κ ℂ} (hp : M.map p = M₀.map (algebraMap ℂ S))
    (hq : M.map q = M₀.map (algebraMap ℂ T)) :
    ∃ E : Matrix κ κ J, E.map i = M ∧ E.map εJ = M₀ := by
  choose E hE using fun a b =>
    h.exists_incl_eq (M a b) (M₀ a b) (congrFun (congrFun hp a) b) (congrFun (congrFun hq a) b)
  refine ⟨Matrix.of E, Matrix.ext fun a b => hE a b, Matrix.ext fun a b => ?_⟩
  have h₁ := congrArg εS ((h.left_incl (E a b)).symm.trans
    ((congrArg p (hE a b)).trans (congrFun (congrFun hp a) b)))
  simpa using h₁

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ} {e₀ : Matrix ι ι ℂ}

/-- A class given by an idempotent that is scalar over the first quotient and vanishes over the
second comes from the ideal. -/
theorem exists_map_eq_of_map_left (h : IsSplitPair σR σS σT σJ p q s t i εS εT εJ)
    (hρ : Continuous ρ) {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σR ρ ρ e) (he₀ : IsIdempotentElem e₀)
    (hc₀ : ∀ g, ρ g * e₀ = e₀ * ρ g) (hd : IsIdempotentElem (e₀.map (algebraMap ℂ R)))
    (hdq : Intertwines σR ρ ρ (e₀.map (algebraMap ℂ R)))
    (hp : e.map p = e₀.map (algebraMap ℂ S))
    (hq : equivariantK0.map q h.map_right
      (idemClass σR ρ hρ e he heq - idemClass σR ρ hρ _ hd hdq) = 0) :
    ∃ z : equivariantK0 σJ, equivariantK0.map εJ h.map_aug z = 0 ∧
      equivariantK0.map i h.map_incl z =
        idemClass σR ρ hρ e he heq - idemClass σR ρ hρ _ hd hdq := by
  obtain ⟨m, θ, hθ, v, v', he₂, heq₂, hd₂, hdq₂, k₁, k₂, hconj, hq₂, hy⟩ :=
    exists_conj_section h.map_right h.map_secRight h.right_secRight hρ he heq hd hdq hq
  set e₂ := v.map t * padMatrix m e * v'.map t with he₂def
  have hεq : (e.map q).map εT = e₀ := Matrix.ext fun a b => by
    have h' := congrArg εS (congrFun (congrFun hp a) b)
    simpa [h.aug_comm] using h'
  have hεv : v.map εT * padMatrix m e₀ = padMatrix m e₀ * v.map εT := by
    have h' := congrArg (fun M : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m))
      ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) T => M.map εT) hconj
    simp only [Matrix.map_mul, map_map_algebraMap, padMatrix_map, hεq] at h'
    simpa [Algebra.algebraMap_self] using h'
  have hp₂ : e₂.map p = (padMatrix m e₀).map (algebraMap ℂ S) := by
    have hpt : ∀ M : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) T,
        (M.map t).map p = (M.map εT).map (algebraMap ℂ S) := fun M =>
      Matrix.ext fun a b => h.left_secRight _
    rw [he₂def, Matrix.map_mul, Matrix.map_mul, hpt, hpt, padMatrix_map, hp, ← padMatrix_map,
      ← Matrix.map_mul, ← Matrix.map_mul, hεv, Matrix.mul_assoc, map_matrix_mul_eq_one k₂ εT,
      Matrix.mul_one]
  obtain ⟨E, hE, hEε⟩ := h.exists_matrix_map_eq hp₂ hq₂
  have hEi : IsIdempotentElem E :=
    Matrix.map_injective h.injective (by simp only [Matrix.map_mul, hE, he₂.eq])
  have hEq : Intertwines σJ (padRep ρ θ) (padRep ρ θ) E :=
    Intertwines.of_map i h.injective h.map_incl (hE ▸ heq₂)
  have hF : IsIdempotentElem ((padMatrix m e₀).map (algebraMap ℂ J)) := by
    rw [IsIdempotentElem, ← Matrix.map_mul, (isIdempotentElem_padMatrix m he₀).eq]
  have hFq : Intertwines σJ (padRep ρ θ) (padRep ρ θ) ((padMatrix m e₀).map (algebraMap ℂ J)) :=
    intertwines_map_algebraMap fun g => by
      simp [padRep, padMatrix, fromBlocks_multiply, hc₀ g]
  refine ⟨idemClass σJ _ (continuous_padRep hρ hθ) E hEi hEq -
    idemClass σJ _ (continuous_padRep hρ hθ) _ hF hFq, ?_, ?_⟩
  · rw [map_sub, map_idemClass, map_idemClass, sub_eq_zero]
    exact idemClass_of_eq _ _ _ _ _
      (hEε.trans (Matrix.ext fun a b => (εJ.commutes _).symm))
  · rw [hy, map_sub, map_idemClass, map_idemClass, idemClass_of_eq _ _ he₂ _ heq₂ hE,
      idemClass_of_eq _ _ hd₂ _ hdq₂ (map_map_algebraMap i _)]

/-- **The classes that vanish on both quotients come from the ideal.** -/
theorem exists_map_eq (h : IsSplitPair σR σS σT σJ p q s t i εS εT εJ) {y : equivariantK0 σR}
    (hp : equivariantK0.map p h.map_left y = 0) (hq : equivariantK0.map q h.map_right y = 0) :
    ∃ z : equivariantK0 σJ,
      equivariantK0.map εJ h.map_aug z = 0 ∧ equivariantK0.map i h.map_incl z = y := by
  obtain ⟨n, k, ρ, hρ, e, he, heq, e₀, he₀, hc₀, hd, hdq, rfl⟩ := exists_eq_idemClass_sub_scalar y
  obtain ⟨m, θ, hθ, w, w', he₁, heq₁, hd₁, hdq₁, -, -, -, hp₁, hy⟩ :=
    exists_conj_section h.map_left h.map_secLeft h.left_secLeft hρ he heq hd hdq hp
  rw [hy] at hq ⊢
  refine h.exists_map_eq_of_map_left _ he₁ heq₁ (isIdempotentElem_padMatrix m he₀) (fun g => ?_)
    hd₁ hdq₁ hp₁ hq
  simp [padRep, padMatrix, fromBlocks_multiply, hc₀ g]

/-- A class of rank zero of the ideal, given by an idempotent with scalar part `e₀`, that maps
to zero is zero. -/
theorem eq_of_map_incl_eq (h : IsSplitPair σR σS σT σJ p q s t i εS εT εJ) (hρ : Continuous ρ)
    {e : Matrix ι ι J} (he : IsIdempotentElem e) (heq : Intertwines σJ ρ ρ e)
    (hd : IsIdempotentElem (e₀.map (algebraMap ℂ J)))
    (hdq : Intertwines σJ ρ ρ (e₀.map (algebraMap ℂ J))) (hε : e.map εJ = e₀)
    (hi : equivariantK0.map i h.map_incl
      (idemClass σJ ρ hρ e he heq - idemClass σJ ρ hρ _ hd hdq) = 0) :
    idemClass σJ ρ hρ e he heq = idemClass σJ ρ hρ _ hd hdq := by
  rw [map_sub, map_idemClass, map_idemClass, sub_eq_zero] at hi
  obtain ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, hconj⟩ :=
    exists_conj_pad_of_idemClass_eq hρ _ _ _ _ hi
  rw [map_map_algebraMap, ← padMatrix_map m e₀, ← padMatrix_map m e] at hconj
  have hpe : ((padMatrix m e).map i).map p = (padMatrix m e₀).map (algebraMap ℂ S) := by
    rw [padMatrix_map, padMatrix_map, padMatrix_map, ← hε]
    exact congrArg (padMatrix m) (Matrix.ext fun a b => h.left_incl _)
  have hqe : ((padMatrix m e).map i).map q = (padMatrix m e₀).map (algebraMap ℂ T) := by
    rw [padMatrix_map, padMatrix_map, padMatrix_map, ← hε]
    exact congrArg (padMatrix m) (Matrix.ext fun a b => h.right_incl _)
  obtain ⟨u, u', hu, hu', l₁, l₂, hconj₁, hpu, hpu', -, -⟩ := exists_conj_map_eq_one h.map_left
    h.map_secLeft h.left_secLeft hw hw' h₁ h₂ hpe hconj
  obtain ⟨v, v', hv, hv', j₁, j₂, hconj₂, hqv, hqv', hvdef, hvdef'⟩ := exists_conj_map_eq_one
    h.map_right h.map_secRight h.right_secRight hu hu' l₁ l₂ hqe hconj₁
  have hε₁ : ∀ {M : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) R},
      M.map p = 1 → ((M.map q).map t).map p = 1 := fun {M} hM => by
    have h' : (M.map q).map εT = 1 := by
      have h'' := congrArg (fun N : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m))
        ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) S => N.map εS) hM
      simp only [Matrix.map_one _ (map_zero εS) (map_one εS)] at h''
      rw [← h'']
      exact Matrix.ext fun a b => (h.aug_comm _).symm
    rw [show ((M.map q).map t).map p = ((M.map q).map εT).map (algebraMap ℂ S) from
      Matrix.ext fun a b => h.left_secRight _, h', Matrix.map_one _ (map_zero _) (map_one _)]
  have hpv : v.map p = 1 := by rw [hvdef, Matrix.map_mul, hε₁ hpu', hpu, Matrix.one_mul]
  have hpv' : v'.map p = 1 := by rw [hvdef', Matrix.map_mul, hε₁ hpu, hpu', Matrix.one_mul]
  obtain ⟨V, hV, -⟩ := h.exists_matrix_map_eq (M₀ := 1)
    (hpv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    (hqv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  obtain ⟨V', hV', -⟩ := h.exists_matrix_map_eq (M₀ := 1)
    (hpv'.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    (hqv'.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have hinj : Function.Injective
      fun M : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) J => M.map i :=
    Matrix.map_injective h.injective
  refine add_right_cancel (b := idemClass σJ θ hθ 1 IsIdempotentElem.one intertwines_one) ?_
  rw [← idemClass_padMatrix hρ he heq hθ, ← idemClass_padMatrix hρ hd hdq hθ]
  refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.of_conj (w := V) (w' := V')
    (Intertwines.of_map i h.injective h.map_incl (hV ▸ hv))
    (Intertwines.of_map i h.injective h.map_incl (hV' ▸ hv'))
    (hinj (by simp only [Matrix.map_mul, hV, hV', j₁, Matrix.map_one _ (map_zero i) (map_one i)]))
    (hinj (by simp only [Matrix.map_mul, hV, hV', j₂, Matrix.map_one _ (map_zero i) (map_one i)]))
    (isIdempotentElem_padMatrix m he) (heq.pad θ) (hinj ?_))
  simp only [Matrix.map_mul, hV]
  rw [hconj₂, ← padMatrix_map m e₀ (algebraMap ℂ J), map_map_algebraMap]

/-- **Classes of rank zero of the ideal map injectively.** -/
theorem eq_zero_of_map_eq_zero (h : IsSplitPair σR σS σT σJ p q s t i εS εT εJ)
    {z : equivariantK0 σJ} (hε : equivariantK0.map εJ h.map_aug z = 0)
    (hi : equivariantK0.map i h.map_incl z = 0) : z = 0 := by
  obtain ⟨n, k, ρ, hρ, e, he, heq, e₀, he₀, hc₀, hd, hdq, rfl⟩ := exists_eq_idemClass_sub_scalar z
  obtain ⟨m, θ, hθ, u, u', he₁, heq₁, hd₁, hdq₁, -, -, -, hε₁, hy⟩ :=
    exists_conj_section (s := Algebra.ofId ℂ J) h.map_aug
      (fun g r => by simp [Algebra.ofId_apply]) (fun x => εJ.commutes x) hρ he heq hd hdq hε
  rw [hy] at hi ⊢
  exact sub_eq_zero.2 (h.eq_of_map_incl_eq _ he₁ heq₁ hd₁ hdq₁
    (hε₁.trans (by ext; simp [Algebra.algebraMap_self])) hi)

end IsSplitPair

end KTheory
