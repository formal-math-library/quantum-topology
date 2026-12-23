/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RelativeClass

/-!
# Images, sums and free complements of equivariant idempotents

An equivariant idempotent is carried by an algebra map that respects a change of group.  When every representation of the acting group is a
summand of a restricted one, each idempotent has a complement in a restricted free module, so
idempotents with the same class become equivalent after adding such a free module.

## Main results

* `KTheory.restrictMap`: the homomorphism of an equivariant algebra map and a change of group.
* `KTheory.IdemEquiv.add_complement`: a common summand is replaced by a larger one.
* `KTheory.exists_free_equivalent`: idempotents with the same class are equivalent after adding
  a restricted free module.
-/

open Matrix

namespace KTheory

variable {G H : Type*} [Group G] [Group H] {R S : Type*} [Semiring R] [Algebra ℂ R]
  [Semiring S] [Algebra ℂ S] {σ : G →* (R →ₐ[ℂ] R)} {σ' : H →* (S →ₐ[ℂ] S)}

section Map

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {φ : H →* G} {f : R →ₐ[ℂ] S}
  (hf : ∀ h r, f (σ (φ h) r) = σ' h (f r))

include hf in
/-- The image of an intertwiner is an intertwiner for the restricted representations. -/
theorem Intertwines.map_restrict {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ} {u : Matrix κ ι R}
    (hu : Intertwines σ π ρ u) :
    Intertwines σ' (fun h => π (φ h)) (fun h => ρ (φ h)) (u.map f) := by
  intro h
  have h1 := congrArg (fun M : Matrix κ ι R => M.map f) (hu (φ h))
  have hσ : (u.map (σ (φ h))).map f = (u.map f).map (σ' h) := by
    ext i j
    simp [hf]
  have hκ : ((π (φ h)).map (algebraMap ℂ R)).map f = (π (φ h)).map (algebraMap ℂ S) := by
    ext i j
    simp
  have hι : ((ρ (φ h)).map (algebraMap ℂ R)).map f = (ρ (φ h)).map (algebraMap ℂ S) := by
    ext i j
    simp
  simpa only [Matrix.map_mul, hσ, hκ, hι] using h1

include hf in
/-- The images of equivalent idempotents are equivalent. -/
theorem IdemEquiv.map_restrict {ρ : G → Matrix ι ι ℂ} {π : G → Matrix κ κ ℂ} {e : Matrix ι ι R}
    {e' : Matrix κ κ R} (h : IdemEquiv σ ρ e π e') :
    IdemEquiv σ' (fun h => ρ (φ h)) (e.map f) (fun h => π (φ h)) (e'.map f) := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨u.map f, v.map f, by rw [← Matrix.map_mul, h₁], by rw [← Matrix.map_mul, h₂],
    h₃.map_restrict hf, h₄.map_restrict hf⟩

variable [TopologicalSpace G] [TopologicalSpace H] (hφ : Continuous φ)

/-- The image of an equivariant idempotent under an equivariant map and a change of group. -/
def mapIdempotent (P : EquivariantIdempotent σ) : EquivariantIdempotent σ' where
  rank := P.rank
  rep := P.rep.comp φ
  continuous_rep := P.continuous_rep.comp hφ
  matrix := P.matrix.map f
  isIdempotentElem := isIdempotentElem_map_algHom P.isIdempotentElem f
  equivariant := Intertwines.map_restrict hf P.equivariant

/-- The homomorphism of equivariant `K_0` of an algebra map `f` that is equivariant along a
continuous homomorphism of groups. -/
def restrictMap : equivariantK0 σ →+ equivariantK0 σ' :=
  equivariantK0.lift (fun P => equivariantK0.of (mapIdempotent hf hφ P))
    (fun _ _ h => equivariantK0.of_eq_of_equivalent (IdemEquiv.map_restrict hf h))
    (fun P Q => by
      rw [← equivariantK0.of_sum]
      congr 1
      simp only [mapIdempotent, EquivariantIdempotent.sum, reindex_apply, ← submatrix_map,
        fromBlocks_map, Matrix.map_zero _ (map_zero f)]
      congr 1)

/-- The value of the homomorphism on the class of an idempotent. -/
@[simp]
theorem restrictMap_of (P : EquivariantIdempotent σ) :
    restrictMap hf hφ (equivariantK0.of P) = equivariantK0.of (mapIdempotent hf hφ P) :=
  equivariantK0.lift_of _ _ _ P

/-- The value of the homomorphism on the class of a matrix on a finite index type. -/
theorem restrictMap_idemClass [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι R} (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) :
    restrictMap hf hφ (idemClass σ ρ hρ e he heq) =
      idemClass σ' (ρ.comp φ) (hρ.comp hφ) (e.map f) (isIdempotentElem_map_algHom he f)
        (heq.map_restrict hf) := by
  rw [idemClass, restrictMap_of]
  exact equivariantK0.of_eq_of_equivalent ((IdemEquiv.map_restrict hf
    (idemEquiv_numbered σ hρ he heq)).symm.trans (numbered σ ρ hρ e he heq |>
      mapIdempotent hf hφ).isIdempotentElem (numbered σ' _ _ _ _ _).isIdempotentElem
    (idemEquiv_numbered σ' (hρ.comp hφ) (isIdempotentElem_map_algHom he f) (heq.map_restrict hf)))

end Map

section Blocks

variable {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} {ι κ μ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
  {θ : G →* Matrix μ μ ℂ} {a : Matrix ι ι R} {b : Matrix κ κ R}

/-- If `a` and `b` are equivalent after adding `s`, and `s ⊕ s'` is equivalent to `t`, then
`a` and `b` are equivalent after adding `t`. -/
theorem IdemEquiv.add_complement {ν τ : Type*} [Fintype ν] [DecidableEq ν] [Fintype τ]
    [DecidableEq τ] {ψ : G →* Matrix ν ν ℂ} {η : G →* Matrix τ τ ℂ}
    {s : Matrix μ μ R} {s' : Matrix ν ν R} {t : Matrix τ τ R}
    (ha : IsIdempotentElem a) (haq : Intertwines σ ρ ρ a)
    (hb : IsIdempotentElem b) (hbq : Intertwines σ π π b)
    (hs : IsIdempotentElem s) (hsq : Intertwines σ θ θ s)
    (hs' : IsIdempotentElem s') (hsq' : Intertwines σ ψ ψ s') (ht : IsIdempotentElem t)
    (h : IdemEquiv σ (blockRep ρ θ) (Matrix.fromBlocks a 0 0 s) (blockRep π θ)
      (Matrix.fromBlocks b 0 0 s))
    (h' : IdemEquiv σ (blockRep θ ψ) (Matrix.fromBlocks s 0 0 s') η t) :
    IdemEquiv σ (blockRep ρ η) (Matrix.fromBlocks a 0 0 t) (blockRep π η)
      (Matrix.fromBlocks b 0 0 t) := by
  have hat := isIdempotentElem_fromBlocks ha ht
  have hbt := isIdempotentElem_fromBlocks hb ht
  have hass := isIdempotentElem_fromBlocks ha (isIdempotentElem_fromBlocks hs hs')
  have hbss := isIdempotentElem_fromBlocks hb (isIdempotentElem_fromBlocks hs hs')
  have h₁ := ((idemEquiv_assoc ha hs hs' haq hsq hsq').trans hass
    (isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks hb hs) hs')
    (h.fromBlocks (IdemEquiv.refl hs' hsq'))).trans hass hbss
    (idemEquiv_assoc hb hs hs' hbq hsq hsq').symm
  exact (((IdemEquiv.refl ha haq).fromBlocks h').symm.trans hat hbss h₁).trans hat hbt
    ((IdemEquiv.refl hb hbq).fromBlocks h')

end Blocks

section Complement

variable [TopologicalSpace G] [TopologicalSpace H] {T : Type*} [Ring T] [Algebra ℂ T]
  {σT : H →* (T →ₐ[ℂ] T)} {φ : H →* G}

omit [TopologicalSpace H] in
/-- The conjugate `i e q` of an intertwining idempotent `e` on a direct summand, `q i = 1`, is
equivalent to `e`. -/
theorem idemEquiv_summand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : H → Matrix ι ι ℂ} {π : H → Matrix κ κ ℂ} {i : Matrix κ ι ℂ} {q : Matrix ι κ ℂ}
    (hqi : q * i = 1) (hi : ∀ h, π h * i = i * ρ h) (hq : ∀ h, ρ h * q = q * π h)
    {e : Matrix ι ι T} (he : IsIdempotentElem e) (heq : Intertwines σT ρ ρ e) :
    IsIdempotentElem (i.map (algebraMap ℂ T) * e * q.map (algebraMap ℂ T)) ∧
      Intertwines σT π π (i.map (algebraMap ℂ T) * e * q.map (algebraMap ℂ T)) ∧
      IdemEquiv σT ρ e π (i.map (algebraMap ℂ T) * e * q.map (algebraMap ℂ T)) := by
  set i' := i.map (algebraMap ℂ T) with hi'
  set q' := q.map (algebraMap ℂ T) with hq'
  have hqi' : q' * i' = 1 := by
    rw [hi', hq', ← Matrix.map_mul, hqi, Matrix.map_one _ (map_zero _) (map_one _)]
  have hI : Intertwines σT π ρ i' := intertwines_map_algebraMap hi
  have hQ : Intertwines σT ρ π q' := intertwines_map_algebraMap hq
  refine ⟨?_, (hI.mul heq).mul hQ, i' * e, e * q', ?_, ?_, hI.mul heq, heq.mul hQ⟩
  · show i' * e * q' * (i' * e * q') = i' * e * q'
    calc i' * e * q' * (i' * e * q') = i' * e * (q' * i') * e * q' := by
          simp only [Matrix.mul_assoc]
      _ = i' * e * q' := by rw [hqi', Matrix.mul_one, Matrix.mul_assoc i' e e, he.eq]
  · calc e * q' * (i' * e) = e * (q' * i') * e := by simp only [Matrix.mul_assoc]
      _ = e := by rw [hqi', Matrix.mul_one, he.eq]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc i' e e, he.eq]

/-- Two idempotents with the same class are equivalent after adding the free module of a
restricted representation, when every representation is a summand of a restricted one. -/
theorem exists_free_equivalent
    (hsum : ∀ (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ →
      ∃ (m : ℕ) (π : G →* Matrix (Fin m) (Fin m) ℂ) (i : Matrix (Fin m) (Fin n) ℂ)
        (q : Matrix (Fin n) (Fin m) ℂ), Continuous π ∧ q * i = 1 ∧
          (∀ h, π (φ h) * i = i * ρ h) ∧ ∀ h, ρ h * q = q * π (φ h))
    {P Q : EquivariantIdempotent σT} (h : equivariantK0.of P = equivariantK0.of Q) :
    ∃ (k : ℕ) (τ : G →* Matrix (Fin k) (Fin k) ℂ), Continuous τ ∧
      IdemEquiv σT (blockRep P.rep (τ.comp φ)) (fromBlocks P.matrix 0 0 1)
        (blockRep Q.rep (τ.comp φ)) (fromBlocks Q.matrix 0 0 1) := by
  obtain ⟨S, hS⟩ := exists_sum_equivalent_of_eq h
  obtain ⟨k, τ, i, q, hτ, hqi, hi, hq⟩ := hsum _ S.rep S.continuous_rep
  obtain ⟨he, heq, heq'⟩ := idemEquiv_summand (T := T) (σT := σT) (π := ⇑(τ.comp φ)) hqi hi hq
    S.isIdempotentElem S.equivariant
  refine ⟨k, τ, hτ, IdemEquiv.add_complement (ψ := τ.comp φ) P.isIdempotentElem
    P.equivariant Q.isIdempotentElem Q.equivariant S.isIdempotentElem S.equivariant he.one_sub
    heq.one_sub IsIdempotentElem.one hS ?_⟩
  exact (IdemEquiv.fromBlocks heq' (IdemEquiv.refl he.one_sub heq.one_sub)).trans
    (isIdempotentElem_fromBlocks S.isIdempotentElem he.one_sub) IsIdempotentElem.one
    (idemEquiv_add_complement he heq)

end Complement

end KTheory
