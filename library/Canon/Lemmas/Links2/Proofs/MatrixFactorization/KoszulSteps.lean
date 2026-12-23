import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Lemmas.MatrixFactorization.KoszulForm
import Canon.Published2.Koszul.Graded

/-!
# Graded factorizations of Koszul type

In the proofs on the homology of Khovanov and Rozansky some graded factorizations have the matrices
of a Koszul factorization of one or two pairs in a given basis.  They are the ones with an
isomorphism to the official Koszul factorization that takes the basis to the standard one.

* `Published2.Links.KoszulSteps.isKoszul_iff`: the official notion of being a Koszul factorization.
* `Published2.Links.KoszulSteps.isOneStep_iff`: one pair.
* `Published2.Links.KoszulSteps.isTwoStep_iff`: two pairs.
-/

noncomputable section

open MatrixFactorization TensorProduct

namespace Published2.Links.KoszulSteps

variable {ι : Type} {n : ℕ} {w w' : MvPolynomial ι ℚ} {K : GradedFactorization ι n w}

/-- The isomorphism `φ` identifies the graded factorization `K` with the factorization `D`: it
commutes with the differentials and takes even and odd elements to even and odd elements. -/
def IsIdentification (K : GradedFactorization ι n w) (D : Duplex (MvPolynomial ι ℚ) w')
    (φ : K.carrier ≃ₗ[MvPolynomial ι ℚ] D.X₀ × D.X₁) : Prop :=
  (∀ v, φ (K.d v) = (D.d₁ (φ v).2, D.d₀ (φ v).1)) ∧ ∀ v, φ (K.sign v) = ((φ v).1, -(φ v).2)

/-- A graded factorization is a Koszul factorization in the official sense exactly if it can be
identified with the official Koszul factorization. -/
theorem isKoszul_iff {m : ℕ} (a b : Fin m → MvPolynomial ι ℚ) :
    Koszul.IsKoszul K a b ↔ ∃ φ, IsIdentification K (Duplex.koszulFactorization m a b) φ := by
  have hself {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] (y : M) :
      y = -y ↔ y = 0 := by
    have h2 : IsUnit (2 : MvPolynomial ι ℚ) :=
      map_ofNat (MvPolynomial.C (R := ℚ) (σ := ι)) 2 ▸
        (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (MvPolynomial.C (R := ℚ) (σ := ι))
    rw [eq_neg_iff_add_eq_zero, ← two_smul (MvPolynomial ι ℚ), h2.smul_eq_zero]
  have hneg {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] (y : M) :
      -y = y ↔ y = 0 := eq_comm.trans (hself y)
  refine exists_congr fun φ => and_comm.trans (and_congr_right fun _ => ?_)
  have hφ : (∀ v, φ (K.sign v) = ((φ v).1, -(φ v).2)) ↔
      ∀ g, φ (K.sign (K.basis g)) = ((φ (K.basis g)).1, -(φ (K.basis g)).2) := by
    refine ⟨fun h g => h _, fun h v => ?_⟩
    have := K.basis.ext (f₁ := φ.toLinearMap.comp K.sign)
      (f₂ := (LinearMap.id.prodMap (-LinearMap.id)).comp φ.toLinearMap) h
    exact LinearMap.congr_fun this v
  rw [hφ]
  refine forall_congr' fun g => ?_
  have hs : K.sign (K.basis g) = paritySign (K.parity g) • K.basis g := K.basis.constr_basis ℤ _ g
  rw [hs]
  rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) (K.parity g) with h | h
  · simp [h, paritySign, Prod.ext_iff, hself, show (0 : ZMod 2) ≠ 1 by decide]
  · simp [h, paritySign, Prod.ext_iff, hneg, show (1 : ZMod 2) ≠ 0 by decide]

/-- Coordinates are those at the given basis elements if and only if they take these elements to the
standard basis. -/
private theorem coordinates_iff {S : Type*} [Finite S] [DecidableEq S] {gen : S → K.Gen}
    (e : K.carrier ≃ₗ[MvPolynomial ι ℚ] (S → MvPolynomial ι ℚ)) :
    (∀ v s, e v s = K.basis.repr v (gen s)) ↔ ∀ s, e (K.basis (gen s)) = Pi.single s 1 := by
  classical
  have := Fintype.ofFinite S
  constructor
  · intro h
    have hinj : Function.Injective gen := fun s t hst => by
      by_contra hne
      have h1 := h (e.symm (Pi.single s 1)) s
      rw [hst, ← h, LinearEquiv.apply_symm_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hne)] at h1
      exact one_ne_zero h1
    intro s
    funext t
    rw [h, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    exact if_congr (hinj.eq_iff.trans eq_comm) rfl rfl
  · intro h
    have hinj : Function.Injective gen := fun s t hst => by
      by_contra hne
      have h1 := congrFun ((h s).symm.trans ((congrArg (e ∘ K.basis) hst).trans (h t))) s
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
      exact one_ne_zero h1
    have hsurj (g : K.Gen) : ∃ s, gen s = g := by
      by_contra! hg
      have h1 : K.basis g = ∑ s, e (K.basis g) s • K.basis (gen s) := by
        refine e.injective ?_
        rw [map_sum]
        simp only [map_smul, h]
        exact (pi_eq_sum_univ' (e (K.basis g))).trans (by simp)
      have h2 := congrArg (fun v => K.basis.repr v g) h1
      simp [hg] at h2
    intro v s
    have h3 : (LinearMap.proj s).comp e.toLinearMap =
        (Finsupp.lapply (gen s)).comp K.basis.repr.toLinearMap := by
      refine K.basis.ext fun g => ?_
      obtain ⟨t, rfl⟩ := hsurj g
      simp [h, Finsupp.single_apply, Pi.single_apply, hinj.eq_iff, eq_comm]
    exact LinearMap.congr_fun h3 v

/-- Coordinates of `K` in which the differential and the parity operator are `F` and `G`, and
identifications of `K` with a factorization `D` on which `F` and `G` are the differential and the
parity operator in the coordinates `T`. -/
private theorem exists_coordinates_iff {S : Type*} [Finite S] [DecidableEq S] {gen : S → K.Gen}
    {D : Duplex (MvPolynomial ι ℚ) w'}
    (T : (D.X₀ × D.X₁) ≃ₗ[MvPolynomial ι ℚ] (S → MvPolynomial ι ℚ))
    {F G : (S → MvPolynomial ι ℚ) → S → MvPolynomial ι ℚ}
    (hF : ∀ x, T (D.d₁ x.2, D.d₀ x.1) = F (T x)) (hG : ∀ x, T (x.1, -x.2) = G (T x)) :
    (∃ e : K.carrier ≃ₗ[MvPolynomial ι ℚ] (S → MvPolynomial ι ℚ), (∀ v, e (K.d v) = F (e v)) ∧
      (∀ v, e (K.sign v) = G (e v)) ∧ ∀ v s, e v s = K.basis.repr v (gen s)) ↔
      ∃ φ, IsIdentification K D φ ∧ ∀ s, φ (K.basis (gen s)) = T.symm (Pi.single s 1) := by
  constructor
  · rintro ⟨e, hd, hs, he⟩
    refine ⟨e.trans T.symm, ⟨fun v => ?_, fun v => ?_⟩,
      fun s => congrArg T.symm ((coordinates_iff e).1 he s)⟩
    · refine T.injective ?_
      rw [hF]
      simp [hd]
    · refine T.injective ?_
      rw [hG]
      simp [hs]
  · rintro ⟨φ, ⟨hd, hs⟩, hφ⟩
    refine ⟨φ.trans T, fun v => ?_, fun v => ?_, (coordinates_iff _).2 fun s => ?_⟩
    · simp [hd, hF]
    · simp [hs, hG]
    · simp [hφ]

variable (a b a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ)

/-- **A factorization with the matrices of the pair `(a, b)`** in the basis `gen` is one that can be
identified with the official Koszul factorization `{a, b}` so that the basis goes to the standard
one. -/
theorem isOneStep_iff (gen : Fin 2 → K.Gen) :
    K.IsOneStep a b gen ↔
      ∃ φ, IsIdentification K (Duplex.koszulFactorization 1 ![a] ![b]) φ ∧
        φ (K.basis (gen 0)) = ((1 : MvPolynomial ι ℚ), (0 : MvPolynomial ι ℚ)) ∧
          φ (K.basis (gen 1)) = ((0 : MvPolynomial ι ℚ), (1 : MvPolynomial ι ℚ)) := by
  refine (exists_coordinates_iff (D := Duplex.koszulFactorization 1 ![a] ![b])
    (LinearEquiv.finTwoArrow (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).symm
    (F := fun v => ![b * v 1, a * v 0]) (G := fun v => ![v 0, -v 1])
    (fun x => rfl) fun x => rfl).trans (exists_congr fun φ => and_congr_right fun _ => ?_)
  rw [Fin.forall_fin_two]
  rfl

variable {a b} in
/-- A factorization with the matrices of one pair is a Koszul factorization in the official
sense. -/
theorem isKoszul_of_isOneStep {gen : Fin 2 → K.Gen} (h : K.IsOneStep a b gen) :
    Koszul.IsKoszul K ![a] ![b] :=
  let ⟨φ, hφ, _⟩ := (isOneStep_iff a b gen).1 h
  (isKoszul_iff _ _).2 ⟨φ, hφ⟩

/-- The sum of the two modules of the Koszul factorization of two pairs. -/
abbrev KoszulSum (ι : Type) : Type :=
  ((MvPolynomial ι ℚ ⊗[MvPolynomial ι ℚ] MvPolynomial ι ℚ) ×
      (MvPolynomial ι ℚ ⊗[MvPolynomial ι ℚ] MvPolynomial ι ℚ)) ×
    ((MvPolynomial ι ℚ ⊗[MvPolynomial ι ℚ] MvPolynomial ι ℚ) ×
      (MvPolynomial ι ℚ ⊗[MvPolynomial ι ℚ] MvPolynomial ι ℚ))

/-- The coordinates of the Koszul factorization of two pairs. -/
private def coordinates (ι : Type) :
    KoszulSum ι ≃ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) :=
  let l := TensorProduct.lid (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
  { toFun := fun x => Sum.elim ![l x.1.1, -l x.1.2] ![l x.2.2, l x.2.1]
    invFun := fun f => ((l.symm (f (.inl 0)), -l.symm (f (.inl 1))),
      (l.symm (f (.inr 1)), l.symm (f (.inr 0))))
    map_add' := fun x y => by
      funext s
      rcases s with s | s <;> fin_cases s <;> simp [add_comm]
    map_smul' := fun c x => by
      funext s
      rcases s with s | s <;> fin_cases s <;> simp
    left_inv := fun x => by simp
    right_inv := fun f => by
      funext s
      rcases s with s | s <;> fin_cases s <;> simp }

private theorem coordinates_apply (x y z u : MvPolynomial ι ℚ) :
    coordinates ι ((1 ⊗ₜ x, 1 ⊗ₜ y), (1 ⊗ₜ z, 1 ⊗ₜ u)) = Sum.elim ![x, -y] ![u, z] := by
  simp [coordinates]

private theorem exists_eq_tmul (x : KoszulSum ι) :
    ∃ p q r s : MvPolynomial ι ℚ, x = ((1 ⊗ₜ p, 1 ⊗ₜ q), (1 ⊗ₜ r, 1 ⊗ₜ s)) := by
  let l := TensorProduct.lid (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)
  exact ⟨l x.1.1, l x.1.2, l x.2.1, l x.2.2, Prod.ext (Prod.ext (l.symm_apply_apply _).symm
    (l.symm_apply_apply _).symm) (Prod.ext (l.symm_apply_apply _).symm
      (l.symm_apply_apply _).symm)⟩

/-- The standard basis of the Koszul factorization of two pairs, with the opposite of the last even
element: `1 ⊗ 1`, `-e₁ ⊗ e₂`, `e₁ ⊗ 1` and `1 ⊗ e₂`. -/
def standardBasis (ι : Type) : Fin 2 ⊕ Fin 2 → KoszulSum ι :=
  Sum.elim ![((1, 0), 0), ((0, -1), 0)] ![(0, (0, 1)), (0, (1, 0))]

/-- The differential of the Koszul factorization of two pairs. -/
private theorem differential_tmul (p q r s : MvPolynomial ι ℚ) :
    (((1 ⊗ₜ (b₂ • r) + (b₁ • 1) ⊗ₜ s, (a₁ • 1) ⊗ₜ r + -(1 ⊗ₜ (a₂ • s))),
      (1 ⊗ₜ (a₂ • p) + (b₁ • 1) ⊗ₜ q, (a₁ • 1) ⊗ₜ p + -(1 ⊗ₜ (b₂ • q)))) : KoszulSum ι) =
      ((1 ⊗ₜ (b₂ * r + b₁ * s), 1 ⊗ₜ (a₁ * r - a₂ * s)),
        (1 ⊗ₜ (a₂ * p + b₁ * q), 1 ⊗ₜ (a₁ * p - b₂ * q))) := by
  simp only [TensorProduct.smul_tmul]
  simp only [TensorProduct.tmul_add, smul_eq_mul, sub_eq_add_neg, TensorProduct.tmul_neg]

/-- **A factorization with the matrices of the pairs `(a₁, b₁)` and `(a₂, b₂)`** in the basis `gen`
is one that can be identified with the official Koszul factorization `{(a₁, a₂), (b₁, b₂)}` so that
the basis goes to the standard one, up to the sign of the second even element. -/
theorem isTwoStep_iff (gen : Fin 2 ⊕ Fin 2 → K.Gen) :
    K.IsTwoStep a₁ b₁ a₂ b₂ gen ↔
      ∃ φ, IsIdentification K (Duplex.koszulFactorization 2 ![a₁, a₂] ![b₁, b₂]) φ ∧
        ∀ s, φ (K.basis (gen s)) = standardBasis ι s := by
  let F (v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ := Sum.elim
    (fun g => ∑ g', (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) _) g g' * v (.inr g'))
    (fun g => ∑ g', (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) _) g g' * v (.inl g'))
  let G (v : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ :=
    Sum.elim (fun g => v (.inl g)) (fun g => -v (.inr g))
  refine (exists_coordinates_iff (D := Duplex.koszulFactorization 2 ![a₁, a₂] ![b₁, b₂])
    (coordinates ι) (F := F) (G := G) (fun x => ?_) fun x => ?_).trans
      (exists_congr fun φ => and_congr_right fun _ => forall_congr' fun s => ?_)
  · obtain ⟨p, q, r, t, rfl⟩ := exists_eq_tmul x
    refine ((congrArg (coordinates ι) (differential_tmul a₁ b₁ a₂ b₂ p q r t)).trans
      (coordinates_apply _ _ _ _)).trans
        (Eq.trans ?_ (congrArg F (coordinates_apply p q r t).symm))
    funext s
    rcases s with s | s <;> fin_cases s <;> simp [F] <;> ring
  · obtain ⟨p, q, r, t, rfl⟩ := exists_eq_tmul x
    have h : -((1 : MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] r,
        (1 : MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] t) = (1 ⊗ₜ (-r), 1 ⊗ₜ (-t)) := by
      rw [Prod.neg_mk, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
    refine ((congrArg (fun x => coordinates ι (_, x)) h).trans (coordinates_apply _ _ _ _)).trans
      (Eq.trans ?_ (congrArg G (coordinates_apply p q r t).symm))
    funext s
    rcases s with s | s <;> fin_cases s <;> simp [G]
  · have h : (coordinates ι).symm (Pi.single s 1) = standardBasis ι s := by
      rcases s with s | s <;> fin_cases s <;>
        simp [coordinates, standardBasis, Algebra.TensorProduct.one_def]
    exact Eq.congr_right h

variable {a₁ b₁ a₂ b₂} in
/-- A factorization with the matrices of two pairs is a Koszul factorization in the official
sense. -/
theorem isKoszul_of_isTwoStep {gen : Fin 2 ⊕ Fin 2 → K.Gen} (h : K.IsTwoStep a₁ b₁ a₂ b₂ gen) :
    Koszul.IsKoszul K ![a₁, a₂] ![b₁, b₂] :=
  let ⟨φ, hφ, _⟩ := (isTwoStep_iff a₁ b₁ a₂ b₂ gen).1 h
  (isKoszul_iff _ _).2 ⟨φ, hφ⟩

end Published2.Links.KoszulSteps
