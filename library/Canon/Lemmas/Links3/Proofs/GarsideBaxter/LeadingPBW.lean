/-
The bases with leading terms that are leading bases over a torus.
-/
import Canon.Lemmas.Algebra.LeadingKoszul.Basic
import Canon.Published3.Algebra.PBWBasis

/-!
# Leading bases over a torus and bases with leading terms

The proofs use bases `x α * K μ` of monomials `x α` times elements `K μ` of a torus, with an order
of the exponents `α` for which products have leading terms. Such a basis is determined by its
members and the order. A basis is of this kind exactly when it has leading terms and the `K μ`
multiply as the lattice adds, act freely from the right and commute with the monomials up to
scalars.

* `Published3.Links.LeadingPBW.hasLeadingTerms_basis`: a leading basis has leading terms.
* `Published3.Links.LeadingPBW.eq_of_basis_eq`: it is determined by its order and its members.
* `Published3.Links.LeadingPBW.exists_leadingPBW_iff`: which bases are leading bases.
* `Published3.Links.LeadingPBW.exists_leadingPBW_iff_of_isEmpty`: the case without a torus, in which
  a basis with leading terms is a leading basis if the exponent zero belongs to `1`.
-/

open Module

namespace Published3.Links.LeadingPBW

variable {k A σ τ O : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid O] [LinearOrder O]

/-- **A leading basis over a torus has leading terms**, for the order of the exponents of its
monomials. -/
theorem hasLeadingTerms_basis (P : LeadingPBW k A σ τ O) :
    HasLeadingTerms (fun p => P.ord p.1) P.basis := by
  intro p q
  obtain ⟨c, hc, h⟩ := P.x_mul p.1 q.1
  refine ⟨Units.mk0 (P.twist p.2 q.1 * c) (mul_ne_zero (P.twist_ne_zero _ _) hc), ?_⟩
  have e : P.basis p * P.basis q - (P.twist p.2 q.1 * c) • P.basis (p + q) =
      P.twist p.2 q.1 • ((P.x p.1 * P.x q.1 - c • P.x (p.1 + q.1)) *
        P.K (.ofAdd (p.2 + q.2))) := by
    rw [P.basis_apply p, mul_assoc, P.K_mul_basis, P.basis_apply, P.basis_apply, sub_mul,
      smul_sub, mul_smul_comm, mul_assoc, smul_mul_assoc, smul_smul]
    rfl
  rw [Units.smul_def, Units.val_mk0, e]
  refine Submodule.smul_mem _ _ (Submodule.span_le
    (p := (Submodule.span k _).comap (LinearMap.mulRight k (P.K _))) |>.2 ?_ h)
  rintro _ ⟨r, hr, rfl⟩
  exact Submodule.subset_span ⟨(r.1, r.2 + (p.2 + q.2)), hr, (P.basis_mul_K _ _).symm⟩

/-- **A leading basis is determined** by the order of the exponents and by its members. -/
theorem eq_of_basis_eq {P Q : LeadingPBW k A σ τ O} (ho : P.ord = Q.ord) (hb : P.basis = Q.basis) :
    P = Q := by
  have hx : P.x = Q.x := funext fun α => by rw [P.x_eq_basis, Q.x_eq_basis, hb]
  have hK : P.K = Q.K := MonoidHom.ext fun μ => by
    have h1 := P.basis_apply (0, μ.toAdd)
    have h2 := Q.basis_apply (0, μ.toAdd)
    rw [P.x_zero, one_mul, ofAdd_toAdd] at h1
    rw [Q.x_zero, one_mul, ofAdd_toAdd] at h2
    rw [← h1, ← h2, hb]
  have ht : P.twist = Q.twist := funext₂ fun μ α => by
    have h1 := P.K_mul_basis μ (α, 0)
    rw [hK, hb, Q.K_mul_basis] at h1
    exact (smul_left_injective k (Q.basis.ne_zero _) h1).symm
  obtain ⟨ord, _, _, _, x, K, twist, _, _, basis, _, _⟩ := P
  obtain ⟨ord', _, _, _, x', K', twist', _, _, basis', _, _⟩ := Q
  subst ho hb hx hK ht
  rfl

/-- **Which bases are leading bases over a torus.** A basis that is indexed by the exponents of the
monomials and of the torus is one, for a given order of the exponents, exactly when it has leading
terms, its members for the torus multiply as the lattice adds and act on the others from the right,
and they commute with the monomials up to scalars. -/
theorem exists_leadingPBW_iff {ord : (σ → ℕ) →+ O} (hi : Function.Injective ord)
    (h0 : ∀ α, ord 0 ≤ ord α) (hw : WellFounded fun α β => ord α < ord β)
    (b : Basis ((σ → ℕ) × (τ → ℤ)) k A) :
    (∃ P : LeadingPBW k A σ τ O, P.ord = ord ∧ P.basis = b) ↔
      HasLeadingTerms (fun p => ord p.1) b ∧ b 0 = 1 ∧
        (∀ p μ, b p * b (0, μ) = b (p.1, p.2 + μ)) ∧
          ∀ μ α, ∃ c : k, b (0, μ) * b (α, 0) = c • b (α, μ) := by
  constructor
  · rintro ⟨P, rfl, rfl⟩
    have hK (μ) : P.basis (0, μ) = P.K (.ofAdd μ) := by rw [P.basis_apply, P.x_zero, one_mul]
    refine ⟨hasLeadingTerms_basis P, ?_, fun p μ => ?_, fun μ α => ⟨P.twist μ α, ?_⟩⟩
    · rw [← P.x_zero, P.x_eq_basis]
      rfl
    · rw [hK, P.basis_mul_K]
    · rw [hK, P.K_mul_basis, add_zero]
  · rintro ⟨hl, h1, hm, hc⟩
    choose t ht using hc
    refine ⟨{
      ord := ord
      ord_injective := hi
      ord_zero_le := h0
      wellFounded := hw
      x := fun α => b (α, 0)
      K := { toFun := fun μ => b (0, μ.toAdd)
             map_one' := h1
             map_mul' := fun μ ν => (hm (0, μ.toAdd) ν.toAdd).symm }
      twist := t
      x_zero := h1
      K_mul_x := fun μ α => (ht μ α).trans (congrArg _ ?_)
      basis := b
      basis_apply := fun p => ?_
      x_mul := fun α β => ?_ }, rfl, rfl⟩
    · exact ((hm (α, 0) μ).trans (by rw [zero_add])).symm
    · exact ((hm (p.1, 0) p.2).trans (by rw [zero_add])).symm
    · obtain ⟨c, hc⟩ := hl (α, 0) (β, 0)
      rw [Prod.mk_add_mk, add_zero] at hc
      exact ⟨c, c.ne_zero, hc⟩

/-- Leading terms do not depend on the names of the exponents. -/
theorem hasLeadingTerms_reindex_iff {M N D : Type*} [AddMonoid M] [AddMonoid N] [LinearOrder D]
    (e : M ≃+ N) (d : N → D) (b : Basis M k A) :
    HasLeadingTerms d (b.reindex e.toEquiv) ↔ HasLeadingTerms (fun m => d (e m)) b := by
  have hb (m) : b.reindex e.toEquiv (e m) = b m :=
    (b.reindex_apply _ _).trans (congrArg b (e.symm_apply_apply m))
  have h (c : D) : b.reindex e.toEquiv '' {n | d n < c} = b '' {m | d (e m) < c} := by
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨e.symm n, by simpa using hn, (b.reindex_apply _ _).symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨e m, hm, hb m⟩
  refine e.surjective.forall₂.trans (forall₂_congr fun m m' => exists_congr fun c => ?_)
  rw [← map_add, hb, hb, hb, h]

/-- **Which bases are leading bases without a torus**: those with leading terms in which the
exponent zero belongs to `1`. -/
theorem exists_leadingPBW_iff_of_isEmpty [IsEmpty τ] {ord : (σ → ℕ) →+ O}
    (hi : Function.Injective ord) (h0 : ∀ α, ord 0 ≤ ord α)
    (hw : WellFounded fun α β => ord α < ord β) (b : Basis (σ → ℕ) k A) :
    (∃ P : LeadingPBW k A σ τ O, P.ord = ord ∧
      P.basis.reindex (Equiv.prodUnique (σ → ℕ) (τ → ℤ)) = b) ↔
        HasLeadingTerms ord b ∧ b 0 = 1 := by
  let e : (σ → ℕ) × (τ → ℤ) ≃+ (σ → ℕ) := AddEquiv.prodUnique
  obtain ⟨b, rfl⟩ : ∃ b' : Basis ((σ → ℕ) × (τ → ℤ)) k A, b'.reindex e.toEquiv = b :=
    ⟨b.reindex e.toEquiv.symm, by ext; simp⟩
  have h (P : LeadingPBW k A σ τ O) : P.basis.reindex (Equiv.prodUnique (σ → ℕ) (τ → ℤ)) =
      b.reindex e.toEquiv ↔ P.basis = b := by
    refine ⟨fun h => Basis.eq_of_apply_eq fun p => ?_, fun h => h ▸ rfl⟩
    have := congrArg (fun c => c (e p)) h
    simp only [Basis.reindex_apply] at this
    exact (congrArg P.basis (Equiv.symm_apply_apply _ p)).symm.trans
      (this.trans (congrArg b (e.symm_apply_apply p)))
  have hμ (p : (σ → ℕ) × (τ → ℤ)) (μ : τ → ℤ) : (p.1, μ) = p :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have h1 : b.reindex e.toEquiv 0 = b 0 :=
    (b.reindex_apply _ _).trans (congrArg b (map_zero e.symm))
  simp only [h]
  rw [exists_leadingPBW_iff hi h0 hw, hasLeadingTerms_reindex_iff, h1]
  refine and_congr_right fun _ => and_iff_left_of_imp fun h1 => ⟨fun p μ => ?_, fun μ α => ⟨1, ?_⟩⟩
  · rw [show ((0 : σ → ℕ), μ) = 0 from hμ 0 μ, h1, mul_one, hμ]
  · rw [show ((0 : σ → ℕ), μ) = 0 from hμ 0 μ, h1, one_mul, one_smul, hμ (α, μ) 0]

end Published3.Links.LeadingPBW
