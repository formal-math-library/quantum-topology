/-
Entries of the homomorphisms of signed counts.
-/
import Canon.Lemmas.FurtherProofs.Excision.SignedCounts

/-!
# Entries of signed counts

The homomorphism of a signed count between the groups of two oriented relations has a matrix with
respect to their classes.

## Main definition

* `FarTopology.Excision.HasEntries`: the matrix of a signed count.

## Main result

* `FarTopology.Excision.HasEntries.comp_eq`: signed counts commute if their matrices do.
-/

namespace FarTopology.Excision

variable {α β C C' X : Type*} {R : α → α → ℤ → Prop} {R' : β → β → ℤ → Prop} {cls : α → C}
  {σ : α → ℤ} {cls' : β → C'} {σ' : β → ℤ} {N : α → X → β → ℤ → Prop} {n : C → C' → ℤ}

/-- The homomorphism of the signed count `N` has the entries `n` between the classes. -/
def HasEntries (R : α → α → ℤ → Prop) (R' : β → β → ℤ → Prop) (cls : α → C) (σ : α → ℤ)
    (cls' : β → C') (σ' : β → ℤ) (N : α → X → β → ℤ → Prop) (n : C → C' → ℤ) : Prop :=
  ∀ e : SignedQuotient R' ≃+ (C' →₀ ℤ),
    (∀ q, e (SignedQuotient.point R' q) = Finsupp.single (cls' q) (σ' q)) →
      ∀ p t, e (countHom R R' N (SignedQuotient.point R p)) t = σ p * n (cls p) t

theorem IsCountedBy.hasEntries {target : α → X → C'} {ε : α → X → ℤ}
    (hN : IsCountedBy cls σ cls' σ' N target ε n) (h : IsSignedBy R cls σ)
    (h' : IsSignedBy R' cls' σ') : HasEntries R R' cls σ cls' σ' N n := fun _ he =>
  hN.countHom_point h h' he

/-- **The homomorphism of a signed count** multiplies with the matrix of its entries. -/
theorem HasEntries.countHom_apply [Fintype C] (hN : HasEntries R R' cls σ cls' σ' N n)
    {e : SignedQuotient R ≃+ (C →₀ ℤ)}
    (he : ∀ p, e (SignedQuotient.point R p) = Finsupp.single (cls p) (σ p))
    {e' : SignedQuotient R' ≃+ (C' →₀ ℤ)}
    (he' : ∀ q, e' (SignedQuotient.point R' q) = Finsupp.single (cls' q) (σ' q))
    (z : SignedQuotient R) (t : C') : e' (countHom R R' N z) t = ∑ s, e z s * n s t := by
  let f : SignedQuotient R →+ ℤ := (Finsupp.applyAddHom t).comp (e'.toAddMonoidHom.comp
    (countHom R R' N))
  let g : SignedQuotient R →+ ℤ := ∑ s, (AddMonoidHom.mulRight (n s t)).comp
    ((Finsupp.applyAddHom s).comp e.toAddMonoidHom)
  have hg (z) : g z = ∑ s, e z s * n s t := by simp [g]
  rw [← hg]
  refine DFunLike.congr_fun (f := f) (g := g) (QuotientAddGroup.addMonoidHom_ext _
    (Finsupp.addHom_ext' fun p => AddMonoidHom.ext_int ?_)) z
  refine (hN e' he' p t).trans ((hg (SignedQuotient.point R p)).trans ?_).symm
  classical
  simp [he, Finsupp.single_apply]

/-- **Signed counts commute** with endomorphisms if their matrices do. -/
theorem HasEntries.comp_eq [Fintype C] [Fintype C'] {X₀ X₁ : Type*} {N₀ : α → X₀ → α → ℤ → Prop}
    {N₁ : β → X₁ → β → ℤ → Prop} {d : C → C → ℤ} {d' : C' → C' → ℤ}
    (hN : HasEntries R R' cls σ cls' σ' N n) (h : IsSignedBy R cls σ) (h' : IsSignedBy R' cls' σ')
    (h₀ : HasEntries R R cls σ cls σ N₀ d) (h₁ : HasEntries R' R' cls' σ' cls' σ' N₁ d')
    (hd : ∀ s t, ∑ x, d s x * n x t = ∑ y, n s y * d' y t) :
    (countHom R R' N).comp (countHom R R N₀) = (countHom R' R' N₁).comp (countHom R R' N) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨e', he'⟩ := h'.exists_equiv
  refine AddMonoidHom.ext fun z => e'.injective (Finsupp.ext fun t => ?_)
  simp only [AddMonoidHom.comp_apply, hN.countHom_apply he he', h₀.countHom_apply he he,
    h₁.countHom_apply he' he', Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := C'))]
  simp only [← Finset.mul_sum, hd]

/-- A signed count without configurations. -/
theorem countHom_eq_zero (h : ∀ p x q τ, N p x q τ → ¬ IsUnit τ) : countHom R R' N = 0 := by
  have h1 (p : α) : countValue R' N p = 0 := by
    rw [countValue]
    refine finsum_eq_zero_of_forall_eq_zero fun x => dif_neg fun h2 => ?_
    obtain ⟨_, ⟨q, τ, hN, hτ, -⟩, -⟩ := h2
    exact h p x q τ hN hτ
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun p => AddMonoidHom.ext_int ?_)
  exact (countHom_point (fun p q ε _ _ => by simp [h1]) p).trans (h1 p)

end FarTopology.Excision
