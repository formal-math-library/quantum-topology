import Canon.TopologicalTheories.Excision.SignedQuotient

/-!
# Signed counts as matrices

Let the pairs of a signed relation be the pairs of one class, with the product of the signs of the
two points as their sign.  Then the group on the points modulo the relation is free on the classes,
and the homomorphism of a signed count has as its entries the numbers of configurations.

## Main results

* `FarTopology.Excision.IsSignedBy.exists_equiv`: the group.
* `FarTopology.Excision.IsCountedBy.countHom_point`: the homomorphism.
-/

open Set

noncomputable section

namespace FarTopology.Excision

variable {α β C C' X : Type*} {R : α → α → ℤ → Prop} {R' : β → β → ℤ → Prop} {cls : α → C}
  {σ : α → ℤ} {cls' : β → C'} {σ' : β → ℤ}

/-- The signed relation `R` joins the points of each class of `cls`, with the products of the
signs `σ`. -/
structure IsSignedBy (R : α → α → ℤ → Prop) (cls : α → C) (σ : α → ℤ) : Prop where
  surjective : Function.Surjective cls
  isUnit (p : α) : IsUnit (σ p)
  iff {p q : α} {ε : ℤ} : IsUnit ε → (R p q ε ↔ cls p = cls q ∧ ε = σ p * σ q)

/-- **The group of an oriented relation** is free on the classes. -/
theorem IsSignedBy.exists_equiv (h : IsSignedBy R cls σ) :
    ∃ e : SignedQuotient R ≃+ (C →₀ ℤ),
      ∀ p, e (SignedQuotient.point R p) = Finsupp.single (cls p) (σ p) := by
  let v : α → C →₀ ℤ := fun p => Finsupp.single (cls p) (σ p)
  have hle : signedRelations R ≤
      (Finsupp.liftAddHom fun p => zmultiplesHom (C →₀ ℤ) (v p)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨a, b, ε, hR, hε, rfl⟩
    obtain ⟨hab, rfl⟩ := (h.iff hε).1 hR
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, v, hab, Finsupp.smul_single, smul_eq_mul, mul_assoc, one_mul,
      Int.isUnit_mul_self (h.isUnit b), mul_one, sub_self]
  let f : SignedQuotient R →+ (C →₀ ℤ) := QuotientAddGroup.lift _ _ hle
  have hf (p : α) : f (SignedQuotient.point R p) = v p := by
    simp [f, SignedQuotient.point]
  let c := Function.surjInv h.surjective
  let g : (C →₀ ℤ) →+ SignedQuotient R := Finsupp.liftAddHom fun s =>
    zmultiplesHom _ (σ (c s) • SignedQuotient.point R (c s))
  have hg (p : α) : g (v p) = SignedQuotient.point R p := by
    have hp : R p (c (cls p)) (σ p * σ (c (cls p))) :=
      (h.iff ((h.isUnit p).mul (h.isUnit _))).2 ⟨(Function.surjInv_eq h.surjective _).symm, rfl⟩
    simp only [g, v, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, smul_smul]
    exact (SignedQuotient.point_eq_zsmul hp ((h.isUnit p).mul (h.isUnit _))).symm
  refine ⟨f.toAddEquiv g ?_ ?_, hf⟩
  · refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun p => ?_)
    refine AddMonoidHom.ext_int ?_
    exact (congrArg g (hf p)).trans (hg p)
  · refine Finsupp.addHom_ext' fun s => AddMonoidHom.ext_int ?_
    have hs : cls (c s) = s := Function.surjInv_eq h.surjective s
    simp [g, hf, v, hs, Int.isUnit_mul_self (h.isUnit _)]

/-- The configurations of `N` end in the classes `target` with the signs `ε`, and `n s t` is their
number from a point of the class `s` to the class `t`, counted with these signs. -/
structure IsCountedBy (cls : α → C) (σ : α → ℤ) (cls' : β → C') (σ' : β → ℤ)
    (N : α → X → β → ℤ → Prop) (target : α → X → C') (ε : α → X → ℤ) (n : C → C' → ℤ) :
    Prop where
  finite (p : α) : {x | ∃ q τ, IsUnit τ ∧ N p x q τ}.Finite
  eq {p : α} {x : X} {q : β} {τ : ℤ} : N p x q τ → IsUnit τ →
    cls' q = target p x ∧ τ = σ p * ε p x * σ' q
  eq_sum (p : α) (t : C') : n (cls p) t =
    ∑ᶠ x ∈ {x | (∃ q τ, IsUnit τ ∧ N p x q τ) ∧ target p x = t}, ε p x

/-- **The homomorphism of a signed count** has the numbers of configurations as its entries. -/
theorem IsCountedBy.countHom_point {N : α → X → β → ℤ → Prop} {target : α → X → C'}
    {ε : α → X → ℤ} {n : C → C' → ℤ} (hN : IsCountedBy cls σ cls' σ' N target ε n)
    (h : IsSignedBy R cls σ) (h' : IsSignedBy R' cls' σ') {e' : SignedQuotient R' ≃+ (C' →₀ ℤ)}
    (he' : ∀ q, e' (SignedQuotient.point R' q) = Finsupp.single (cls' q) (σ' q)) (p : α) (t : C') :
    e' (countHom R R' N (SignedQuotient.point R p)) t = σ p * n (cls p) t := by
  classical
  have key (p : α) (t : C') : e' (countValue R' N p) t = σ p * n (cls p) t := by
    let S : Set X := {x | ∃ q τ, IsUnit τ ∧ N p x q τ}
    let F : X → C' →₀ ℤ := S.indicator fun x => Finsupp.single (target p x) (σ p * ε p x)
    have hv {x : X} {q : β} {τ : ℤ} (hx : N p x q τ) (hτ : IsUnit τ) :
        e' (τ • SignedQuotient.point R' q) = F x := by
      have hS : x ∈ S := ⟨q, τ, hτ, hx⟩
      obtain ⟨hq, hτ'⟩ := hN.eq hx hτ
      simp only [F, indicator_of_mem hS]
      rw [map_zsmul, he', hq, hτ', Finsupp.smul_single, smul_eq_mul, mul_assoc,
        Int.isUnit_mul_self (h'.isUnit q), mul_one]
    have hF : e' (countValue R' N p) = ∑ᶠ x, F x := by
      rw [countValue, AddEquiv.map_finsum]
      refine finsum_congr fun x => ?_
      split_ifs with hx
      · obtain ⟨q, τ, hxq, hτ, hval⟩ := hx.choose_spec.1
        rw [hval, hv hxq hτ]
      · rw [map_zero]
        have hS : x ∉ S := by
          rintro ⟨q, τ, hτ, hxq⟩
          refine hx ⟨τ • SignedQuotient.point R' q, ⟨q, τ, hxq, hτ, rfl⟩, ?_⟩
          rintro _ ⟨q', τ', hxq', hτ', rfl⟩
          exact e'.injective ((hv hxq' hτ').trans (hv hxq hτ).symm)
        simp only [F, indicator_of_notMem hS]
    have hfin : (Function.support F).Finite := (hN.finite p).subset support_indicator_subset
    rw [hF, ← Finsupp.applyAddHom_apply, AddMonoidHom.map_finsum _ hfin, hN.eq_sum, finsum_mem_def,
      ← smul_eq_mul, smul_finsum]
    refine finsum_congr fun x => ?_
    have hS : x ∈ {x | (∃ q τ, IsUnit τ ∧ N p x q τ) ∧ target p x = t} ↔
      x ∈ S ∧ target p x = t := Iff.rfl
    simp only [F, indicator_apply, hS]
    by_cases hx : x ∈ S <;> by_cases ht : target p x = t <;> simp [hx, ht]
  refine (congrArg (fun z => e' z t) (FarTopology.Excision.countHom_point
    (fun p q δ hR hδ => e'.injective (Finsupp.ext fun s => ?_)) p)).trans (key p t)
  obtain ⟨hpq, rfl⟩ := (h.iff hδ).1 hR
  rw [map_zsmul, Finsupp.smul_apply, key, key, hpq, smul_eq_mul, ← mul_assoc, mul_assoc (σ p),
    Int.isUnit_mul_self (h.isUnit q), mul_one]

end FarTopology.Excision

end
