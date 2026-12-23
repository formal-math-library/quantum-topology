/-
The order of the Alexander module of a surgered closed braid with one component set to one.
-/
import Canon.Lemmas.FurtherTheorems.Torres.LoopMatrix

/-!
# Setting the variable of a component to one

Let `G` be presented by the Artin relators of a braid word and the loop words at some slots, and
let `G'` be its quotient by the generators of one more component, the cycle of the strand `b`.
Let `ψ` and `ψ'` map `G` and `G'` onto commutative groups, with `F ∘ ψ = ψ'` along the quotient.
Then `F` sends an order of the Alexander module of `(G, ψ)` to `ψ' β - 1` times an order of that of
`(G', ψ')`, for the loop word `β` of `b`
(`FurtherTheorems.Torres.associated_mapDomain_of_isRelPrime`); if `ψ'` has an infinite cyclic target,
the first order is to be multiplied by `t - 1`
(`FurtherTheorems.Torres.associated_mapDomain_of_generator`).
-/

open AddMonoidAlgebra Alexander Burau
open scoped BigOperators Matrix

namespace FurtherTheorems.Torres

section Cofactor

variable {α : Type*} [DecidableEq α] [Fintype α] {A : Type*} [AddCommGroup A]
  {G : Type*} [Group G] {ι : Type*} {r : ι → FreeGroup α} {π : FreeGroup α →* G}
  {ψ : G →* Multiplicative A}

/-- **A square presentation in several variables.**  Let the rows of a square matrix `M` span the
free differentials of the relators, let a vector with a unit at `q` kill `M` from the left, and let
`ψ x_q - 1` be relatively prime to some `ψ x_q' - 1`.  Then the principal cofactor of `M` at `q` is
`ψ x_q - 1` times an order of the Alexander module. -/
theorem associated_adjugate_of_isRelPrime [IsDomain (AddMonoidAlgebra ℤ A)]
    [IsGCDMonoid (AddMonoidAlgebra ℤ A)] [IsNoetherianRing (AddMonoidAlgebra ℤ A)]
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))
    (hψ : Function.Surjective ψ) {M : Matrix α α (AddMonoidAlgebra ℤ A)}
    (hM : multiRel r (ψ.comp π) = Submodule.span (AddMonoidAlgebra ℤ A) (Set.range M))
    {l : α → AddMonoidAlgebra ℤ A} (hl : l ᵥ* M = 0) {q q' : α} (hlq : IsUnit (l q))
    (hrel : IsRelPrime (single (ψ (π (FreeGroup.of q))).toAdd 1 - 1 : AddMonoidAlgebra ℤ A)
      (single (ψ (π (FreeGroup.of q'))).toAdd 1 - 1))
    {Δ : AddMonoidAlgebra ℤ A}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) Δ) :
    Associated (M.adjugate q q) ((single (ψ (π (FreeGroup.of q))).toAdd 1 - 1) * Δ) := by
  obtain ⟨hd, hd'⟩ := (isOrder_multiModule_iff_of_isRelPrime r π ψ hπ hker hψ (FreeGroup.of q)
    (FreeGroup.of q') hrel Δ).1 hΔ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨q⟩).ne'
  let E : Fin (m + 1) ≃ α := (Fintype.equivFinOfCardEq hm).symm
  have hE : (multiMatrix r (ψ.comp π)).elementaryIdeal 1 = (M.submatrix E E).elementaryIdeal 1 := by
    refine Matrix.elementaryIdeal_eq_of_linearEquiv _ _ (Submodule.Quotient.equiv _ _
      (LinearEquiv.funCongrLeft (AddMonoidAlgebra ℤ A) (AddMonoidAlgebra ℤ A) E) ?_) 1
    refine (congrArg (Submodule.map _) hM).trans ((Submodule.map_span _ _).trans ?_)
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨E.symm i, funext fun c => by simp [LinearEquiv.funCongrLeft_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨M (E i), ⟨E i, rfl⟩, rfl⟩
  rw [hE] at hd hd'
  have hs : M *ᵥ augVec (ψ.comp π) = 0 := by
    have h : multiRel r (ψ.comp π) ≤ LinearMap.ker (augLinear (ψ.comp π)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact congrFun (multiMatrix_mulVec_augVec (ψ.comp π) r (comp_relator_eq_one r π ψ hker)) i
    funext i
    exact h (hM ▸ Submodule.subset_span ⟨i, rfl⟩)
  have h := Matrix.associated_adjugate_of_isRelPrime (M.submatrix E E) (l ∘ E)
    (augVec (ψ.comp π) ∘ E) (by rw [Matrix.submatrix_vecMul_equiv]; simp [Function.comp_assoc, hl])
    (by rw [Matrix.submatrix_mulVec_equiv]; simp [Function.comp_assoc, hs]) (E.symm q) (E.symm q')
    (by simpa using hlq) (by simpa [augVec] using hrel) hd hd'
  rw [Matrix.adjugate_submatrix_equiv_self] at h
  simpa [augVec] using h

end Cofactor

section Reduction

variable {N k : ℕ} {w : List (Fin (N + 1 - 1) × Bool)} {f : Fin k → Fin (N + 1)}
  {G G' : Type*} [Group G] [Group G'] {π : FreeGroup (Fin (N + 1)) →* G} {j : G →* G'}
  {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] {F : H →+ H'}
  {ψ : G →* Multiplicative H} {ψ' : G' →* Multiplicative H'}

/-- A homomorphism that kills the Artin relators and the generator of a strand kills the
generators of its component. -/
theorem apply_eq_one_of_sameCycle {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {g : FreeGroup (Fin n) →* G} (hg : ∀ r, g (Braid.artinRelator w r) = 1) {b r : Fin n}
    (hb : g (FreeGroup.of b) = 1) (hr : (Braid.strandPerm w).SameCycle b r) :
    g (FreeGroup.of r) = 1 := by
  have hstep : ∀ s, g (FreeGroup.of s) = 1 → g (FreeGroup.of (Braid.strandPerm w s)) = 1 :=
    fun s hs => by
      have h := hg s
      rw [Braid.artinRelator, map_mul, map_inv, hs, inv_one, one_mul,
        Braid.artinWordEquiv_of_eq_strandConjugator, map_mul, map_mul, map_inv,
        mul_inv_eq_one, mul_eq_left] at h
      exact h
  obtain ⟨i, rfl⟩ := hr.exists_nat_pow_eq
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hstep _ (ih ⟨i, by simp⟩)

/-- **The presentation without a component, and its cofactor.**  The quotient by the generators of
the cycle of `b` is presented on the other strands, with a square matrix whose rows span the
relations, and `F` sends an order of the first Alexander module, times `t - 1` for the colour `t`
of the strand `a`, to the principal cofactor of this matrix at `a` times `ψ' β - 1`, for the loop
word `β` of `b`. -/
theorem exists_presentation_offCycle
    [IsDomain (AddMonoidAlgebra ℤ H)] [IsGCDMonoid (AddMonoidAlgebra ℤ H)]
    [IsNoetherianRing (AddMonoidAlgebra ℤ H)]
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    {b : Fin (N + 1)} (hb : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) b)
    (hj : Function.Surjective j) (hjker : j.ker = Subgroup.normalClosure {π (FreeGroup.of b)})
    (hψ : Function.Surjective ψ)
    (hcomp : ψ'.comp j = (AddMonoidHom.toMultiplicative F).comp ψ)
    {a : Fin (N + 1)} (ha : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) a)
    (hab : ¬ (Braid.strandPerm w).SameCycle b a)
    (hrel : IsRelPrime (single (ψ (π (FreeGroup.of a))).toAdd 1 - 1 : AddMonoidAlgebra ℤ H)
      (single (ψ (π (FreeGroup.of b))).toAdd 1 - 1))
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule ψ hψ) Δ) :
    ∃ (π' : FreeGroup (OffCycle w b) →* G') (r' : Fin (N + 1) ⊕ Fin k → FreeGroup (OffCycle w b))
      (M : Matrix (OffCycle w b) (OffCycle w b) (AddMonoidAlgebra ℤ H'))
      (l : OffCycle w b → AddMonoidAlgebra ℤ H'),
      (∀ r, π' (FreeGroup.of r) = j (π (FreeGroup.of r))) ∧ Function.Surjective π' ∧
      π'.ker = Subgroup.normalClosure (Set.range r') ∧
      multiRel r' (ψ'.comp π') = Submodule.span (AddMonoidAlgebra ℤ H') (Set.range M) ∧
      l ᵥ* M = 0 ∧ IsUnit (l ⟨a, hab⟩) ∧
      Associated ((single (ψ' (j (π (FreeGroup.of a)))).toAdd 1 - 1) * mapDomain F Δ)
        ((single (ψ' (j (π (Dichromatic.loopWord w b)))).toAdd 1 - 1) *
          M.adjugate ⟨a, hab⟩ ⟨a, hab⟩) := by
  classical
  set r := Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  -- the colours of the group and those with the component set to one
  have hr := comp_relator_eq_one r π ψ hker
  set χ : FreeGroup (Fin (N + 1)) →* Multiplicative H' :=
    (AddMonoidHom.toMultiplicative F).comp (ψ.comp π) with hχdef
  have hχv : ∀ x, χ x = ψ' (j (π x)) := fun x =>
    (DFunLike.congr_fun hcomp (π x)).symm
  have hχ : ∀ s, χ (Braid.artinRelator w s) = 1 := fun s =>
    (congrArg (AddMonoidHom.toMultiplicative F) (hr (Sum.inl s))).trans (map_one _)
  have hB : ∀ i, χ (Dichromatic.loopWord w (f i)) = 1 := fun i =>
    (congrArg (AddMonoidHom.toMultiplicative F) (hr (Sum.inr i))).trans (map_one _)
  have hjb : j (π (FreeGroup.of b)) = 1 := by
    rw [← MonoidHom.mem_ker, hjker]
    exact Subgroup.subset_normalClosure rfl
  have h1 : χ (FreeGroup.of b) = 1 := by rw [hχv, hjb, map_one]
  -- the group without the component
  have hrel1 : ∀ s, (j.comp π) (Braid.artinRelator w s) = 1 := fun s => by
    have h : Braid.artinRelator w s ∈ π.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure ⟨Sum.inl s, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]
  have hrange : ∀ s, s ∉ Set.range (Subtype.val : OffCycle w b → Fin (N + 1)) ↔
      (Braid.strandPerm w).SameCycle b s := fun s => by
    rw [Subtype.range_val_subtype, Set.mem_ofPred_eq, not_not]
  obtain ⟨π', hπ'of, hπ'comp, hπ', hπ'ker⟩ := exists_presentation_keepGen
    (Subtype.val_injective : Function.Injective (Subtype.val : OffCycle w b → Fin (N + 1)))
    r π hπ hker j hj (fun s hs => apply_eq_one_of_sameCycle hrel1 hjb ((hrange s).1 hs)) (by
      rw [hjker]
      exact Subgroup.normalClosure_mono (Set.singleton_subset_iff.2
        ⟨_, ⟨b, (hrange b).2 (Equiv.Perm.SameCycle.refl _ _), rfl⟩, rfl⟩))
  have hcomp' : (ψ'.comp π').comp (keepGen Subtype.val) = χ := by
    rw [MonoidHom.comp_assoc, hπ'comp, ← MonoidHom.comp_assoc, hcomp]
    rfl
  obtain ⟨l, hl, hla⟩ := exists_vecMul_loopMatrix_eq_zero hf hχ hB ha
  refine ⟨π', _, (loopMatrix w f χ).submatrix Subtype.val Subtype.val, fun s => l s, hπ'of, hπ',
    hπ'ker, multiRel_keepGen_eq_span hχ hb h1 hf hB hcomp', vecMul_submatrix_loopMatrix hχ hb h1 hl,
    hla, ?_⟩
  -- the cofactor over the first group
  obtain ⟨l₀, hl₀, hl₀a⟩ := exists_vecMul_loopMatrix_eq_zero hf (χ := ψ.comp π)
    (fun s => hr (Sum.inl s)) (fun i => hr (Sum.inr i)) ha
  have hcof := (associated_adjugate_of_isRelPrime hπ hker hψ (multiRel_eq_span_loopMatrix hf
    (fun s => hr (Sum.inl s)) (fun i => hr (Sum.inr i))) hl₀ hl₀a hrel hΔ).map
      (mapDomainRingHom ℤ F)
  have hmap : mapDomainRingHom ℤ F ((loopMatrix w f (ψ.comp π)).adjugate a a) =
      (loopMatrix w f χ).adjugate a a := by
    rw [hχdef, loopMatrix_comp F hinj, ← RingHom.map_adjugate]
    rfl
  have ha' : mapDomainRingHom ℤ F (single (ψ (π (FreeGroup.of a))).toAdd 1 - 1) =
      single (ψ' (j (π (FreeGroup.of a)))).toAdd 1 - 1 := by
    rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, ← hχv]
    rfl
  rw [hmap, map_mul, ha', adjugate_loopMatrix_of_trivial hχ hb h1 ⟨a, hab⟩, hχv] at hcof
  exact hcof.symm.trans (((Associated.of_eq (neg_sub _ _).symm).trans
    (Associated.neg_left (Associated.refl _))).mul_right _)

/-- **Setting the variable of a component to one, several variables left.**  Here `a` and `a'` are
strands of two of the components that are left. -/
theorem associated_mapDomain_of_isRelPrime
    [IsDomain (AddMonoidAlgebra ℤ H)] [IsGCDMonoid (AddMonoidAlgebra ℤ H)]
    [IsNoetherianRing (AddMonoidAlgebra ℤ H)] [IsDomain (AddMonoidAlgebra ℤ H')]
    [IsGCDMonoid (AddMonoidAlgebra ℤ H')] [IsNoetherianRing (AddMonoidAlgebra ℤ H')]
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    {b : Fin (N + 1)} (hb : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) b)
    (hj : Function.Surjective j) (hjker : j.ker = Subgroup.normalClosure {π (FreeGroup.of b)})
    (hψ : Function.Surjective ψ) (hψ' : Function.Surjective ψ')
    (hcomp : ψ'.comp j = (AddMonoidHom.toMultiplicative F).comp ψ)
    {a a' : Fin (N + 1)} (ha : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) a)
    (hab : ¬ (Braid.strandPerm w).SameCycle b a)
    (hab' : ¬ (Braid.strandPerm w).SameCycle b a')
    (hrel : IsRelPrime (single (ψ (π (FreeGroup.of a))).toAdd 1 - 1 : AddMonoidAlgebra ℤ H)
      (single (ψ (π (FreeGroup.of b))).toAdd 1 - 1))
    (hrel' : IsRelPrime
      (single (ψ' (j (π (FreeGroup.of a)))).toAdd 1 - 1 : AddMonoidAlgebra ℤ H')
      (single (ψ' (j (π (FreeGroup.of a')))).toAdd 1 - 1))
    (hne : (single (ψ' (j (π (FreeGroup.of a)))).toAdd 1 - 1 : AddMonoidAlgebra ℤ H') ≠ 0)
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule ψ hψ) Δ)
    {Δ' : AddMonoidAlgebra ℤ H'}
    (hΔ' : Module.IsOrderB (AddMonoidAlgebra ℤ H') (MultiModule ψ' hψ') Δ') :
    Associated (mapDomain F Δ)
      ((single (ψ' (j (π (Dichromatic.loopWord w b)))).toAdd 1 - 1) * Δ') := by
  obtain ⟨π', r', M, l, hof, hπ', hker', hM, hl, hla, h⟩ :=
    exists_presentation_offCycle hf hπ hker hb hj hjker hψ hcomp ha hab hrel hΔ
  have h' := associated_adjugate_of_isRelPrime (q' := ⟨a', hab'⟩) hπ' hker' hψ' hM hl hla
    (by rw [hof, hof]; exact hrel') hΔ'
  rw [hof] at h'
  exact (h.trans ((h'.mul_left _).trans (Associated.of_eq (mul_left_comm _ _ _)))).of_mul_left
    (Associated.refl _) hne

/-- **Setting the variable of a component to one, one variable left.**  Here the colour of the
strand `a` of the component that is left generates the group of the colours. -/
theorem associated_mapDomain_of_generator
    [IsDomain (AddMonoidAlgebra ℤ H)] [IsGCDMonoid (AddMonoidAlgebra ℤ H)]
    [IsNoetherianRing (AddMonoidAlgebra ℤ H)] [IsDomain (AddMonoidAlgebra ℤ H')]
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    {b : Fin (N + 1)} (hb : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) b)
    (hj : Function.Surjective j) (hjker : j.ker = Subgroup.normalClosure {π (FreeGroup.of b)})
    (hψ : Function.Surjective ψ) (hψ' : Function.Surjective ψ')
    (hcomp : ψ'.comp j = (AddMonoidHom.toMultiplicative F).comp ψ)
    {a : Fin (N + 1)} (ha : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) a)
    (hab : ¬ (Braid.strandPerm w).SameCycle b a)
    (hrel : IsRelPrime (single (ψ (π (FreeGroup.of a))).toAdd 1 - 1 : AddMonoidAlgebra ℤ H)
      (single (ψ (π (FreeGroup.of b))).toAdd 1 - 1))
    (hgen : ∀ h : H', ∃ n : ℤ, h = n • (ψ' (j (π (FreeGroup.of a)))).toAdd)
    (hne : (single (ψ' (j (π (FreeGroup.of a)))).toAdd 1 - 1 : AddMonoidAlgebra ℤ H') ≠ 0)
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule ψ hψ) Δ)
    {Δ' : AddMonoidAlgebra ℤ H'}
    (hΔ' : Module.IsOrderB (AddMonoidAlgebra ℤ H') (MultiModule ψ' hψ') Δ') :
    Associated ((single (ψ' (j (π (FreeGroup.of a)))).toAdd 1 - 1) * mapDomain F Δ)
      ((single (ψ' (j (π (Dichromatic.loopWord w b)))).toAdd 1 - 1) * Δ') := by
  obtain ⟨π', r', M, l, hof, hπ', hker', hM, hl, hla, h⟩ :=
    exists_presentation_offCycle hf hπ hker hb hj hjker hψ hcomp ha hab hrel hΔ
  have h' := isOrder_adjugate_of_generator r' π' ψ' hπ' hker' hψ' M hM l hl ⟨a, hab⟩ hla
    (by rw [hof]; exact hgen) (by rw [hof]; exact hne)
  exact h.trans ((h'.associated hΔ').mul_left _)

end Reduction

end FurtherTheorems.Torres
