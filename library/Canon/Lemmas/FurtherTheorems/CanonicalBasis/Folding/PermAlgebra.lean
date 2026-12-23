import Canon.Lemmas.KLR.Positivity.OperatorRep
import Canon.Lemmas.KLR.Positivity.Relabel
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Rotation

/-!
# Permutations of the vertices acting on the algebras of a quiver

A permutation of the vertices of a quiver that keeps the numbers of arrows and the multiset `N` acts
on the algebra `R(N)`: it renames the vertices in the generators. On the operators between words it
renames the variables.

* `KLRAlgebra.permSeq`: the action on sequences.
* `KLRAlgebra.exists_permAlgebra`: the action on the algebra.
-/

open MvPolynomial QuantumGroup.PositivityRoute

namespace KLRAlgebra

/-- Renaming the vertices in the generators, for any name of the image of the multiset. -/
theorem exists_permHom {I k : Type*} [CommRing k] {ρ : Equiv.Perm I} {N M : Multiset I}
    (h : N.map ρ = M) (Q : I → I → MvPolynomial (Fin 2) k) :
    ∃ φ : KLRAlgebra (fun x y => Q (ρ x) (ρ y)) N →ₐ[k] KLRAlgebra Q M,
      ∀ (hc : Multiset.card N = Multiset.card M) (s : Seq N) (t : Seq M),
        (∀ a, t (finCongr hc a) = ρ (s a)) → φ (idem _ s) = idem Q t ∧
          (∀ a, φ (dot _ a s) = dot Q (finCongr hc a) t) ∧
            ∀ a, φ (cross _ a s) = cross Q (finCongr (congrArg (· - 1) hc) a) t := by
  subst h
  refine ⟨relabel ρ.toEmbedding Q N, fun hc s t ht => ?_⟩
  obtain rfl : relabelSeq ρ.toEmbedding N s = t := Seq.ext fun a => by
    obtain ⟨a, rfl⟩ := (finCongr hc).surjective a
    exact (relabelSeq_apply ρ.toEmbedding N s a).trans (ht a).symm
  exact ⟨relabel_gen _ Q N _, fun a => relabel_gen _ Q N _, fun a => relabel_gen _ Q N _⟩

section Seq

variable {I : Type*} {ρ : Equiv.Perm I} {N : Multiset I} (hN : N.map ρ = N)

/-- The sequence of the images under a permutation of the vertices. -/
def permSeq (s : Seq N) : Seq N :=
  ⟨fun a => ρ (s a), (Multiset.map_map ρ s.1 _).symm.trans ((congrArg _ s.2).trans hN)⟩

theorem permSeq_apply (s : Seq N) (a : Fin (Multiset.card N)) : permSeq hN s a = ρ (s a) := rfl

theorem permSeq_injective : Function.Injective (permSeq hN) := fun _ _ h =>
  Seq.ext fun a => ρ.injective (congrFun (congrArg Subtype.val h) a)

theorem permSeq_bijective : Function.Bijective (permSeq hN) :=
  Finite.injective_iff_bijective.1 (permSeq_injective hN)

/-- **The action of a permutation of the vertices on an algebra `R(N)`.** -/
theorem exists_permEquiv {k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ : ∀ x y, Q (ρ x) (ρ y) = Q x y) :
    ∃ σ : KLRAlgebra Q N ≃ₐ[k] KLRAlgebra Q N, ∀ s, σ (idem Q s) = idem Q (permSeq hN s) ∧
      (∀ a, σ (dot Q a s) = dot Q a (permSeq hN s)) ∧
        ∀ a, σ (cross Q a s) = cross Q a (permSeq hN s) := by
  have hN' : N.map ρ.symm = N := by
    conv_lhs => rw [← hN, Multiset.map_map]
    simp
  have hσ := exists_permHom hN Q
  have hτ := exists_permHom hN' Q
  rw [show (fun x y => Q (ρ x) (ρ y)) = Q from funext₂ hQ] at hσ
  rw [show (fun x y => Q (ρ.symm x) (ρ.symm y)) = Q from funext₂ fun x y => by
    rw [← hQ, ρ.apply_symm_apply, ρ.apply_symm_apply]] at hτ
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨τ, hτ⟩ := hτ
  replace hσ := fun s => hσ rfl s (permSeq hN s) fun _ => rfl
  replace hτ := fun s => hτ rfl (permSeq hN s) s fun a => (ρ.symm_apply_apply (s a)).symm
  have hs := (permSeq_bijective hN).surjective
  exact ⟨.ofAlgHom σ τ
    (hom_ext _ (hs.forall.2 fun s => (congrArg σ (hτ s).1).trans (hσ s).1)
      (fun a => hs.forall.2 fun s => (congrArg σ ((hτ s).2.1 a)).trans ((hσ s).2.1 a))
      fun a => hs.forall.2 fun s => (congrArg σ ((hτ s).2.2 a)).trans ((hσ s).2.2 a))
    (hom_ext _ (fun s => (congrArg τ (hσ s).1).trans (hτ s).1)
      (fun a s => (congrArg τ ((hσ s).2.1 a)).trans ((hτ s).2.1 a))
      fun a s => (congrArg τ ((hσ s).2.2 a)).trans ((hτ s).2.2 a)), hσ⟩

end Seq

variable {I : Type} {ρ : Equiv.Perm I} {N : Multiset I} (hN : N.map ρ = N) [Fintype I]
  [LinearOrder I]

/-- The strands of the renamed variables in the renamed sequence. -/
theorem seqPlace_permSeq {π : Equiv.Perm (Var (seqWeight N))}
    (hπ : ∀ x, (π x).1 = ρ x.1 ∧ ((π x).2 : ℕ) = x.2) (s : Seq N) (x : Var (seqWeight N)) :
    seqPlace (permSeq hN s) (π x) = seqPlace s x := by
  have h := eq_seqPlace (permSeq hN s) (fun x => seqPlace s (π.symm x)) (fun x => ?_)
    fun c r r' hr => ?_
  · exact (congrFun h (π x)).symm.trans (congrArg _ (π.symm_apply_apply x))
  · rw [permSeq_apply, seq_seqPlace, ← (hπ _).1, π.apply_symm_apply]
  · have h1 := hπ (π.symm ⟨c, r⟩)
    have h2 := hπ (π.symm ⟨c, r'⟩)
    rw [π.apply_symm_apply] at h1 h2
    generalize π.symm ⟨c, r⟩ = y at h1 ⊢
    generalize π.symm ⟨c, r'⟩ = z at h2 ⊢
    obtain ⟨y, t⟩ := y
    obtain ⟨z, t'⟩ := z
    obtain rfl : y = z := ρ.injective (h1.1.symm.trans h2.1)
    exact seqPlace_lt_seqPlace s (Fin.lt_def.2 (by rw [← h1.2, ← h2.2]; exact hr))

/-- **The action of a permutation of the vertices on the algebra of a quiver.** -/
theorem exists_permAlgebra (Γ : Quiver I)
    (hρ : ∀ x y, Nat.card (Γ.Hom (ρ x) (ρ y)) = Nat.card (Γ.Hom x y)) :
    ∃ σ : KLRAlgebra (orientedDatum (k := ℝ) Γ) N ≃ₐ[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) N,
      (∀ s, σ (idem _ s) = idem _ (permSeq hN s)) ∧
      (∀ a s, σ (dot _ a s) = dot _ a (permSeq hN s)) ∧
      (∀ a s, σ (cross _ a s) = cross _ a (permSeq hN s)) ∧
      ∀ π : Equiv.Perm (Var (seqWeight N)), (∀ x, (π x).1 = ρ x.1 ∧ ((π x).2 : ℕ) = x.2) →
        ∀ j i a, operatorEntry Γ (permSeq hN j) (permSeq hN i) (σ a) =
          permOperators _ π (operatorEntry Γ j i a) := by
  obtain ⟨σ, hσ⟩ := exists_permEquiv hN (orientedDatum (k := ℝ) Γ) fun x y => by
    simp only [orientedDatum, hρ]
    by_cases h : x = y
    · rw [if_pos (congrArg ρ h), if_pos h]
    · rw [if_neg (ρ.injective.ne h), if_neg h]
  refine ⟨σ, fun s => (hσ s).1, fun a s => (hσ s).2.1 a, fun a s => (hσ s).2.2 a,
    fun π hπ j i a => ?_⟩
  have hpl : ∀ s b, (seqPlace (permSeq hN s)).symm b = π ((seqPlace s).symm b) := fun s b => by
    rw [Equiv.symm_apply_eq, seqPlace_permSeq hN hπ, Equiv.apply_symm_apply]
  have hmul : ∀ p : Pol (seqWeight N), permOperators _ π (p • (1 : Module.End ℝ _)) =
      rename π p • (1 : Module.End ℝ (Pol (seqWeight N))) := fun p => LinearMap.ext fun f => by
    rw [permOperators_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul]
    simp [rename_rename]
  have hinj := permSeq_injective hN
  have hite : ∀ {P P' : Prop} {_ : Decidable P} {_ : Decidable P'}
      {f g : Module.End ℝ (Pol (seqWeight N))}, (P ↔ P') → f = permOperators _ π g →
        (if P then f else 0) = permOperators _ π (if P' then g else 0) := by
    intro P P' _ _ f g hP hf
    by_cases h : P'
    · rw [if_pos (hP.2 h), if_pos h, hf]
    · rw [if_neg (hP.not.2 h), if_neg h, map_zero]
  obtain ⟨p, rfl⟩ := mk_surjective _ a
  induction p using FreeAlgebra.induction generalizing i j with
  | grade0 r =>
    rw [AlgHom.commutes, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      map_smul, operatorEntry_one, operatorEntry_one, hite hinj.eq_iff (map_one _).symm]
  | grade1 g =>
    rcases g with s | ⟨b, s⟩ | ⟨b, s⟩
    · refine (congrArg _ (hσ s).1).trans ((operatorEntry_idem Γ _ _ _).trans
        (Eq.trans ?_ (congrArg _ (operatorEntry_idem Γ j i s).symm)))
      exact hite (and_congr hinj.eq_iff hinj.eq_iff) (map_one _).symm
    · refine (congrArg _ ((hσ s).2.1 b)).trans ((operatorEntry_dot Γ _ _ _ _).trans
        (Eq.trans ?_ (congrArg _ (operatorEntry_dot Γ j i s b).symm)))
      refine hite (and_congr hinj.eq_iff hinj.eq_iff) ?_
      rw [hmul, rename_X, hpl]
    · refine (congrArg _ ((hσ s).2.2 b)).trans ((operatorEntry_cross Γ _ _ _ _).trans
        (Eq.trans ?_ (congrArg _ (operatorEntry_cross Γ j i s b).symm)))
      refine hite (and_congr (hinj.eq_iff (a := j) (b := s.swap b)) hinj.eq_iff) ?_
      rw [levelCrossing, levelCrossing, show loVar b (permSeq hN s) = π (loVar b s) from hpl s _,
        show hiVar b (permSeq hN s) = π (hiVar b s) from hpl s _, permSeq_apply, permSeq_apply, hρ]
      by_cases h : s (lo b) = s (hi b)
      · rw [if_pos h, if_pos (congrArg ρ h)]
        have hne : loVar b s ≠ hiVar b s := fun e => lo_ne_hi b ((seqPlace s).symm.injective e)
        refine LinearMap.ext fun f => ?_
        rw [permOperators_apply, rename_demazure_equiv _ hne, rename_rename, π.self_comp_symm,
          rename_id_apply]
      · rw [if_neg h, if_neg (ρ.injective.ne h), hmul, map_pow, map_sub, rename_X, rename_X]
  | mul p q hp hq =>
    rw [map_mul, map_mul, operatorEntry_mul, operatorEntry_mul, map_sum,
      ← (Equiv.ofBijective _ (permSeq_bijective hN)).sum_comp]
    exact Finset.sum_congr rfl fun m _ => by
      rw [map_mul, ← hp, ← hq]
      rfl
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]

end KLRAlgebra
