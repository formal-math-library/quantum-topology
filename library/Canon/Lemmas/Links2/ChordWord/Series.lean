/-
Linear combinations of words of chord diagrams: their values in Lie algebras, and the four-term
relations.
-/
import Canon.Lemmas.Lie.UniversalFormula
import Canon.Lemmas.Links2.ChordWord.Coefficient
import Canon.Lemmas.Links2.ChordWord.Equivalent
import Canon.Lemmas.Links2.ChordWord.FourTerm
import Canon.Lemmas.Links2.ChordWord.Rename
import Canon.Lemmas.StrandChord.Lines

/-!
# Linear combinations of words of chord diagrams

The value of a chord diagram at a tensor `t` is compatible with homomorphisms of Lie algebras, and
the values of a linear combination of words in all Lie algebras determine it up to the names of the
chords. In the algebra of chord diagrams on lines a linear combination of words is zero exactly when
it is a combination of four-term relations, again up to the names of the chords.

## Main results

* `Published2.ChordWord.mapTensorPower_lieValue`: the value of a diagram under a homomorphism.
* `Published2.ChordWord.forall_sum_lieValue_eq_zero_iff`: the combinations all of whose values are
  zero.
* `Published2.ChordWord.toAlgebra n m R`: a combination as an element of the algebra.
* `Published2.ChordWord.toAlgebra_eq_zero_iff`: the combinations that are zero in the algebra.
-/

open scoped TensorProduct

namespace Published2

/-- A linear combination is sent to zero by a map of the basis vectors exactly when it is a
combination of differences of two basis vectors with the same image. -/
theorem mapDomain_eq_zero_iff {R α β : Type*} [CommRing R] {f : α → β} {x : α →₀ R} :
    x.mapDomain f = 0 ↔
      x ∈ Submodule.span R {y | ∃ a b, f a = f b ∧ y = .single a 1 - .single b 1} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases isEmpty_or_nonempty α
    · exact Subsingleton.elim 0 x ▸ zero_mem _
    suffices h1 : ∀ y : α →₀ R, y - y.mapDomain (Function.invFun f ∘ f) ∈ Submodule.span R
        {y | ∃ a b, f a = f b ∧ y = .single a 1 - .single b 1} by
      simpa only [Finsupp.mapDomain_comp, h, Finsupp.mapDomain_zero, sub_zero] using h1 x
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [Finsupp.mapDomain_add, add_sub_add_comm]
      exact add_mem hy hz
    | single a c =>
      rw [Finsupp.mapDomain_single, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single,
        ← Finsupp.smul_single, ← smul_sub]
      exact Submodule.smul_mem _ c (Submodule.subset_span
        ⟨a, _, (Function.invFun_eq (f := f) ⟨a, rfl⟩).symm, rfl⟩)
  · refine Submodule.span_le (p := LinearMap.ker (Finsupp.lmapDomain R R f)).2 ?_ h
    rintro _ ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    simp [hab]

namespace FourTermData

variable {L C α : Type*} [Fintype L] [Fintype C] [DecidableEq α]

/-- The fixed chord has two ends. -/
theorem card_ends (D : FourTermData L C α) :
    (Finset.univ.filter fun x : Σ c, Fin (D.word c).length =>
      (D.word x.1)[x.2] = D.fixed).card = 2 := by
  rw [← D.count_eq_two D.fixed D.fixed_ne_moving, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.card_filter]
  exact Fin.card_filter_univ_eq_vector_get_eq_count D.fixed ⟨D.word c, rfl⟩

/-- The four terms of a relation, when the places of the two ends of the fixed chord are given. -/
theorem relator_eq [DecidableEq L] [DecidableEq C] (R : Type*) [CommRing R]
    (D : FourTermData L C α) {x y : Σ c, Fin (D.word c).length} (hx : (D.word x.1)[x.2] = D.fixed)
    (hy : (D.word y.1)[y.2] = D.fixed) (hxy : x ≠ y) : D.relator R =
      .single (D.insert x.1 x.2.castSucc) 1 - .single (D.insert x.1 x.2.succ) 1 +
        (.single (D.insert y.1 y.2.castSucc) 1 - .single (D.insert y.1 y.2.succ) 1) := by
  have h : {x, y} = Finset.univ.filter fun x : Σ c, Fin (D.word c).length =>
      (D.word x.1)[x.2] = D.fixed :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2 ⟨Finset.mem_filter_univ _ |>.2 hx,
      Finset.singleton_subset_iff.2 (Finset.mem_filter_univ _ |>.2 hy)⟩)
      (by rw [card_ends, Finset.card_pair hxy])
  let F (x : Σ c, Fin (D.word c).length) : ChordWord L C α →₀ R :=
    if (D.word x.1)[x.2] = D.fixed then
      .single (D.insert x.1 x.2.castSucc) 1 - .single (D.insert x.1 x.2.succ) 1 else 0
  have hsum : D.relator R = ∑ x, F x := (Fintype.sum_sigma F).symm
  rw [hsum, ← Finset.sum_filter, ← h, Finset.sum_pair hxy]

end FourTermData

namespace ChordWord

variable {n m : ℕ}

/-! ### Values in Lie algebras -/

section Value

open UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {k : Type u} [CommRing k]

/-- The value of a chord diagram is compatible with homomorphisms of Lie algebras. -/
theorem mapTensorPower_lieValue {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g']
    [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g') (t : g ⊗[k] g) (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    mapTensorPower k f n (w.lieValue t) =
      w.lieValue (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) := by
  obtain ⟨r, x, y, rfl⟩ := LieAlgebra.exists_eq_sum_tmul t
  rw [lieValue_sum, map_sum, map_sum]
  simp only [TensorProduct.map_tmul]
  rw [lieValue_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_list_prod, List.map_ofFn]
  refine congrArg (fun F => (List.ofFn F).prod) (funext fun p => ?_)
  rw [Function.comp_apply, legι_apply, legι_apply, mapTensorPower_single, lift_ι_apply,
    LieHom.comp_apply, stateAt, stateAt, apply_ite f]
  rfl

/-- All values of a linear combination of words are zero exactly when it is a combination of
differences of two families of words that belong to the same chord diagram. -/
theorem forall_sum_lieValue_eq_zero_iff {x : ChordWord (Fin n) (Fin 0) (Fin m) →₀ k} :
    (∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      (x.sum fun w c => c • w.lieValue t) = 0) ↔
        x ∈ Submodule.span k {y | ∃ w v, w.Equivalent v ∧ y = .single w 1 - .single v 1} := by
  classical
  simp_rw [← Equivalent.equivalence.quot_mk_eq_iff, ← mapDomain_eq_zero_iff]
  refine ⟨fun h => ?_, fun h g _ _ t => ?_⟩
  · ext D
    obtain ⟨w⟩ := D
    have h1 := congrArg (coeffAt k (w.word ∘ .inl))
      (h _ (∑ a, FreeLieAlgebra.of k a ⊗ₜ[k] FreeLieAlgebra.of k a))
    rw [map_finsuppSum, map_zero] at h1
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.zero_apply]
    refine Eq.trans (Finsupp.sum_congr fun v _ => ?_) h1
    rw [map_smul, coeffAt_lieValue, Finsupp.single_apply,
      Equivalent.equivalence.quot_mk_eq_iff, smul_ite, smul_eq_mul, mul_one, smul_zero]
  · have h1 := congrArg (Finsupp.linearCombination k (Quot.lift (fun w => w.lieValue t)
      fun _ _ h => lieValue_eq_of_equivalent h t)) h
    rwa [Finsupp.linearCombination_mapDomain, map_zero] at h1

end Value

/-! ### The algebra of chord diagrams on lines -/

section Algebra

open StrandChord

variable {R : Type*} [CommRing R]

variable (n m R) in
/-- A linear combination of words on lines in the algebra of chord diagrams on these lines, where
the four-term relations hold. -/
noncomputable def toAlgebra : (ChordWord (Fin n) (Fin 0) (Fin m) →₀ R) →ₗ[R]
    ChordAlgebra R (Fin n) :=
  Finsupp.linearCombination R fun w => ChordAlgebra.of R (Fin n) w.strand

theorem toAlgebra_single (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    toAlgebra n m R (.single w 1) = ChordAlgebra.of R (Fin n) w.strand := by
  simp [toAlgebra]

variable (n m R) in
/-- The combinations of words with `m` chords give the part of degree `m`. -/
theorem range_toAlgebra :
    LinearMap.range (toAlgebra n m R) = ChordAlgebra.degreePart R (Fin n) m := by
  rw [toAlgebra, Finsupp.range_linearCombination, ChordAlgebra.degreePart]
  congr 1
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.degree_strand.trans (Fintype.card_fin m), rfl⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨w, rfl⟩ := exists_strand_eq (Fin 0) D (hD.trans (Fintype.card_fin m).symm)
    exact ⟨w, rfl⟩

variable (n m R) in
/-- The relations among words on lines: families of words of the same chord diagram are equal, and
the four-term relations hold. -/
noncomputable def relations : Submodule R (ChordWord (Fin n) (Fin 0) (Fin m) →₀ R) :=
  .span R {x | ∃ w v, w.Equivalent v ∧ x = .single w 1 - .single v 1} ⊔
    .span R (Set.range (FourTermData.relator R))

/-- A linear combination of words is zero in the algebra exactly when it is a combination of
four-term relations, up to the names of the chords. -/
theorem toAlgebra_eq_zero_iff {x : ChordWord (Fin n) (Fin 0) (Fin m) →₀ R} :
    toAlgebra n m R x = 0 ↔ x ∈ relations n m R := by
  constructor
  · intro h
    let mk (w : ChordWord (Fin n) (Fin 0) (Fin m)) := (relations n m R).mkQ (.single w 1)
    have hmk {w v} (h : w.Equivalent v) : mk w = mk v := by
      refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left (Submodule.subset_span ?_))
      exact ⟨w, v, h, rfl⟩
    classical
    let g (D : Diagram (Fin n)) : _ ⧸ relations n m R :=
      if h : D.degree = Fintype.card (Fin m) then mk (exists_strand_eq (Fin 0) D h).choose else 0
    have hg (w : ChordWord (Fin n) (Fin 0) (Fin m)) : g w.strand = mk w := by
      rw [show g w.strand = mk _ from dif_pos w.degree_strand]
      exact hmk (strand_eq_strand_iff.1 (exists_strand_eq (Fin 0) _ w.degree_strand).choose_spec)
    obtain ⟨Φ, hΦ, -⟩ := ChordAlgebra.existsUnique_linearMap R g fun D p q r hpq => by
      by_cases hD : Fintype.card (Fin m) = D.degree + 1
      · obtain ⟨T, i₁, i₂, h₁, h₂, hne, e⟩ := exists_strand_insert_eq_fourTerm (C := Fin 0) hpq r hD
        have h1 : T.relator R ∈ relations n m R :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨T, rfl⟩)
        rw [T.relator_eq R (x := ⟨_, i₁⟩) (y := ⟨_, i₂⟩) h₁ h₂ fun h => hne (by
            simpa using congrArg (fun x => (x.1, (x.2 : ℕ))) h),
          ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply] at h1
        simp only [map_add, map_sub] at h1
        simp only [← e, Matrix.cons_val, hg, mk]
        rwa [← sub_eq_zero, add_sub_add_comm]
      · have h1 (k : Fin 4) : g (D.fourTerm p q r k) = 0 :=
          dif_neg fun h => hD (h.symm.trans (Diagram.degree_fourTerm D p q r k))
        simp only [h1]
    have h1 : Φ ∘ₗ toAlgebra n m R = (relations n m R).mkQ :=
      Finsupp.lhom_ext' fun w => LinearMap.ext_ring
        ((congrArg Φ (toAlgebra_single w)).trans ((hΦ _).trans (hg w)))
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← h1, LinearMap.comp_apply, h,
      map_zero]
  · refine fun h => sup_le (a := Submodule.span R _) (c := LinearMap.ker (toAlgebra n m R))
      (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) h
    · rintro _ ⟨w, v, hwv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toAlgebra_single, toAlgebra_single,
        strand_eq_strand_iff.2 hwv, sub_self]
    · rintro _ ⟨T, rfl⟩
      obtain ⟨⟨c₁ | l, i₁⟩, ⟨c₂ | l, i₂⟩, hne, h⟩ := Finset.card_eq_two.1 T.card_ends
      · have h₁ := (Finset.mem_filter.1 (h.symm ▸ Finset.mem_insert_self _ _)).2
        have h₂ := (Finset.mem_filter.1
          (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
        have h3 := ChordAlgebra.of_isFourTermQuad R
          (isFourTermQuad_strand_insert T h₁ h₂ fun e => hne (by
            obtain ⟨rfl, e⟩ := Prod.mk.inj e
            exact congrArg _ (Fin.ext e)))
        rw [SetLike.mem_coe, LinearMap.mem_ker, T.relator_eq R h₁ h₂ hne]
        simp only [map_add, map_sub, toAlgebra_single]
        simp only [Matrix.cons_val] at h3
        rw [sub_add_sub_comm, h3, sub_self]
      · exact l.elim0
      · exact l.elim0
      · exact l.elim0

end Algebra

end ChordWord

end Published2
