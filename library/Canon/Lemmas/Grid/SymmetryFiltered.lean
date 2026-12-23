/-
Changes of signs, cyclic permutations and the transposition, for the filtered quasi-isomorphism
type of the grid complex.
-/
import Canon.Lemmas.Grid.FilteredEquiv
import Canon.Lemmas.Grid.FilteredTwist
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.SymmetryHomology
import Canon.Lemmas.Grid.Transpose

/-!
# Signs and symmetries of the torus for the filtered grid complex

An isomorphism of the grid complexes of two marked grid diagrams that is semilinear along a
renaming of the columns, commutes with the differentials and matches the Maslov pieces and the
levels of the Alexander filtrations makes the grid complexes quasi-isomorphic
(`Grid.Diagram.filteredEquiv_of_linearEquiv`).  This gives the relation
`Grid.Diagram.FilteredEquiv`

* between a marked diagram with two choices of signs that can serve
  (`Grid.Diagram.filteredEquiv_of_isSignFunction`);
* between a marked diagram and a cyclic permutation of it
  (`Grid.Diagram.filteredEquiv_of_finCycle`).

The reflection in the diagonal carries a sign assignment of the transpose to a function with the
signs of the two kinds of annuli exchanged, so the grid complex of the transpose is not the grid
complex of the diagram: it is the grid complex of the diagram with every variable acting as its
negative (`Grid.Diagram.exists_linearEquiv_of_inv`).  Quasi-isomorphisms are carried along such
identifications, so the relation holds between two marked diagrams as soon as it holds between
their transposes (`Grid.Diagram.filteredEquiv_of_transpose`).
-/

namespace Grid

namespace Diagram

open Equiv MvPolynomial

variable {n l : ℕ} {k : Type*} [CommRing k]

/-! ### Isomorphic grid complexes -/

/-- **Isomorphic grid complexes are quasi-isomorphic.**  Let `Φ` be an isomorphism, linear over
`k`, of the chains of `G` onto the chains of `G'` that is semilinear along the renaming of the
columns by `σ`, commutes with the differentials and matches the Maslov pieces and the levels of
the Alexander filtrations indexed by the numbers of the components.  Then the grid complexes of
`G`, validly marked by `m`, and of `G'`, marked by `σ ∘ m`, are quasi-isomorphic. -/
theorem filteredEquiv_of_linearEquiv {G G' : Diagram n} {m : Fin l → Fin n} (σ : Fin n → Fin n)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l) (hme : ∀ i, e (G.comp (m i)) = i)
    {S S' : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k] (Perm (Fin n) →₀ MvPolynomial (Fin n) k))
    (hsmul : ∀ (p : MvPolynomial (Fin n) k) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      Φ (p • v) = rename σ p • Φ v)
    (hd : ∀ v, Φ (G.differential k S v) = G'.differential k S' (Φ v))
    (hM : ∀ d v, Φ v ∈ G'.maslovPiece k d ↔ v ∈ G.maslovPiece k d)
    (hA : ∀ (s : Fin l → ℚ) v, Φ v ∈ G'.alexanderFiltration k (fun c => s (e' c)) ↔
      v ∈ G.alexanderFiltration k (fun c => s (e c))) :
    G.FilteredEquiv k G' m (σ ∘ m) e e' S S' := by
  refine FilteredQuasiIsomorphicAlong.of_map (G.isFilteredComplex_labelled e hS)
    (fun i => by rw [hme]) Φ.toLinearMap.toAddMonoidHom (fun p v => ?_)
    (fun d v hv => (hM d v).2 hv) (fun s v hv => (hA s v).2 hv) hd (fun s => ?_) fun s => ?_
  · change Φ (rename m p • v) = rename (σ ∘ m) p • Φ v
    rw [hsmul, rename_rename]
  · rintro a ha hda ⟨b, hb, hdb⟩
    refine ⟨Φ.symm b, (hA s _).1 (by rwa [Φ.apply_symm_apply]), ?_⟩
    apply Φ.injective
    rw [hd, Φ.apply_symm_apply]
    exact hdb
  · intro b hb hdb
    refine ⟨Φ.symm b, (hA s _).1 (by rwa [Φ.apply_symm_apply]), ?_, 0, zero_mem _, ?_⟩
    · apply Φ.injective
      rw [hd, Φ.apply_symm_apply, hdb, map_zero]
    · rw [map_zero]
      exact (sub_eq_zero.2 (Φ.apply_symm_apply b)).symm

/-! ### Changes of signs -/

/-- Over a ring in which `2 = 0` the differential of the grid complex does not depend on the
signs. -/
theorem differential_eq_of_two_eq_zero (G : Diagram n) (h2 : (2 : k) = 0)
    (S S' : EmptyRectB n → ℤˣ) : G.differential k S = G.differential k S' := by
  have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
    rw [← map_ofNat (C : k →+* MvPolynomial (Fin n) k) 2, h2, map_zero]
  unfold differential
  simp only [intCast_units_eq_one_of_two_eq_zero h2']

/-- Two choices of signs that can serve give quasi-isomorphic grid complexes. -/
theorem filteredEquiv_of_isSignFunction (G : Diagram n) (m : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (hme : ∀ i, e (G.comp (m i)) = i) {S₁ S₂ : EmptyRectB n → ℤˣ}
    (hS₁ : IsSignFunction k S₁) (hS₂ : IsSignFunction k S₂) :
    G.FilteredEquiv k G m m e e S₁ S₂ := by
  have key : ∀ h2 : (2 : k) = 0, G.FilteredEquiv k G m m e e S₁ S₂ := fun h2 => by
    unfold FilteredEquiv
    rw [G.differential_eq_of_two_eq_zero h2 S₂ S₁]
    exact FilteredEquiv.refl k G m e hme hS₁
  rcases hS₁ with h2 | ⟨T₁, rfl⟩
  · exact key h2
  rcases hS₂ with h2 | ⟨T₂, rfl⟩
  · exact key h2
  obtain ⟨Φ, hd, hM, hA⟩ := G.exists_linearEquiv_differential (k := k) T₁ T₂
  have h := filteredEquiv_of_linearEquiv (m := m) id e e hme (T₁.isSignFunction k)
    (Φ.restrictScalars k)
    (fun p v => by
      rw [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply, map_smul,
        rename_id_apply])
    hd hM fun s v => hA _ v
  rwa [Function.id_comp] at h

/-! ### Cyclic permutations -/

/-- A diagram and a cyclic permutation of it have quasi-isomorphic grid complexes, the column
`c` of the permuted diagram being the column `finCycle b c` of the diagram. -/
theorem filteredEquiv_of_finCycle {G G' : Diagram n} (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (hX : G'.X = finCycle a * G.X * finCycle b)
    (m : Fin l → Fin n) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp c) = e (G.comp (finCycle b c)))
    (hme : ∀ i, e (G.comp (m i)) = i) {S S' : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.FilteredEquiv k G' m ((finCycle b).symm ∘ m) e e' S S' := by
  obtain ⟨T⟩ := nonempty_signAssignment n
  have hT := T.isSignFunction k
  have hme' : ∀ i, e' (G'.comp (((finCycle b).symm ∘ m) i)) = i := fun i => by
    rw [hee', Function.comp_apply, Equiv.apply_symm_apply, hme]
  obtain ⟨Φ, hsmul, hd, -, hM, hA, -⟩ := exists_linearEquiv_of_finCycle k hO hX T T
  have h : G.FilteredEquiv k G' m ((finCycle b).symm ∘ m) e e' T.sign T.sign :=
    filteredEquiv_of_linearEquiv _ e e' hme hT Φ hsmul hd hM fun s v =>
      hA (fun c => s (e c)) (fun c => s (e' c)) (fun i => by rw [hee']) v
  exact ((G.filteredEquiv_of_isSignFunction m e hme hS hT).trans h hme hT).trans
    (G'.filteredEquiv_of_isSignFunction _ e' hme' hT hS') hme' hT

/-! ### Negating the variables of the grid complex -/

variable (n k) in
/-- The automorphism of the chains of the grid complex, linear over `k`, that negates the
variables in every coefficient: it sends `U^m x` to `(-1)^(m_1 + ⋯ + m_n) U^m x`. -/
noncomputable def negChains :
    (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k] (Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  Finsupp.mapRange.linearEquiv
    (LinearEquiv.ofInvolutive (negVars (Fin n) k).toLinearMap negVars_negVars)

/-- The negation of the variables on a multiple of a grid state. -/
theorem negChains_single (x : Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    negChains n k (Finsupp.single x p) = Finsupp.single x (negVars (Fin n) k p) := by
  unfold negChains
  rw [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  rfl

/-- Negating the variables of the chains is semilinear along the negation of the variables. -/
theorem negChains_smul (p : MvPolynomial (Fin n) k) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    negChains n k (p • v) = negVars (Fin n) k p • negChains n k v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | single x q =>
    rw [Finsupp.smul_single, negChains_single, negChains_single, Finsupp.smul_single, smul_eq_mul,
      smul_eq_mul, map_mul]

/-- Negating the variables of the chains is an involution. -/
theorem negChains_negChains (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    negChains n k (negChains n k v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x q => rw [negChains_single, negChains_single, negVars_negVars]

variable (G : Diagram n)

/-- Negating the variables multiplies the monomial of the `O`s of a 2-chain by the sign
`(-1)^N`, where `N` is the number of these `O`s. -/
theorem negVars_chainMonomial (c : Fin n × Fin n → ℤ) :
    negVars (Fin n) k (G.chainMonomial k c) =
      (-1) ^ (∑ i, (c (i, G.O i)).toNat) * G.chainMonomial k c := by
  unfold chainMonomial
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, negVars_X, neg_pow]

/-- Negating the variables carries the differential with the signs `S` to the differential in
which the sign of every rectangle is multiplied by `(-1)^N`, where `N` is the number of `O`s in
the rectangle. -/
theorem negChains_differential (S : EmptyRectB n → ℤˣ)
    (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    negChains n k (G.differential k S v) =
      G.differential k (fun r => S r * (-1) ^ (∑ i, (r.rect.chain (i, G.O i)).toNat))
        (negChains n k v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x p =>
    rw [negChains_single, differential_single, differential_single, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [negChains_single, map_mul, map_mul, map_intCast, negVars_chainMonomial]
    congr 2
    push_cast
    ring

/-- Negating the variables maps every Maslov piece into itself. -/
theorem negChains_mem_maslovPiece {d : ℤ} {c : Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hc : c ∈ G.maslovPiece k d) : negChains n k c ∈ G.maslovPiece k d := by
  unfold maslovPiece at hc ⊢
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hd, rfl⟩ := hc
    have h1 : negChains n k (Finsupp.single x (monomial m (1 : k))) =
        ((-1) ^ (m.sum fun _ j => j) : k) • Finsupp.single x (monomial m (1 : k)) := by
      rw [negChains_single, negVars_monomial, Finsupp.smul_single, smul_monomial, smul_eq_mul,
        mul_one, show ((-1 : MvPolynomial (Fin n) k)) ^ (m.sum fun _ j => j) =
          C ((-1) ^ (m.sum fun _ j => j)) by simp, C_mul_monomial, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, hd, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ _ hc

/-- Negating the variables maps every level of the Alexander filtration into itself. -/
theorem negChains_mem_alexanderFiltration {s : G.Component → ℚ}
    {c : Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.alexanderFiltration k s) :
    negChains n k c ∈ G.alexanderFiltration k s := by
  unfold alexanderFiltration at hc ⊢
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    have h1 : negChains n k (Finsupp.single x (monomial m (1 : k))) =
        ((-1) ^ (m.sum fun _ j => j) : MvPolynomial (Fin n) k) •
          Finsupp.single x (monomial m (1 : k)) := by
      rw [negChains_single, negVars_monomial, Finsupp.smul_single, smul_eq_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, hm, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc => rw [negChains_smul]; exact Submodule.smul_mem _ _ hc

/-! ### The reflection in the diagonal -/

/-- The sign of a grid state in the gauge of the transposition: `(-1)^⌊(M(x) + δ(x)) / 2⌋`,
where `δ(x)` is `1` when the sign of the permutation `x` is `(-1)^M(x)` and `0` otherwise. -/
def transposeGauge (x : Perm (Fin n)) : ℤˣ :=
  Int.negOnePow ((G.maslov x + if Perm.sign x = Int.negOnePow (G.maslov x) then 1 else 0) / 2)

/-- Along an empty rectangle `r` the gauge of the transposition changes by the sign of the
initial state times `(-1)^N`, where `N` is the number of `O`s in `r`. -/
theorem transposeGauge_tgt (r : EmptyRectB n) :
    G.transposeGauge r.tgt = G.transposeGauge r.src * Perm.sign r.src *
      (-1) ^ (∑ i, (r.rect.chain (i, G.O i)).toNat) := by
  have hq : ∑ i, r.rect.chain (i, G.O i) =
      ((∑ i, (r.rect.chain (i, G.O i)).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (Int.toNat_of_nonneg (r.rect.chain_nonneg _)).symm
  have hM := G.maslov_src r
  rw [hq] at hM
  generalize (∑ i, (r.rect.chain (i, G.O i)).toNat) = q at hM ⊢
  have hb : G.maslov r.tgt = G.maslov r.src - 1 + 2 * q := by omega
  have hpow : ((-1 : ℤˣ)) ^ q = Int.negOnePow q := by
    rw [Int.negOnePow_def, zpow_natCast]
  have hneg : Int.negOnePow (G.maslov r.src - 1 + 2 * q) = -Int.negOnePow (G.maslov r.src) := by
    rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
    omega
  unfold transposeGauge
  rw [r.sign_tgt, hb, hneg, hpow]
  generalize G.maslov r.src = a
  by_cases hs : Perm.sign r.src = Int.negOnePow a
  · rw [if_pos hs, if_pos (by rw [hs]), hs, ← Int.negOnePow_add, ← Int.negOnePow_add,
      Int.negOnePow_eq_iff, Int.even_iff]
    omega
  · rw [if_neg hs, if_neg fun h => hs (neg_inj.1 h), Int.units_ne_iff_eq_neg.1 hs,
      ← Int.negOnePow_succ, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff,
      Int.even_iff]
    omega


/-- The change of signs of the grid states carries a Maslov piece onto itself. -/
theorem signEquiv_mem_maslovPiece_iff (f : Perm (Fin n) → ℤˣ) (d : ℤ)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k f c ∈ G.maslovPiece k d ↔ c ∈ G.maslovPiece k d := by
  refine ⟨fun h => ?_, G.signEquiv_mem_maslovPiece f⟩
  rw [← signEquiv_signEquiv f c]
  exact G.signEquiv_mem_maslovPiece f h

/-- The change of signs of the grid states carries a level of the Alexander filtration onto
itself. -/
theorem signEquiv_mem_alexanderFiltration_iff (f : Perm (Fin n) → ℤˣ) (s : G.Component → ℚ)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k f c ∈ G.alexanderFiltration k s ↔ c ∈ G.alexanderFiltration k s := by
  refine ⟨fun h => ?_, G.signEquiv_mem_alexanderFiltration f⟩
  rw [← signEquiv_signEquiv f c]
  exact G.signEquiv_mem_alexanderFiltration f h

/-- Negating the variables carries a Maslov piece onto itself. -/
theorem negChains_mem_maslovPiece_iff (d : ℤ) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    negChains n k c ∈ G.maslovPiece k d ↔ c ∈ G.maslovPiece k d := by
  refine ⟨fun h => ?_, G.negChains_mem_maslovPiece⟩
  rw [← negChains_negChains c]
  exact G.negChains_mem_maslovPiece h

/-- Negating the variables carries a level of the Alexander filtration onto itself. -/
theorem negChains_mem_alexanderFiltration_iff (s : G.Component → ℚ)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    negChains n k c ∈ G.alexanderFiltration k s ↔ c ∈ G.alexanderFiltration k s := by
  refine ⟨fun h => ?_, G.negChains_mem_alexanderFiltration⟩
  rw [← negChains_negChains c]
  exact G.negChains_mem_alexanderFiltration h

variable {G} {G' : Diagram n}

variable (k) in
/-- **The reflection of a grid diagram in the diagonal induces an isomorphism of the signed grid
complexes that anticommutes with the variables.**  Let `G'` be the transpose of `G` and let `S`
and `S'` be sign assignments.  There is an isomorphism `Φ` of the chains of `G` onto those of
`G'`, linear over `k`, that carries the action of the variable of the column `i` of `G` to the
action of minus the variable of the column of `G'` through the same `O`, intertwines the
differentials of the grid complexes with the signs `S` and `S'`, and carries the Maslov grading
and the Alexander filtration of `G` to those of `G'`, a multi-grading `s` of `G` and a
multi-grading `s'` of `G'` corresponding when they agree on the components of corresponding
columns.

The pull-back of `S'` along the reflection is a sign assignment `T` multiplied by the sign of
the initial grid state.  The isomorphism is the change of signs along a gauge between `S` and
`T`, followed by the negation of the variables, which multiplies the sign of every rectangle by
`(-1)^N` for `N` the number of its `O`s, by the change of signs along
`Grid.Diagram.transposeGauge`, and by the reflection. -/
theorem exists_linearEquiv_of_inv (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (S S' : SignAssignment n) :
    ∃ Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k]
        (Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (∀ (p : MvPolynomial (Fin n) k) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k),
        Φ (p • v) = rename ⇑G.O (negVars (Fin n) k p) • Φ v) ∧
      (∀ v, Φ (G.differential k S.sign v) = G'.differential k S'.sign (Φ v)) ∧
      (∀ d v, Φ v ∈ G'.maslovPiece k d ↔ v ∈ G.maslovPiece k d) ∧
      ∀ (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp (G.O i)) = s (G.comp i)) →
          ∀ v, Φ v ∈ G'.alexanderFiltration k s' ↔ v ∈ G.alexanderFiltration k s := by
  have hgr := isGradedRelabelling_of_inv hO hX
  obtain ⟨ρ, hsrc, htgt, -, hOc, hT⟩ := exists_emptyRect_equiv_of_inv hO hX S'
  obtain ⟨f, hf⟩ := S.exists_gauge S'.transpose
  have hw : ∀ r : EmptyRectB n,
      S'.transpose.sign r * (-1) ^ (∑ i, (r.rect.chain (i, G.O i)).toNat) =
        G.transposeGauge r.src * G.transposeGauge r.tgt * S'.sign (ρ r) := fun r => by
    have e1 := Int.units_mul_self (G.transposeGauge r.src)
    have e2 := Int.units_mul_self (Perm.sign r.src)
    rw [hT, G.transposeGauge_tgt]
    calc S'.transpose.sign r * (-1) ^ (∑ i, (r.rect.chain (i, G.O i)).toNat)
        = (G.transposeGauge r.src * G.transposeGauge r.src) *
            (Perm.sign r.src * Perm.sign r.src) *
              (S'.transpose.sign r * (-1) ^ (∑ i, (r.rect.chain (i, G.O i)).toNat)) := by
          rw [e1, e2, one_mul, one_mul]
      _ = _ := by ac_rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k]
      (Perm (Fin n) →₀ MvPolynomial (Fin n) k), ∀ v, Φ v =
        relabelChains k (Equiv.inv (Perm (Fin n))) G.O
          (signEquiv n k G.transposeGauge (negChains n k (signEquiv n k f v))) :=
    ⟨((signEquiv n k f).restrictScalars k).trans ((negChains n k).trans
      (((signEquiv n k G.transposeGauge).restrictScalars k).trans
        (relabelChains k (Equiv.inv (Perm (Fin n))) G.O))), fun v => rfl⟩
  refine ⟨Φ, fun p v => ?_, fun v => ?_, fun d v => ?_, fun s s' h v => ?_⟩
  · rw [hΦ, hΦ, map_smul, negChains_smul, map_smul, relabelChains_smul]
  · rw [hΦ, hΦ, signEquiv_differential G hf, negChains_differential,
      signEquiv_differential G hw]
    exact relabelChains_differential_of_equiv G k G' _ _ ρ _ _ hsrc htgt hOc (fun r => rfl) _
  · rw [hΦ, hgr.relabelChains_mem_maslovPiece_iff, signEquiv_mem_maslovPiece_iff,
      negChains_mem_maslovPiece_iff, signEquiv_mem_maslovPiece_iff]
  · rw [hΦ, hgr.relabelChains_mem_alexanderFiltration_iff h,
      signEquiv_mem_alexanderFiltration_iff, negChains_mem_alexanderFiltration_iff,
      signEquiv_mem_alexanderFiltration_iff]

/-! ### Transport along the transposition -/

/-- **Transport along the transposition.**  The grid complexes of two validly marked diagrams
are quasi-isomorphic as soon as those of their transposes are, the column `c` of each diagram
being matched with the column of its transpose through the same `O`.

The grid complex of the transpose is the grid complex of the diagram with every variable acting
as its negative (`Grid.Diagram.exists_linearEquiv_of_inv`), and a quasi-isomorphism between two
filtered complexes gives one between the complexes with the variables negated
(`Grid.FilteredQuasiIsomorphicAlong.of_negVars`). -/
theorem filteredEquiv_of_transpose {n' : ℕ} {G : Diagram n} {G' : Diagram n'}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} (e : G.Component ≃ Fin l)
    (e' : G'.Component ≃ Fin l) (eT : G.transpose.Component ≃ Fin l)
    (eT' : G'.transpose.Component ≃ Fin l)
    (heT : ∀ c, eT (G.transpose.comp (G.O c)) = e (G.comp c))
    (heT' : ∀ c, eT' (G'.transpose.comp (G'.O c)) = e' (G'.comp c))
    (hme : ∀ i, e (G.comp (m i)) = i) (hme' : ∀ i, e' (G'.comp (m' i)) = i)
    {S T : EmptyRectB n → ℤˣ} {S' T' : EmptyRectB n' → ℤˣ} (hS : IsSignFunction k S)
    (hS' : IsSignFunction k S') (hT : IsSignFunction k T) (hT' : IsSignFunction k T')
    (h : G.transpose.FilteredEquiv k G'.transpose (G.O ∘ m) (G'.O ∘ m') eT eT' T T') :
    G.FilteredEquiv k G' m m' e e' S S' := by
  obtain ⟨A⟩ := nonempty_signAssignment n
  obtain ⟨A'⟩ := nonempty_signAssignment n'
  have hA := A.isSignFunction k
  have hA' := A'.isSignFunction k
  -- the markings of the transposes are valid
  have hv : ∀ i, eT (G.transpose.comp ((G.O ∘ m) i)) = i := fun i => by
    rw [Function.comp_apply, heT, hme]
  have hv' : ∀ i, eT' (G'.transpose.comp ((G'.O ∘ m') i)) = i := fun i => by
    rw [Function.comp_apply, heT', hme']
  -- the transposes with the signs of sign assignments
  have h₀ : G.transpose.FilteredEquiv k G'.transpose (G.O ∘ m) (G'.O ∘ m') eT eT' A.sign
      A'.sign :=
    ((G.transpose.filteredEquiv_of_isSignFunction _ eT hv hA hT).trans h hv hT).trans
      (G'.transpose.filteredEquiv_of_isSignFunction _ eT' hv' hT' hA') hv' hT'
  -- the two reflections
  obtain ⟨Φ, hΦ, hΦd, hΦM, hΦA⟩ := exists_linearEquiv_of_inv k (G := G.transpose) (G' := G)
    (inv_inv G.O).symm (inv_inv G.X).symm A A
  obtain ⟨Ψ, hΨ, hΨd, hΨM, hΨA⟩ := exists_linearEquiv_of_inv k (G := G'.transpose) (G' := G')
    (inv_inv G'.O).symm (inv_inv G'.X).symm A' A'
  have h₁ : G.FilteredEquiv k G' m m' e e' A.sign A'.sign := by
    refine FilteredQuasiIsomorphicAlong.of_negVars h₀ Φ.toAddEquiv (fun p a => ?_)
      (fun d a ha => (hΦM d a).2 ha) (fun s a => hΦA _ _ (fun i => ?_) a) hΦd Ψ.toAddEquiv
      (fun p b => ?_) (fun d b hb => (hΨM d b).2 hb) (fun s b => hΨA _ _ (fun i => ?_) b) hΨd
    · change Φ (rename (G.O ∘ m) p • a) = rename m (negVars (Fin l) k p) • Φ a
      have hc : ⇑G.transpose.O ∘ ⇑G.O ∘ m = m := funext fun i => G.O.symm_apply_apply (m i)
      rw [hΦ, ← rename_negVars, rename_rename, hc]
    · have h2 := heT (G.O.symm i)
      rw [Equiv.apply_symm_apply] at h2
      exact congrArg s h2.symm
    · change Ψ (rename (G'.O ∘ m') p • b) = rename m' (negVars (Fin l) k p) • Ψ b
      have hc : ⇑G'.transpose.O ∘ ⇑G'.O ∘ m' = m' :=
        funext fun i => G'.O.symm_apply_apply (m' i)
      rw [hΨ, ← rename_negVars, rename_rename, hc]
    · have h2 := heT' (G'.O.symm i)
      rw [Equiv.apply_symm_apply] at h2
      exact congrArg s h2.symm
  exact ((G.filteredEquiv_of_isSignFunction m e hme hS hA).trans h₁ hme hA).trans
    (G'.filteredEquiv_of_isSignFunction m' e' hme' hA' hS') hme' hA'

end Diagram

end Grid
