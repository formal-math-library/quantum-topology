import Canon.Lemmas.FurtherProofs.BundleQuotient.GeneratedLattice
import Canon.Lemmas.FurtherProofs.BundleQuotient.Vanishing

/-!
# Sections with an invertible determinant

Sections of a bundle and of its dual are pairs of vectors in paired spaces.  If combinations of few
of them at many places determine them, and there are as many as the rank allows, then the bundles
that they generate are dual to each other, the sections are a basis of all sections, and there is
no first cohomology.

## Main results

* `CurveField.perfect_of_injective`
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {V' : Type*} [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']

/-- The vectors with zeros. -/
theorem twist_le (L : Place k K → Submodule k V) {E : Place k K →₀ ℤ} {x : Place k K}
    (hE : E x ≤ 0) : twist L E x ≤ L x := fun v hv => by
  have := hv 1 (mem_ordGE.2 (Or.inr (by rwa [ord_one])))
  rwa [one_smul] at this

/-- Without first cohomology a family with zeros has none without the zeros either. -/
theorem subsingleton_H1_of_twist {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    {E : Place k K →₀ ℤ} (hE : ∀ x, E x ≤ 0) (h : Subsingleton (H1 (twist L E))) :
    Subsingleton (H1 L) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun a _ => ?_)
  have h1 : (a : Place k K → V) ∈ adeles (twist L E) := by
    refine (a.2.union E.hasFiniteSupport).subset fun x hx => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support] at hn
    obtain ⟨b, hb⟩ := hL.exists_basis x
    exact hx (twist_eq_of_apply_eq_zero hb hn.2 ▸ hb ▸ hn.1)
  have h2 : (⟨a, h1⟩ : adeles (twist L E)) ∈
      (principalPart (twist L E)).comap (adeles _).subtype := by
    rw [Submodule.Quotient.subsingleton_iff.1 h]
    trivial
  exact sup_le_sup_right (Submodule.pi_mono fun x _ => twist_le L (hE x)) _ h2

variable [IsAlgClosed k] [IsCurveField k K]

/-- The vectors of a lattice modulo those with a zero. -/
theorem quotDim_twist_neg_single {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (x : Place k K) : IsFiniteOver (L x) (twist L (-Finsupp.single x 1) x) ∧
      quotDim (L x) (twist L (-Finsupp.single x 1) x) = finrank K V := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 := twist_eq_basisLattice (E := -Finsupp.single x 1) hb hπ0 (by simp [hπ])
  let b' := b.map (LinearEquiv.smulOfUnit (Units.mk0 π hπ0))
  obtain ⟨h2, h3⟩ := relIndex_basisLattice b b' x
  have h4 : b.det b' = π ^ finrank K V := by
    have h5 : b.toMatrix b' = π • (1 : Matrix _ _ K) := by
      ext i j
      have h6 : b' j = π • b j := rfl
      simp [h6, Basis.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [Basis.det_apply, h5, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have h5 := twist_le L (E := -Finsupp.single x 1) (x := x) (by simp)
  rw [h1, hb] at h5 ⊢
  refine ⟨h2.2, ?_⟩
  rw [relIndex, (isFiniteOver_of_le h5).2, h4, ord_pow, hπ] at h3
  push_cast at h3
  linarith

variable [CharZero k]

private theorem sections_of_injective {n e r a : ℕ} (hn : finrank K V ≤ n) {w : Fin a → V}
    (hw : Submodule.span K (Set.range w) = ⊤) {P : Place k K →₀ ℤ}
    {x : Fin (r * e) → Place k K} {l : Fin (r * e) → Fin r → k}
    (hP : ∀ y, 0 ≤ P y) (hr : 0 < r) (ha : a = n * e)
    (heP : finrank k (H1 (divisorLattice (-P))) < e)
    (hinj : ∀ u : Fin r → Fin a → k, (∀ i, ∑ p, l i p • ∑ j, u p j • w j ∈
      twist (generatedLattice w) (-Finsupp.single (x i) 1) (x i)) → u = 0) :
    finrank K V = n ∧ LinearIndependent k w ∧
      Subsingleton (H1 (twist (generatedLattice w : Place k K → Submodule k V) (-P))) ∧
      (a : ℤ) ≤ chi (generatedLattice w : Place k K → Submodule k V) ∧
      (chi (generatedLattice w : Place k K → Submodule k V) ≤ a →
        H0 (generatedLattice w : Place k K → Submodule k V) = Submodule.span k (Set.range w)) := by
  set L : Place k K → Submodule k V := generatedLattice w
  have hL : IsLatticeFamily L := isLatticeFamily_generatedLattice hw
  have hwL : ∀ (c : Fin a → k) y, ∑ j, c j • w j ∈ L y := fun c y => sum_mem fun j _ =>
    (L y).smul_mem _ (by simpa using smul_mem_generatedLattice w (one_mem y.ring) j)
  let N : ∀ i, Submodule k (L (x i)) := fun i =>
    (twist L (-Finsupp.single (x i) 1) (x i)).comap (L (x i)).subtype
  have hN : ∀ i, FiniteDimensional k (L (x i) ⧸ N i) := fun i =>
    (quotDim_twist_neg_single hL (x i)).1
  have hN' : ∀ i, finrank k (L (x i) ⧸ N i) = finrank K V := fun i =>
    (quotDim_twist_neg_single hL (x i)).2
  let g : ∀ i, (Fin r → Fin a → k) →ₗ[k] L (x i) := fun i =>
    { toFun := fun u => ⟨∑ p, l i p • ∑ j, u p j • w j,
        sum_mem fun p _ => (L _).smul_mem _ (hwL _ _)⟩
      map_add' := fun u v => Subtype.ext (by
        simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c u => Subtype.ext (by
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, smul_comm (l i _) c]
        rfl) }
  let Φ : (Fin r → Fin a → k) →ₗ[k] ∀ i, L (x i) ⧸ N i := LinearMap.pi fun i => (N i).mkQ ∘ₗ g i
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun u hu => hinj u fun i => ?_
    exact (Submodule.Quotient.mk_eq_zero (N i)).1 (congrFun hu i)
  have h1 : finrank k (Fin r → Fin a → k) = r * a := by
    simp [finrank_pi_fintype]
  have h2 : finrank k (∀ i, L (x i) ⧸ N i) = r * e * finrank K V := by
    simp [finrank_pi_fintype, hN']
  have he : 0 < e := by omega
  have h3 : finrank K V = n := by
    have h4 := LinearMap.finrank_le_finrank_of_injective hΦ
    rw [h1, h2, ha, mul_comm n, ← mul_assoc] at h4
    exact hn.antisymm (Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos hr he))
  have hΦs : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [h1, h2, h3, ha, mul_comm n, ← mul_assoc])).1 hΦ
  have h4 : LinearIndependent k w := Fintype.linearIndependent_iff.2 fun c hc j => by
    have h5 := hinj (fun _ => c) fun i => by
      rw [hc]
      simp
    exact congrFun (congrFun h5 ⟨0, hr⟩) j
  have h5 : Subsingleton (H1 (twist L (-P))) := by
    refine subsingleton_H1_twist_neg hL (x := x) (l := l) (fun u hu => ?_)
      (Nat.mul_lt_mul_of_pos_left heP hr)
    obtain ⟨c, hc⟩ := hΦs fun i => (N i).mkQ ⟨u i, hu i⟩
    refine ⟨fun p => ∑ j, c p j • w j, fun p => mem_H0.2 fun y => hwL _ _, fun i => ?_⟩
    exact (Submodule.Quotient.eq (N i)).1 (congrFun hc i)
  have h6 := subsingleton_H1_of_twist hL (fun y => by simpa using hP y) h5
  have h7 := hL.isFiniteFamily.1
  have h8 : chi L = finrank k (H0 L) := by
    rw [chi, finrank_zero_of_subsingleton (M := H1 L), Nat.cast_zero, sub_zero]
  have h9 : Submodule.span k (Set.range w) ≤ H0 L := Submodule.span_le.2 fun _ ⟨j, hj⟩ =>
    mem_H0.2 fun y => by simpa [← hj] using smul_mem_generatedLattice w (one_mem y.ring) j
  have h10 : finrank k (Submodule.span k (Set.range w)) = a := by
    rw [finrank_span_eq_card h4, Fintype.card_fin]
  refine ⟨h3, h4, h5, ?_, fun h => (Submodule.eq_of_le_of_finrank_le h9 ?_).symm⟩
  · rw [h8, ← h10, Nat.cast_le]
    exact Submodule.finrank_mono h9
  · rw [h10]
    exact_mod_cast h8 ▸ h

/-- **Sections with an invertible determinant.** Vectors `w` and `w'` in paired spaces of dimension
at most `n`, whose pairings have poles at `2 D`; if combinations of `r` of them with the covectors
`l` at `r e` places determine them, where `e` is the number of sections of `D` and there are `n e`
vectors, then the pairing is perfect, `w` is a basis of the sections of the family it generates, and
this family has no first cohomology, even with zeros at `P`. -/
theorem perfect_of_injective {n e r a : ℕ} [FiniteDimensional K V]
    (hn : finrank K V ≤ n) {w : Fin a → V} {w' : Fin a → V'}
    (hw : Submodule.span K (Set.range w) = ⊤) (hw' : Submodule.span K (Set.range w') = ⊤)
    {β : V' →ₗ[K] V →ₗ[K] K} (hβ : β.IsPerfPair) {D P : Place k K →₀ ℤ}
    (hD : ∀ x i j, β (w' i) (w j) ∈ divisorLattice (D + D) x)
    {x : Fin (r * e) → Place k K} {l : Fin (r * e) → Fin r → k}
    (hP : ∀ y, 0 ≤ P y) (hr : 0 < r) (ha : a = n * e)
    (he : finrank k (H0 (divisorLattice D)) = e) (he1 : Subsingleton (H1 (divisorLattice D)))
    (heP : finrank k (H1 (divisorLattice (-P))) < e)
    (hinj : ∀ u : Fin r → Fin a → k, (∀ i, ∑ p, l i p • ∑ j, u p j • w j ∈
      twist (generatedLattice w) (-Finsupp.single (x i) 1) (x i)) → u = 0)
    (hinj' : ∀ u : Fin r → Fin a → k, (∀ i, ∑ p, l i p • ∑ j, u p j • w' j ∈
      twist (generatedLattice w') (-Finsupp.single (x i) 1) (x i)) → u = 0) :
    finrank K V = n ∧ LinearIndependent k w ∧
      H0 (generatedLattice w : Place k K → Submodule k V) = Submodule.span k (Set.range w) ∧
      Subsingleton (H1 (twist (generatedLattice w : Place k K → Submodule k V) (-P))) ∧
      ∀ x v, (∀ i, β (w' i) v ∈ divisorLattice (D + D) x) → v ∈ generatedLattice w x := by
  have hβ' : finrank K V' = finrank K V := (finrank_of_isPerfPair β.flip).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := sections_of_injective hn hw hP hr ha heP hinj
  obtain ⟨-, -, -, h6, -⟩ := sections_of_injective (hβ'.le.trans hn) hw' hP hr ha heP hinj'
  have h7 : degree D + 1 - genus k K = e := by
    rw [← chi_divisorLattice, chi, he, finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero]
  have h8 : degree (D + D) = degree D + degree D :=
    Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
  have hdiv : ∀ y (f g : K), f ∈ y.ring → g ∈ divisorLattice (D + D) y →
      f * g ∈ divisorLattice (D + D) y := fun y f g hf hg => by
    rw [← mem_regular, ← ordGE_zero] at hf
    have h := mul_mem_ordGE hf hg
    rwa [zero_add] at h
  have h9 : ∀ y v, (∀ i, β (w' i) v ∈ divisorLattice (D + D) y) →
      ∀ v' ∈ generatedLattice w' y, β v' v ∈ divisorLattice (D + D) y := fun y v hv v' hv' => by
    induction hv' using Submodule.span_induction with
    | mem v' hv' =>
      obtain ⟨f, hf, i, rfl⟩ := hv'
      simpa using hdiv y f _ hf (hv i)
    | zero => simp
    | add v' u' _ _ h h' => simpa using add_mem h h'
    | smul c v' _ h => simpa using Submodule.smul_mem _ c h
  have h10 : ∀ y, ∀ v' ∈ generatedLattice w' y, ∀ v ∈ generatedLattice w y,
      β v' v ∈ divisorLattice (D + D) y := fun y v' hv' v hv => h9 y v (fun i => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f, hf, j, rfl⟩ := hv
      simpa using hdiv y f _ hf (hD y i j)
    | zero => simp
    | add v u _ _ h h' => simpa using add_mem h h'
    | smul c v _ h => simpa using Submodule.smul_mem _ c h) v' hv'
  obtain ⟨h11, h12⟩ := chi_add_chi_le (isLatticeFamily_generatedLattice hw)
    (isLatticeFamily_generatedLattice hw') hβ h10
  have h13 : (finrank K V : ℤ) * (2 * (1 - genus k K : ℤ) + degree (D + D)) = 2 * a := by
    rw [h1, h8, ha, Nat.cast_mul, ← h7]
    ring
  rw [h13] at h11 h12
  exact ⟨h1, h2, h5 (by linarith), h3, fun y v hv => h12 (by linarith) y v (h9 y v hv)⟩

end CurveField
