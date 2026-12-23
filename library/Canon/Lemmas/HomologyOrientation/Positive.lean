/-
Homology orientations determined by graded bases.
-/
import Canon.AlgebraicTopology.HomologyOrientationB

/-!
# Homology orientations determined by graded bases

A graded basis of the real homology of a pair with finitely many non-zero degrees determines
exactly one homology orientation, and every homology orientation is this one or its opposite.
Negating one vector of the basis, or exchanging two vectors of one degree, gives the opposite
orientation; exchanging two vectors in each of two degrees gives the same one.  Two graded bases
determine the same orientation exactly when the determinant of one with respect to the other is
positive.  The orientation of an alternating form of top degree is the one determined by a
graded basis exactly when the form is positive on the vectors of the basis.

For a space `X`, that is for the pair `(X, ∅)`, the same holds for graded bases of the singular
homology of `X`.

## Main results

* `AlgebraicTopology.HomologyOrientation.exists_isPositive`, `IsPositive.unique`: the
  orientation determined by a graded basis.
* `AlgebraicTopology.HomologyOrientation.isPositive_or_isPositive_neg`: the two orientations.
* `AlgebraicTopology.HomologyOrientation.IsPositive.neg_update_unitsSMul`: negating a vector of
  the basis.
* `AlgebraicTopology.HomologyOrientation.IsPositive.iff_det_pos`: two graded bases determine
  the same orientation exactly when the change of basis has positive determinant.
-/

namespace AlgebraicTopology.HomologyOrientation

universe u

open CategoryTheory DirectSum

section Basis

/-- A vector of the basis of a direct sum formed by bases of the summands is a basis vector of
one summand, placed in that summand. -/
theorem dfinsuppBasis_apply {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] {η : ι → Type*} (b : ∀ i, Module.Basis (η i) ℝ (M i)) (i : ι)
    (j : η i) : DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  classical
  apply (DFinsupp.basis b).repr.injective
  refine Eq.trans (Module.Basis.repr_self _ _) ?_
  refine Finsupp.ext ?_
  rintro ⟨i', x⟩
  symm
  show ((b i').repr ((DFinsupp.single i (b i j) : Π₀ i, M i) i')) x = _
  by_cases hij : i = i'
  · subst hij
    by_cases hx : j = x
    · subst hx
      simp
    · have : (⟨i, j⟩ : Σ i, η i) ≠ ⟨i, x⟩ := fun e => hx (by cases e; rfl)
      simp [hx, this]
  · have : (⟨i, j⟩ : Σ i, η i) ≠ ⟨i', x⟩ := fun e => hij (by cases e; rfl)
    simp [hij, this]

/-- Exchanging two vectors of a basis reverses its orientation. -/
theorem orientation_reindex_swap {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℝ M] (b : Module.Basis ι ℝ M) {a a' : ι} (haa' : a ≠ a') :
    (b.reindex (Equiv.swap a a')).orientation = -b.orientation := by
  have hdet : (b.reindex (Equiv.swap a a')).det = -b.det := by
    ext v
    rw [Module.Basis.det_reindex, AlternatingMap.neg_apply, AlternatingMap.map_swap _ _ haa']
  simp only [Module.Basis.orientation, hdet, neg_rayOfNeZero]

/-- Carrying a basis along a linear equivalence commutes with rescaling its vectors by units. -/
theorem map_unitsSMul {ι M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] (b : Module.Basis ι ℝ M) (w : ι → ℝˣ) (e : M ≃ₗ[ℝ] M') :
    (b.unitsSMul w).map e = (b.map e).unitsSMul w :=
  Module.Basis.eq_of_apply_eq fun j => by
    simp [Module.Basis.unitsSMul_apply, Units.smul_def]

/-- Carrying a basis along a linear equivalence commutes with reindexing it. -/
theorem map_reindex {ι ι' M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] (b : Module.Basis ι ℝ M) (σ : ι ≃ ι') (e : M ≃ₗ[ℝ] M') :
    (b.reindex σ).map e = (b.map e).reindex σ :=
  Module.Basis.eq_of_apply_eq fun j => by simp

/-- The basis of a direct sum formed by bases of the summands, each carried along a linear
equivalence, is that basis carried along the direct sum of the equivalences. -/
theorem dfinsuppBasis_map {ι : Type*} [DecidableEq ι] {M M' : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, AddCommGroup (M' i)]
    [∀ i, Module ℝ (M' i)] {η : ι → Type*} (b : ∀ i, Module.Basis (η i) ℝ (M i))
    (e : ∀ i, M i ≃ₗ[ℝ] M' i) :
    DFinsupp.basis (fun i => (b i).map (e i)) =
      (DFinsupp.basis b).map (DFinsupp.mapRange.linearEquiv e) := by
  refine Module.Basis.eq_of_apply_eq ?_
  rintro ⟨i, j⟩
  rw [dfinsuppBasis_apply, Module.Basis.map_apply, Module.Basis.map_apply, dfinsuppBasis_apply]
  simp

end Basis

section Pair

variable {X : Type u} [TopologicalSpace X] {Y : Set X} {k : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) ℝ
    (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
  {ω ω' : HomologyOrientation X Y}

/-- A homology orientation is determined by a graded basis only when finitely many homology
groups are non-zero. -/
theorem IsPairPositive.finite (hω : ω.IsPairPositive h) : {i | k i ≠ 0}.Finite := by
  obtain ⟨hk, ft, -⟩ := hω
  have hfin : Finite (Σ i : ℕ, Fin (k i)) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun i => finCongr (hk i)).symm
  have himg : {i | k i ≠ 0} ⊆ Set.range (Sigma.fst : (Σ i : ℕ, Fin (k i)) → ℕ) := by
    intro i hi
    exact ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩, rfl⟩
  exact (Set.finite_range _).subset himg

/-- A graded basis determines at most one homology orientation. -/
theorem IsPairPositive.unique (hω : ω.IsPairPositive h) (hω' : ω'.IsPairPositive h) : ω = ω' := by
  obtain ⟨hk, ft, rfl⟩ := hω
  obtain ⟨hk', ft', rfl⟩ := hω'
  have : ft = ft' := Subsingleton.elim _ _
  subst this
  rfl

/-- A graded basis of the real homology with finitely many non-zero degrees determines a
homology orientation. -/
theorem exists_isPairPositive
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (hk : {i | k i ≠ 0}.Finite) : ∃ ω : HomologyOrientation X Y, ω.IsPairPositive h := by
  have hk' : ∀ i, k i = Module.finrank ℝ
    (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) := fun i => by
    rw [Module.finrank_eq_card_basis (h i), Fintype.card_fin]
  have : Fintype {i | k i ≠ 0} := hk.fintype
  have hfin : Finite (Σ i : ℕ, Fin (k i)) :=
    Finite.of_injective
      (fun x : Σ i : ℕ, Fin (k i) =>
        (⟨⟨x.1, fun h0 : k x.1 = 0 => (Fin.cast h0 x.2).elim0⟩, x.2⟩ :
          Σ i : {i | k i ≠ 0}, Fin (k i)))
      (by
        rintro ⟨i, j⟩ ⟨i', j'⟩ hij
        simp only [Sigma.mk.injEq, Subtype.mk.injEq] at hij
        obtain ⟨rfl, hj⟩ := hij
        rw [eq_of_heq hj])
  have hfin' : Finite (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun i => finCongr (hk' i))
  exact ⟨_, hk', Fintype.ofFinite _, rfl⟩

/-- The opposite of the homology orientation determined by a graded basis is not determined by
that basis. -/
theorem IsPairPositive.not_neg (hω : ω.IsPairPositive h) : ¬ (-ω).IsPairPositive h := fun hω' =>
  Module.Ray.ne_neg_self ω (hω.unique hω')

/-- Every homology orientation, or its opposite, is determined by a given graded basis with
finitely many non-zero degrees: there are exactly two homology orientations. -/
theorem isPairPositive_or_isPairPositive_neg
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (hk : {i | k i ≠ 0}.Finite) (ω : HomologyOrientation X Y) :
    ω.IsPairPositive h ∨ (-ω).IsPairPositive h := by
  obtain ⟨ω₀, hk', ft, rfl⟩ := exists_isPairPositive h hk
  rcases Module.Basis.orientation_eq_or_eq_neg
    ((DFinsupp.basis h).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk' i))) ω with h1 | h1
  · exact Or.inl ⟨hk', ft, h1.symm⟩
  · refine Or.inr ⟨hk', ft, ?_⟩
    rw [h1]
    exact (neg_neg (G := Orientation ℝ _ _) _).symm

/-- A pair whose real homology has a graded basis with finitely many non-zero degrees has
exactly two homology orientations, opposite to each other. -/
theorem IsPairPositive.eq_or_eq_neg (hω : ω.IsPairPositive h) (ω' : HomologyOrientation X Y) :
    ω' = ω ∨ ω' = -ω := by
  rcases isPairPositive_or_isPairPositive_neg h hω.finite ω' with h1 | h1
  · exact Or.inl (h1.unique hω)
  · refine Or.inr ?_
    rw [← h1.unique hω]
    exact (neg_neg (G := Orientation ℝ _ _) _).symm

/-- A pair whose real homology has a graded basis with finitely many non-zero degrees has
two homology orientations: the type of its homology orientations has two elements. -/
theorem IsPairPositive.card_eq_two (hω : ω.IsPairPositive h) :
    Nat.card (HomologyOrientation X Y) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨ω, -ω, Module.Ray.ne_neg_self ω, ?_⟩
  ext ω'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact hω.eq_or_eq_neg ω'

/-- If the bases of the total homology formed by two graded bases have opposite orientations,
the graded bases determine opposite homology orientations. -/
theorem IsPairPositive.neg_of_orientation_eq_neg
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h)
    (key : ∀ [Fintype (Σ i : ℕ, Fin (k i))],
      (DFinsupp.basis h').orientation = -(DFinsupp.basis h).orientation) :
    (-ω).IsPairPositive h' := by
  obtain ⟨hk, ft, rfl⟩ := hω
  refine ⟨hk, ft, ?_⟩
  let _ : Fintype (Σ i : ℕ, Fin (k i)) :=
    Fintype.ofEquiv _ (Equiv.sigmaCongrRight fun i => finCongr (hk i)).symm
  rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex, key,
    Orientation.reindex_neg]

/-- Negating one vector of a graded basis reverses the homology orientation that it
determines. -/
theorem IsPairPositive.neg_update_unitsSMul (hω : ω.IsPairPositive h) (i : ℕ) (j : Fin (k i)) :
    (-ω).IsPairPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) := by
  refine hω.neg_of_orientation_eq_neg ?_
  intro ft
  have hb : DFinsupp.basis (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) =
      (DFinsupp.basis h).unitsSMul (Function.update 1 ⟨i, j⟩ (-1)) := by
    refine Module.Basis.eq_of_apply_eq ?_
    rintro ⟨i', j'⟩
    rw [dfinsuppBasis_apply, Module.Basis.unitsSMul_apply, dfinsuppBasis_apply]
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self, Module.Basis.unitsSMul_apply]
      by_cases hj : j' = j
      · subst hj
        simp
      · have hne : (⟨i', j'⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i', j⟩ := fun e => hj (by cases e; rfl)
        simp [Function.update_of_ne hj, Function.update_of_ne hne]
    · have hne : (⟨i', j'⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i, j⟩ := fun e => hi (by cases e; rfl)
      rw [Function.update_of_ne hi, Function.update_of_ne hne]
      simp
  rw [hb, Module.Basis.orientation_neg_single]

/-- Exchanging two vectors of one degree of a graded basis reverses the homology orientation
that it determines. -/
theorem IsPairPositive.neg_update_reindex_swap (hω : ω.IsPairPositive h) (i : ℕ) {j j' : Fin (k i)}
    (hjj' : j ≠ j') :
    (-ω).IsPairPositive (Function.update h i ((h i).reindex (Equiv.swap j j'))) := by
  refine hω.neg_of_orientation_eq_neg ?_
  intro ft
  have hne : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i, j'⟩ := fun e => hjj' (by cases e; rfl)
  have hb : DFinsupp.basis (Function.update h i ((h i).reindex (Equiv.swap j j'))) =
      (DFinsupp.basis h).reindex (Equiv.swap (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) ⟨i, j'⟩) := by
    refine Module.Basis.eq_of_apply_eq ?_
    rintro ⟨i', x⟩
    rw [dfinsuppBasis_apply, Module.Basis.reindex_apply, Equiv.symm_swap]
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self, Module.Basis.reindex_apply, Equiv.symm_swap]
      have hsw : Equiv.swap (⟨i', j⟩ : Σ i : ℕ, Fin (k i)) ⟨i', j'⟩ ⟨i', x⟩ =
          ⟨i', Equiv.swap j j' x⟩ := by
        by_cases hxj : x = j
        · subst hxj
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hxj' : x = j'
          · subst hxj'
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have h1 : (⟨i', x⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i', j⟩ := fun e => hxj (by cases e; rfl)
            have h2 : (⟨i', x⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i', j'⟩ :=
              fun e => hxj' (by cases e; rfl)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxj hxj']
      rw [hsw, dfinsuppBasis_apply]
    · have h1 : (⟨i', x⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i, j⟩ := fun e => hi (by cases e; rfl)
      have h2 : (⟨i', x⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i, j'⟩ := fun e => hi (by cases e; rfl)
      rw [Function.update_of_ne hi, Equiv.swap_apply_of_ne_of_ne h1 h2, dfinsuppBasis_apply]
  rw [hb, orientation_reindex_swap _ hne]

/-- Exchanging two vectors in each of two different degrees of a graded basis does not change
the homology orientation that it determines. -/
theorem IsPairPositive.update_reindex_swap_swap (hω : ω.IsPairPositive h) {i i' : ℕ} (hii' : i ≠ i')
    {j₁ j₂ : Fin (k i)} (hj : j₁ ≠ j₂) {l₁ l₂ : Fin (k i')} (hl : l₁ ≠ l₂) :
    ω.IsPairPositive (Function.update (Function.update h i ((h i).reindex (Equiv.swap j₁ j₂))) i'
      ((h i').reindex (Equiv.swap l₁ l₂))) := by
  have h1 := (hω.neg_update_reindex_swap i hj).neg_update_reindex_swap i' hl
  rw [Function.update_of_ne hii'.symm] at h1
  have hnn : - -ω = ω := neg_neg (G := Orientation ℝ _ _) ω
  rwa [hnn] at h1

/-- The homology orientation of a top-degree alternating form is determined by a graded basis
exactly when the form is positive on the vectors of the basis. -/
theorem isPairPositive_rayOfNeZero_iff (hk : {i | k i ≠ 0}.Finite)
    (hk' : ∀ i, k i = Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (f : (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)
      [⋀^(Σ i : ℕ, Fin (Module.finrank ℝ
        (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    IsPairPositive (X := X) (Y := Y) (rayOfNeZero ℝ f hf) h ↔
      0 < f fun x => DirectSum.of
        (fun i : ℕ => relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) x.1
        (h x.1 (Fin.cast (hk' x.1).symm x.2)) := by
  obtain ⟨ω₀, hω₀⟩ := exists_isPairPositive h hk
  have key : ω₀ = rayOfNeZero ℝ f hf ↔ 0 < f fun x => DirectSum.of
      (fun i : ℕ => relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) x.1
      (h x.1 (Fin.cast (hk' x.1).symm x.2)) := by
    obtain ⟨hk'', ft, rfl⟩ := hω₀
    have hfam : (fun x : Σ i : ℕ, Fin (Module.finrank ℝ
        (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)) => DirectSum.of
        (fun i : ℕ => relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) x.1
        (h x.1 (Fin.cast (hk' x.1).symm x.2))) =
        ⇑((DFinsupp.basis h).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk'' i))) := by
      funext x
      rw [Module.Basis.reindex_apply]
      exact (dfinsuppBasis_apply h x.1 _).symm
    rw [hfam, Module.Basis.orientation, ray_eq_iff]
    have hne := (f.map_basis_ne_zero_iff
      ((DFinsupp.basis h).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk'' i)))).2 hf
    conv_lhs => rw [f.eq_smul_basis_det
      ((DFinsupp.basis h).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk'' i)))]
    exact sameRay_smul_right_iff_of_ne (Module.Basis.det_ne_zero _) hne
  constructor
  · intro hpos
    exact key.1 (hω₀.unique hpos)
  · intro hpos
    rw [← key.2 hpos]
    exact hω₀

/-- A graded basis with the same vectors determines the same homology orientation. -/
theorem IsPairPositive.of_apply_eq
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h) (heq : ∀ i j, h' i j = h i j) : ω.IsPairPositive h' := by
  have : h' = h := funext fun i => Module.Basis.eq_of_apply_eq (heq i)
  rw [this]
  exact hω

/-- A graded basis that differs from a given one by the sign of one vector determines the
opposite homology orientation. -/
theorem IsPairPositive.neg_of_apply_eq_neg
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h) (i₀ : ℕ) (j₀ : Fin (k i₀)) (hdiag : h' i₀ j₀ = -h i₀ j₀)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₀, j₀⟩ → h' x.1 x.2 = h x.1 x.2) :
    (-ω).IsPairPositive h' := by
  refine (hω.neg_update_unitsSMul i₀ j₀).of_apply_eq fun i j => ?_
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, Module.Basis.unitsSMul_apply]
    by_cases hj : j = j₀
    · subst hj
      simp [hdiag]
    · have hne : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i, j₀⟩ := fun e => hj (by cases e; rfl)
      simp [Function.update_of_ne hj, hoff ⟨i, j⟩ hne]
  · have hne : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i₀, j₀⟩ := fun e => hi (by cases e; rfl)
    rw [Function.update_of_ne hi, hoff ⟨i, j⟩ hne]

/-- A graded basis with one vector negated does not determine the same homology
orientation. -/
theorem IsPairPositive.not_update_unitsSMul (hω : ω.IsPairPositive h) (i : ℕ) (j : Fin (k i)) :
    ¬ ω.IsPairPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) :=
  fun hω' => Module.Ray.ne_neg_self ω (hω'.unique (hω.neg_update_unitsSMul i j))

/-- Two graded bases determine the same homology orientation exactly when the basis of the total
homology formed by the second has positive determinant with respect to the basis formed by the
first. -/
theorem IsPairPositive.iff_det_pos
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h) [Fintype (Σ i : ℕ, Fin (k i))] :
    ω.IsPairPositive h' ↔ 0 < (DFinsupp.basis h).det (DFinsupp.basis h') := by
  obtain ⟨hk, ft, rfl⟩ := hω
  have key : ((DFinsupp.basis h).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i))).det
      ((DFinsupp.basis h').reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i))) =
      (DFinsupp.basis h).det (DFinsupp.basis h') := by
    rw [Module.Basis.det_reindex]
    congr 1
    funext x
    show ((DFinsupp.basis h').reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i)))
      ((Equiv.sigmaCongrRight fun i => finCongr (hk i)) x) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [← key, ← Module.Basis.orientation_eq_iff_det_pos]
  constructor
  · rintro ⟨hk', ft', heq⟩
    have : ft' = ft := Subsingleton.elim _ _
    subst this
    exact heq.symm
  · intro heq
    exact ⟨hk, ft, heq.symm⟩

end Pair

section Absolute

variable {X : Type u} [TopologicalSpace X] {k : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
  {ω ω' : HomologyOrientation X}

/-- A graded basis of the real homology of a space determines a homology orientation of the
space exactly when the corresponding graded basis of the homology of the pair `(X, ∅)`
determines it. -/
theorem isPositive_iff_isPairPositive :
    ω.IsPositive h ↔ ω.IsPairPositive fun i => (h i).map (absoluteEquiv X i) :=
  Iff.rfl

/-- Replacing the basis of one degree and passing to the homology of the pair `(X, ∅)` are
done in either order. -/
theorem map_update
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (i₀ : ℕ) (b : Module.Basis (Fin (k i₀)) ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) i₀).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))) :
    (fun i => (Function.update h i₀ b i).map (absoluteEquiv X i)) =
      Function.update (fun i => (h i).map (absoluteEquiv X i)) i₀
        (b.map (absoluteEquiv X i₀)) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- A homology orientation of a space is determined by a graded basis only when finitely many
homology groups are non-zero. -/
theorem IsPositive.finite (hω : ω.IsPositive h) : {i | k i ≠ 0}.Finite :=
  IsPairPositive.finite (isPositive_iff_isPairPositive.1 hω)

/-- A graded basis of the homology of a space determines at most one homology orientation. -/
theorem IsPositive.unique (hω : ω.IsPositive h) (hω' : ω'.IsPositive h) : ω = ω' :=
  IsPairPositive.unique (isPositive_iff_isPairPositive.1 hω) (isPositive_iff_isPairPositive.1 hω')

/-- A graded basis of the real homology of a space with finitely many non-zero degrees
determines a homology orientation of the space. -/
theorem exists_isPositive
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (hk : {i | k i ≠ 0}.Finite) : ∃ ω : HomologyOrientation X, ω.IsPositive h :=
  exists_isPairPositive (fun i => (h i).map (absoluteEquiv X i)) hk

/-- The opposite of the homology orientation of a space determined by a graded basis is not
determined by that basis. -/
theorem IsPositive.not_neg (hω : ω.IsPositive h) : ¬ (-ω).IsPositive h := fun hω' =>
  Module.Ray.ne_neg_self ω (hω.unique hω')

/-- Every homology orientation of a space, or its opposite, is determined by a given graded
basis with finitely many non-zero degrees. -/
theorem isPositive_or_isPositive_neg
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (hk : {i | k i ≠ 0}.Finite) (ω : HomologyOrientation X) :
    ω.IsPositive h ∨ (-ω).IsPositive h :=
  isPairPositive_or_isPairPositive_neg (fun i => (h i).map (absoluteEquiv X i)) hk ω

/-- A space whose real homology has a graded basis with finitely many non-zero degrees has
exactly two homology orientations, opposite to each other. -/
theorem IsPositive.eq_or_eq_neg (hω : ω.IsPositive h) (ω' : HomologyOrientation X) :
    ω' = ω ∨ ω' = -ω :=
  IsPairPositive.eq_or_eq_neg (isPositive_iff_isPairPositive.1 hω) ω'

/-- A space whose real homology has a graded basis with finitely many non-zero degrees has
two homology orientations: the type of its homology orientations has two elements. -/
theorem IsPositive.card_eq_two (hω : ω.IsPositive h) : Nat.card (HomologyOrientation X) = 2 :=
  IsPairPositive.card_eq_two (isPositive_iff_isPairPositive.1 hω)

/-- Negating one vector of a graded basis of the homology of a space reverses the homology
orientation that it determines. -/
theorem IsPositive.neg_update_unitsSMul (hω : ω.IsPositive h) (i : ℕ) (j : Fin (k i)) :
    (-ω).IsPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) := by
  have h1 := IsPairPositive.neg_update_unitsSMul (isPositive_iff_isPairPositive.1 hω) i j
  rw [isPositive_iff_isPairPositive, map_update, map_unitsSMul]
  exact h1

/-- Exchanging two vectors of one degree of a graded basis of the homology of a space reverses
the homology orientation that it determines. -/
theorem IsPositive.neg_update_reindex_swap (hω : ω.IsPositive h) (i : ℕ) {j j' : Fin (k i)}
    (hjj' : j ≠ j') :
    (-ω).IsPositive (Function.update h i ((h i).reindex (Equiv.swap j j'))) := by
  have h1 := IsPairPositive.neg_update_reindex_swap (isPositive_iff_isPairPositive.1 hω) i hjj'
  rw [isPositive_iff_isPairPositive, map_update, map_reindex]
  exact h1

/-- Exchanging two vectors in each of two different degrees of a graded basis of the homology of
a space does not change the homology orientation that it determines. -/
theorem IsPositive.update_reindex_swap_swap (hω : ω.IsPositive h) {i i' : ℕ} (hii' : i ≠ i')
    {j₁ j₂ : Fin (k i)} (hj : j₁ ≠ j₂) {l₁ l₂ : Fin (k i')} (hl : l₁ ≠ l₂) :
    ω.IsPositive (Function.update (Function.update h i ((h i).reindex (Equiv.swap j₁ j₂))) i'
      ((h i').reindex (Equiv.swap l₁ l₂))) := by
  have h1 := (hω.neg_update_reindex_swap i hj).neg_update_reindex_swap i' hl
  rw [Function.update_of_ne hii'.symm] at h1
  have hnn : - -ω = ω := neg_neg (G := Orientation ℝ _ _) ω
  rwa [hnn] at h1

/-- Two graded bases of the homology of a space determine the same homology orientation exactly
when the basis of the total homology formed by the second has positive determinant with respect
to the basis formed by the first. -/
theorem IsPositive.iff_det_pos
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive h) [Fintype (Σ i : ℕ, Fin (k i))] :
    ω.IsPositive h' ↔ 0 < (DFinsupp.basis h).det (DFinsupp.basis h') := by
  rw [isPositive_iff_isPairPositive,
    IsPairPositive.iff_det_pos (isPositive_iff_isPairPositive.1 hω), dfinsuppBasis_map,
    dfinsuppBasis_map, Module.Basis.det_map]
  have hv : (⇑(DFinsupp.mapRange.linearEquiv fun i => absoluteEquiv X i).symm ∘
      ⇑((DFinsupp.basis h').map (DFinsupp.mapRange.linearEquiv fun i => absoluteEquiv X i))) =
      ⇑(DFinsupp.basis h') := by
    funext x
    rw [Function.comp_apply, Module.Basis.map_apply, LinearEquiv.symm_apply_apply]
  rw [hv]

/-- A graded basis of the homology of a space with the same vectors determines the same
homology orientation. -/
theorem IsPositive.of_apply_eq
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive h) (heq : ∀ i j, h' i j = h i j) : ω.IsPositive h' := by
  have : h' = h := funext fun i => Module.Basis.eq_of_apply_eq (heq i)
  rw [this]
  exact hω

/-- A graded basis of the homology of a space that differs from a given one by the sign of one
vector determines the opposite homology orientation. -/
theorem IsPositive.neg_of_apply_eq_neg
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive h) (i₀ : ℕ) (j₀ : Fin (k i₀)) (hdiag : h' i₀ j₀ = -h i₀ j₀)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₀, j₀⟩ → h' x.1 x.2 = h x.1 x.2) :
    (-ω).IsPositive h' := by
  refine (hω.neg_update_unitsSMul i₀ j₀).of_apply_eq fun i j => ?_
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, Module.Basis.unitsSMul_apply]
    by_cases hj : j = j₀
    · subst hj
      simp [hdiag]
    · have hne : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i, j₀⟩ := fun e => hj (by cases e; rfl)
      simp [Function.update_of_ne hj, hoff ⟨i, j⟩ hne]
  · have hne : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i₀, j₀⟩ := fun e => hi (by cases e; rfl)
    rw [Function.update_of_ne hi, hoff ⟨i, j⟩ hne]

/-- A graded basis of the homology of a space with one vector negated does not determine the
same homology orientation. -/
theorem IsPositive.not_update_unitsSMul (hω : ω.IsPositive h) (i : ℕ) (j : Fin (k i)) :
    ¬ ω.IsPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) :=
  fun hω' => Module.Ray.ne_neg_self ω (hω'.unique (hω.neg_update_unitsSMul i j))

end Absolute

end AlgebraicTopology.HomologyOrientation
