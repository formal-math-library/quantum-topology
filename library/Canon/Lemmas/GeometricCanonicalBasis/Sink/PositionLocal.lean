import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionFlag

/-!
# The flag of sums and intersections

Let `V` be a partial flag on a reduced scheme and `X` a matrix of functions such that the dimensions
of the sums of the steps of `V` with the image of `X` are constant. Then these sums, and the
intersections of the steps of `V` with the image of `X`, are the steps of a partial flag `W`.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {m n : ℕ} {μ : Fin m → ℕ} {μ' : Fin (m + m) → ℕ} {N : Type*} {T T' : Scheme.{u}}

/-- A function on a reduced scheme vanishes if its values do. -/
theorem eq_zero_of_evaluation [IsReduced T] {s : Γ(T, ⊤)}
    (h : ∀ t, T.evaluation ⊤ t trivial s = 0) : s = 0 :=
  (basicOpen_eq_bot_iff s).1 ((T.basicOpen_eq_bot_iff_forall_evaluation_eq_zero s).2 fun t => h t)

/-- A matrix maps the columns of a second one to the columns of the product, also over another
ring. -/
theorem mulVec_col_map {R S κ J N : Type*} [CommRing R] [CommRing S] [Fintype κ] (φ : R →+* S)
    (M : Matrix J κ R) (X : Matrix κ N R) (l : N) :
    (M.map φ).mulVec ((X.map φ).col l) = ((M * X).map φ).col l := by
  ext p
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- The block `r` has `μ r` members. -/
theorem card_filter_fst (r : Fin m) :
    (Finset.univ.filter fun j : Σ r, Fin (μ r) => j.1 = r).card = μ r := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- If the members of `P` stay in the first `m` blocks and the others move to the last `m` blocks,
then the new blocks have the sizes `μ' r`. -/
theorem card_position (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {P : Finset (Σ r, Fin (μ r))} (hP : ∀ r, (P.filter (·.1 = r)).card = μ' (Fin.castAdd m r))
    (r : Fin (m + m)) : Nat.card {j : Σ r, Fin (μ r) //
      (if j ∈ P then Fin.castAdd m j.1 else Fin.natAdd m j.1) = r} = μ' r := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction r using Fin.addCases with
  | left r =>
    rw [← hP]
    congr 1
    ext j
    by_cases hj : j ∈ P
    · simp [hj]
    · have : Fin.natAdd m j.1 ≠ Fin.castAdd m r := fun e => by
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp only [Finset.mem_filter, Finset.mem_univ, hj, this, if_false, false_and, and_false]
  | right r =>
    have h : (Finset.univ.filter fun j : Σ r, Fin (μ r) =>
        (if j ∈ P then Fin.castAdd m j.1 else Fin.natAdd m j.1) = Fin.natAdd m r) =
          (Finset.univ.filter fun j : Σ r, Fin (μ r) => j.1 = r) \ P.filter (·.1 = r) := by
      ext j
      by_cases hj : j ∈ P
      · have : Fin.castAdd m j.1 ≠ Fin.natAdd m r := fun e => by
          have := congrArg Fin.val e
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        simp [hj, this, -Fin.natAdd_eq_addNat]
      · simp [hj, -Fin.natAdd_eq_addNat]
    rw [h, Finset.card_sdiff_of_subset, card_filter_fst, hP, ← hμ, Nat.add_sub_cancel_left]
    exact fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩

/-- If the rows of `X` outside the set `P`, in an adapted basis of the flag `V`, have a right
inverse, and the dimensions of the sums of the steps of `V` with the image of `X` are as small as
possible, then the sums and intersections form a flag. -/
theorem exists_inPosition_of_mul_eq_one [IsReduced T] [Fintype N]
    (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r) {V : BundleFlag n μ T}
    {G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)} {G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)}
    (h : V.IsAdapted G G') (X : Matrix (Fin n) N Γ(T, ⊤)) {P : Finset (Σ r, Fin (μ r))}
    (hP : ∀ r, (P.filter (·.1 = r)).card = μ' (Fin.castAdd m r))
    (hX : ∀ t r, V.joinRank X r t + (P.filter (level · < r)).card = n)
    {B : Matrix N {q // q ∉ P} Γ(T, ⊤)}
    (hB : (G' * (X * B)).submatrix (Subtype.val : {q // q ∉ P} → _) id = 1) :
    ∃ W : BundleFlag n μ' T, V.InPosition W ∧ ∀ t, W.step t m = columnSpan X t := by
  let C := G' * (X * B)
  have hCQ (p q : {q // q ∉ P}) : C p q = (1 : Matrix {q // q ∉ P} {q // q ∉ P} Γ(T, ⊤)) p q :=
    congrFun (congrFun hB p) q
  have hpt (t : T) : (∀ l p, T.evaluation ⊤ t trivial ((G' * X) p l) =
      ∑ q : {q // q ∉ P}, T.evaluation ⊤ t trivial ((G' * X) q l) *
        T.evaluation ⊤ t trivial (C p q)) ∧
      ∀ (q : {q // q ∉ P}) p, level p < level q.1 → T.evaluation ⊤ t trivial (C p q) = 0 := by
    let φ := (T.evaluation ⊤ t trivial).hom
    obtain ⟨b, hb, hrank⟩ := h.exists_basis_residueField X t
    have hbX (p) (l : N) : b.repr ((X.map φ).col l) p = φ ((G' * X) p l) := by
      rw [hb]
      exact congrFun (mulVec_col_map φ G' X l) p
    have hbC (p) (q : {q // q ∉ P}) : b.repr (((X * B).map φ).col q) p = φ (C p q) := by
      rw [hb]
      exact congrFun (mulVec_col_map φ G' (X * B) q) p
    have hmem (q : {q // q ∉ P}) : ((X * B).map φ).col q ∈
        Submodule.span (T.residueField t) (Set.range (X.map φ).col) := by
      have : ((X * B).map φ).col q = ∑ l, φ (B l q) • (X.map φ).col l := by
        ext a
        simp [Matrix.mul_apply, mul_comm]
      rw [this]
      exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    obtain ⟨h₁, h₂⟩ := repr_eq_sum_of_finrank_le b _ level (P := P) (fun r => by
        rw [← finrank_eq_card_basis b, finrank_fin_fun]
        exact ((congrArg (· + _) (hrank r)).symm.trans (hX t r)).le) hmem fun q q' => by
          rw [hbC]
          refine (congrArg φ (hCQ q' q)).trans ?_
          rw [Matrix.one_apply]
          split_ifs with h₁ h₂ h₂
          · exact map_one φ
          · exact absurd h₁.symm h₂
          · exact absurd h₂.symm h₁
          · exact map_zero φ
    refine ⟨fun l p => ?_, fun q p hqp => ?_⟩
    · have := h₁ _ (Submodule.subset_span ⟨l, rfl⟩) p
      simp only [hbX, hbC] at this
      exact this
    · have := h₂ q p hqp
      rw [hbC] at this
      exact this
  have hA (p l) : (G' * X) p l = ∑ q : {q // q ∉ P}, (G' * X) q l * C p q := by
    refine sub_eq_zero.1 (eq_zero_of_evaluation fun t => ?_)
    rw [map_sub, map_sum, (hpt t).1, sub_eq_zero]
    exact Finset.sum_congr rfl fun q _ => (map_mul _ _ _).symm
  have hC (q : {q // q ∉ P}) (p) (hqp : level p < level q.1) : C p q = 0 :=
    eq_zero_of_evaluation fun t => (hpt t).2 q p hqp
  let D : Matrix (Σ r, Fin (μ r)) (Σ r, Fin (μ r)) Γ(T, ⊤) :=
    .of fun p j => if h : j ∉ P ∧ p ∈ P then C p ⟨j, h.1⟩ else 0
  have hD : D * D = 0 := by
    ext p j
    refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ => ?_)
    simp only [D, Matrix.of_apply]
    split_ifs with h h'
    · exact absurd h'.2 h.1
    all_goals simp
  have hCD (p) (q : {q // q ∉ P}) : C p q =
      D p q + (1 : Matrix (Σ r, Fin (μ r)) (Σ r, Fin (μ r)) Γ(T, ⊤)) p q := by
    by_cases hp : p ∈ P
    · rw [Matrix.one_apply_ne (by rintro rfl; exact q.2 hp), add_zero]
      have hq : q.1 ∉ P ∧ p ∈ P := ⟨q.2, hp⟩
      exact (show D p q = C p q from dif_pos hq).symm
    · have : D p q = 0 := dif_neg fun h : q.1 ∉ P ∧ p ∈ P => hp h.2
      refine (hCQ ⟨p, hp⟩ q).trans ?_
      rw [this, zero_add, Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.ext_iff]
  obtain ⟨g, hg⟩ := h.exists_basis_col
  obtain ⟨f, hf⟩ := exists_basis_add g hD
  have hfQ (q : {q // q ∉ P}) : f q = (X * B).col q := by
    have e : X * B = G * C := by rw [← Matrix.mul_assoc, h.mul_inv, Matrix.one_mul]
    rw [hf, hg, e]
    ext a
    simp only [Matrix.col_apply, Matrix.mul_apply, hCD, mul_add, Finset.sum_add_distrib]
    simp [Matrix.one_apply, add_comm, mul_comm]
  have hfV (t : T) (j) : T.presheaf.germ ⊤ t trivial ∘ f j ∈ V.step t (level j) := by
    have e : T.presheaf.germ ⊤ t trivial ∘ f j = T.presheaf.germ ⊤ t trivial ∘ G.col j +
        ∑ p, T.presheaf.germ ⊤ t trivial (D p j) • (T.presheaf.germ ⊤ t trivial ∘ G.col p) := by
      rw [hf, hg, ← comp_sum_smul (T.presheaf.germ ⊤ t trivial).hom]
      ext a
      exact map_add _ _ _
    rw [e, h.step]
    refine add_mem (mem_flagStep _ _ le_rfl) (sum_mem fun p _ => ?_)
    by_cases hp : level p < level j
    · have : D p j = 0 := by
        simp only [D, Matrix.of_apply]
        split_ifs with h
        · exact hC ⟨j, h.1⟩ p hp
        · rfl
      rw [this, map_zero, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (mem_flagStep _ _ (not_lt.1 hp))
  let ρ (j : Σ r, Fin (μ r)) : Fin (m + m) := if j ∈ P then Fin.castAdd m j.1 else Fin.natAdd m j.1
  obtain ⟨e, he⟩ := exists_equiv_level (μ := μ') ρ (card_position hμ hP)
  have hρP {j} (hj : j ∈ P) : (ρ j).1 = level j := by simp [ρ, hj, level]
  have hρQ {j} (hj : j ∉ P) : (ρ j).1 = m + level j := by
    simp [ρ, hj, level, -Fin.natAdd_eq_addNat]
  obtain ⟨W, hW⟩ := BundleFlag.exists_step_eq (ρ := fun j => (ρ j).1)
    (fun j => congrArg Fin.val (he j)) f
  refine ⟨W, ⟨fun t r => ?_, fun t r => ?_⟩, fun t => le_antisymm ?_ ?_⟩
  · rw [hW]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hj' : m + r ≤ (ρ j).1 := hj
    have hP : j ∉ P := fun h => by
      rw [hρP h] at hj'
      exact absurd j.1.2 (not_lt.2 (le_of_add_le_left hj'))
    rw [hρQ hP] at hj'
    exact V.step_antitone t (by omega) (hfV t j)
  · rw [hW t r]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hj' : r ≤ (ρ j).1 := hj
    by_cases hP : j ∈ P
    · rw [hρP hP] at hj'
      exact Submodule.mem_sup_left (V.step_antitone t hj' (hfV t j))
    · refine Submodule.mem_sup_right ?_
      rw [hW]
      exact mem_flagStep (fun j => (ρ j).1) _ (by rw [hρQ hP]; exact Nat.le_add_right _ _)
  · rw [hW]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hP : j ∉ P := fun h => absurd (show m ≤ (ρ j).1 from hj) (not_le.2 (by
      rw [hρP h]
      exact j.1.2))
    have e : T.presheaf.germ ⊤ t trivial ∘ f j = ∑ l, T.presheaf.germ ⊤ t trivial (B l ⟨j, hP⟩) •
        (T.presheaf.germ ⊤ t trivial ∘ X.col l) := by
      rw [hfQ ⟨j, hP⟩, ← comp_sum_smul (T.presheaf.germ ⊤ t trivial).hom]
      congr 1
      ext a
      simp [Matrix.mul_apply, mul_comm]
    change T.presheaf.germ ⊤ t trivial ∘ f j ∈ columnSpan X t
    rw [e]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    have e₁ : X = X * B * (G' * X).submatrix (Subtype.val : {q // q ∉ P} → _) id :=
      calc X = G * (G' * X) := by rw [← Matrix.mul_assoc, h.mul_inv, Matrix.one_mul]
        _ = G * (C * (G' * X).submatrix Subtype.val id) := congrArg _ (by
          ext p l
          rw [hA, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun q _ => mul_comm _ _)
        _ = X * B * (G' * X).submatrix Subtype.val id := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc G, h.mul_inv, Matrix.one_mul]
    have e : X.col l = ∑ q : {q // q ∉ P}, (G' * X) q l • f q := by
      ext a
      refine (congrFun (congrFun e₁ a) l).trans ?_
      rw [Matrix.mul_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hfQ]
      exact mul_comm _ _
    have e' : (fun a => T.presheaf.germ ⊤ t trivial (X a l)) = ∑ q : {q // q ∉ P},
        T.presheaf.germ ⊤ t trivial ((G' * X) q l) • (T.presheaf.germ ⊤ t trivial ∘ f q) := by
      rw [← comp_sum_smul (T.presheaf.germ ⊤ t trivial).hom, ← e]
      rfl
    change (fun a => T.presheaf.germ ⊤ t trivial (X a l)) ∈ W.step t m
    rw [e', hW]
    exact sum_mem fun q _ => Submodule.smul_mem _ _ (mem_flagStep (fun j => (ρ j).1) _ (by
      rw [hρQ q.2]
      exact Nat.le_add_right _ _))

/-- A matrix of functions that is surjective at a point has a right inverse near it. -/
theorem exists_opens_mul_eq_one {J : Type*} [Fintype J] [Fintype N] [DecidableEq J]
    (A : Matrix J N Γ(T, ⊤)) (t : T)
    (h : Function.Surjective (A.map (T.evaluation ⊤ t trivial)).mulVec) :
    ∃ U : T.Opens, t ∈ U ∧ ∃ B : Matrix N J Γ(U, ⊤), A.map U.ι.appTop * B = 1 := by
  obtain ⟨U, ht, B, hB⟩ := exists_opens_right_inverse A t h
  refine ⟨U, ht, B.map U.topIso.inv, ?_⟩
  have e : A.map U.ι.appTop = (restrictMatrix A U).map U.topIso.inv := by
    ext i j
    exact (congrArg (fun φ => φ.hom (A i j)) (T.presheaf.map_comp (homOfLE le_top).op
      (eqToIso U.ι_image_top.symm).op.inv))
  rw [e]
  refine (Matrix.map_mul (f := U.topIso.inv.hom)).symm.trans ?_
  rw [hB]
  exact Matrix.map_one _ (map_zero _) (map_one _)

end ComparisonTheorems.GeometricCanonicalBasis
