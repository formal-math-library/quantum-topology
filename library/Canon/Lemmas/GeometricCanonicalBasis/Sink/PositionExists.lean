import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionLocal

/-!
# The flag of sums and intersections exists

On a reduced scheme the sums of the steps of a flag with the image of a matrix, and the
intersections, form a flag as soon as the dimensions of the sums are constant.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {m n : ℕ} {μ : Fin m → ℕ} {μ' : Fin (m + m) → ℕ} {N : Type*} {T T' : Scheme.{u}}

/-- The sum of the first `r + 1` numbers is the sum of the first `r` and the next number. -/
theorem sum_ite_lt_succ (a : Fin m → ℕ) (r : Fin m) :
    ∑ s : Fin m, (if s.1 < r + 1 then a s else 0) =
      ∑ s : Fin m, (if s.1 < r then a s else 0) + a r := by
  rw [← Fintype.sum_ite_eq r a, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases eq_or_ne r s with rfl | hs
  · simp
  · have : s.1 ≠ r.1 := fun e => hs (Fin.ext e.symm)
    rw [if_neg hs, add_zero]
    exact if_congr (by omega) rfl rfl

/-- The members of a set `P` in the single blocks are counted by those in the first `r` blocks. -/
theorem card_filter_eq {P : Finset (Σ r, Fin (μ r))} {a : Fin m → ℕ}
    (h : ∀ r, (P.filter (level · < r)).card = ∑ s : Fin m, if s.1 < r then a s else 0) (r : Fin m) :
    (P.filter (·.1 = r)).card = a r := by
  have h₁ : P.filter (level · < r + 1) = P.filter (level · < r) ∪ P.filter (·.1 = r) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun j _ => ?_
    rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    rfl
  have h₂ : Disjoint (P.filter (level · < r)) (P.filter (·.1 = r)) :=
    Finset.disjoint_filter.2 fun j _ hj e => absurd (congrArg Fin.val e) hj.ne
  have h₃ := h (r + 1)
  rw [h₁, Finset.card_union_of_disjoint h₂, sum_ite_lt_succ, h r] at h₃
  exact Nat.add_left_cancel h₃

/-- Near every point the sums and intersections form a flag. -/
theorem exists_local_inPosition [IsReduced T] [Fintype N]
    (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r) (V : BundleFlag n μ T)
    (X : Matrix (Fin n) N Γ(T, ⊤)) (hX : ∀ t (r : ℕ), V.joinRank X r t +
      ∑ s : Fin m, (if s.1 < r then μ' (Fin.castAdd m s) else 0) = n) (t : T) :
    ∃ (T' : Scheme.{u}) (j : T' ⟶ T), IsOpenImmersion j ∧ t ∈ Set.range j ∧
      ∃ W : BundleFlag n μ' T', (V.pullback j).InPosition W ∧
        ∀ s, W.step s m = columnSpan (X.map j.appTop) s := by
  obtain ⟨U, ht, G, G', hG⟩ := V.exists_isAdapted t
  let s : U.toScheme := ⟨t, ht⟩
  let X₁ := X.map U.ι.appTop
  let φ := (U.toScheme.evaluation ⊤ s trivial).hom
  obtain ⟨b, hb, hb'⟩ := hG.exists_basis_residueField X₁ s
  replace hb : ∀ v j, b.repr v j = (G'.map φ).mulVec v j := hb
  obtain ⟨P, hP, hP'⟩ := exists_finset_finrank_sup b
    (Submodule.span _ (Set.range (X₁.map φ).col)) level
  have hP'' (r : ℕ) : (P.filter (level · < r)).card =
      ∑ s : Fin m, if s.1 < r then μ' (Fin.castAdd m s) else 0 := by
    have h₁ := hP' r
    have h₂ := hX t r
    rw [← finrank_eq_card_basis b, finrank_fin_fun] at h₁
    exact Nat.add_left_cancel ((congrArg (· + _)
      ((V.joinRank_pullback X U.ι r s).symm.trans (hb' r))).trans (h₁.trans h₂.symm))
  have hsurj : Function.Surjective (((G' * X₁).submatrix (Subtype.val : {q // q ∉ P} → _) id).map
      φ).mulVec := by
    intro y
    obtain ⟨x, hx, w, hw, e⟩ := Submodule.mem_sup.1
      (hP ▸ Submodule.mem_top : ∑ q : {q // q ∉ P}, y q • b q ∈ _)
    rw [← Matrix.range_mulVecLin] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z, funext fun q => ?_⟩
    have h₁ : b.repr w q = 0 := by
      by_contra hne
      exact q.2 (b.mem_span_image.1 hw (Finsupp.mem_support_iff.2 hne))
    have h₂ : b.repr ((X₁.map φ).mulVec z) q + b.repr w q = y q := by
      rw [← Finsupp.add_apply, ← map_add]
      refine (congrArg (fun v => b.repr v q) e).trans ?_
      simp [Finsupp.single_apply, Subtype.coe_inj]
    have h₃ : (G' * X₁).map φ = G'.map φ * X₁.map φ := Matrix.map_mul
    rw [h₁, add_zero, hb, Matrix.mulVec_mulVec, ← h₃] at h₂
    exact h₂
  obtain ⟨U', hs, B, hB⟩ := exists_opens_mul_eq_one _ s hsurj
  obtain ⟨W, hW, hW'⟩ := exists_inPosition_of_mul_eq_one hμ (hG.pullback U'.ι)
    (X₁.map U'.ι.appTop) (card_filter_eq hP'') (fun t' r => by
      rw [hP'', BundleFlag.joinRank_pullback, BundleFlag.joinRank_pullback]
      exact hX _ r) (B := B) (by
        have h₄ : (G' * X₁).map U'.ι.appTop = G'.map U'.ι.appTop * X₁.map U'.ι.appTop :=
          Matrix.map_mul (f := U'.ι.appTop.hom)
        rw [← hB, ← Matrix.mul_assoc, ← h₄]
        rfl)
  refine ⟨U', U'.ι ≫ U.ι, inferInstance, ⟨⟨s, hs⟩, rfl⟩, W, ?_, fun s' => ?_⟩
  · rw [BundleFlag.pullback_comp]
    exact hW
  · rw [hW', Scheme.Hom.comp_appTop]
    rfl

/-- An inclusion of submodules at a point can be tested on an open subscheme. -/
theorem le_of_span_stalkMap_le (f : T' ⟶ T) [IsOpenImmersion f] {s : T'}
    {M M' : Submodule (T.presheaf.stalk (f s)) (Fin n → T.presheaf.stalk (f s))}
    (h : Submodule.span (T'.presheaf.stalk s)
      ((f.stalkMap s ∘ ·) '' (M : Set (Fin n → T.presheaf.stalk (f s)))) ≤
        Submodule.span (T'.presheaf.stalk s)
          ((f.stalkMap s ∘ ·) '' (M' : Set (Fin n → T.presheaf.stalk (f s))))) : M ≤ M' := by
  intro v hv
  have := (comp_mem_span_image_iff (ConcreteCategory.bijective_of_isIso (f.stalkMap s))
    (M' : Set (Fin n → T.presheaf.stalk (f s))) v).1 (h (Submodule.subset_span ⟨v, hv, rfl⟩))
  rwa [Submodule.span_eq] at this

open Limits in
/-- On a reduced scheme the sums and intersections of the steps of a flag with the image of a matrix
form a flag if the dimensions of the sums are constant. -/
theorem exists_inPosition_of_joinRank [IsReduced T] [Finite N]
    (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r) (V : BundleFlag n μ T)
    (X : Matrix (Fin n) N Γ(T, ⊤)) (hX : ∀ t (r : ℕ), V.joinRank X r t +
      ∑ s : Fin m, (if s.1 < r then μ' (Fin.castAdd m s) else 0) = n) :
    ∃ W : BundleFlag n μ' T, V.InPosition W ∧ ∀ t, W.step t m = columnSpan X t := by
  have := Fintype.ofFinite N
  choose T' j hj ht W hW hW' using exists_local_inPosition hμ V X hX
  let 𝒰 : T.OpenCover := .mkOfCovers T T' j (fun t => ⟨t, ht t⟩) hj
  have hm {T'' : Scheme.{u}} {i : T} (f : T'' ⟶ T' i) (s : T'') :
      ((W i).pullback f).step s m = columnSpan (X.map (f ≫ j i).appTop) s := by
    rw [BundleFlag.step_pullback, hW', ← columnSpan_map, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨W₀, hW₀⟩ := BundleFlag.exists_pullback_eq 𝒰 W fun i i' => by
    refine BundleFlag.InPosition.eq hμ (V := V.pullback (pullback.fst (j i) (j i') ≫ j i)) ?_ ?_
      fun s => ?_
    · rw [BundleFlag.pullback_comp]
      exact (hW i).pullback _
    · rw [pullback.condition, BundleFlag.pullback_comp]
      exact (hW i').pullback _
    · refine (hm _ s).trans (Eq.trans ?_ (hm _ s).symm)
      exact congrArg (fun f => columnSpan (X.map (Scheme.Hom.appTop f)) s) pullback.condition
  have cover (t : T) : ∃ i, t ∈ Set.range (j i) := ⟨t, ht t⟩
  refine ⟨W₀, ⟨fun t r => ?_, fun t r => ?_⟩, fun t => ?_⟩
  all_goals obtain ⟨i, s, rfl⟩ := cover t
  · have := (hW i).step_add_le s r
    rw [← hW₀ i] at this
    exact le_of_span_stalkMap_le (j i) this
  · have := (hW i).step_le s r
    rw [← hW₀ i] at this
    exact le_of_span_stalkMap_le (j i)
      (this.trans_eq (span_comp_image_sup ((j i).stalkMap s).hom _ _).symm)
  · have := (hW' i s).trans (columnSpan_map (j i) X s)
    rw [← hW₀ i] at this
    exact le_antisymm (le_of_span_stalkMap_le (j i) this.le) (le_of_span_stalkMap_le (j i) this.ge)

end ComparisonTheorems.GeometricCanonicalBasis
