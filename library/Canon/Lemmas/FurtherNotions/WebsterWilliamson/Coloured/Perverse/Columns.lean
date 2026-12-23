import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Ranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup

/-!
# The dimension of the substacks where some columns are zero

Let the square blocks of a web have the ranks `a t` on a closed substack. On the substack where the
first `J t` columns are zero as well, the dimension is smaller by the sum of the products
`a t * J t`: these are the numbers of the conditions that the group has to satisfy.

## Main results

* `WebsterWilliamson.Web.trdeg_range_add_le`: the transcendence degree of a point.
-/

open Cardinal IntermediateField Matrix FurtherNotions.WebsterWilliamson

/-- The columns of an invertible block are different. -/
theorem Matrix.injective_of_isUnit_submatrix {L m n o : Type*} [Field L] [Fintype o] [DecidableEq o]
    {M : Matrix m n L} {r : o → m} {s : o → n} (h : IsUnit (M.submatrix r s)) :
    Function.Injective s := fun _ _ hij ↦
  (linearIndependent_cols_iff_isUnit.2 h).injective (funext fun l ↦ congrArg (M (r l)) hij)

/-- The rank of a square matrix whose first `J` columns are zero. -/
theorem Matrix.rank_le_sub_of_forall_eq_zero {L : Type*} [Field L] {m J : ℕ}
    {M : Matrix (Fin m) (Fin m) L} (h : ∀ i (j : Fin m), (j : ℕ) < J → M i j = 0) :
    M.rank ≤ m - J := by
  obtain ⟨r, s, hrs⟩ := exists_isUnit_submatrix (rfl : M.rank = _)
  have hs (l) : J ≤ s l := not_lt.1 fun hl ↦ ((isUnit_iff_isUnit_det _).1 hrs).ne_zero
    (det_eq_zero_of_column_eq_zero l fun _ ↦ h _ _ hl)
  have h₁ : Function.Injective fun l ↦ (⟨s l - J, Nat.sub_lt_sub_right (hs l) (s l).2⟩ :
      Fin (m - J)) := fun l l' hl ↦ injective_of_isUnit_submatrix hrs (Fin.ext
    ((tsub_left_inj (hs l) (hs l')).1 (congrArg Fin.val hl)))
  simpa using Fintype.card_le_of_injective _ h₁

/-- Take linear equations with coefficients in a subfield, and an invertible block of the
coefficients. The subfield contains a solution, if it contains the unknowns outside the block. -/
theorem Matrix.apply_mem_of_mulVec_eq_zero {L m n : Type*} [Field L] [Fintype n] {M : Matrix m n L}
    {a : ℕ} {r : Fin a → m} {s : Fin a → n} (h : IsUnit (M.submatrix r s)) {K : Subfield L}
    (hM : ∀ i j, M i j ∈ K) {v : n → L} (hv : M *ᵥ v = 0) (hs : ∀ j ∉ Set.range s, v j ∈ K)
    (j : n) : v j ∈ K := by
  classical
  by_cases hj : j ∈ Set.range s
  · obtain ⟨l, rfl⟩ := hj
    let w (l : Fin a) : L := -∑ j ∈ (Finset.univ.image s)ᶜ, M (r l) j * v j
    have h₁ : M.submatrix r s *ᵥ (v ∘ s) = w := by
      ext l
      have h₂ := congrFun hv (r l)
      rw [mulVec, dotProduct, ← Finset.sum_add_sum_compl (Finset.univ.image s),
        Finset.sum_image (injective_of_isUnit_submatrix h).injOn] at h₂
      exact eq_neg_of_add_eq_zero_left h₂
    have h₂ : v ∘ s = (M.submatrix r s)⁻¹ *ᵥ w := by
      rw [← h₁, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h), one_mulVec]
    rw [← Function.comp_apply (f := v), h₂]
    refine mulVec_mem K (inv_apply_mem K (M := M.submatrix r s) fun _ _ ↦ hM _ _) (fun l ↦ neg_mem
      (sum_mem fun j hj ↦ mul_mem (hM _ _) (hs j ?_))) l
    simpa using hj
  · exact hs j hj

namespace WebsterWilliamson.Web

open QuotientStack blockSubgroup

variable {N : ℕ} {W : Web N} [Fintype W.Edge] {k : Type} [Field k] {ι : Type} [Fintype ι]
  {m a J : ι → ℕ} {κ : ∀ t, W.Corner (m t)}

/-- The entries of the matrices of the edges. -/
abbrev groupEntries {L : Type} [CommRing L] [Algebra k L] (g : (W.stack k).Group L)
    (p : Place W.edge) : L :=
  (W.group L g p.1.1).1.1 p.1.2.1 p.1.2.2

variable (W k) in
/-- The group of a web has a point with independent entries over a larger field. -/
theorem exists_algebraicIndependent (L : Type) [Field L] [Algebra k L] :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L')
      (g : (W.stack k).Group L'), AlgebraicIndependent L (groupEntries g) := by
  have := isDomain_coordinateRing L W.edge
  let R := CoordinateRing W.edge L
  have h : determinant W.edge L ≠ 0 := fun h ↦
    (IsLocalization.Away.algebraMap_isUnit (S := R) (determinant W.edge L)).ne_zero
      ((congrArg _ h).trans (map_zero _))
  have h' : Function.Injective (algebraMap (MvPolynomial (Place W.edge) L) R) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  let ψ := (IsScalarTower.toAlgHom L R (FractionRing R)).comp
    (IsScalarTower.toAlgHom L (MvPolynomial (Place W.edge) L) R)
  let g : (W.stack k).Group (FractionRing R) := (W.group _).symm fun e ↦
    blockSubgroup.map (W.edge e) (algebraMap R _) (universal W.edge L e)
  have hg : ψ ∘ MvPolynomial.X = groupEntries g :=
    funext ((map_universal_eq_iff _ (IsScalarTower.toAlgHom L R (FractionRing R)) _).1 rfl)
  exact ⟨FractionRing R, inferInstance, inferInstance, inferInstance, inferInstance, g,
    hg ▸ (MvPolynomial.algebraicIndependent_X (Place W.edge) L).map'
      ((IsFractionRing.injective R (FractionRing R)).comp h')⟩

/-- **The dimension of the substack where some columns are zero.** If the square blocks have the
ranks `a t` on a closed substack of dimension `d` and their first `J t` columns are zero at a point,
then the transcendence degree of the point is at most `d` minus the sum of the numbers
`a t * J t`. -/
theorem trdeg_range_add_le [Fintype W.Vertex]
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (hcol : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) (hJ : ∀ t, J t ≤ m t)
    {U V : OpenPart (W.stack k)} {d : ℕ} (hd : Adic.IsComplementDim U d)
    (ha : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = a t)
    {L : Type} [Field L] [Algebra k L] (f : CoordinateRing W.vertex k →ₐ[k] L)
    (hV : mapPoint f (W.universalPoint k) ∈ V.1 L) (hU : mapPoint f (W.universalPoint k) ∉ U.1 L)
    (hf : ∀ t i (j : Fin (m t)), (j : ℕ) < J t → matrixStack.points L
      (((κ t).map k).onPoints (mapPoint f (W.universalPoint k))) i j = 0) :
    Algebra.trdeg k f.range + (∑ t, a t * J t : ℕ) ≤ d := by
  classical
  obtain ⟨L', _, _, _, _, g, hv⟩ := W.exists_algebraicIndependent k L
  let i : L →ₐ[k] L' := IsScalarTower.toAlgHom k L L'
  let x := mapPoint (i.comp f) (W.universalPoint k)
  have hx : x = mapPoint i (mapPoint f (W.universalPoint k)) := mapPoint_comp _ _ _
  have hyU : g • x ∉ U.1 L' := fun h ↦ hU (mem_of_mapPoint_mem i
    (hx ▸ by simpa using (U.1 L').smul_mem g⁻¹ h))
  have hyV : g • x ∈ V.1 L' := (V.1 L').smul_mem g (hx ▸ OpenPart.map i hV)
  obtain ⟨f', hf', -⟩ := W.existsUnique_mapPoint (g • x)
  have h₁ := trdeg_range_le (fun _ _ _ ↦ W.existsUnique_mapPoint) hd (f := f') (hf'.symm ▸ hyU)
  let C t := matrixStack.points L' (((κ t).map k).onPoints (g • x))
  let G t := matrixStack.group L' (((κ t).map k).onGroup L' g)
  have hC t : C t * (G t).2.1 =
      (G t).1.1 * matrixStack.points L' (((κ t).map k).onPoints x) := by
    refine (congrArg (fun z ↦ matrixStack.points L' z * (G t).2.1)
      (((κ t).map k).onPoints_smul g x)).trans ?_
    rw [matrixStack.points_smul, mul_assoc]
    exact (congrArg _ (Units.inv_mul (G t).2)).trans (mul_one _)
  choose r s hrs using fun t ↦ exists_isUnit_submatrix (ha L' (g • x) hyV hyU t)
  let b (z : Σ t, Fin (a t) × Fin (J t)) : Place W.edge :=
    ⟨(W.right (κ z.1).vertex, (κ z.1).col (s z.1 z.2.1),
      (κ z.1).col (Fin.castLE (hJ z.1) z.2.2)), hcol _ _ _⟩
  have hb : Function.Injective b := by
    rintro ⟨t, l, j⟩ ⟨t', l', j'⟩ h
    obtain rfl : t = t' := hκ congr($(h).1.1)
    obtain rfl := injective_of_isUnit_submatrix (hrs t) ((κ t).col.injective congr($(h).1.2.1))
    obtain rfl := Fin.castLE_injective (hJ t) ((κ t).col.injective congr($(h).1.2.2))
    rfl
  let P : Set (Place W.edge) := (Set.range b)ᶜ
  let K₀ := adjoin k (f'.range : Set L')
  let K := (adjoin K₀ (Set.range fun p : P ↦ groupEntries g p)).restrictScalars k
  have hK₀ (c) : f' c ∈ K := (adjoin K₀ (Set.range fun p : P ↦ groupEntries g p)).algebraMap_mem
    ⟨f' c, subset_adjoin k _ ⟨c, rfl⟩⟩
  have hP (p) (hp : p ∈ P) : groupEntries g p ∈ K := subset_adjoin K₀ _ ⟨⟨p, hp⟩, rfl⟩
  have hg (e p q) (h : ∀ h, groupEntries g ⟨(e, p, q), h⟩ ∈ K) : (W.group L' g e).1.1 p q ∈ K := by
    by_cases h' : W.edge e p = W.edge e q
    · exact h h'
    · exact (W.group L' g e).2 p q h' ▸ zero_mem K
  have hpt (h : CoordinateRing W.vertex k →ₐ[k] L') (p : Place W.vertex) : h (coordinate k p) =
      (W.points L' (mapPoint h (W.universalPoint k)) p.1.1).1.1 p.1.2.1 p.1.2.2 :=
    (map_universal_eq_iff _ h _).1 rfl p
  have hy (c p q) : (W.points L' (g • x) c).1.1 p q ∈ K := by
    by_cases h : W.vertex c p = W.vertex c q
    · exact hf' ▸ hpt f' ⟨(c, p, q), h⟩ ▸ hK₀ _
    · exact (W.points L' (g • x) c).2 p q h ▸ zero_mem K
  have hK (p : Place W.edge) : groupEntries g p ∈ K := by
    by_cases hp : p ∈ P
    · exact hP p hp
    obtain ⟨⟨t, l, j⟩, rfl⟩ := not_not.1 hp
    refine apply_mem_of_mulVec_eq_zero (hrs t) (K := K.toSubfield) (fun _ _ ↦ hy _ _ _)
      (v := fun q ↦ (G t).2.1 q (Fin.castLE (hJ t) j)) (funext fun p ↦ ?_)
        (fun q hq ↦ hg _ _ _ fun h ↦ hP _ ?_) (s t l)
    · have h := congr($(hC t) p (Fin.castLE (hJ t) j))
      rw [mul_apply, mul_apply] at h
      rw [mulVec, dotProduct]
      refine h.trans (Finset.sum_eq_zero fun q _ ↦ ?_)
      exact (congrArg _ ((congrArg i (hf t q (Fin.castLE (hJ t) j) j.2)).trans (map_zero i))).trans
        (mul_zero _)
    · rintro ⟨⟨t', l', j'⟩, h'⟩
      obtain rfl : t' = t := hκ congr($(h').1.1)
      exact hq ⟨l', (κ t').col.injective congr($(h').1.2.1)⟩
  have hgK (e p q) : (W.group L' g e).1.1 p q ∈ K := hg e p q fun h ↦ hK _
  have hx' (c) : i (f c) ∈ K := by
    refine apply_mem (f := i.comp f) (fun p ↦ ?_) c
    let A := W.leftMatrix L' p.1.1 (W.group L' g)
    let B := W.rightMatrix L' p.1.1 (W.group L' g)
    have h : W.points L' x p.1.1 = A⁻¹ * W.points L' (g • x) p.1.1 * B := by
      change _ = A⁻¹ * (A * W.points L' x p.1.1 * B⁻¹) * B
      group
    have h' : (W.points L' x p.1.1).1.1 = A.1.1⁻¹ * (W.points L' (g • x) p.1.1).1.1 * B.1.1 :=
      congr($(h).1.1).trans congr($(coe_units_inv A.1) * _ * B.1.1)
    rw [hpt]
    exact h' ▸ mul_apply_mem K.toSubfield (mul_apply_mem _ (inv_apply_mem _ (hgK _)) (hy _)) (hgK _)
      _ _
  have h₂ : Algebra.trdeg k f.range + Nat.card (Place W.edge) ≤ Algebra.trdeg k K :=
    trdeg_add_natCard_le (A := f.range) (fun _ ⟨c, hc⟩ ↦ hc ▸ hx' c) hv hK
  have h₃ : Algebra.trdeg k K₀ ≤ d := by
    rwa [trdeg_adjoin, Algebra.adjoin_eq]
  have h₄ := trdeg_restrictScalars_le K₀ fun p : P ↦ groupEntries g p
  have h₅ : Nat.card (Place W.edge) = ∑ t, a t * J t + Nat.card P := by
    rw [← Nat.card_congr (Equiv.Set.sumCompl (Set.range b)), Nat.card_sum,
      ← Nat.card_congr (Equiv.ofInjective b hb), Nat.card_sigma]
    simp [P]
  have : Algebra.FiniteType k f.range := .of_surjective _ f.rangeRestrict_surjective
  obtain ⟨n, h₆, -⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := f.range)
  have h₇ := h₂.trans (h₄.trans (add_le_add_left h₃ _))
  rw [h₆, h₅] at h₇
  rw [h₆]
  norm_cast at h₇ ⊢
  omega

end WebsterWilliamson.Web
