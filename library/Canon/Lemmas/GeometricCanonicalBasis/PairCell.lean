import Canon.Lemmas.GeometricCanonicalBasis.FlagFrameAction
import Canon.Lemmas.GeometricCanonicalBasis.FlagCell

/-!
# Cells of pairs of stable flags

A family of representations with two stable flags has coordinates: those of the second flag in a
chart, and those of the first flag, written in an adapted basis of the second one, in another chart.
The cells are the parts of the charts where both flags have matrices in reduced echelon form. Such a
pair of flags is determined by the free entries of the two matrices and by the entries of the
matrices of the arrows that respect both filtrations, and these are arbitrary.

## Main results

* `exists_isPairPoint`: all coordinates of a cell occur.
* `IsPairPoint.eq_cellCoord`: the coordinates of the cell determine the others.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

section Filtered

variable {R α β γ : Type*} [CommRing R]

/-- The matrix `M` maps the filtration of `R^β` by `ρ'` into that of `R^α` by `ρ`. -/
def IsFiltered (ρ : α → ℕ) (ρ' : β → ℕ) (M : Matrix α β R) : Prop :=
  ∀ a b, ρ a < ρ' b → M a b = 0

/-- Products of matrices that respect the filtrations respect them. -/
theorem IsFiltered.mul [Fintype β] {ρ : α → ℕ} {ρ' : β → ℕ} {ρ'' : γ → ℕ} {M : Matrix α β R}
    {N : Matrix β γ R} (hM : IsFiltered ρ ρ' M) (hN : IsFiltered ρ' ρ'' N) :
    IsFiltered ρ ρ'' (M * N) := by
  intro a c hac
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases lt_or_ge (ρ a) (ρ' b) with h | h
  · rw [hM a b h, zero_mul]
  · rw [hN b c (h.trans_lt hac), mul_zero]

variable {J κ : Type*} [Fintype J] [DecidableEq J] [LinearOrder κ] {ρ : J → ℕ} {σ : J ≃ κ}
  {u : Matrix J J R} {w : κ → ℕ}

omit [Fintype J] in
/-- The chart matrix of a point of a cell respects each filtration of the places by a monotone
function. -/
theorem IsCellMatrix.isFiltered_chartMatrix (hu : IsCellMatrix ρ σ u) (hw : Monotone w) :
    IsFiltered w (w ∘ σ) (chartMatrix σ u) := by
  intro a q haq
  have h : a < σ q := hw.reflect_lt haq
  rw [chartMatrix, Matrix.submatrix_apply, hu _ _ fun h' => ?_, Matrix.one_apply_ne]
  · exact fun h' => h.ne (σ.symm_apply_eq.1 h')
  · rw [σ.apply_symm_apply] at h'
    exact h'.2.not_gt h

/-- The inverse of the chart matrix of a point of a cell respects such a filtration too. -/
theorem IsCellMatrix.isFiltered_chartMatrixInv (hu : IsCellMatrix ρ σ u) (hw : Monotone w) :
    IsFiltered (w ∘ σ) w (chartMatrixInv σ u) := by
  have htri : u.BlockTriangular (OrderDual.toDual ∘ σ) := fun i j hij => by
    rw [hu _ _ fun h => h.2.not_gt hij, Matrix.one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hij
  have := Matrix.invertibleOfIsUnitDet u hu.isBlockUnipotent.isUnit_det
  intro q a hqa
  refine Matrix.blockTriangular_inv_of_blockTriangular htri ?_
  exact OrderDual.toDual_lt_toDual.2 (by simpa using hw.reflect_lt hqa)

end Filtered

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {T T' : Scheme.{u}}

section Frame

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix whose columns are the adapted vectors of the flag with coordinates `c` in the chart
of `σ`, in the order `e`. -/
noncomputable def coordFrame (σ e : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (c : ChartIndex out inn ν → R) (i : I) : GL (Fin (d i)) R where
  val := (chartMatrix (σ i) (flagMatrix c i)).submatrix id (e i).symm
  inv := (chartMatrixInv (σ i) (flagMatrix c i)).submatrix (e i).symm id
  val_inv := by
    rw [Matrix.submatrix_mul_equiv, chartMatrix_mul_inv _ (isBlockUnipotent_flagMatrix c i),
      Matrix.submatrix_id_id]
  inv_val := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      inv_mul_chartMatrix _ (isBlockUnipotent_flagMatrix c i), Matrix.submatrix_one_equiv]

/-- The frame of the images of coordinates under a ring homomorphism is the image of their frame. -/
theorem coordFrame_comp (σ e : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (c : ChartIndex out inn ν → R) (φ : R →+* S) (i : I) :
    coordFrame σ e (φ ∘ c) i = GeneralLinearGroup.map φ (coordFrame σ e c i) := by
  ext a b
  exact congrFun (congrFun (flagMatrix_comp φ c i) _) _

/-- Writing a family of representations in an adapted basis commutes with pull-backs. -/
theorem comp_repAct_coordFrame (σ e : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (c : ChartIndex out inn ν → Γ(T, ⊤)) (f : T' ⟶ T) (x : T ⟶ repSpace out inn k d) :
    f ≫ repAct (coordFrame σ e c)⁻¹ x = repAct (coordFrame σ e (f.appTop ∘ c))⁻¹ (f ≫ x) := by
  rw [comp_repAct]
  congr 1
  ext1 i
  rw [Pi.inv_apply, Pi.inv_apply, map_inv, ← coordFrame_comp]

/-- Writing a flag in an adapted basis of another one commutes with pull-backs. -/
theorem pullback_act_coordFrame {μ : Fin m' → ℕ} (σ e : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (c : ChartIndex out inn ν → Γ(T, ⊤)) (f : T' ⟶ T) (i : I) (V : BundleFlag (d i) μ T) :
    (V.act (coordFrame σ e c i)⁻¹).pullback f =
      (V.pullback f).act (coordFrame σ e (f.appTop ∘ c) i)⁻¹ := by
  rw [BundleFlag.act_pullback, map_inv, ← coordFrame_comp]

end Frame

/-- The family of representations `x` with the stable flags `V'` and `V` has the coordinates `c'`
and `c`: those of `V'` in the chart of `σ'`, and those of `V`, written in an adapted basis of `V'`,
in the chart of `σ`. -/
structure IsPairPoint (e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i))
    (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) (c' : ChartIndex out inn ν' → Γ(T, ⊤))
    (c : ChartIndex out inn ν → Γ(T, ⊤)) (x : T ⟶ repSpace out inn k d)
    (V' : ∀ i, BundleFlag (d i) (fun r => ν' r i) T)
    (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) : Prop where
  snd : IsChartPoint σ' c' x V'
  fst : IsChartPoint σ c (repAct (coordFrame σ' e c')⁻¹ x)
    fun i => (V i).act (coordFrame σ' e c' i)⁻¹

namespace IsPairPoint

variable {e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)} {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)}
  {c' b' : ChartIndex out inn ν' → Γ(T, ⊤)} {c b : ChartIndex out inn ν → Γ(T, ⊤)}
  {x y : T ⟶ repSpace out inn k d} {V' W' : ∀ i, BundleFlag (d i) (fun r => ν' r i) T}
  {V W : ∀ i, BundleFlag (d i) (fun r => ν r i) T}

/-- The coordinates of a family with two stable flags pull back to those of the pulled-back family.
-/
theorem pullback (h : IsPairPoint e σ' σ c' c x V' V) (f : T' ⟶ T) :
    IsPairPoint e σ' σ (f.appTop ∘ c') (f.appTop ∘ c) (f ≫ x) (fun i => (V' i).pullback f)
      (fun i => (V i).pullback f) where
  snd := h.snd.pullback f
  fst := by
    have := h.fst.pullback f
    rw [comp_repAct_coordFrame] at this
    simpa only [pullback_act_coordFrame] using this

/-- The coordinates are determined by the family of representations and the flags. -/
theorem eq (h : IsPairPoint e σ' σ c' c x V' V) (h' : IsPairPoint e σ' σ b' b x V' V) :
    c' = b' ∧ c = b := by
  obtain rfl := h.snd.eq h'.snd
  exact ⟨rfl, h.fst.eq h'.fst⟩

/-- The family of representations and the flags are determined by the coordinates, where for the
first flag the entries of the block unipotent matrices are enough. -/
theorem ext (h : IsPairPoint e σ' σ c' c x V' V) (h' : IsPairPoint e σ' σ b' c y W' W)
    (hc : ∀ i, flagMatrix c' i = flagMatrix b' i)
    (hx : x ≫ (repSpace out inn k d ↘ Spec (.of k)) = y ≫ (repSpace out inn k d ↘ Spec (.of k))) :
    x = y ∧ V' = W' ∧ V = W := by
  have hg : coordFrame σ' e c' = coordFrame σ' e b' := funext fun i => Units.ext
    (congrArg (fun M => (chartMatrix (σ' i) M).submatrix id (e i).symm) (hc i))
  have hfst := h.fst
  rw [hg] at hfst
  obtain ⟨h₁, h₂⟩ := hfst.ext h'.fst (by rw [repAct_over, repAct_over, hx])
  refine ⟨?_, ?_, funext fun i => ?_⟩
  · have := congrArg (repAct (coordFrame σ' e b')) h₁
    rwa [← repAct_mul, ← repAct_mul, mul_inv_cancel, repAct_one, repAct_one] at this
  · ext i t r : 4
    rw [h.snd.sub, h'.snd.sub, hc]
  · have := congrArg (BundleFlag.act (coordFrame σ' e b' i)) (congrFun h₂ i)
    rwa [← BundleFlag.act_mul, ← BundleFlag.act_mul, mul_inv_cancel, BundleFlag.act_one,
      BundleFlag.act_one] at this

end IsPairPoint

section Cells

variable (out inn) in
/-- The index set of the coordinates of a cell: the free entries of the matrices of the two flags,
and the entries of the matrices of the arrows that respect both flags. -/
abbrev CellIndex (e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i))
    (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) : Type u :=
  ((Σ i, {p : (Σ r, Fin (ν' r i)) × (Σ r, Fin (ν' r i)) //
      level p.1 < level p.2 ∧ σ' i p.2 < σ' i p.1}) ⊕
    Σ i, {p : (Σ r, Fin (ν r i)) × (Σ r, Fin (ν r i)) //
      level p.1 < level p.2 ∧ σ i p.2 < σ i p.1}) ⊕
    Σ a : Ω, {p : (Σ r, Fin (ν r (inn a))) × (Σ r, Fin (ν r (out a))) // level p.2 ≤ level p.1 ∧
      level ((e (out a)).symm (σ (out a) p.2)) ≤ level ((e (inn a)).symm (σ (inn a) p.1))}

variable {R S : Type*} [CommRing R] [CommRing S] {e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)}
  {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)}

/-- The coordinates of the second flag and of the arrows at a point of a cell. -/
def cellCoord (z : CellIndex out inn e σ' σ → R) : ChartIndex out inn ν → R :=
  open Classical in
  Sum.elim (fun a => if h : σ a.1 a.2.1.2 < σ a.1 a.2.1.1 then
      z (.inl (.inr ⟨a.1, a.2.1, a.2.2, h⟩)) else 0)
    fun a => if h : level ((e (out a.1)).symm (σ (out a.1) a.2.1.2)) ≤
        level ((e (inn a.1)).symm (σ (inn a.1) a.2.1.1)) then
      z (.inr ⟨a.1, a.2.1, a.2.2, h⟩) else 0

/-- The matrix of the arrow `a` at a point of a cell, in an adapted basis of the first flag. -/
noncomputable def cellArrow (z : CellIndex out inn e σ' σ → R) (a : Ω) :
    Matrix (Fin (d (inn a))) (Fin (d (out a))) R :=
  chartMatrix (σ (inn a)) (flagMatrix (cellCoord z) (inn a)) * arrowMatrix (cellCoord z) a *
    chartMatrixInv (σ (out a)) (flagMatrix (cellCoord z) (out a))

/-- The coordinates of the first flag at a point of a cell. -/
noncomputable def cellCoord' (z : CellIndex out inn e σ' σ → R) : ChartIndex out inn ν' → R :=
  open Classical in
  Sum.elim (fun a => if h : σ' a.1 a.2.1.2 < σ' a.1 a.2.1.1 then
      z (.inl (.inl ⟨a.1, a.2.1, a.2.2, h⟩)) else 0)
    fun a => cellArrow z a.1 (e (inn a.1) a.2.1.1) (e (out a.1) a.2.1.2)

/-- The coordinates of the second flag at a point of a cell form a matrix of the cell of `σ`. -/
theorem isCellMatrix_cellCoord (z : CellIndex out inn e σ' σ → R) (i : I) :
    IsCellMatrix level (σ i) (flagMatrix (cellCoord z) i) := by
  intro p q h
  by_cases hpq : level p < level q
  · have hne : p ≠ q := by
      rintro rfl
      exact lt_irrefl _ hpq
    rw [Matrix.one_apply_ne hne, flagMatrix, Matrix.of_apply, dif_pos hpq]
    exact dif_neg fun h' => h ⟨hpq, h'⟩
  · exact dif_neg hpq

/-- The coordinates of the first flag at a point of a cell form a matrix of the cell of `σ'`. -/
theorem isCellMatrix_cellCoord' (z : CellIndex out inn e σ' σ → R) (i : I) :
    IsCellMatrix level (σ' i) (flagMatrix (cellCoord' z) i) := by
  intro p q h
  by_cases hpq : level p < level q
  · have hne : p ≠ q := by
      rintro rfl
      exact lt_irrefl _ hpq
    rw [Matrix.one_apply_ne hne, flagMatrix, Matrix.of_apply, dif_pos hpq]
    exact dif_neg fun h' => h ⟨hpq, h'⟩
  · exact dif_neg hpq

/-- At a point of a cell the matrix of each arrow respects the first flag. -/
theorem isFiltered_cellArrow (he : ∀ i, Monotone fun a => level ((e i).symm a))
    (z : CellIndex out inn e σ' σ → R) (a : Ω) :
    IsFiltered (fun b => level ((e (inn a)).symm b)) (fun b => level ((e (out a)).symm b))
      (cellArrow z a) := by
  refine (((isCellMatrix_cellCoord z (inn a)).isFiltered_chartMatrix (he _)).mul ?_).mul
    ((isCellMatrix_cellCoord z (out a)).isFiltered_chartMatrixInv (he _))
  intro p q hpq
  rw [arrowMatrix, Matrix.of_apply]
  split_ifs with h
  · exact dif_neg (not_le.2 hpq)
  · rfl

/-- At a point of a cell the block triangular matrix of an arrow in the first chart is the whole
matrix of the arrow. -/
theorem arrowMatrix_cellCoord' (he : ∀ i, Monotone fun a => level ((e i).symm a))
    (z : CellIndex out inn e σ' σ → R) (a : Ω) :
    (arrowMatrix (cellCoord' z) a).submatrix (e (inn a)).symm (e (out a)).symm = cellArrow z a := by
  ext p q
  rw [Matrix.submatrix_apply, arrowMatrix, Matrix.of_apply]
  split_ifs with h
  · simp [cellCoord']
  · exact (isFiltered_cellArrow he z a p q (not_le.1 h)).symm

/-- The coordinates of a pair of flags that belong to a cell. -/
def cellRestrict (c' : ChartIndex out inn ν' → R) (c : ChartIndex out inn ν → R) :
    CellIndex out inn e σ' σ → R :=
  Sum.elim (Sum.elim (fun a => c' (.inl ⟨a.1, a.2.1, a.2.2.1⟩))
    fun a => c (.inl ⟨a.1, a.2.1, a.2.2.1⟩)) fun a => c (.inr ⟨a.1, a.2.1, a.2.2.1⟩)

/-- The coordinates of a point of a cell are found again from those of its two flags. -/
theorem cellRestrict_cellCoord (z : CellIndex out inn e σ' σ → R) :
    cellRestrict (cellCoord' z) (cellCoord z) = z := by
  ext ((⟨i, p, h⟩ | ⟨i, p, h⟩) | ⟨a, p, h⟩)
  · exact dif_pos h.2
  · exact dif_pos h.2
  · exact dif_pos h.2

/-- Taking the coordinates that belong to a cell commutes with ring homomorphisms. -/
theorem cellRestrict_comp (φ : R →+* S) (c' : ChartIndex out inn ν' → R)
    (c : ChartIndex out inn ν → R) :
    (cellRestrict (φ ∘ c') (φ ∘ c) : CellIndex out inn e σ' σ → S) = φ ∘ cellRestrict c' c := by
  ext ((a | a) | a) <;> rfl

/-- The coordinates of the second flag commute with ring homomorphisms. -/
theorem cellCoord_comp (φ : R →+* S) (z : CellIndex out inn e σ' σ → R) :
    cellCoord (φ ∘ z) = φ ∘ cellCoord z := by
  ext (a | a) <;> simp only [cellCoord, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] <;>
    split_ifs <;> simp

/-- The matrices of the first flag commute with ring homomorphisms. -/
theorem flagMatrix_cellCoord'_comp (φ : R →+* S) (z : CellIndex out inn e σ' σ → R) (i : I) :
    flagMatrix (cellCoord' (φ ∘ z)) i = flagMatrix (φ ∘ cellCoord' z) i := by
  ext p q
  simp only [flagMatrix, Matrix.of_apply, cellCoord', Sum.elim_inl, Function.comp_apply]
  split_ifs <;> simp

/-- In an adapted basis of the flag the matrices of the arrows are block triangular. -/
theorem IsChartPoint.pointMatrix_repAct {c' : ChartIndex out inn ν' → Γ(T, ⊤)}
    {x : T ⟶ repSpace out inn k d} {V' : ∀ i, BundleFlag (d i) (fun r => ν' r i) T}
    (h : IsChartPoint σ' c' x V') (a : Ω) : pointMatrix (repAct (coordFrame σ' e c')⁻¹ x) a =
      (arrowMatrix c' a).submatrix (e (inn a)).symm (e (out a)).symm := by
  rw [ComparisonTheorems.GeometricCanonicalBasis.pointMatrix_repAct, Pi.inv_apply, Pi.inv_apply, inv_inv,
    Matrix.mul_assoc]
  have h₁ : pointMatrix x a * (coordFrame σ' e c' (out a)).1 =
      (coordFrame σ' e c' (inn a)).1 *
        (arrowMatrix c' a).submatrix (e (inn a)).symm (e (out a)).symm :=
    (Matrix.submatrix_mul _ _ id id (e (out a)).symm Function.bijective_id).symm.trans
      ((congrArg (fun M => Matrix.submatrix M id (e (out a)).symm) (h.mul a)).trans
        (Matrix.submatrix_mul _ _ id (e (inn a)).symm (e (out a)).symm (e (inn a)).symm.bijective))
  rw [h₁, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- All coordinates of a cell occur. -/
theorem exists_isPairPoint (he : ∀ i, Monotone fun a => level ((e i).symm a))
    (z : CellIndex out inn e σ' σ → Γ(T, ⊤)) (s : T ⟶ Spec (.of k)) :
    ∃ (x : T ⟶ repSpace out inn k d) (V' : ∀ i, BundleFlag (d i) (fun r => ν' r i) T)
      (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T),
      IsPairPoint e σ' σ (cellCoord' z) (cellCoord z) x V' V ∧
        x ≫ (repSpace out inn k d ↘ Spec (.of k)) = s := by
  obtain ⟨y, W, hW, hy⟩ := IsChartPoint.exists_of_coord σ (cellCoord z) s
  obtain ⟨x, V', hV', hx⟩ := IsChartPoint.exists_of_coord σ' (cellCoord' z) s
  have hxy : repAct (coordFrame σ' e (cellCoord' z))⁻¹ x = y := by
    refine AffineSpace.hom_ext (by rw [repAct_over, hx, hy]) fun ⟨a, p, q⟩ => ?_
    refine congrFun (congrFun (?_ : pointMatrix _ a = pointMatrix y a) p) q
    rw [hV'.pointMatrix_repAct, arrowMatrix_cellCoord' he, cellArrow, ← hW.mul, Matrix.mul_assoc,
      chartMatrix_mul_inv _ (isBlockUnipotent_flagMatrix _ _), Matrix.mul_one]
  refine ⟨x, V', fun i => (W i).act (coordFrame σ' e (cellCoord' z) i), ⟨hV', ?_⟩, hx⟩
  simp only [hxy, ← BundleFlag.act_mul, inv_mul_cancel, BundleFlag.act_one]
  exact hW

omit [Field k] in
/-- The coordinates of a flag in a cell vanish outside of the cell. -/
theorem IsCellMatrix.coord_eq_zero {n : ℕ} {i : I} {σ : (Σ r, Fin (ν r i)) ≃ Fin n}
    {c : ChartIndex out inn ν → R} (h : IsCellMatrix level σ (flagMatrix c i))
    {p q : Σ r, Fin (ν r i)} (hpq : level p < level q) (hσ : ¬ σ q < σ p) :
    c (.inl ⟨i, (p, q), hpq⟩) = 0 := by
  have hne : p ≠ q := by
    rintro rfl
    exact lt_irrefl _ hpq
  have := h p q fun h => hσ h.2
  rwa [flagMatrix, Matrix.of_apply, dif_pos hpq, Matrix.one_apply_ne hne] at this

/-- A pair of flags in the cell is determined by the coordinates that belong to the cell. -/
theorem IsPairPoint.eq_cellCoord {c' : ChartIndex out inn ν' → Γ(T, ⊤)}
    {c : ChartIndex out inn ν → Γ(T, ⊤)} {x : T ⟶ repSpace out inn k d}
    {V' : ∀ i, BundleFlag (d i) (fun r => ν' r i) T}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T}
    (he : ∀ i, Monotone fun a => level ((e i).symm a)) (h : IsPairPoint e σ' σ c' c x V' V)
    (h' : ∀ i, IsCellMatrix level (σ' i) (flagMatrix c' i))
    (h'' : ∀ i, IsCellMatrix level (σ i) (flagMatrix c i)) :
    (∀ i, flagMatrix (cellCoord' (cellRestrict c' c : CellIndex out inn e σ' σ → _)) i =
      flagMatrix c' i) ∧ cellCoord (cellRestrict c' c : CellIndex out inn e σ' σ → _) = c := by
  refine ⟨fun i => ?_, ?_⟩
  · ext p q
    simp only [flagMatrix, Matrix.of_apply]
    split_ifs with hpq
    · by_cases hσ : σ' i q < σ' i p
      · exact dif_pos hσ
      · exact (dif_neg hσ).trans ((h' i).coord_eq_zero hpq hσ).symm
    · rfl
  · ext (⟨i, ⟨p, q⟩, hpq⟩ | ⟨a, ⟨p, q⟩, hpq⟩)
    · by_cases hσ : σ i q < σ i p
      · exact dif_pos hσ
      · exact (dif_neg hσ).trans ((h'' i).coord_eq_zero hpq hσ).symm
    · by_cases hσ : level ((e (out a)).symm (σ (out a) q)) ≤ level ((e (inn a)).symm (σ (inn a) p))
      · exact dif_pos hσ
      · refine (dif_neg hσ).trans ?_
        have hY : IsFiltered (fun b => level ((e (inn a)).symm b))
            (fun b => level ((e (out a)).symm b))
            (pointMatrix (repAct (coordFrame σ' e c')⁻¹ x) a) := by
          rw [h.snd.pointMatrix_repAct]
          exact fun p q hpq => dif_neg (not_le.2 hpq)
        have hZ := (((h'' (inn a)).isFiltered_chartMatrixInv (he _)).mul hY).mul
          ((h'' (out a)).isFiltered_chartMatrix (he _))
        rw [Matrix.mul_assoc, h.fst.mul, ← Matrix.mul_assoc,
          inv_mul_chartMatrix _ (isBlockUnipotent_flagMatrix _ _), Matrix.one_mul] at hZ
        exact (hZ p q (not_le.1 hσ)).symm.trans (dif_pos hpq)

end Cells

end ComparisonTheorems.GeometricCanonicalBasis
