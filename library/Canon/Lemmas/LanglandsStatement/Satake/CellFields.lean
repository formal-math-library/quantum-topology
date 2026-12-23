/-
The vector fields of the cell group on the big-cell chart of a lattice ambient variety.
-/
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SpanPoint
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Torus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.LanglandsStatement.Satake.AffineFields
import Canon.Lemmas.LanglandsStatement.Satake.BlockFields
import Canon.Lemmas.LanglandsStatement.Satake.CellRoots
import Canon.Lemmas.LanglandsStatement.Satake.WeightSlots

/-!
# The fields of the cell group on the big-cell chart

In weight bases the big-cell chart at `t^ν` has the matrices from the slots of the lattice to the
other slots as coordinates. A root vector `e_α` times `t^s`, `0 ≤ s < ν α`, keeps the span of the
other slots, so gives a linear vector field on the chart. These fields are triangular for
brackets and independent at `t^ν`.

## Main definitions

* `LanglandsStatement.MatrixRealisation.LatticeSlot`, `OtherSlot`: the two kinds of slots.
* `LanglandsStatement.MatrixRealisation.cellBlock`: the block matrices of `t^s ξ`.

## Main results

* `LanglandsStatement.MatrixRealisation.weight_bounds`: bounded translations have bounded weights.
* `LanglandsStatement.MatrixRealisation.exists_cellFields`: the fields.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory HopfAlgebra DerivedGeometry ClassicalLanglands WithConv

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (ν : X →+ ℤ) (N : ℕ)

/-- The slots of the lattice of `t^ν`. -/
abbrev LatticeSlot (j : Fin ρ.count) : Type u :=
  {p : ρ.Slots j N // InLatticeSlot ν (F j).weight N p}

/-- The slots outside the lattice of `t^ν`. -/
abbrev OtherSlot (j : Fin ρ.count) : Type u :=
  {p : ρ.Slots j N // ¬InLatticeSlot ν (F j).weight N p}

/-- The matrices of `t^s ξ` on the slots of the weight bases, in blocks. -/
def cellBlock (ξ : PointDerivation k H) (s : ℕ) (j : Fin ρ.count) :
    Matrix (LatticeSlot F ν N j ⊕ OtherSlot F ν N j) (LatticeSlot F ν N j ⊕ OtherSlot F ν N j) k :=
  (slotShift N ((F j).lieMatrix ξ) s).submatrix (Equiv.sumCompl _) (Equiv.sumCompl _)

/-- In the original bases it is the matrix of `t^s ξ`. -/
theorem slotShift_lieMatrix (ξ : PointDerivation k H) (s : ℕ) (j : Fin ρ.count) :
    slotShift N ((F j).lieMatrix ξ) s = slotShift N (F j).basis 0 *
      slotShift N (FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H ξ))) s *
        slotShift N (F j).inv 0 := by
  rw [slotShift_mul_slotShift, slotShift_mul_slotShift, zero_add, add_zero, ← mul_assoc]
  rfl

theorem cellBlock_zero (s : ℕ) : cellBlock F ν N 0 s = 0 := by
  funext j
  ext p q
  simp [cellBlock, slotShift]

theorem cellBlock_smul (c : k) (ξ : PointDerivation k H) (s : ℕ) :
    cellBlock F ν N (c • ξ) s = c • cellBlock F ν N ξ s := by
  funext j
  simp only [Pi.smul_apply, cellBlock, map_smul, slotShift_smul]
  rfl

/-- The commutator of two blocks is that of the opposite bracket. -/
theorem cellBlock_commutator (ξ η : PointDerivation k H) (s r : ℕ) :
    (fun j => cellBlock F ν N ξ s j * cellBlock F ν N η r j -
      cellBlock F ν N η r j * cellBlock F ν N ξ s j) = cellBlock F ν N ⁅η, ξ⁆ (s + r) := by
  funext j
  simp only [cellBlock, Matrix.submatrix_mul_equiv]
  rw [slotShift_mul_slotShift, slotShift_mul_slotShift, add_comm r s,
    (F j).lieMatrix_lie (ρ.isComatrix j), slotShift_sub]
  rfl

omit [IsAlgClosed k] in
/-- A point derivation is known by its values on the coefficients. -/
theorem eq_zero_of_toForm_coeff_eq_zero (ρ : MatrixRealisation k H) {ξ : PointDerivation k H}
    (h : ∀ j a b, PointDerivation.toForm k H ξ (ρ.coeff j a b) = 0) : ξ = 0 := by
  refine PointDerivation.ext fun f => ?_
  rw [map_zero, LinearMap.zero_apply]
  have hf : f ∈ Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
      ({ρ.coeff j a b, antipode k (ρ.coeff j a b)} : Set H)) := ρ.generates ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain ⟨j, a, b, rfl | rfl⟩ := hx
    · exact h j a b
    · have e := congrArg (PointDerivation.toForm k H ξ) ((ρ.isComatrix j).sum_mul_antipode a b)
      rw [map_sum] at e
      simp only [PointDerivation.toForm_mul, (ρ.isComatrix j).2, h, HopfAlgebra.counit_antipode,
        ite_mul, one_mul, zero_mul, add_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
      rw [e]
      split_ifs
      · exact PointDerivation.toForm_one ξ
      · exact map_zero _
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one,
      smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, hx, hy, mul_zero, zero_mul, add_zero]

variable {N}

/-- In a weight basis the matrix of a translation is the diagonal of the powers of `t`. -/
theorem conj_loopPoint_eq_diagonal (j : Fin ρ.count) :
    (F j).inv.map (algebraMap k (LaurentSeries k)) *
        (Matrix.of fun p q => (P.loopPoint ν).val.ofConv (ρ.coeff j p q) :
          Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) *
        (F j).basis.map (algebraMap k (LaurentSeries k)) =
      Matrix.diagonal fun i => HahnSeries.single (ν ((F j).weight i)) 1 := by
  classical
  set g := (P.loopPoint ν).val.ofConv
  refine Matrix.ext fun x y => ?_
  have h := congrArg (fun f => LaurentPolynomial.toLaurentSeriesAlgHom k
    (AddMonoidAlgebra.mapDomainBialgHom k ν f)) ((F j).torus_apply x y)
  have hg : g (∑ p, ∑ q, ((F j).inv x p * (F j).basis q y) • ρ.coeff j p q) = _ :=
    (P.loopPoint_apply ν _).trans h
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes] at hg
  refine Eq.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring)
    (hg.trans ?_)
  split_ifs with hxy
  · subst hxy
    rw [BorelTorus.toLaurentSeries_mapDomain_single, map_one, one_mul, Matrix.diagonal_apply_eq]
  · rw [map_zero, map_zero, Matrix.diagonal_apply_ne _ hxy]

/-- **A translation of level `N` has weights in `[-N, N]`.** -/
theorem weight_bounds (hb : ρ.IsBounded N (P.loopPoint ν)) (j : Fin ρ.count)
    (a : Fin (ρ.size j)) : -(N : ℤ) ≤ ν ((F j).weight a) ∧ ν ((F j).weight a) ≤ N := by
  classical
  set g := (P.loopPoint ν).val.ofConv
  let M : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k) :=
    Matrix.of fun p q => g (ρ.coeff j p q)
  let M' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k) :=
    Matrix.of fun p q => g (antipode k (ρ.coeff j p q))
  let S := (F j).basis.map (algebraMap k (LaurentSeries k))
  let S' := (F j).inv.map (algebraMap k (LaurentSeries k))
  have hMM : M * M' = 1 := by
    ext p q
    have h := congrArg g ((ρ.isComatrix j).sum_mul_antipode p q)
    simp only [map_sum, map_mul] at h
    simp only [Matrix.mul_apply, M, M', Matrix.of_apply, Matrix.one_apply]
    rw [h]
    split_ifs <;> simp
  have hSS : S * S' = 1 := by rw [← Matrix.map_mul, (F j).mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hS'S : S' * S = 1 := by rw [← Matrix.map_mul, (F j).inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hdiag : S' * M * S = Matrix.diagonal fun i => HahnSeries.single (ν ((F j).weight i)) 1 :=
    conj_loopPoint_eq_diagonal F ν j
  have hcoeff : ∀ (A : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) (n : ℤ),
      (∀ p q, (A p q).coeff n = 0) → ((S' * A * S) a a).coeff n = 0 := by
    intro A n hA
    simp only [Matrix.mul_apply, Finset.sum_mul, S, S', Matrix.map_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
    rw [mul_comm (algebraMap k (LaurentSeries k) _), mul_assoc, ← map_mul, mul_comm,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, hA, mul_zero]
  refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
  · have h := hcoeff M _ fun p q => (hb j p q _ hlt).1
    simp [hdiag] at h
  · have hprod : (S' * M * S) * (S' * M' * S) = 1 := by
      rw [show (S' * M * S) * (S' * M' * S) = S' * (M * (S * S') * M') * S by
        simp only [mul_assoc], hSS, mul_one, hMM, mul_one, hS'S]
    have hinv : (S' * M' * S) a a = HahnSeries.single (-ν ((F j).weight a)) 1 := by
      have h := congrFun (congrFun hprod a) a
      rw [hdiag, Matrix.diagonal_mul, Matrix.one_apply_eq] at h
      have h' := congrArg (HahnSeries.single (-ν ((F j).weight a)) (1 : k) * ·) h
      simpa [← mul_assoc, HahnSeries.single_mul_single] using h'
    have h := hcoeff M' (-ν ((F j).weight a)) fun p q => (hb j p q _ (by omega)).2
    simp [hinv] at h

variable (N) [CharZero k] [Algebra.FiniteType k H]

/-- The block from the other slots to those of the lattice vanishes. -/
theorem cellBlock_toBlocks₂₁ {α : X} {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace α) {s : ℕ}
    (hs : (s : ℤ) ≤ ν α) (j : Fin ρ.count) : (cellBlock F ν N ξ s j).toBlocks₂₁ = 0 := by
  ext p q
  exact slotShift_apply_eq_zero
    (fun a b => (F j).lieMatrix_eq_zero_or (ρ.isComatrix j)
      (P.mem_weightSpace_iff_forall_lie.1 hξ) a b) hs p.2 q.2

variable {N}

/-- Root vectors times different powers of `t` move `t^ν` independently. -/
theorem linearIndependent_cellBlock (hb : ρ.IsBounded N (P.loopPoint ν)) {d : ℕ} {α : Fin d → X}
    {s : Fin d → ℕ} {ξ : Fin d → PointDerivation k H}
    (hinj : Function.Injective fun a => (α a, s a)) (hξ : ∀ a, ξ a ∈ P.weightSpace (α a))
    (hne : ∀ a, ξ a ≠ 0) (hs : ∀ a, (s a : ℤ) < ν (α a)) :
    LinearIndependent k fun a (i : Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) =>
      cellBlock F ν N (ξ a) (s a) i.1 (Sum.inl i.2.1) (Sum.inr i.2.2) := by
  classical
  have hw := fun (a : Fin d) j x y => (F j).lieMatrix_eq_zero_or (ρ.isComatrix j)
    (P.mem_weightSpace_iff_forall_lie.1 (hξ a)) x y
  rw [Fintype.linearIndependent_iff]
  intro g hg a₀
  obtain ⟨j, x, y, hxy⟩ : ∃ j x y, (F j).lieMatrix (ξ a₀) x y ≠ 0 := by
    by_contra! h
    refine hne a₀ (ρ.eq_zero_of_toForm_coeff_eq_zero fun j p q => ?_)
    have hM : (F j).lieMatrix (ξ a₀) = 0 := Matrix.ext (h j)
    have hc := congrArg (fun M => (F j).basis * M * (F j).inv) hM
    have : FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H (ξ a₀))) = 0 := by
      have e : (F j).lieMatrix (ξ a₀) = (F j).inv *
          FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H (ξ a₀))) *
            (F j).basis := rfl
      simp only [e, ← mul_assoc, (F j).mul_inv, one_mul, mul_zero, zero_mul] at hc
      rwa [mul_assoc, (F j).mul_inv, mul_one] at hc
    exact congrFun (congrFun this p) q
  have hχ := (hw a₀ j x y).resolve_left hxy
  obtain ⟨hy1, hy2⟩ := weight_bounds F ν hb j y
  obtain ⟨hx1, hx2⟩ := weight_bounds F ν hb j x
  have hνx : ν ((F j).weight x) = ν ((F j).weight y) + ν (α a₀) := by rw [hχ, map_add]
  have hs0 := hs a₀
  let m : ℕ := (ν ((F j).weight y) + N).toNat
  let p : ρ.Slots j N := ⟨y, ⟨m, by omega⟩⟩
  let q : ρ.Slots j N := ⟨x, ⟨m + s a₀, by omega⟩⟩
  have hp : InLatticeSlot ν (F j).weight N p := by
    simp only [InLatticeSlot, p, m]; omega
  have hq : ¬InLatticeSlot ν (F j).weight N q := by
    simp only [InLatticeSlot, q, m]; push_cast; omega
  have h := congrFun hg ⟨j, ⟨p, hp⟩, ⟨q, hq⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, cellBlock, Matrix.submatrix_apply,
    Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Pi.zero_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single a₀ ?_ fun h => absurd (Finset.mem_univ _) h] at h
  · simpa [slotShift, p, q, hxy] using h
  · intro b _ hb'
    simp only [slotShift, Matrix.of_apply, p, q]
    split_ifs with hsb
    · rcases hw b j x y with h0 | hb0
      · rw [h0, mul_zero]
      · refine absurd (hinj (a₁ := b) (a₂ := a₀) ?_) hb'
        have hsb' : s b = s a₀ := by omega
        rw [hb0] at hχ
        simp only [add_left_cancel hχ, hsb']
    · rw [mul_zero]

/-- The commutator of two fields of the cell. -/
theorem lie_cellBlock {α β : X} {ξ η : PointDerivation k H} (hξ : ξ ∈ P.weightSpace α)
    (hη : η ∈ P.weightSpace β) {s r : ℕ} (hs : (s : ℤ) ≤ ν α) (hr : (r : ℤ) ≤ ν β) :
    ⁅GrassmannianChart.blockField (cellBlock F ν N ξ s),
        GrassmannianChart.blockField (cellBlock F ν N η r)⁆ =
      GrassmannianChart.blockField (cellBlock F ν N ⁅η, ξ⁆ (s + r)) := by
  rw [← cellBlock_commutator, GrassmannianChart.lie_blockField _ _
    (cellBlock_toBlocks₂₁ F ν N hξ hs) (cellBlock_toBlocks₂₁ F ν N hη hr)]

/-- **The fields of the cell group on the big-cell chart.** For a chart with the coordinates of
the weight slots and a point `x` at its origin, the root vectors `t^s e_α` give `⟨2ρ, ν⟩` vector
fields, the bracket of two being a combination of later ones, independent at `x`. -/
theorem exists_cellFields [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν))
    {Y : Over (Spec (CommRingCat.of k))} {U : Y.left.Opens} (hU : IsAffineOpen U)
    (e : MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k ≃ₐ[k] Γ(Y.left, U))
    {x : Y.left} (hxU : x ∈ U) (hx : ∀ i, x ∉ Y.left.basicOpen (e (MvPolynomial.X i))) :
    ∃ (d : ℕ) (v : Fin d → vectorFields Y U) (ξ : Fin d → PointDerivation k H) (s : Fin d → ℕ),
      (d : ℤ) = ν P.twoRho ∧
      (∀ a, (∀ f ∈ P.radical, PointDerivation.toForm k H (ξ a) f = 0) ∧
        ∃ α ∈ P.positiveRoots, ξ a ∈ P.weightSpace α ∧ (s a : ℤ) < ν α) ∧
      (∀ a r, vectorFieldApply (v a) (e r) =
        e (GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a)) r)) ∧
      (∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
        Submodule.span k ((fun l => (v l).1) '' Set.Ioi a)) ∧
      ∃ f : Fin d → Γ(Y.left, U),
        x ∈ Y.left.basicOpen (Matrix.of fun a b => vectorFieldApply (v a) (f b)).det := by
  classical
  obtain ⟨d, α, s, ξ, hd, hinj, hprop, hbr⟩ := P.exists_cellVectors hH hν
  choose v hv using fun a => exists_vectorField_chart hU e
    (GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a)))
  refine ⟨d, v, ξ, s, hd, fun a => ⟨(hprop a).2.2.2.2, α a, (hprop a).1, (hprop a).2.1,
    (hprop a).2.2.2.1⟩, hv, fun a b hab => ?_, ?_⟩
  · have hlie : ∀ r, vectorFieldApply (v b) (vectorFieldApply (v a) (e r)) -
        vectorFieldApply (v a) (vectorFieldApply (v b) (e r)) =
          e (GrassmannianChart.blockField (cellBlock F ν N ⁅ξ a, ξ b⁆ (s b + s a)) r) := fun r => by
      rw [hv, hv, hv, hv, ← map_sub, ← Derivation.commutator_apply,
        lie_cellBlock F ν (hprop b).2.1 (hprop a).2.1 (hprop b).2.2.2.1.le (hprop a).2.2.2.1.le]
    rcases hbr a b with h0 | ⟨l, hal, -, -, hsl, c, hc⟩
    · rw [coe_bracket_eq_smul hU e (c := (0 : k)) (u := v b) fun r => by
        rw [hlie, h0, cellBlock_zero, map_zero, zero_smul, Derivation.zero_apply, map_zero],
        zero_smul]
      exact zero_mem _
    · rw [coe_bracket_eq_smul hU e (c := c) (u := v l) fun r => by
        rw [hlie, hc, cellBlock_smul, map_smul, Derivation.smul_apply, map_smul, add_comm (s b),
          ← hsl, hv]]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨l, hal, rfl⟩)
  · let M : Matrix (Fin d) (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k :=
      Matrix.of fun a i => cellBlock F ν N (ξ a) (s a) i.1 (Sum.inl i.2.1) (Sum.inr i.2.2)
    obtain ⟨J, hJ⟩ := Grassmannian.exists_minor_isUnit (M := M) (linearIndependent_cellBlock F ν hb
      hinj (fun a => (hprop a).2.1) (fun a => (hprop a).2.2.1) fun a => (hprop a).2.2.2.1)
    let Q : Matrix (Fin d) (Fin d)
        (MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k) :=
      Matrix.of fun a b =>
        GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a)) (MvPolynomial.X (J b))
    refine ⟨fun b => e (MvPolynomial.X (J b)), ?_⟩
    have hQ : (Matrix.of fun a b => vectorFieldApply (v a) (e (MvPolynomial.X (J b)))).det =
        e Q.det := by
      rw [AlgEquiv.map_det]
      exact congrArg Matrix.det (Matrix.ext fun a b => hv a _)
    rw [hQ]
    refine mem_basicOpen_of_constantCoeff_ne_zero e hxU hx ?_
    rw [RingHom.map_det]
    have hM : MvPolynomial.constantCoeff.mapMatrix Q = M.submatrix id J := Matrix.ext fun a b =>
      GrassmannianChart.constantCoeff_blockField _ (J b).1 (J b).2.1 (J b).2.2
    rw [hM]
    exact hJ.ne_zero

end LanglandsStatement.MatrixRealisation
