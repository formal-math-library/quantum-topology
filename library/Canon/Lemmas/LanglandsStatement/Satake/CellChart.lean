/-
The big-cell chart at a translation.
-/
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.Lemmas.LanglandsStatement.Satake.CellFields
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts

/-!
# The big-cell chart at a translation

In weight bases the lattice of `t^ν` is spanned by the slots of degree at least the weights, so its
point in the lattice ambient is the centre of the chart of these slots in the frames of the weight
bases. The functions on this chart are the polynomials in the matrices from the slots of the
lattice to the others, the form in which the fields of the cell group are given.

## Main definitions

* `LanglandsStatement.MatrixRealisation.cellColumns`, `cellFrame`, `cellOpen`, `cellEquiv`.

## Main results

* `LanglandsStatement.MatrixRealisation.cellEquiv_X`, `loopClosedPoint_mem_cellOpen`,
  `loopClosedPoint_not_mem_basicOpen`.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace AlgebraicGeometry

/-- A point of a chart is where a function is not zero exactly when its prime misses it. -/
theorem mem_basicOpen_chartSections {X : Scheme.{u}} {R : CommRingCat.{u}} (c : Spec R ⟶ X)
    [IsOpenImmersion c] (a : R) (x : Spec R) :
    c x ∈ X.basicOpen ((chartSections c).hom a) ↔ a ∉ x.asIdeal := by
  have h := congrArg (fun f : R ⟶ Γ(Spec R, ⊤) => f a) (chartSections_appLE c)
  simp only [CommRingCat.comp_apply] at h
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply] at h
  change x ∈ c ⁻¹ᵁ X.basicOpen ((chartSections c).hom a) ↔ _
  rw [Scheme.preimage_basicOpen]
  have hb := congrArg (Spec R).basicOpen h
  rw [Scheme.basicOpen_res, basicOpen_eq_of_affine] at hb
  exact (show x ∈ _ ↔ x ∈ (⊤ : (Spec R).Opens) ⊓ _ from
    ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩).trans (by rw [hb]; rfl)

end AlgebraicGeometry

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (ν : X →+ ℤ) (N : ℕ)

/-- The numbers of slots of the lattice of `t^ν`. -/
def cellDim : ρ.AmbientDim N := fun j =>
  ⟨Fintype.card (LatticeSlot F ν N j), Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

/-- The slots of the lattice of `t^ν`, listed. -/
def cellColumns (j : Fin ρ.count) : Fin (cellDim F ν N j) → ρ.Slots j N :=
  fun i => ((Fintype.equivFin (LatticeSlot F ν N j)).symm i).1

theorem cellColumns_injective (j : Fin ρ.count) : Function.Injective (cellColumns F ν N j) :=
  Subtype.val_injective.comp (Equiv.injective _)

theorem not_mem_range_cellColumns_iff {j : Fin ρ.count} {p : ρ.Slots j N} :
    p ∉ Set.range (cellColumns F ν N j) ↔ ¬InLatticeSlot ν (F j).weight N p := by
  refine not_congr ⟨?_, fun h => ⟨Fintype.equivFin (LatticeSlot F ν N j) ⟨p, h⟩, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin (LatticeSlot F ν N j)).symm i).2
  · simp [cellColumns]

/-- The frames of the weight bases on the slots. -/
def cellFrame (j : Fin ρ.count) : Matrix.GeneralLinearGroup (ρ.Slots j N) k where
  val := slotShift N (F j).basis 0
  inv := slotShift N (F j).inv 0
  val_inv := by rw [slotShift_mul_slotShift, (F j).inv_mul, slotShift_one]
  inv_val := by rw [slotShift_mul_slotShift, (F j).mul_inv, slotShift_one]

/-- The variables of the chart are the pairs of a slot of the lattice and another slot. -/
def cellVariables : Grassmannian.ProductVariables (cellColumns F ν N) ≃
    Σ j, LatticeSlot F ν N j × OtherSlot F ν N j :=
  Equiv.sigmaCongrRight fun j =>
    (Fintype.equivFin (LatticeSlot F ν N j)).symm.prodCongr
      (Equiv.subtypeEquivRight fun _ => not_mem_range_cellColumns_iff F ν N)

/-- The big-cell chart at `t^ν`. -/
def cellOpen : (ρ.latticeAmbient N k).left.Opens :=
  (ρ.frameChart N k (cellColumns_injective F ν N) (cellFrame F N)).opensRange

theorem isAffineOpen_cellOpen : IsAffineOpen (cellOpen F ν N) :=
  ρ.isAffineOpen_frameChart N k _ _

/-- Its functions. -/
def cellEquiv : MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k ≃ₐ[k]
    Γ((ρ.latticeAmbient N k).left, cellOpen F ν N) :=
  (MvPolynomial.renameEquiv k (cellVariables F ν N)).symm.trans
    (ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N))

theorem cellEquiv_X (p : Grassmannian.ProductVariables (cellColumns F ν N)) :
    cellEquiv F ν N (MvPolynomial.X (cellVariables F ν N p)) =
      ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N) (MvPolynomial.X p) := by
  refine congrArg (ρ.frameChartEquiv N k (cellColumns_injective F ν N) (cellFrame F N)) ?_
  simp

variable {N}

/-- **In the weight bases the window of `t^ν` is spanned by the slots of the lattice.** -/
theorem window_loopPoint_eq (hb : ρ.IsBounded N (P.loopPoint ν)) (j : Fin ρ.count) :
    ρ.window N (P.loopPoint ν) j = Submodule.span k (Set.range
      ((cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix
        (cellColumns F ν N j) id).row) := by
  classical
  set w := fun c => ν ((F j).weight c)
  let g : Fin (ρ.size j) × Fin (2 * N) → ρ.Slots j N → k := fun p q =>
    slotShift N (F j).basis 0 ⟨p⟩ q
  let S := (F j).basis.map (algebraMap k (LaurentSeries k))
  let S' := (F j).inv.map (algebraMap k (LaurentSeries k))
  have hS : ∀ A : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k,
      ∀ (a b : Fin (ρ.size j)) (f : LaurentSeries k) (n : ℤ),
      (algebraMap k (LaurentSeries k) (A a b) * f).coeff n = A a b * f.coeff n := fun A a b f n => by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    rfl
  have hM : ρ.matrix (P.loopPoint ν) j =
      S * (Matrix.diagonal fun i => HahnSeries.single (w i) 1) * S' := by
    have h1 : S * S' = 1 := by
      rw [← Matrix.map_mul, (F j).mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← conj_loopPoint_eq_diagonal F ν j]
    change _ = S * (S' * ρ.matrix (P.loopPoint ν) j * S) * S'
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  let rowOf : Fin (ρ.size j) × ℕ → ρ.Slots j N → k := fun bi p =>
    (ρ.matrix (P.loopPoint ν) j p.down.1 bi.1).coeff ((p.down.2.1 : ℤ) - N - bi.2)
  have hrow : ∀ bi p, rowOf bi p = ∑ c, (F j).inv c bi.1 *
      ((F j).basis p.down.1 c * if ((p.down.2.1 : ℤ) - N - bi.2) = w c then 1 else 0) := by
    intro bi p
    simp only [rowOf, hM]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, HahnSeries.coeff_sum, Matrix.map_apply, S, S']
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm, hS (F j).inv, hS (F j).basis, HahnSeries.coeff_single]
    split_ifs <;> simp_all [eq_comm]
  change Submodule.span k (Set.range rowOf) = _
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    have hlat : ∀ c, ∀ h : i + (w c + N).toNat < 2 * N,
        InLatticeSlot ν (F j).weight N (⟨c, ⟨_, h⟩⟩ : ρ.Slots j N) := fun c h => by
      have := (weight_bounds F ν hb j c).1
      simp only [InLatticeSlot, w] at *
      omega
    have e : rowOf (b, i) = ∑ c, (F j).inv c b •
        if h : i + (w c + N).toNat < 2 * N then g (c, ⟨_, h⟩) else 0 := funext fun p => by
      rw [hrow, Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      congr 1
      have := (weight_bounds F ν hb j c).1
      have hp := p.down.2.2
      split_ifs with h1 h2 h3
      · simp only [g, slotShift, Matrix.of_apply]
        rw [if_pos (by simp only [w] at *; omega), mul_one]
      · simp only [w] at *; omega
      · simp only [g, slotShift, Matrix.of_apply]
        rw [if_neg (by simp only [w] at *; omega), mul_zero]
      · simp
    rw [SetLike.mem_coe, e]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    split_ifs with h
    · refine Submodule.subset_span
        ⟨Fintype.equivFin (LatticeSlot F ν N j) ⟨⟨c, ⟨_, h⟩⟩, hlat c h⟩, funext fun q => ?_⟩
      change slotShift N (F j).basis 0 (cellColumns F ν N j _) q = _
      simp only [g, cellColumns, Equiv.symm_apply_apply]
    · exact zero_mem _
  · rintro _ ⟨i₀, rfl⟩
    obtain ⟨c, s, hcs⟩ : ∃ c s, (⟨c, s⟩ : ρ.Slots j N) = cellColumns F ν N j i₀ ∧
        InLatticeSlot ν (F j).weight N (⟨c, s⟩ : ρ.Slots j N) :=
      ⟨_, _, rfl, ((Fintype.equivFin (LatticeSlot F ν N j)).symm i₀).2⟩
    have hi : ((((s : ℕ) : ℤ) - N - w c).toNat : ℤ) = (s : ℕ) - N - w c := by
      have := hcs.2
      simp only [InLatticeSlot, w] at this ⊢
      omega
    have e : ((cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix
        (cellColumns F ν N j) id).row i₀ =
        ∑ b, (F j).basis b c • rowOf (b, (((s : ℕ) : ℤ) - N - w c).toNat) := funext fun p => by
      simp only [Matrix.row, Matrix.submatrix_apply, id, ← hcs.1, cellFrame, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hrow, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ c', ∑ b, (F j).inv c' b * (F j).basis b c =
          if c' = c then 1 else 0 := fun c' => by
        have := congrFun (congrFun (F j).inv_mul c') c
        rwa [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [hi, slotShift, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
      have hterm : ∀ x, ∑ b, (F j).basis b c * ((F j).inv x b * (F j).basis p.down.1 x) =
          if x = c then (F j).basis p.down.1 x else 0 := fun x => by
        simp only [mul_left_comm ((F j).basis _ c), ← mul_assoc ((F j).inv _ _)]
        rw [← Finset.sum_mul, hcol, ite_mul, one_mul, zero_mul]
      simp only [hterm]
      rw [Finset.sum_eq_single c (fun x _ hx => by simp [hx])
        (fun h => absurd (Finset.mem_univ c) h)]
      simp only [if_true]
      exact if_congr (by omega) rfl rfl
    rw [SetLike.mem_coe, e]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The closed point of `t^ν` is the centre of the chart. -/
theorem loopClosedPoint_eq_centre (hb : ρ.IsBounded N (P.loopPoint ν)) :
    ρ.loopClosedPoint N (P.loopPoint ν) =
      ρ.frameChart N k (cellColumns_injective F ν N) (cellFrame F N)
        (MvPolynomial.pointToPoint (fun _ => (0 : k))) := by
  classical
  have hli : ∀ j, LinearIndependent k ((cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k
      ).submatrix (cellColumns F ν N j) id).row := fun j => by
    have h : LinearIndependent k (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).row :=
      Matrix.linearIndependent_rows_iff_isUnit.2 (cellFrame F N j).isUnit
    exact h.comp _ (cellColumns_injective F ν N j)
  choose J' hJ' using fun j => Grassmannian.exists_minor_isUnit (hli j)
  have hpt : (ρ.loopPoint N (P.loopPoint ν)).left = ρ.ambientPoint N
      (fun j => (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix
        (cellColumns F ν N j) id) J' hJ' := by
    refine ρ.ambient_hom_ext N ?_ fun j => ?_
    · rw [ambientPoint_hom]
      exact Over.w (ρ.loopPoint N _)
    · rw [loopPoint_left_factor, ambientPoint_factor]
      exact subspacePoint_left_eq (hJ' j) _ _ (window_loopPoint_eq F ν hb j)
  rw [loopClosedPoint, hpt, ← ρ.centre_frameChart N k _ _ J' hJ',
    ← ρ.aeval_closedPoint (J := cellColumns F ν N) fun _ => 0]
  rfl

/-- The point of `t^ν` lies in the chart. -/
theorem loopClosedPoint_mem_cellOpen (hb : ρ.IsBounded N (P.loopPoint ν)) :
    ρ.loopClosedPoint N (P.loopPoint ν) ∈ cellOpen F ν N :=
  ⟨_, (loopClosedPoint_eq_centre F ν hb).symm⟩

/-- The point of `t^ν` is the origin of the chart. -/
theorem loopClosedPoint_not_mem_basicOpen (hb : ρ.IsBounded N (P.loopPoint ν))
    (i : Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) :
    ρ.loopClosedPoint N (P.loopPoint ν) ∉
      (ρ.latticeAmbient N k).left.basicOpen (cellEquiv F ν N (MvPolynomial.X i)) := by
  obtain ⟨p, rfl⟩ := (cellVariables F ν N).surjective i
  rw [cellEquiv_X, loopClosedPoint_eq_centre F ν hb]
  intro h
  refine (mem_basicOpen_chartSections _ _ _).1 h ((MvPolynomial.mem_vanishingIdeal_iff (k := k) (K := k)).2 fun x hx => by
    simp [Set.mem_singleton_iff.1 hx])

end LanglandsStatement.MatrixRealisation

end
