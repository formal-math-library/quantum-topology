/-
A simplicial complex whose degeneracies are equivalences is equivalent to its vertices.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Retraction
import Canon.Lemmas.FurtherProofs.BlobAction.Total
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The vertices of a simplicial complex as a retract of the total complex

Let `M` be a simplicial complex of modules for which the degeneracies `M₀ ⟶ M_q` have homotopy
inverses.  Then `M₀` is a deformation retract of the total complex of `M`.

## Main definitions

* `FurtherProofs.BlobAction.pointIncl M`: the inclusion of `M₀` into the total complex.

## Main results

* `FurtherProofs.BlobAction.exists_retraction_total`,
  `FurtherProofs.BlobAction.exists_homotopyEquiv_total`.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace FurtherProofs.BlobAction

variable {R : Type u} [CommRing R] (M : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ))

/-- The vertex `j` of a simplex. -/
def vertexMap (q : ℕ) (j : Fin (q + 1)) : M _⦋q⦌ ⟶ M _⦋0⦌ :=
  M.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ j).op

/-- The degenerate simplices on a vertex. -/
def constMap (q : ℕ) : M _⦋0⦌ ⟶ M _⦋q⦌ :=
  M.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op

@[reassoc]
theorem constMap_vertexMap (q : ℕ) (j : Fin (q + 1)) : constMap M q ≫ vertexMap M q j = 𝟙 _ := by
  rw [constMap, vertexMap, ← M.map_comp, ← op_comp, SimplexCategory.eq_const_to_zero
    (SimplexCategory.const ⦋0⦌ ⦋q⦌ j ≫ SimplexCategory.const ⦋q⦌ ⦋0⦌ 0),
    SimplexCategory.const_eq_id, op_id, M.map_id]

@[reassoc]
theorem constMap_δ (q : ℕ) (i : Fin (q + 2)) : constMap M (q + 1) ≫ M.δ i = constMap M q := by
  rw [constMap, SimplicialObject.δ, ← M.map_comp, ← op_comp, SimplexCategory.eq_const_to_zero
    (SimplexCategory.δ i ≫ SimplexCategory.const ⦋q + 1⦌ ⦋0⦌ 0)]
  rfl

@[reassoc]
theorem δ_vertexMap (q : ℕ) (i : Fin (q + 2)) (j : Fin (q + 1)) :
    M.δ i ≫ vertexMap M q j = vertexMap M (q + 1) (i.succAbove j) := by
  rw [vertexMap, SimplicialObject.δ, ← M.map_comp, ← op_comp, SimplexCategory.const_comp]
  rfl

/-- The alternating sum of the faces of a degenerate simplex of even dimension. -/
theorem faceSum_constMap {q : ℕ} (hq : Odd q) (s : ℕ) (x : (M _⦋0⦌).X s) :
    faceSum M (q + 1) s (((constMap M (q + 1)).f s).hom x) = ((constMap M q).f s).hom x := by
  rw [faceSum_succ]
  have h : ∀ i : Fin (q + 2), ((M.δ i).f s).hom (((constMap M (q + 1)).f s).hom x) =
      ((constMap M q).f s).hom x := fun i =>
    congr((HomologicalComplex.Hom.f $(constMap_δ M q i) s).hom x)
  simp only [h, ← Finset.sum_smul, Fin.sum_neg_one_pow]
  rw [if_neg (by simpa [parity_simps] using hq), one_smul]

/-- The first vertex of the alternating sum of the faces. -/
theorem vertexMap_faceSum {q : ℕ} (hq : Odd q) (s : ℕ) (y : (M _⦋q + 1⦌).X s) :
    ((vertexMap M q 0).f s).hom (faceSum M (q + 1) s y) =
      ((vertexMap M (q + 1) 1).f s).hom y := by
  rw [faceSum_succ, map_sum, Fin.sum_univ_succ]
  have h : ∀ i : Fin (q + 2), ((vertexMap M q 0).f s).hom (((M.δ i).f s).hom y) =
      ((vertexMap M (q + 1) (i.succAbove 0)).f s).hom y := fun i =>
    congr((HomologicalComplex.Hom.f $(δ_vertexMap M q i 0) s).hom y)
  simp only [map_zsmul, h, Fin.succ_succAbove_zero, Fin.val_succ, pow_succ, ← Finset.sum_smul,
    ← Finset.sum_mul, Fin.sum_neg_one_pow]
  rw [if_pos (by simpa [parity_simps] using hq), Fin.val_zero, pow_zero, one_smul, zero_mul,
    zero_smul, add_zero, Fin.succAbove_zero, Fin.succ_zero_eq_one]

/-- The inclusion of the vertices into the total complex. -/
def pointIncl : M _⦋0⦌ ⟶ total M :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (incl M 0 n n)) fun n => by
    ext y
    refine (d_incl 0 (n + 1) n y (zero_add _)).trans ?_
    rw [incl_eq_zero M (show 0 - 1 + (n + 1) ≠ n by omega), pow_zero, one_smul]
    exact zero_add _

theorem pointIncl_apply (n : ℕ) (y : (M _⦋0⦌).X n) : (pointIncl M).f n y = incl M 0 n n y := rfl

@[reassoc]
theorem pointIncl_mapTotal {M' : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ)} (f : M ⟶ M') :
    pointIncl M ≫ mapTotal f = f.app (op ⦋0⦌) ≫ pointIncl M' := by
  ext n y
  exact mapTotal_incl f 0 n n y

/-- The part over the vertices, as a linear map. -/
def pointPart (n : ℕ) : (total M).X n →ₗ[R] (M _⦋0⦌).X n :=
  totalLift fun q s => match q with
    | 0 => if h : s = n then (eqToHom (congrArg (M _⦋0⦌).X h)).hom else 0
    | _ + 1 => 0

theorem pointPart_zero (n : ℕ) (y : (M _⦋0⦌).X n) : pointPart M n (incl M 0 n n y) = y := by
  rw [pointPart, totalLift_incl _ (zero_add n)]
  simp

theorem pointPart_succ {q s n : ℕ} (h : q + 1 + s = n) (y : (M _⦋q + 1⦌).X s) :
    pointPart M n (incl M (q + 1) s n y) = 0 := by
  rw [pointPart, totalLift_incl _ h]
  rfl

section Contraction

variable {M} (H : ∀ q s, (M _⦋q⦌).X s →ₗ[R] (M _⦋q⦌).X (s + 1))

/-- The operator of degree one: the homotopies of the columns, and the degenerate simplices of even
dimension over those of odd dimension. -/
def columnOperator (n : ℕ) : (total M).X n →ₗ[R] (total M).X (n + 1) :=
  totalLift fun q s => (-1 : R) ^ q • (incl M q (s + 1) (n + 1) ∘ₗ H q s) +
    if Odd q then incl M (q + 1) s (n + 1) ∘ₗ ((vertexMap M q 0 ≫ constMap M (q + 1)).f s).hom
      else 0

/-- The part of the operator that lowers the simplicial degree. -/
def columnDefect (n : ℕ) : (total M).X n →ₗ[R] (total M).X n :=
  totalLift fun q s => (-1 : R) ^ q • (incl M (q - 1) (s + 1) n ∘ₗ
    (faceSum M q (s + 1) ∘ₗ H q s - H (q - 1) s ∘ₗ faceSum M q s))

theorem columnDefect_pow (n k q s : ℕ) (hq : q < k) (h : q + s = n) (y : (M _⦋q⦌).X s) :
    (columnDefect H n ^ k) (incl M q s n y) = 0 := by
  induction k generalizing q s with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, columnDefect, totalLift_incl _ h, LinearMap.smul_apply,
      map_smul, LinearMap.comp_apply]
    rcases q with _ | q
    · rw [incl_eq_zero M (show 0 - 1 + (s + 1) ≠ n by omega), LinearMap.zero_apply, map_zero,
        smul_zero]
    · exact (congrArg _ (ih q (s + 1) (by omega) (by omega) _)).trans (smul_zero _)

theorem isUnit_one_add_columnDefect (n : ℕ) : IsUnit (1 + columnDefect H n) :=
  IsNilpotent.isUnit_one_add ⟨n + 1, total_ext fun q s h y =>
    columnDefect_pow H n (n + 1) q s (by omega) h y⟩

/-- The differential of the operator on one part. -/
theorem d_columnOperator {q s n : ℕ} (h : q + s = n) (y : (M _⦋q⦌).X s) :
    ((total M).d (n + 1) n).hom (columnOperator H n (incl M q s n y)) =
      (-1 : R) ^ q • incl M (q - 1) (s + 1) n (faceSum M q (s + 1) (H q s y)) +
        incl M q s n (((M _⦋q⦌).d (s + 1) s).hom (H q s y)) +
        if Odd q then incl M q s n (((vertexMap M q 0 ≫ constMap M q).f s).hom y) +
          incl M (q + 1) (s - 1) n (((M _⦋q + 1⦌).d s (s - 1)).hom
            (((vertexMap M q 0 ≫ constMap M (q + 1)).f s).hom y)) else 0 := by
  rw [columnOperator, totalLift_incl _ h, LinearMap.add_apply, map_add, LinearMap.smul_apply,
    map_smul, LinearMap.comp_apply, d_incl q (s + 1) n _ (by omega), smul_add, smul_smul, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_smul]
  congr 1
  split_ifs with hq
  · rw [LinearMap.comp_apply, d_incl (q + 1) s n _ (by omega),
      Even.neg_one_pow (by simpa [parity_simps] using hq), one_smul]
    congr 2
    exact faceSum_constMap M hq s _
  · rw [LinearMap.zero_apply, map_zero]

/-- The differential of a column followed by the homotopy. -/
def homotopyD (q : ℕ) : ∀ s, (M _⦋q⦌).X s →ₗ[R] (M _⦋q⦌).X s
  | 0 => 0
  | s + 1 => H q s ∘ₗ ((M _⦋q⦌).d (s + 1) s).hom

/-- The operator on the differential of one part. -/
theorem columnOperator_d {q s n : ℕ} (h : q + 1 + s = n + 1) (y : (M _⦋q + 1⦌).X s) :
    columnOperator H n (((total M).d (n + 1) n).hom (incl M (q + 1) s (n + 1) y)) =
      (-1 : R) ^ q • incl M q (s + 1) (n + 1) (H q s (faceSum M (q + 1) s y)) +
        (if Odd q then
          incl M (q + 1) s (n + 1) (((vertexMap M (q + 1) 1 ≫ constMap M (q + 1)).f s).hom y)
            else 0) +
        incl M (q + 1) s (n + 1) (homotopyD H (q + 1) s y) -
        if Odd (q + 1) then incl M (q + 2) (s - 1) (n + 1)
          (((vertexMap M (q + 1) 0 ≫ constMap M (q + 2)).f (s - 1)).hom
            (((M _⦋q + 1⦌).d s (s - 1)).hom y)) else 0 := by
  rw [d_incl (q + 1) s n _ h, map_add, map_smul, add_sub_assoc]
  congr 1
  · rw [columnOperator, totalLift_incl _ (show q + 1 - 1 + s = n by omega), LinearMap.add_apply]
    congr 1
    show (if Odd q then _ else _ : (M _⦋q⦌).X s →ₗ[R] _) _ = _
    split_ifs with hq
    · exact congrArg (fun x => incl M (q + 1) s (n + 1) (((constMap M (q + 1)).f s).hom x))
        (vertexMap_faceSum M hq s y)
    · rfl
  · rcases s with _ | s
    · rw [(M _⦋q + 1⦌).shape 0 (0 - 1) (by simp)]
      simp [homotopyD]
    · rw [columnOperator, totalLift_incl _ (show q + 1 + (s + 1 - 1) = n by omega),
        LinearMap.add_apply, smul_add, LinearMap.smul_apply, smul_smul, ← mul_pow, neg_mul_neg,
        one_mul, one_pow, one_smul, sub_eq_add_neg]
      congr 1
      split_ifs with hq
      · rw [hq.neg_one_pow, neg_one_smul]
        rfl
      · simp

end Contraction

variable {M}

/-- The vertices of a simplicial complex are a deformation retract of the total complex if all
degeneracies of the vertices have homotopy inverses. -/
theorem exists_retraction_total (h : ∀ q, ∃ g : M _⦋q⦌ ⟶ M _⦋0⦌,
      Nonempty (Homotopy (g ≫ constMap M q) (𝟙 _))) :
    ∃ r : total M ⟶ M _⦋0⦌, pointIncl M ≫ r = 𝟙 _ ∧
      Nonempty (Homotopy (r ≫ pointIncl M) (𝟙 _)) := by
  -- each vertex is a homotopy inverse
  have hv : ∀ q (j : Fin (q + 1)), Nonempty (Homotopy (vertexMap M q j ≫ constMap M q) (𝟙 _)) :=
    fun q j => by
      obtain ⟨g, ⟨hg⟩⟩ := h q
      have h₁ : Homotopy (vertexMap M q j) g :=
        ((Homotopy.ofEq (Category.id_comp _).symm).trans (hg.symm.compRight _)).trans
          (Homotopy.ofEq (by rw [Category.assoc, constMap_vertexMap, Category.comp_id]))
      exact ⟨(h₁.compRight _).trans hg⟩
  -- the homotopies of the columns
  let j : ∀ q, Fin (q + 1) := fun q => if Odd q then 0 else 1
  let k := fun q => (hv q (j q)).some
  let H : ∀ q s, (M _⦋q⦌).X s →ₗ[R] (M _⦋q⦌).X (s + 1) := fun q s =>
    if q = 0 then 0 else -((k q).hom s (s + 1)).hom
  have hH₀ : ∀ s, H 0 s = 0 := fun s => rfl
  have hH : ∀ q s y, ((M _⦋q + 1⦌).d (s + 1) s).hom (H (q + 1) s y) + homotopyD H (q + 1) s y +
      ((vertexMap M (q + 1) (j (q + 1)) ≫ constMap M (q + 1)).f s).hom y = y := fun q s y => by
    have e := congr(ModuleCat.Hom.hom $((k (q + 1)).comm s) y)
    have hneg : ∀ s, H (q + 1) s = -((k (q + 1)).hom s (s + 1)).hom := fun s => rfl
    rcases s with _ | s
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at e
      refine (congrArg (_ + ·) e).trans ?_
      show _ + (0 : _ →ₗ[R] _) y + (0 + ((M _⦋q + 1⦌).d 1 0).hom ((k (q + 1)).hom 0 1 y) + y) = y
      rw [hneg, LinearMap.neg_apply, map_neg, LinearMap.zero_apply]
      abel
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
      refine (congrArg (_ + ·) e).trans ?_
      show _ + H (q + 1) s (((M _⦋q + 1⦌).d (s + 1) s).hom y) +
        ((k (q + 1)).hom s (s + 1) (((M _⦋q + 1⦌).d (s + 1) s).hom y) +
          ((M _⦋q + 1⦌).d (s + 2) (s + 1)).hom ((k (q + 1)).hom (s + 1) (s + 2) y) + y) = y
      rw [hneg, hneg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
      abel
  let φ : ∀ n, (total M).X n ≃ₗ[R] (total M).X n := fun n =>
    LinearEquiv.ofBijective (1 + columnDefect H n)
      ((Module.End.isUnit_iff _).1 (isUnit_one_add_columnDefect H n))
  have hS : ∀ n b, columnOperator H n (incl M 0 n n b) = 0 := fun n b => by
    rw [columnOperator, totalLift_incl _ (zero_add n), LinearMap.add_apply, hH₀,
      if_neg (by simp)]
    simp
  have hN : ∀ n b, columnDefect H n (incl M 0 n n b) = 0 := fun n b => by
    rw [← pow_one (columnDefect H n), columnDefect_pow H n 1 0 n one_pos (zero_add n)]
  refine exists_retraction_of_bijective (pointIncl M) (pointPart M) (pointPart_zero M)
    (columnOperator H) hS φ (fun x => ?_) fun n x => ?_
  · suffices e : 1 + columnDefect H 0 = ((total M).d 1 0).hom ∘ₗ columnOperator H 0 +
        ((pointIncl M).f 0).hom ∘ₗ pointPart M 0 from congr($e x)
    refine total_ext fun q s hq y => ?_
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ s = 0 := by omega
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hS, hN, map_zero, pointPart_zero]
    exact (add_zero _).trans (zero_add _).symm
  · suffices e : 1 + columnDefect H (n + 1) =
        ((total M).d (n + 2) (n + 1)).hom ∘ₗ columnOperator H (n + 1) +
          columnOperator H n ∘ₗ ((total M).d (n + 1) n).hom +
            ((pointIncl M).f (n + 1)).hom ∘ₗ pointPart M (n + 1) from congr($e x)
    refine total_ext fun q s hq y => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rcases q with _ | q
    · obtain rfl : s = n + 1 := by omega
      have hd : ((total M).d (n + 1) n).hom (incl M 0 (n + 1) (n + 1) y) =
          incl M 0 n n (((M _⦋0⦌).d (n + 1) n).hom y) :=
        congr(ModuleCat.Hom.hom $((pointIncl M).comm (n + 1) n) y)
      rw [hS, hN, hd, hS, map_zero, pointPart_zero]
      exact (add_zero _).trans ((congrArg (· + _) (zero_add _)).trans (zero_add _)).symm
    · rw [d_columnOperator H hq, columnOperator_d H hq, pointPart_succ M hq, map_zero, add_zero]
      have hd : ((M _⦋q + 2⦌).d s (s - 1)).hom
          (((vertexMap M (q + 1) 0 ≫ constMap M (q + 2)).f s).hom y) =
          ((vertexMap M (q + 1) 0 ≫ constMap M (q + 2)).f (s - 1)).hom
            (((M _⦋q + 1⦌).d s (s - 1)).hom y) :=
        congr(ModuleCat.Hom.hom $((vertexMap M (q + 1) 0 ≫ constMap M (q + 2)).comm s (s - 1)) y)
      have e := congrArg (incl M (q + 1) s (n + 1)) (hH q s y)
      rw [map_add, map_add] at e
      have e₁ : columnDefect H (n + 1) (incl M (q + 1) s (n + 1) y) =
          (-1 : R) ^ (q + 1) • incl M (q + 1 - 1) (s + 1) (n + 1)
              (faceSum M (q + 1) (s + 1) (H (q + 1) s y)) +
            (-1 : R) ^ q • incl M q (s + 1) (n + 1) (H q s (faceSum M (q + 1) s y)) := by
        rw [columnDefect, totalLift_incl _ hq, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.sub_apply, map_sub, smul_sub, sub_eq_add_neg, ← neg_smul, pow_succ, mul_neg_one,
          neg_neg]
        rfl
      refine (congrArg₂ (· + ·) e.symm e₁).trans ?_
      rw [hd]
      by_cases hodd : Odd q
      · have hodd' : ¬Odd (q + 1) := by simpa [parity_simps] using hodd
        simp only [j, if_pos hodd, if_neg hodd', sub_zero, add_zero]
        abel
      · have hodd' : Odd (q + 1) := by simpa [parity_simps] using hodd
        simp only [j, if_neg hodd, if_pos hodd', add_zero]
        abel

/-- The total complex of a simplicial complex is equivalent to the vertices if all degeneracies of
the vertices have homotopy inverses. -/
theorem exists_homotopyEquiv_total (h : ∀ q, ∃ g : M _⦋q⦌ ⟶ M _⦋0⦌,
      Nonempty (Homotopy (g ≫ constMap M q) (𝟙 _))) :
    ∃ φ : HomotopyEquiv (M _⦋0⦌) (total M), φ.hom = pointIncl M := by
  obtain ⟨r, hr, ⟨H⟩⟩ := exists_retraction_total h
  exact ⟨⟨pointIncl M, r, Homotopy.ofEq hr, H⟩, rfl⟩

end FurtherProofs.BlobAction

end
