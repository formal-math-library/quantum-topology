/-
The homology of the complex of a rank two Frobenius system as cycles modulo boundaries.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Homology.Pieces
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange

/-!
# The homology of the rank two complex on all enhanced states

The complex `KhovanovB.rankTwoComplex` is cut out of the free module on all enhanced states by
the chains of one height, with the matrix of the cube as differential.  Hence its homology in
place `i` is the submodule of the homology of the whole module given by the cycles of height
`i + n₋`.  For `h = 0`, `t = 1` and the standard signs over `ℚ` this is Lee homology.

## Main results

* `KhovanovB.RankTwo.nonempty_piecesIso`: the complex as a complex of pieces.
* `KhovanovB.RankTwo.nonempty_leeHomologyEquiv`: Lee homology.
-/

namespace KhovanovB

open Diagram CategoryTheory

universe u

namespace RankTwo

variable {R : Type u} [CommRing R] {D : PD}

/-- A chain lies in the span of the generators of a set exactly when it vanishes off the set. -/
theorem mem_span_basisFun_iff (s : Set (EnhancedState D)) (f : EnhancedState D → R) :
    f ∈ Submodule.span R (Pi.basisFun R (EnhancedState D) '' s) ↔ ∀ x, f x ≠ 0 → x ∈ s := by
  rw [Module.Basis.mem_span_image]
  simp [Set.subset_def]

variable (h t : R) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ)

/-- The matrix of the cube sends a chain supported at height `r` to one supported at `r + 1`. -/
theorem height_of_vecMul_ne_zero {f : EnhancedState D → R} {r : ℤ}
    (hf : ∀ x, f x ≠ 0 → x.height = r) {y : EnhancedState D}
    (hy : Matrix.vecMul f (Matrix.of (rankTwoIncidence h t D σ hσ)) y ≠ 0) : y.height = r + 1 := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [height_of_rankTwoIncidence_ne_zero h t (hσ := hσ)
      (right_ne_zero_of_mul hx), hf x (left_ne_zero_of_mul hx)]

/-- The part of a chain at one height has as image the part one height up of the image. -/
theorem vecMul_indicator (f : EnhancedState D → R) (r : ℤ) :
    Matrix.vecMul (fun x => if x.height = r then f x else 0)
        (Matrix.of (rankTwoIncidence h t D σ hσ)) =
      fun y => if y.height = r + 1 then Matrix.vecMul f (Matrix.of (rankTwoIncidence h t D σ hσ)) y
        else 0 := by
  funext y
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [zero_mul]
      by_contra hne
      have := height_of_rankTwoIncidence_ne_zero h t (hσ := hσ) (right_ne_zero_of_mul (Ne.symm hne))
      omega
  · refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · by_contra hne
      have := height_of_rankTwoIncidence_ne_zero h t (hσ := hσ) (right_ne_zero_of_mul hne)
      omega
    · exact zero_mul _

/-- The matrix of the cube with any sign assignment squares to zero on all enhanced states. -/
theorem rankTwoMatrix_mul_self :
    Matrix.of (rankTwoIncidence h t D σ hσ) * Matrix.of (rankTwoIncidence h t D σ hσ) = 0 := by
  ext x z
  rw [Matrix.mul_apply]
  exact sum_signedEdgeSum_mul_eq_zero D.isPlanar hσ h t (rankTwoMulCoeff h t)
    (rankTwoComulCoeff h t) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (rankTwoEdgeCoeff h t D)
    (fun _ _ _ => rfl) x z

/-- On a chain given at one height and extended by zero, the matrix of the cube is its block. -/
theorem vecMul_extend (a r : ℤ) (ha : a + 1 = r)
    (f : {x : EnhancedState D // x.height = a} → R) (y : EnhancedState D) :
    Matrix.vecMul (fun x => if hx : x.height = a then f ⟨x, hx⟩ else 0)
        (Matrix.of (rankTwoIncidence h t D σ hσ)) y =
      if hy : y.height = r then
        Matrix.vecMul f (Matrix.of fun (x : {x : EnhancedState D // x.height = a})
          (z : {z : EnhancedState D // z.height = r}) => rankTwoIncidence h t D σ hσ
              x.1 z.1) ⟨y, hy⟩
      else 0 := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  split_ifs with hy
  · rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun x : EnhancedState D => x.height = a))
      (fun x _ hx => by rw [dif_neg (by simpa using hx), zero_mul]),
      Finset.sum_subtype (p := fun x : EnhancedState D => x.height = a) _ (by simp)]
    exact Finset.sum_congr rfl fun x _ => by rw [dif_pos x.2]
  · refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · by_contra hne
      exact hy (by rw [height_of_rankTwoIncidence_ne_zero h t (hσ := hσ)
          (right_ne_zero_of_mul hne), hx, ha])
    · exact zero_mul _

/-- A chain spanned by the generators of place `i` vanishes away from height `i + n`. -/
theorem height_eq_of_mem_span {i n : ℤ} {f : EnhancedState D → R}
    (hf : f ∈ Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i}))
    {x : EnhancedState D} (hx : f x ≠ 0) : x.height = i + n := by
  have : x.height - n = i := (mem_span_basisFun_iff _ f).1 hf x hx
  omega

/-- A chain that vanishes away from height `i + n` is spanned by the generators of place `i`. -/
theorem mem_span_of_height_eq {i n : ℤ} {f : EnhancedState D → R}
    (hf : ∀ x, f x ≠ 0 → x.height = i + n) :
    f ∈ Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i}) :=
  (mem_span_basisFun_iff _ f).2 fun x hx => by
    show x.height - n = i
    rw [hf x hx]; ring

/-- The chains at one height are the span of their generators among all chains. -/
theorem exists_extendEquiv (i n : ℤ) :
    ∃ e : ({x : EnhancedState D // x.height = i + n} → R) ≃ₗ[R]
        ↥(Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i})),
      ∀ f, (e f : EnhancedState D → R) =
        fun x => if hx : x.height = i + n then f ⟨x, hx⟩ else 0 := by
  refine ⟨{
    toFun := fun f => ⟨fun x => if hx : x.height = i + n then f ⟨x, hx⟩ else 0,
      mem_span_of_height_eq fun x hx => by_contra fun hne => hx (dif_neg hne)⟩
    invFun := fun f x => f.1 x.1
    map_add' := fun f g => by
      ext x
      by_cases hx : x.height = i + n <;> simp [hx]
    map_smul' := fun r f => by
      ext x
      by_cases hx : x.height = i + n <;> simp [hx]
    left_inv := fun f => funext fun x => dif_pos x.2
    right_inv := fun f => ?_ }, fun f => rfl⟩
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x.height = i + n
  · exact dif_pos hx
  · exact (dif_neg hx).trans
      (by_contra fun hne => hx (height_eq_of_mem_span f.2 (Ne.symm hne)))

/-- The complex is the complex of pieces of the free module on all enhanced states, the piece in
place `i` being spanned by the states of height `i + n₋`. -/
theorem nonempty_piecesIso (o : D.Orientation) :
    ∃ hP hd, Nonempty (rankTwoComplex h t D o σ hσ ≅
      ModuleComplex.ofPieces (Matrix.of (rankTwoIncidence h t D σ hσ)).vecMulLinear
        (fun i => Submodule.span R (Pi.basisFun R (EnhancedState D) ''
          {x | x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i}))
        hP hd) := by
  set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hn
  choose e he using fun i => exists_extendEquiv (R := R) (D := D) i n
  set d := (Matrix.of (rankTwoIncidence h t D σ hσ)).vecMulLinear
  set P : ℤ → Submodule R (EnhancedState D → R) := fun i =>
    Submodule.span R (Pi.basisFun R (EnhancedState D) '' {x | x.height - n = i})
  have hP : ∀ i, ∀ f ∈ P i, d f ∈ P (i + 1) := fun i f hf =>
    mem_span_of_height_eq fun y hy =>
      (height_of_vecMul_ne_zero h t σ hσ
          (fun x hx => height_eq_of_mem_span hf hx) hy).trans (by ring)
  have hd : ∀ i, ∀ f ∈ P i, d (d f) = 0 := fun i f _ =>
    (Matrix.vecMul_vecMul f (Matrix.of (rankTwoIncidence h t D σ hσ)) _).trans
      (by rw [rankTwoMatrix_mul_self h t σ hσ, Matrix.vecMul_zero])
  refine ⟨hP, hd, ⟨HomologicalComplex.Hom.isoOfComponents (fun i => (e i).toModuleIso)
    fun i j hij => ?_⟩⟩
  obtain rfl : i + 1 = j := hij
  refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext ?_)
  refine (ModuleComplex.ofPieces_d_apply d P hP hd rfl (e i f)).trans ?_
  refine Eq.trans (congrArg d (he i f)) ?_
  funext y
  refine (vecMul_extend h t σ hσ (i + n) (i + 1 + n) (by ring) f y).trans ?_
  simp only [rankTwoComplex, CochainComplex.of_d]
  exact (congrFun (he (i + 1) _) y).symm

/-- At `h = 0`, `t = 1` over `ℚ` with the standard signs the homology in place `i` is Lee
homology in degree `i`. -/
theorem nonempty_leeHomologyEquiv (o : D.Orientation) (hσ : IsSignAssignment D edgeSign) (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : ℚ) 1 D o edgeSign hσ).homology i ≃ₗ[ℚ]
      leeHomologyDegree D o i) := by
  set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
  set P : ℤ → Submodule ℚ (EnhancedState D → ℚ) := fun i =>
    Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) '' {x | x.height - n = i})
  obtain ⟨hP, hd, ⟨iso⟩⟩ := nonempty_piecesIso (0 : ℚ) 1 edgeSign hσ o
  have hlee : (Matrix.of (rankTwoIncidence (0 : ℚ) 1 D edgeSign hσ)).vecMulLinear =
      leeDifferential D := by
    unfold leeDifferential
    congr
    funext x y
    exact rankTwoIncidence_zero_one hσ x y
  set d := (Matrix.of (rankTwoIncidence (0 : ℚ) 1 D edgeSign hσ)).vecMulLinear
  let f : ↥(LinearMap.ker d ⊓ P i) →ₗ[ℚ] LeeHomology D :=
    (Submodule.mkQ (leeBoundaries D)).comp
      (Submodule.inclusion (show LinearMap.ker d ⊓ P i ≤ leeCycles D from
        inf_le_left.trans_eq (congrArg LinearMap.ker hlee)))
  have hrange : LinearMap.range f = leeHomologyDegree D o i := by
    rw [LinearMap.range_comp, Submodule.range_inclusion]
    refine congrArg (Submodule.map _) (Submodule.ext fun z => ?_)
    show z.1 ∈ LinearMap.ker d ⊓ P i ↔ z.1 ∈ P i
    rw [Submodule.mem_inf, hlee]
    exact and_iff_right z.2
  have hker : LinearMap.ker f =
      ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype := by
    refine Submodule.ext fun z => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    show z.1 ∈ LinearMap.range (leeDifferential D) ↔ z.1 ∈ (P (i - 1)).map d
    rw [← hlee]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun x => if x.height = i - 1 + n then w x else 0,
        (mem_span_basisFun_iff _ _).2 fun x hx => ?_, ?_⟩
      · show x.height - n = i - 1
        by_contra hne
        exact hx (if_neg fun e => hne (by omega))
      · refine (vecMul_indicator (0 : ℚ) 1 edgeSign hσ w (i - 1 + n)).trans (funext fun y => ?_)
        split_ifs with hy
        · exact congrFun hw y
        · by_contra hne
          have := (mem_span_basisFun_iff _ _).1 z.2.2 y (Ne.symm hne)
          exact hy (show y.height = i - 1 + n + 1 by
            have : y.height - n = i := this
            omega)
    · rintro ⟨w, -, hw⟩
      exact ⟨w, hw⟩
  exact ⟨((HomologicalComplex.homologyMapIso iso i).toLinearEquiv.trans
    (ModuleComplex.ofPiecesHomologyEquiv d P hP hd i)).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)))⟩

end RankTwo

end KhovanovB
