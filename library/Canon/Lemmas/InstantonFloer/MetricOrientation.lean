/-
The orientations of the spaces of metrics on a cube, as orientations of vector spaces.
-/
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.LinearAlgebra.FrameOrientation
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis

/-!
# Orientations of the spaces of metrics

The spaces of metrics on a cube are the vector spaces `ℝ^I`.  The signs of their orientations obey
the rule of Kronheimer and Mrowka if and only if the natural identifications `ℝ^(I ∪ J) ≅ ℝ^I × ℝ^J`
preserve the orientations.

## Main results

* `SingularInstanton.isMetricOrientation_iff_congr`
-/

open Module Finset Function

noncomputable section

namespace SingularInstanton

variable {N : ℕ}

/-- The standard orientation of `ℝ^I`: the coordinates in increasing order. -/
def coordinateOrientation (I : Finset (Fin N)) :
    Orientation ℝ (I → ℝ) (Fin (finrank ℝ (I → ℝ))) :=
  ((Pi.basisFun ℝ I).reindex (I.orderIsoOfFin (by simp)).symm.toEquiv).orientation

/-- The natural identification `ℝ^(I ∪ J) ≅ ℝ^I × ℝ^J`. -/
def splitCoordinates {I J K : Finset (Fin N)} (h : Disjoint I J) (hK : I ∪ J = K) :
    (K → ℝ) ≃ₗ[ℝ] (I → ℝ) × (J → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ
    ((Equiv.Finset.union I J h).trans (Equiv.subtypeEquivRight fun i => by rw [hK]))).trans
      (LinearEquiv.sumArrowLequivProdArrow I J ℝ ℝ)

/-- The sign of a permutation that merges two increasing sequences. -/
theorem sign_of_merge {a b m : ℕ} (hm : a + b = m) {x : Fin a → Fin N} {y : Fin b → Fin N}
    (hx : StrictMono x) (hy : StrictMono y) {σ : Equiv.Perm (Fin m)} {z : Fin m → Fin N}
    (hz : StrictMono z) (hσ : ∀ i, z (σ (Fin.cast hm i)) = Fin.append x y i) :
    Equiv.Perm.sign σ = ∏ i, ∏ j, if x i < y j then 1 else -1 := by
  subst hm
  have h (i j : Fin (a + b)) : σ i < σ j ↔ Fin.append x y i < Fin.append x y j := by
    rw [← hσ, ← hσ, hz.lt_iff_lt]
    rfl
  simp only [σ.sign_eq_prod_prod_Iio, h, ← Finset.filter_gt_eq_Iio, Finset.prod_filter]
  have hlt (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j :=
    Fin.lt_def.2 (i.2.trans_le (Nat.le_add_right a j))
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, hx.lt_iff_lt, hy.lt_iff_lt, hlt,
    (hlt _ _).not_gt, if_true, if_false, prod_const_one, mul_one,
    (Fin.strictMono_castAdd b).lt_iff_lt, (Fin.strictMono_natAdd a).lt_iff_lt]
  have h1 (n : ℕ) : ∏ i : Fin n, ∏ j : Fin n, (if j < i then if j < i then 1 else -1 else 1) =
      (1 : ℤˣ) := prod_eq_one fun i _ => prod_eq_one fun j _ => by split_ifs <;> rfl
  simp only [prod_mul_distrib, h1, one_mul, mul_one]
  exact prod_comm

/-- The orientations of a basis in two orders. -/
theorem orientation_reindex_reindex {E ι : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (b : Basis ι ℝ E) (e f : ι ≃ Fin m) :
    (b.reindex e).orientation = Equiv.Perm.sign (f.symm.trans e) • (b.reindex f).orientation := by
  set σ : Equiv.Perm (Fin m) := f.symm.trans e
  have h : b.reindex e = (b.reindex f).reindex σ := by
    ext i
    simp [σ]
  have h' := (b.reindex f).orientation_reindex σ
  rw [h, h', Basis.orientation, Orientation.reindex_apply, smul_rayOfNeZero]
  congr 1
  rw [AlternatingMap.domDomCongr_perm]

/-- The natural identification `ℝ^(I ∪ J) ≅ ℝ^I × ℝ^J` multiplies the standard orientations by `-1`
for each coordinate in `J` that precedes one in `I`. -/
theorem congr_coordinateOrientation {I J K : Finset (Fin N)} (h : Disjoint I J) (hK : I ∪ J = K) :
    Orientation.congr (splitCoordinates h hK) (coordinateOrientation K) =
      (-1 : ℤˣ) ^ (∑ i ∈ I, ((Iio i).filter fun j => j ∈ J).card) •
        (coordinateOrientation I).prod (coordinateOrientation J) := by
  set φ := splitCoordinates h hK
  let P := (Pi.basisFun ℝ I).prod (Pi.basisFun ℝ J)
  let u : I ⊕ J ≃ K :=
    (Equiv.Finset.union I J h).trans (Equiv.subtypeEquivRight fun i => by rw [hK])
  let oI := (I.orderIsoOfFin (k := finrank ℝ (I → ℝ)) (by simp)).symm.toEquiv
  let oJ := (J.orderIsoOfFin (k := finrank ℝ (J → ℝ)) (by simp)).symm.toEquiv
  let oK := (K.orderIsoOfFin (k := finrank ℝ (K → ℝ)) (by simp)).symm.toEquiv
  have hP : (Pi.basisFun ℝ K).map φ = P.reindex u := by
    refine Basis.eq_of_apply_eq fun k => ?_
    obtain ⟨s, rfl⟩ := u.surjective k
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, Pi.basisFun_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · change (Pi.single (u s) 1 : K → ℝ) (u (Sum.inl i)) = _
      rcases s with s | s <;> simp [P, Pi.single_apply, u.injective.eq_iff]
    · change (Pi.single (u s) 1 : K → ℝ) (u (Sum.inr j)) = _
      rcases s with s | s <;> simp [P, Pi.single_apply, u.injective.eq_iff]
  have h1 : Orientation.congr φ (coordinateOrientation K) =
      (P.reindex ((u.trans oK).trans (finCongr φ.finrank_eq))).orientation := by
    rw [coordinateOrientation, Orientation.congr_basis_orientation]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    have := DFunLike.congr_fun hP (oK.symm (Fin.cast φ.finrank_eq.symm i))
    simpa [oK] using this
  have h2 : (coordinateOrientation I).prod (coordinateOrientation J) =
      (P.reindex ((Equiv.sumCongr oI oJ).trans
        (Orientation.finSumFinrankEquiv ℝ (I → ℝ) (J → ℝ)))).orientation := by
    refine (Orientation.prod_basis_orientation _ _).trans (congrArg Basis.orientation ?_)
    refine Basis.eq_of_apply_eq fun i => ?_
    simp only [Basis.reindex_apply, Equiv.symm_trans_apply]
    generalize (Orientation.finSumFinrankEquiv ℝ (I → ℝ) (J → ℝ)).symm i = s
    rcases s with s | s <;> simp [P, Basis.prod_apply, oI, oJ]
  rw [h1, h2, orientation_reindex_reindex P _ ((Equiv.sumCongr oI oJ).trans
    (Orientation.finSumFinrankEquiv ℝ (I → ℝ) (J → ℝ)))]
  congr 1
  rw [sign_of_merge (finrank_prod (R := ℝ) (M := I → ℝ) (M' := J → ℝ)).symm
    (x := fun i => (oI.symm i : Fin N)) (y := fun j => (oJ.symm j : Fin N))
    (z := fun k => (oK.symm (Fin.cast φ.finrank_eq.symm k) : Fin N))]
  · rw [oI.symm.prod_comp fun i : I => ∏ j, if (i : Fin N) < oJ.symm j then (1 : ℤˣ) else -1,
      ← prod_pow_eq_pow_sum, ← prod_coe_sort I]
    refine prod_congr rfl fun i _ => ?_
    rw [oJ.symm.prod_comp fun j : J => if (i : Fin N) < j then (1 : ℤˣ) else -1,
      prod_coe_sort J fun j => if (i : Fin N) < j then (1 : ℤˣ) else -1, prod_ite,
      prod_const_one, one_mul, prod_const]
    congr 2
    ext j
    have hij (hj : j ∈ J) : j ≠ i := fun hji => disjoint_left.1 h i.2 (hji ▸ hj)
    simp only [mem_filter, mem_Iio, not_lt]
    exact ⟨fun hj => ⟨hj.2.lt_of_ne (hij hj.1), hj.1⟩, fun hj => ⟨hj.2, hj.1.le⟩⟩
  · exact fun a b hab => (I.orderIsoOfFin _).strictMono hab
  · exact fun a b hab => (J.orderIsoOfFin _).strictMono hab
  · exact fun a b hab => (K.orderIsoOfFin _).strictMono hab
  · intro i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rcases s with s | s <;> simp [Orientation.finSumFinrankEquiv, u]

/-- The metrics of a cube with diagonal from `u` to `v` have no coordinate in common with those of a
cube with diagonal from `v` to `w`. -/
theorem disjoint_differing {w v u : Fin N → Fin 2} (hvw : v ≤ w) (huv : u ≤ v) :
    Disjoint (differing w v) (differing v u) := by
  refine disjoint_left.2 fun i hi hj => ?_
  have h (a b c : Fin 2) : b ≤ a → c ≤ b → a ≠ b → b ≠ c → False := by decide +revert
  exact h _ _ _ (hvw i) (huv i) (mem_filter.1 hi).2 (mem_filter.1 hj).2

/-- The coordinates of the metrics of two adjacent cubes are those of the cube they span. -/
theorem differing_union_differing {w v u : Fin N → Fin 2} (hvw : v ≤ w) (huv : u ≤ v) :
    differing w v ∪ differing v u = differing w u := by
  ext i
  have h (a b c : Fin 2) : b ≤ a → c ≤ b → (a ≠ b ∨ b ≠ c ↔ a ≠ c) := by decide +revert
  simpa [differing] using h _ _ _ (hvw i) (huv i)

/-- Signs are orientations of the spaces of metrics in the sense of Kronheimer and Mrowka if and
only if those of the edges are the explicit ones and the natural identifications
`G_wu ≅ G_wv × G_vu` preserve the orientations. -/
theorem isMetricOrientation_iff_congr {η : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤˣ} :
    IsMetricOrientation (fun v u => (η v u : ℤ)) ↔
      (∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 →
        η (update u i 1) u = (-1) ^ (∑ l ∈ Iio i, (update u i 1 l : ℕ))) ∧
      ∀ (w v u : Fin N → Fin 2) (hvw : v < w) (huv : u < v),
        Orientation.congr (splitCoordinates (disjoint_differing hvw.le huv.le)
            (differing_union_differing hvw.le huv.le))
          (η w u • coordinateOrientation (differing w u)) =
        (η w v • coordinateOrientation (differing w v)).prod
          (η v u • coordinateOrientation (differing v u)) := by
  have hprod {I J : Finset (Fin N)} (σ τ : ℤˣ) :
      (σ • coordinateOrientation I).prod (τ • coordinateOrientation J) =
        (σ * τ) • (coordinateOrientation I).prod (coordinateOrientation J) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      simp [Module.Ray.neg_one_intUnits_smul, Orientation.prod_neg_left,
        Orientation.prod_neg_right, Orientation.neg_neg_eq]
  have hcongr {I J K : Finset (Fin N)} (h : Disjoint I J) (hK : I ∪ J = K) (σ : ℤˣ) :
      Orientation.congr (splitCoordinates h hK) (σ • coordinateOrientation K) =
        σ • Orientation.congr (splitCoordinates h hK) (coordinateOrientation K) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [Module.Ray.neg_one_intUnits_smul, Orientation.congr_neg]
  refine and_congr (forall₃_congr fun u i _ => ?_)
    (forall₃_congr fun w v u => forall₂_congr fun hvw huv => ?_)
  · rw [Units.ext_iff]
    push_cast
    rfl
  · rw [hcongr, congr_coordinateOrientation, hprod, smul_smul, Module.Ray.intUnits_smul_left_inj,
      ← eq_mul_inv_iff_mul_eq, Int.units_inv_eq_self, Units.ext_iff]
    push_cast
    rfl

end SingularInstanton

end
