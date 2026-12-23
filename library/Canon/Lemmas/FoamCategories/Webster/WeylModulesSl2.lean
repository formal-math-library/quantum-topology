import Canon.KLR.CupCap
import Canon.Lemmas.QuantumGroup.LusztigRep.WeylBasis
import Canon.QuantumGroup.LusztigRepRibbon

/-!
# The Weyl modules of `SL₂` with their extremal vectors

For each weight `μ ≥ 0` the free module with basis `e_0, …, e_n`, `n = μ`, in the coordinates of
the simply connected root datum of type `A₁`, the vector `e_0` of highest weight that generates
it, and the coordinate of `e_n`, which is `1` on `F^(n) e_0` and zero on the weight spaces other
than that of the lowest weight.
-/

open scoped LaurentPolynomial

noncomputable section

namespace FoamCat.Webster

open KLR.CupCap QuantumGroup

variable (hC : (CartanDatum.typeA 1).IsFiniteType) (hN : (CartanDatum.typeA 1).IsNormalized)
  (q : ℤ[T;T⁻¹]ˣ) (μ : Fin 1 → ℕ)

/-- The Weyl module of highest weight `μ`, free of rank `μ + 1`. -/
def sl2WeylModule :
    FreeLusztigRep (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN) ℤ[T;T⁻¹] q :=
  ⟨LusztigRep.weyl (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN) ℤ[T;T⁻¹] q
      (fun i => (μ i : ℤ)) (μ 0) rfl,
    inferInstanceAs (Module.Finite ℤ[T;T⁻¹] (Fin (μ 0 + 1) → ℤ[T;T⁻¹])),
    inferInstanceAs (Module.Free ℤ[T;T⁻¹] (Fin (μ 0 + 1) → ℤ[T;T⁻¹]))⟩

/-- The vector `e_0`. -/
def sl2WeylVec : (sl2WeylModule hC hN q μ).obj.V :=
  (Pi.single 0 1 : Fin (μ 0 + 1) → ℤ[T;T⁻¹])

/-- The coordinate of the last basis vector. -/
def sl2WeylDual : Module.Dual ℤ[T;T⁻¹] (sl2WeylModule hC hN q μ).obj.V :=
  (LinearMap.proj (Fin.last (μ 0)) : (Fin (μ 0 + 1) → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])

/-- The vector `e_0` is not zero. -/
theorem sl2WeylVec_ne_zero : sl2WeylVec hC hN q μ ≠ 0 := fun h =>
  one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin (μ 0 + 1) => ℤ[T;T⁻¹]) 0 1).symm.trans
    (congrFun h 0))

/-- The vector `e_0` has the weight `μ`. -/
theorem sl2WeylVec_mem :
    sl2WeylVec hC hN q μ ∈ (sl2WeylModule hC hN q μ).obj.weight fun i => (μ i : ℤ) := by
  have h := (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).single_mem_weylDegree
    ℤ[T;T⁻¹] (fun i => (μ i : ℤ)) (μ 0) 0 1
  rwa [Fin.val_zero, zero_smul, sub_zero] at h

/-- The divided powers of `E` kill `e_0`. -/
theorem sl2Weyl_E_vec (i : Fin 1) (n : ℕ) (hn : n ≠ 0) :
    (sl2WeylModule hC hN q μ).obj.ρ
      (RestrictedUq.E (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).latticeDatum
        ℤ[T;T⁻¹] q i n) (sl2WeylVec hC hN q μ) = 0 :=
  LusztigRep.weyl_E_single_eq_zero _ _ q _ (μ 0) rfl i n 0 (Nat.pos_of_ne_zero hn)

/-- `F^(j) e_0 = e_j`. -/
theorem sl2Weyl_F_vec (j : Fin (μ 0 + 1)) :
    (sl2WeylModule hC hN q μ).obj.ρ
      (RestrictedUq.F (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).latticeDatum
        ℤ[T;T⁻¹] q 0 j) (sl2WeylVec hC hN q μ) =
      (Pi.single j 1 : Fin (μ 0 + 1) → ℤ[T;T⁻¹]) := by
  refine (LusztigRep.weyl_F_single _ _ q _ (μ 0) rfl 0 j j 0 (Nat.zero_add _).symm).trans ?_
  rw [qBinomial_self, one_smul]

/-- The vector `e_0` generates the module. -/
theorem sl2WeylVec_generated :
    Function.Surjective fun a => (sl2WeylModule hC hN q μ).obj.ρ a (sl2WeylVec hC hN q μ) := by
  intro v
  refine ⟨∑ j : Fin (μ 0 + 1), (v : Fin (μ 0 + 1) → ℤ[T;T⁻¹]) j •
    RestrictedUq.F (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).latticeDatum
      ℤ[T;T⁻¹] q 0 j, ?_⟩
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sl2Weyl_F_vec]
  exact (pi_eq_sum_univ' (v : Fin (μ 0 + 1) → ℤ[T;T⁻¹])).symm

/-- The last coordinate is `1` on `F^(μ) e_0`. -/
theorem sl2WeylDual_F_vec :
    sl2WeylDual hC hN q μ ((sl2WeylModule hC hN q μ).obj.ρ
      (RestrictedUq.F (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).latticeDatum
        ℤ[T;T⁻¹] q 0 (μ 0)) (sl2WeylVec hC hN q μ)) = 1 :=
  (congrArg (fun v => sl2WeylDual hC hN q μ v) (sl2Weyl_F_vec hC hN q μ (Fin.last _))).trans
    (Pi.single_eq_same _ _)

/-- The last coordinate vanishes on the weight spaces other than that of the weight `-μ*`. -/
theorem sl2WeylDual_eq_zero (x : Fin 1 → ℤ)
    (hx : x ≠ fun i => -(dualWeight (CartanDatum.typeA 1) [0] μ i : ℤ))
    (v : (sl2WeylModule hC hN q μ).obj.V) (hv : v ∈ (sl2WeylModule hC hN q μ).obj.weight x) :
    sl2WeylDual hC hN q μ v = 0 := by
  refine hv (Fin.last _) fun h => hx ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [← h]
  show (μ 0 : ℤ) - ((Fin.last (μ 0) : ℕ) • fun i => (CartanDatum.typeA 1).cartan i 0) 0 = _
  simp only [Pi.smul_apply, Fin.val_last, nsmul_eq_mul, dualWeight, List.foldl_cons,
    List.foldl_nil, CartanDatum.simpleReflection, CartanDatum.simpleRoot, Pi.sub_apply,
    CartanDatum.cartan_diag, smul_eq_mul]
  omega

end FoamCat.Webster
