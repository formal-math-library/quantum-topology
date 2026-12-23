import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.StrictTensor
import Canon.Lemmas.DerivedGeometry.SingularSupport.PairTensorSupport

/-!
# Products of classes of degree zero

A map out of the tensor product of two semifree modules multiplies classes of degree zero,
bilinearly over the classes of degree zero of the algebra.

## Main results

* `DerivedGeometry.pairZero`, `DerivedGeometry.exists_homologyZeroProduct`: the product, of elements
  and of classes.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N P : SemifreeModule R.1.obj}

/-- A pair of homogeneous elements, as a tuple. -/
def pairHomog (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    ∀ c : Fin 2, ((pairTuple M N).obj c).toDGModule.Homog :=
  Fin.cases x (Fin.cases y fun c => c.elim0)

/-- Replacing the first member of a pair. -/
theorem slot_pairHomog_zero (x x' : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    DGModule.slot (pairHomog x y) (0 : Fin 2) x' = pairHomog x' y := by
  funext c
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (by decide) _ _

/-- Replacing the second member of a pair. -/
theorem slot_pairHomog_one (x : M.toDGModule.Homog) (y y' : N.toDGModule.Homog) :
    DGModule.slot (pairHomog x y) (1 : Fin 2) y' = pairHomog x y' := by
  funext c
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · exact Function.update_of_ne (by decide) _ _
  · exact Function.update_self _ _ _

variable (G : (pairTensor M N).toDGModule ⟶ P.toDGModule)

/-- The product of two homogeneous elements along a map out of the tensor product. -/
def pairZero (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) : P.toDGModule.carrier :=
  G.toLinearMap ((semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).toFun
    (pairHomog x y))

variable {G}

/-- The product adds degrees. -/
theorem pairZero_mem (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    pairZero G x y ∈ P.toDGModule.deg (x.degree + y.degree) := by
  have h := G.map_mem ((semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).mem'
    (pairHomog x y))
  rwa [Fin.sum_univ_two] at h

/-- The product is additive in the first element. -/
theorem pairZero_add_left {n : ℤ} (u v : M.toDGModule.carrier) (hu : u ∈ M.toDGModule.deg n)
    (hv : v ∈ M.toDGModule.deg n) (y : N.toDGModule.Homog) :
    pairZero G ⟨n, u + v, add_mem hu hv⟩ y =
      pairZero G ⟨n, u, hu⟩ y + pairZero G ⟨n, v, hv⟩ y := by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_add'
    (Finset.mem_univ (0 : Fin 2)) (pairHomog ⟨n, u, hu⟩ y) u v hu hv
  unfold pairZero
  rw [← slot_pairHomog_zero ⟨n, u, hu⟩ ⟨n, u + v, add_mem hu hv⟩ y,
    ← slot_pairHomog_zero ⟨n, u, hu⟩ ⟨n, v, hv⟩ y]
  refine (congrArg G.toLinearMap h).trans ((map_add G.toLinearMap _ _).trans ?_)
  exact congrArg (fun t => G.toLinearMap ((semifreeTensorMap _ _ _).toFun t) + _)
    (slot_pairHomog_zero _ _ _)

/-- The product is additive in the second element. -/
theorem pairZero_add_right {n : ℤ} (x : M.toDGModule.Homog) (u v : N.toDGModule.carrier)
    (hu : u ∈ N.toDGModule.deg n) (hv : v ∈ N.toDGModule.deg n) :
    pairZero G x ⟨n, u + v, add_mem hu hv⟩ =
      pairZero G x ⟨n, u, hu⟩ + pairZero G x ⟨n, v, hv⟩ := by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_add'
    (Finset.mem_univ (1 : Fin 2)) (pairHomog x ⟨n, u, hu⟩) u v hu hv
  unfold pairZero
  rw [← slot_pairHomog_one x ⟨n, u, hu⟩ ⟨n, u + v, add_mem hu hv⟩,
    ← slot_pairHomog_one x ⟨n, u, hu⟩ ⟨n, v, hv⟩]
  refine (congrArg G.toLinearMap h).trans ((map_add G.toLinearMap _ _).trans ?_)
  exact congrArg (fun t => G.toLinearMap ((semifreeTensorMap _ _ _).toFun t) + _)
    (slot_pairHomog_one _ _ _)

/-- A scalar of degree zero on the first element comes out. -/
theorem pairZero_smul_left {a : R.1.obj.carrier} (ha : a ∈ R.1.obj.deg 0)
    (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    pairZero G (x.smul a ha) y = a • pairZero G x y := by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_smul'
    (Finset.mem_univ (0 : Fin 2)) (pairHomog x y) a ha
  refine (congrArg (fun t => G.toLinearMap ((semifreeTensorMap _ _ _).toFun t))
    (slot_pairHomog_zero _ _ _).symm).trans ((congrArg G.toLinearMap h).trans ?_)
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  exact map_smul G.toLinearMap a _

/-- A scalar of degree zero on the second element comes out. -/
theorem pairZero_smul_right {a : R.1.obj.carrier} (ha : a ∈ R.1.obj.deg 0)
    (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    pairZero G x (y.smul a ha) = a • pairZero G x y := by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_smul'
    (Finset.mem_univ (1 : Fin 2)) (pairHomog x y) a ha
  refine (congrArg (fun t => G.toLinearMap ((semifreeTensorMap _ _ _).toFun t))
    (slot_pairHomog_one _ _ _).symm).trans ((congrArg G.toLinearMap h).trans ?_)
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  exact map_smul G.toLinearMap a _

/-- The differential of a product. -/
theorem d_pairZero (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    P.toDGModule.d (pairZero G x y) = pairZero G x.boundary y +
      ((x.degree).negOnePow : ℤ) • pairZero G x y.boundary := by
  refine (G.map_d _).symm.trans ((congrArg G.toLinearMap
    (((semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).d_apply' _).trans
      (Fin.sum_univ_two _))).trans ((map_add G.toLinearMap _ _).trans ?_))
  refine congrArg₂ (· + ·) ((map_zsmul G.toLinearMap _ _).trans ?_)
    ((map_zsmul G.toLinearMap _ _).trans ?_)
  · refine Eq.trans ?_ (one_smul ℤ _)
    exact congrArg₂ (· • ·) (by simp [Koszul.before])
      (congrArg (fun t => G.toLinearMap ((semifreeTensorMap _ _ _).toFun t))
        (slot_pairHomog_zero _ _ _))
  · exact congrArg₂ (· • ·) (by simp [Koszul.before]; rfl)
      (congrArg (fun t => G.toLinearMap ((semifreeTensorMap _ _ _).toFun t))
        (slot_pairHomog_one _ _ _))

/-- A product with a zero member on the left is zero. -/
theorem pairZero_zero_left (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) (h : x.val = 0) :
    pairZero G x y = 0 :=
  (congrArg G.toLinearMap (MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (0 : Fin 2)) _ h)).trans
    (map_zero G.toLinearMap)

/-- A product with a zero member on the right is zero. -/
theorem pairZero_zero_right (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) (h : y.val = 0) :
    pairZero G x y = 0 :=
  (congrArg G.toLinearMap (MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (1 : Fin 2)) _ h)).trans
    (map_zero G.toLinearMap)

variable (G)

/-- The product of two cycles of degree zero. -/
def cyclesZeroProduct : M.toDGModule.cycles 0 →+ N.toDGModule.cycles 0 →+ P.toDGModule.cycles 0 :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun y => ⟨pairZero G ⟨0, x.1, x.2.1⟩ ⟨0, y.1, y.2.1⟩, by
        refine ⟨by simpa using pairZero_mem (G := G) ⟨0, x.1, x.2.1⟩ ⟨0, y.1, y.2.1⟩, ?_⟩
        have hx : M.toDGModule.d x.1 = 0 := x.2.2
        have hy : N.toDGModule.d y.1 = 0 := y.2.2
        show P.toDGModule.d _ = 0
        rw [d_pairZero, pairZero_zero_left _ _ hx, pairZero_zero_right _ _ hy, smul_zero,
          add_zero]⟩)
      fun y y' => Subtype.ext (pairZero_add_right _ y.1 y'.1 y.2.1 y'.2.1))
    fun x x' => AddMonoidHom.ext fun y =>
      Subtype.ext (pairZero_add_left x.1 x'.1 x.2.1 x'.2.1 _)

/-- **The product of two classes of degree zero.** -/
theorem exists_homologyZeroProduct :
    ∃ μ : M.toDGModule.homology 0 →ₗ[CommDGAlgCat.zeroHomology R.1]
        N.toDGModule.homology 0 →ₗ[CommDGAlgCat.zeroHomology R.1] P.toDGModule.homology 0,
      ∀ x y, μ (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
        QuotientAddGroup.mk (cyclesZeroProduct G x y) := by
  let pr : M.toDGModule.cycles 0 → (N.toDGModule.cycles 0 →+ P.toDGModule.homology 0) := fun x =>
    (QuotientAddGroup.mk' ((P.toDGModule.boundaries 0).addSubgroupOf (P.toDGModule.cycles 0))).comp
      (cyclesZeroProduct G x)
  have hr : ∀ x (y : N.toDGModule.cycles 0), y.1 ∈ N.toDGModule.boundaries 0 → pr x y = 0 := by
    rintro x y ⟨w, hw, hwy⟩
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2
      ⟨pairZero G ⟨0, x.1, x.2.1⟩ ⟨0 + 1, w, hw⟩,
        by simpa using pairZero_mem (G := G) ⟨0, x.1, x.2.1⟩ ⟨0 + 1, w, hw⟩, ?_⟩)
    have hx : M.toDGModule.d x.1 = 0 := x.2.2
    refine (d_pairZero _ _).trans ?_
    rw [pairZero_zero_left _ _ hx, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
    exact congrArg (pairZero G _) (DGModule.Homog.ext (by simp [DGModule.Homog.boundary]) hwy)
  have hl : ∀ (x : M.toDGModule.cycles 0) y, x.1 ∈ M.toDGModule.boundaries 0 → pr x y = 0 := by
    rintro x y ⟨w, hw, hwx⟩
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2
      ⟨pairZero G ⟨0 + 1, w, hw⟩ ⟨0, y.1, y.2.1⟩,
        by simpa using pairZero_mem (G := G) ⟨0 + 1, w, hw⟩ ⟨0, y.1, y.2.1⟩, ?_⟩)
    have hy : N.toDGModule.d y.1 = 0 := y.2.2
    refine (d_pairZero _ _).trans ?_
    rw [pairZero_zero_right (G := G) (⟨0 + 1, w, hw⟩ : M.toDGModule.Homog)
      (DGModule.Homog.boundary ⟨0, y.1, y.2.1⟩) hy, smul_zero, add_zero]
    exact congrArg (fun t => pairZero G t _)
      (DGModule.Homog.ext (by simp [DGModule.Homog.boundary]) hwx)
  let p₁ : M.toDGModule.cycles 0 →+ (N.toDGModule.homology 0 →+ P.toDGModule.homology 0) :=
    AddMonoidHom.mk' (fun x => QuotientAddGroup.lift _ (pr x) fun y hy =>
        hr x y (AddSubgroup.mem_addSubgroupOf.1 hy))
      fun x x' => AddMonoidHom.ext fun c => by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
        exact congrArg QuotientAddGroup.mk
          (DFunLike.congr_fun (map_add (cyclesZeroProduct G) x x') y)
  let p₂ : M.toDGModule.homology 0 →+ (N.toDGModule.homology 0 →+ P.toDGModule.homology 0) :=
    QuotientAddGroup.lift _ p₁ fun x hx => AddMonoidHom.ext fun c => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact hl x y (AddSubgroup.mem_addSubgroupOf.1 hx)
  refine ⟨LinearMap.mk₂ _ (fun c c' => p₂ c c')
    (fun c₁ c₂ c' => by simp) (fun r c c' => ?_) (fun c c₁ c₂ => by simp) (fun r c c' => ?_),
      fun x y => rfl⟩
  all_goals
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c'
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  · refine Eq.trans ?_ (pairZero_smul_left a.2.1 ⟨0, x.1, x.2.1⟩ ⟨0, y.1, y.2.1⟩)
    exact congrArg (fun t => pairZero G t _) (DGModule.Homog.ext (zero_add _).symm rfl)
  · refine Eq.trans ?_ (pairZero_smul_right a.2.1 ⟨0, x.1, x.2.1⟩ ⟨0, y.1, y.2.1⟩)
    exact congrArg (pairZero G _) (DGModule.Homog.ext (zero_add _).symm rfl)

end DerivedGeometry

end
