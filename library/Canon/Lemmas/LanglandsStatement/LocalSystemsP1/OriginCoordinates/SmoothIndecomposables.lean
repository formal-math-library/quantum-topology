import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DG.GroundHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.PointContraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Smooth.Flat

/-!
# The indecomposables of a resolution of a smooth algebra at a rational point

Let `H` be a smooth algebra over a field of characteristic zero, `εH : H → k` a point and
`f₁, …, fₙ` elements of its maximal ideal `m` whose classes are a basis of `m/m²`. The tests of
positive degree of the semifree resolution of `H` are null, so its indecomposables at the point
have no homology in positive degrees, and in degree zero they are `m/m²`. So they contract onto
any lifts of the `fᵢ`.

## Main results

* `CommDGAlgCat.NullTests.comp`: nullity passes to a further augmentation.
* `CommDGAlgCat.exists_sub_d_mem_pointDecomposables`: null tests and indecomposable cycles.
* `DerivedGeometry.isFlatMap_resolution_incl`: the resolution is flat over the ground field.
* `DerivedGeometry.exists_pointContraction_resolution`: the contraction.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry

noncomputable section

/-- A map between free modules of rank one that is the ring map in coordinates is a base
change. -/
theorem LinearMap.isSemilinearBaseChange_of_linearEquiv {A B M N : Type*} [CommRing A]
    [CommRing B] {φ : A →+* B} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (eM : A ≃ₗ[A] M) (eN : B ≃ₗ[B] N) (g : M →ₛₗ[φ] N) (h : ∀ a, g (eM a) = eN (φ a)) :
    g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (IsBaseChange.iff_of_equiv_comm eM eN (LinearMap.ext h)).1 (IsBaseChange.linearMap A B)

namespace CommDGAlgCat

variable {k : Type u}

/-- Nullity of tests passes to a further augmentation. -/
theorem NullTests.comp [CommRing k] {R B : CommDGAlgCat.{u} k} {φ : R ⟶ B} {T T' : Type u}
    [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {ε : B.obj.carrier →ₐ[k] T} {j : ℤ}
    (h : NullTests φ ε j) (χ : T →ₐ[k] T') : NullTests φ (χ.comp ε) j := by
  intro N _ _ _ _ D hD hDd
  let : Module T N := Module.compHom N χ.toRingHom
  have : IsScalarTower k T N := IsScalarTower.of_algebraMap_smul fun c x => by
    show χ (algebraMap k T c) • x = c • x
    rw [AlgHom.commutes, algebraMap_smul]
  obtain ⟨w, hw, hDw⟩ := h N D ⟨hD.eq_zero_of_ne, hD.map_image, hD.leibniz⟩ hDd
  exact ⟨w, ⟨hw.eq_zero_of_ne, hw.map_image, hw.leibniz⟩, hDw⟩

/-- Null tests at a point over a field: an indecomposable cycle is an indecomposable boundary. -/
theorem exists_sub_d_mem_pointDecomposables [Field k] {G R : CommDGAlgCat.{u} k} {φ : G ⟶ R}
    {ε : R.obj.carrier →ₐ[k] k} (hε : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ R.obj.deg n, ε x = 0)
    (hφ : ∀ r, φ.hom.toAlgHom r ∈ pointDecomposables R ε) {m : ℤ} (hn : NullTests φ ε m)
    {x : R.obj.carrier} (hx : x ∈ R.obj.deg m) (hdx : R.obj.d x ∈ pointDecomposables R ε) :
    ∃ y ∈ R.obj.deg (m + 1), x - R.obj.d y ∈ pointDecomposables R ε := by
  classical
  suffices h : x ∈ pointDecomposables R ε ⊔ (R.obj.deg (m + 1)).map R.obj.d by
    obtain ⟨a, ha, -, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨y, hy, by rwa [add_sub_cancel_right]⟩
  by_contra hxW
  obtain ⟨l, hlx, hlW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxW inferInstance
  have hl : ∀ w ∈ pointDecomposables R ε ⊔ (R.obj.deg (m + 1)).map R.obj.d, l w = 0 :=
    fun w hw => (Submodule.mem_bot k).1 (hlW ▸ Submodule.mem_map_of_mem hw)
  let D : R.obj.carrier →ₗ[k] k :=
    l ∘ₗ (R.obj.deg m).subtype ∘ₗ DirectSum.component k ℤ (fun i => R.obj.deg i) m ∘ₗ
      (decomposeLinearEquiv R.obj.deg).toLinearMap
  have hD : ∀ z, D z = l (decompose R.obj.deg z m : R.obj.carrier) := fun z => rfl
  have hDN : ∀ z ∈ pointDecomposables R ε, D z = 0 := fun z hz =>
    hl _ (Submodule.mem_sup_left (decompose_mem_pointDecomposables hz m))
  have hDd : ∀ z, D (R.obj.d z) = 0 := fun z => by
    rw [hD, show (decompose R.obj.deg (R.obj.d z) m : R.obj.carrier) =
      R.obj.d (decompose R.obj.deg z (m + 1) : R.obj.carrier) by
        rw [d_decompose, add_sub_cancel_right]]
    exact hl _ (Submodule.mem_sup_right
      (Submodule.mem_map_of_mem (decompose R.obj.deg z (m + 1)).2))
  have hDder : IsDerivationInto φ ε D m :=
    ⟨fun i hi z hz => by rw [hD, decompose_of_mem_ne _ hz hi, map_zero],
      fun r => hDN _ (hφ r), map_mul_of_pointDecomposables hε D hDN⟩
  obtain ⟨w, hw, hDw⟩ := hn k D hDder hDd
  have hw₁ : w 1 = 0 := by
    simpa using congrArg (fun t : k => t) (hw.leibniz 1 1)
  have hwN : w (R.obj.d x) = 0 :=
    map_eq_zero_of_mem_pointDecomposables w hw₁
      (fun a b ha hb => by rw [hw.leibniz, ha, hb, zero_smul, zero_smul, add_zero]) hdx
  exact hlx (by rw [← decompose_of_mem_same R.obj.deg hx, ← hD, hDw, hwN])

set_option synthInstance.maxHeartbeats 100000 in
/-- A map that is flat on `H₀`, between algebras whose homology is in degree zero, is flat. -/
theorem isFlatMap_of_flat_mapZeroHomology [CommRing k] {A B : CommDGAlgCat.{u} k} (i : A ⟶ B)
    (hi : (mapZeroHomology i).toRingHom.Flat)
    (hA : ∀ q : ℤ, q ≠ 0 → ∀ z : homogeneousCycles A q, z.1 ∈ homogeneousBoundaries A q)
    (hB : ∀ q : ℤ, q ≠ 0 → ∀ z : homogeneousCycles B q, z.1 ∈ homogeneousBoundaries B q) :
    IsFlatMap i := by
  obtain ⟨eA, heA⟩ := exists_zeroHomologyEquiv A
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv B
  have hmap : homologyZeroMap i =
      eB.toRingHom.comp ((mapZeroHomology i).toRingHom.comp eA.symm.toRingHom) := by
    refine RingHom.ext fun c => ?_
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
    rw [homologyZeroMap_zeroCycleClass, RingHom.comp_apply, RingHom.comp_apply,
      show eA.symm.toRingHom (zeroCycleClass A c) = A.toZeroHomology c from
        eA.symm_apply_eq.2 (heA c).symm]
    exact (heB _).symm
  refine ⟨?_, fun q => ?_⟩
  · rw [hmap]
    exact ((RingHom.Flat.of_bijective (f := eA.symm.toRingHom) eA.symm.bijective).comp hi).comp
      (RingHom.Flat.of_bijective (f := eB.toRingHom) eB.bijective)
  rcases eq_or_ne q 0 with rfl | hq
  · let e : ∀ C : CommDGAlgCat.{u} k, C.homologyZero ≃ₗ[C.homologyZero] C.homologyModule 0 :=
      fun C =>
        { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact LinearMap.isSemilinearBaseChange_of_linearEquiv (e A) (e B) (homologyModuleMap i 0)
      fun _ => rfl
  · have : Subsingleton (A.homologyModule q) := subsingleton_of_forall_eq 0 fun z => by
      obtain ⟨c, rfl⟩ := toHomologyModule_surjective q z
      exact (toHomologyModule_eq_zero_iff c).2 (hA q hq c)
    have : Subsingleton (B.homologyModule q) := subsingleton_of_forall_eq 0 fun z => by
      obtain ⟨c, rfl⟩ := toHomologyModule_surjective q z
      exact (toHomologyModule_eq_zero_iff c).2 (hB q hq c)
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat CellExtension

variable {k : Type u} [Field k] [Algebra ℚ k] (H : Type u) [CommRing H] [Algebra k H]

/-- Elements of `H` outside degree zero vanish, so the resolution projection kills them. -/
theorem resolutionProj_eq_zero {m : ℤ} (hm : m ≠ 0)
    {x : (semifreeResolution (ofAlgebra k H)).obj.carrier}
    (hx : x ∈ (semifreeResolution (ofAlgebra k H)).obj.deg m) :
    (resolutionProj (ofAlgebra k H)).hom.toAlgHom x = 0 :=
  eq_zero_of_mem_degreeZeroDeg hm ((resolutionProj (ofAlgebra k H)).hom.map_mem hx)

/-- The projection kills boundaries. -/
theorem resolutionProj_d (x : (semifreeResolution (ofAlgebra k H)).obj.carrier) :
    (resolutionProj (ofAlgebra k H)).hom.toAlgHom
      ((semifreeResolution (ofAlgebra k H)).obj.d x) = 0 :=
  ((resolutionProj (ofAlgebra k H)).hom.map_d x).trans rfl

/-- Elements of negative degree of the resolution vanish. -/
theorem eq_zero_of_neg_resolution {m : ℤ} (hm : m < 0)
    {x : (semifreeResolution (ofAlgebra k H)).obj.carrier}
    (hx : x ∈ (semifreeResolution (ofAlgebra k H)).obj.deg m) : x = 0 := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree
    (isSemifree_semifreeResolution (ofAlgebra k H))
  exact G.eq_zero_of_neg hm hx

/-- Every element of `H` lifts to degree zero of the resolution. -/
theorem exists_degreeZero_resolutionProj_eq (a : H) :
    ∃ x ∈ (semifreeResolution (ofAlgebra k H)).obj.deg 0,
      (resolutionProj (ofAlgebra k H)).hom.toAlgHom x = a := by
  obtain ⟨x, hx, e⟩ := Factorization.exists_proj_eq (fromGround (ofAlgebra k H))
    (fun m hm b hb => eq_zero_of_mem_degreeZeroDeg hm.ne hb) 0 a (mem_degreeZeroDeg_zero a)
  exact ⟨x, hx, e⟩

/-- A cycle of the resolution killed by the projection bounds in its degree. -/
theorem exists_d_eq_of_resolutionProj_eq_zero {m : ℤ}
    {x : (semifreeResolution (ofAlgebra k H)).obj.carrier}
    (hx : x ∈ (semifreeResolution (ofAlgebra k H)).obj.deg m)
    (hπ : (resolutionProj (ofAlgebra k H)).hom.toAlgHom x = 0)
    (hdx : (semifreeResolution (ofAlgebra k H)).obj.d x = 0) :
    ∃ y ∈ (semifreeResolution (ofAlgebra k H)).obj.deg (m + 1),
      (semifreeResolution (ofAlgebra k H)).obj.d y = x := by
  obtain ⟨c, -, hc⟩ := resolutionProj_exists_primitive (ofAlgebra k H) x hπ hdx
  exact ⟨_, (decompose (semifreeResolution (ofAlgebra k H)).obj.deg c (m + 1)).2, by
    rw [d_decompose, hc, add_sub_cancel_right, decompose_of_mem_same _ hx]⟩

/-- The map from `H₀` of the resolution to `H`. -/
def zeroHomologyProj : (semifreeResolution (ofAlgebra k H)).zeroHomology →ₐ[k] H :=
  Ideal.Quotient.liftₐ (zeroBoundaries (semifreeResolution (ofAlgebra k H)))
    ((resolutionProj (ofAlgebra k H)).hom.toAlgHom.comp
      (zeroCycles (semifreeResolution (ofAlgebra k H))).val)
    fun z ⟨y, _, hy⟩ => by
      show (resolutionProj (ofAlgebra k H)).hom.toAlgHom z.1 = 0
      rw [← hy]
      exact resolutionProj_d H y

/-- `H₀` of the resolution is `H`. -/
theorem bijective_zeroHomologyProj : Function.Bijective (zeroHomologyProj (k := k) H) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun a => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨y, hy, e⟩ := exists_d_eq_of_resolutionProj_eq_zero H z.2.1 ht z.2.2
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨y, by simpa using hy, e⟩
  · obtain ⟨x, hx, e⟩ := exists_degreeZero_resolutionProj_eq (k := k) H a
    exact ⟨toZeroHomology _ ⟨x, hx, eq_zero_of_neg_resolution H (by omega)
      ((semifreeResolution (ofAlgebra k H)).obj.d_mem hx)⟩, e⟩

/-- The map on `H₀` of the inclusion of the ground field into the resolution is smooth. -/
theorem smooth_mapZeroHomology_resolution_incl [Algebra.Smooth k H] :
    (mapZeroHomology
      (Factorization.extension (fromGround (ofAlgebra k H))).incl).toRingHom.Smooth := by
  let eG := RingEquiv.ofBijective (algebraMap k (groundAlgebra k).zeroHomology)
    bijective_algebraMap_zeroHomology_groundAlgebra
  let eR := (AlgEquiv.ofBijective (zeroHomologyProj (k := k) H)
    (bijective_zeroHomologyProj H)).symm.toRingEquiv
  have e : (mapZeroHomology (Factorization.extension (fromGround (ofAlgebra k H))).incl).toRingHom =
      eR.toRingHom.comp ((algebraMap k H).comp eG.symm.toRingHom) := by
    refine RingHom.ext fun t => ?_
    obtain ⟨c, rfl⟩ := eG.surjective t
    refine ((mapZeroHomology _).commutes c).trans ?_
    show _ = eR (algebraMap k H (eG.symm (eG c)))
    rw [eG.symm_apply_apply]
    exact ((AlgEquiv.ofBijective (zeroHomologyProj (k := k) H)
      (bijective_zeroHomologyProj H)).symm.commutes c).symm
  rw [e]
  exact ((RingHom.Smooth.of_bijective (f := eG.symm.toRingHom) eG.symm.bijective).comp
    (RingHom.smooth_algebraMap.2 inferInstance)).comp
      (RingHom.Smooth.of_bijective (f := eR.toRingHom) eR.bijective)

/-- **The resolution of a smooth algebra is flat over the ground field.** -/
theorem isFlatMap_resolution_incl [Algebra.Smooth k H] :
    IsFlatMap (Factorization.extension (fromGround (ofAlgebra k H))).incl :=
  isFlatMap_of_flat_mapZeroHomology _ (smooth_mapZeroHomology_resolution_incl H).flat
    (fun q hq z => by
      rw [eq_zero_of_mem_groundDeg k hq z.2.1]
      exact zero_mem _)
    (fun q hq z => exists_d_eq_of_resolutionProj_eq_zero H z.2.1
      (resolutionProj_eq_zero H hq z.2.1) z.2.2)

variable {H}

/-- The point of the resolution over a point of `H`. -/
def resolutionPointHom (εH : H →ₐ[k] k) :
    (semifreeResolution (ofAlgebra k H)).obj.carrier →ₐ[k] k :=
  εH.comp (resolutionProj (ofAlgebra k H)).hom.toAlgHom

theorem resolutionPointHom_of_ne (εH : H →ₐ[k] k) (m : ℤ) (hm : m ≠ 0)
    (x : (semifreeResolution (ofAlgebra k H)).obj.carrier)
    (hx : x ∈ (semifreeResolution (ofAlgebra k H)).obj.deg m) : resolutionPointHom εH x = 0 :=
  (congrArg εH (resolutionProj_eq_zero H hm hx)).trans (map_zero εH)

theorem resolutionPointHom_d (εH : H →ₐ[k] k)
    (x : (semifreeResolution (ofAlgebra k H)).obj.carrier) :
    resolutionPointHom εH ((semifreeResolution (ofAlgebra k H)).obj.d x) = 0 :=
  (congrArg εH (resolutionProj_d H x)).trans (map_zero εH)

/-- The tests of positive degree at a point of a smooth algebra are null. -/
theorem nullTests_resolution [Algebra.Smooth k H] (εH : H →ₐ[k] k) {m : ℕ} (hm : 1 ≤ m) :
    NullTests (Factorization.extension (fromGround (ofAlgebra k H))).incl
      (resolutionPointHom εH) m := by
  obtain ⟨GA⟩ : Nonempty (FreeGenerators (Factorization.extension
      (fromGround (ofAlgebra k H))).total) :=
    FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution (ofAlgebra k H))
  let χ : (Factorization.extension (fromGround (ofAlgebra k H))).total.zeroHomology →ₐ[k] k :=
    εH.comp (zeroHomologyProj (k := k) H)
  have h := NullTests.comp (CellExtension.nullTests_of_isFlatMap_of_smooth GA
    (isSemifree_groundAlgebra k) (isFlatMap_resolution_incl H)
    (smooth_mapZeroHomology_resolution_incl H) hm) χ
  suffices e : ∀ x : (semifreeResolution (ofAlgebra k H)).obj.carrier,
      resolutionPointHom εH x = χ (GA.classZero x) by
    have e' : resolutionPointHom εH = χ.comp GA.classZero := DFunLike.ext _ _ e
    exact e' ▸ h
  intro x
  induction x using DirectSum.Decomposition.inductionOn
      (semifreeResolution (ofAlgebra k H)).obj.deg with
  | zero => exact (map_zero _).trans ((congrArg χ (map_zero GA.classZero)).trans (map_zero χ)).symm
  | add x y hx hy =>
    exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans
      ((congrArg χ (map_add GA.classZero x y)).trans (map_add χ _ _)).symm
  | @homogeneous i a =>
    obtain ⟨a, ha⟩ := a
    rcases eq_or_ne i 0 with rfl | hi
    · have hd : (semifreeResolution (ofAlgebra k H)).obj.d a = 0 :=
        eq_zero_of_neg_resolution H (by omega)
          ((semifreeResolution (ofAlgebra k H)).obj.d_mem ha)
      exact (congrArg (εH.comp (zeroHomologyProj (k := k) H))
        (CellExtension.classZero_val GA ⟨a, ha, hd⟩)).symm
    · rw [resolutionPointHom_of_ne εH i hi a ha]
      exact ((congrArg χ (GA.classZero_of_ne hi ha)).trans (map_zero χ)).symm

/-- A product in `m²` lifts to a decomposable element of the resolution. -/
theorem exists_decomposable_lift (εH : H →ₐ[k] k) {y : H} (hy : y ∈ RingHom.ker εH ^ 2) :
    ∃ z ∈ pointDecomposables (semifreeResolution (ofAlgebra k H)) (resolutionPointHom εH),
      (resolutionProj (ofAlgebra k H)).hom.toAlgHom z = y := by
  rw [pow_two] at hy
  induction hy using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    obtain ⟨a', -, ea⟩ := exists_degreeZero_resolutionProj_eq (k := k) H a
    obtain ⟨b', -, eb⟩ := exists_degreeZero_resolutionProj_eq (k := k) H b
    refine ⟨a' * b', mul_mem_pointDecomposables (resolutionPointHom_of_ne εH)
      ((congrArg εH ea).trans (RingHom.mem_ker.1 ha))
      ((congrArg εH eb).trans (RingHom.mem_ker.1 hb)), ?_⟩
    exact (map_mul _ _ _).trans (congrArg₂ (fun s t : H => s * t) ea eb)
  | add a _ b _ ha hb =>
    obtain ⟨z, hz, ez⟩ := ha
    obtain ⟨w, hw, ew⟩ := hb
    exact ⟨z + w, add_mem hz hw, (map_add _ _ _).trans (congrArg₂ (fun s t : H => s + t) ez ew)⟩

/-- **The contraction onto coordinates at a point of a smooth algebra.** -/
theorem exists_pointContraction_resolution [Algebra.Smooth k H] (εH : H →ₐ[k] k) {n : ℕ}
    (f : Fin n → RingHom.ker εH) (b : Module.Basis (Fin n) k (RingHom.ker εH).Cotangent)
    (hb : ∀ i, b i = (RingHom.ker εH).toCotangent (f i))
    (g : Fin n → (semifreeResolution (ofAlgebra k H)).obj.carrier)
    (hg : ∀ i, g i ∈ (semifreeResolution (ofAlgebra k H)).obj.deg 0)
    (hgf : ∀ i, (resolutionProj (ofAlgebra k H)).hom.toAlgHom (g i) = (f i : H)) :
    Nonempty (PointContraction (semifreeResolution (ofAlgebra k H)) (resolutionPointHom εH) g) := by
  classical
  let R := semifreeResolution (ofAlgebra k H)
  let π : R.obj.carrier →ₐ[k] H := (resolutionProj (ofAlgebra k H)).hom.toAlgHom
  have hε := resolutionPointHom_of_ne (k := k) εH
  let toM : R.obj.carrier →ₗ[k] RingHom.ker εH :=
    { toFun := fun x => ⟨π x - algebraMap k H (εH (π x)), by simp⟩
      map_add' := fun x y => Subtype.ext (by
        show π (x + y) - algebraMap k H (εH (π (x + y))) =
          (π x - algebraMap k H (εH (π x))) + (π y - algebraMap k H (εH (π y)))
        rw [map_add, map_add, map_add]
        abel)
      map_smul' := fun r x => Subtype.ext (by
        show π (r • x) - algebraMap k H (εH (π (r • x))) =
          r • (π x - algebraMap k H (εH (π x)))
        rw [map_smul, map_smul, smul_sub, Algebra.smul_def r (algebraMap k H _), smul_eq_mul,
          map_mul]) }
  let cls : R.obj.carrier →ₗ[k] (RingHom.ker εH).Cotangent :=
    (RingHom.ker εH).toCotangent.restrictScalars k ∘ₗ toM
  let coord : Fin n → R.obj.carrier →ₗ[k] k := fun i => b.coord i ∘ₗ cls
  have hcls : ∀ x, π x = 0 → cls x = 0 := fun x hx => by
    have : toM x = 0 := Subtype.ext (by show π x - algebraMap k H (εH (π x)) = 0; simp [hx])
    show (RingHom.ker εH).toCotangent (toM x) = 0
    rw [this, map_zero]
  refine exists_pointContraction hε (resolutionPointHom_d εH)
    (fun x hx => eq_zero_of_neg_resolution H (by omega) hx) hg
    (fun i => eq_zero_of_neg_resolution H (by omega) (R.obj.d_mem (hg i))) coord
    (fun i j => ?_) (fun i x hx => ?_) (fun i x => ?_) (fun i m hm x hx => ?_)
    (fun m x hx hdx hcx => ?_)
  · have : toM (g j) = f j := Subtype.ext (by
      show π (g j) - algebraMap k H (εH (π (g j))) = (f j : H)
      rw [show π (g j) = (f j : H) from hgf j, RingHom.mem_ker.1 (f j).2, map_zero, sub_zero])
    show b.coord i ((RingHom.ker εH).toCotangent (toM (g j))) = _
    rw [this, ← hb, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  · refine map_eq_zero_of_mem_pointDecomposables (coord i) ?_ (fun a b' ha hb' => ?_) hx
    · show b.coord i ((RingHom.ker εH).toCotangent (toM 1)) = 0
      rw [show toM 1 = 0 from Subtype.ext (by
        show π 1 - algebraMap k H (εH (π 1)) = 0
        simp), map_zero, map_zero]
    · show b.coord i ((RingHom.ker εH).toCotangent (toM (a * b'))) = 0
      rw [((RingHom.ker εH).toCotangent_eq_zero _).2 ?_, map_zero]
      show π (a * b') - algebraMap k H (εH (π (a * b'))) ∈ RingHom.ker εH ^ 2
      have ha' : εH (π a) = 0 := ha
      have hb'' : εH (π b') = 0 := hb'
      rw [map_mul, map_mul, ha', zero_mul, map_zero, sub_zero, pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.2 ha') (RingHom.mem_ker.2 hb'')
  · show b.coord i (cls _) = 0
    rw [hcls _ (resolutionProj_d H x), map_zero]
  · show b.coord i (cls x) = 0
    rw [hcls _ (resolutionProj_eq_zero H hm hx), map_zero]
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · exact ⟨0, zero_mem _, by
        rw [eq_zero_of_neg_resolution H hm hx, map_zero, sub_zero]; exact zero_mem _⟩
    · have hsq : π x - algebraMap k H (εH (π x)) ∈ RingHom.ker εH ^ 2 :=
        ((RingHom.ker εH).toCotangent_eq_zero (toM x)).1 (b.ext_elem fun i => by
          rw [map_zero]; exact hcx i)
      obtain ⟨z, hz, ez⟩ := exists_decomposable_lift εH hsq
      let z₀ : R.obj.carrier := (decompose R.obj.deg z 0).1
      have hz₀ : π z₀ = π x - algebraMap k H (εH (π x)) := by
        refine (CommDGAlgCat.map_decompose (resolutionProj (ofAlgebra k H)) z 0).trans ?_
        rw [ez]
        exact decompose_of_mem_same _ (mem_degreeZeroDeg_zero (k := k) _)
      let w : R.obj.carrier := x - algebraMap k _ (εH (π x)) - z₀
      have hw : w ∈ R.obj.deg 0 := sub_mem (sub_mem hx (SetLike.algebraMap_mem_graded _ _))
        (decompose R.obj.deg z 0).2
      have hπw : π w = 0 := by
        show π (x - algebraMap k _ (εH (π x)) - z₀) = 0
        rw [map_sub, map_sub, AlgHom.commutes, hz₀, sub_self]
      obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_resolutionProj_eq_zero H hw hπw
        (eq_zero_of_neg_resolution H (by omega) (R.obj.d_mem hw))
      refine ⟨y, hy, ?_⟩
      rw [hdy, show x - w = algebraMap k _ (εH (π x)) + z₀ by simp only [w]; abel]
      exact add_mem (algebraMap_mem_pointDecomposables _ _ _)
        (decompose_mem_pointDecomposables hz 0)
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = l := ⟨m.toNat, (Int.toNat_of_nonneg hm.le).symm⟩
      refine exists_sub_d_mem_pointDecomposables hε (fun r => ?_)
        (nullTests_resolution εH (by omega)) hx hdx
      rw [show r = algebraMap k (groundAlgebra k).obj.carrier r from rfl, AlgHom.commutes]
      exact algebraMap_mem_pointDecomposables _ _ _

end DerivedGeometry

end
