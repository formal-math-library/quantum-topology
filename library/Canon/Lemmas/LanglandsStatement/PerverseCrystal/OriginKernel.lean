import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffinePoints

/-!
# The homology of the delta crystal of the line

The coordinate acts nilpotently on each element of the homology of the delta crystal at the origin
of the line, and one element generates those that it kills.

## Main results

* `DerivedGeometry.IsOddCell.exists_generator`: elements that a function kills.
* `DerivedGeometry.exists_generator_coordinate`: those killed by the coordinate.
* `DerivedGeometry.exists_pow_coordinate_smul_eq_zero`: nilpotence.
-/

universe u v

open CategoryTheory CommDGAlgCat Opposite Simplicial SSet

noncomputable section

namespace DerivedGeometry

open DGModule SemifreeModule

section Generators

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A} {n : ℤ}

/-- One class generates the homology of degree `n`. -/
def DGModule.HasGenerator (M : DGModule A) (n : ℤ) : Prop :=
  ∃ z ∈ M.cycles n, ∀ w ∈ M.cycles n, ∃ r ∈ A.deg 0, r • z - w ∈ M.boundaries n

/-- This passes to retracts. -/
theorem DGModule.HasGenerator.of_maps (hN : N.HasGenerator n) (g : M ⟶ N) (h : N ⟶ M)
    (hgh : ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) :
    M.HasGenerator n := by
  obtain ⟨z, hz, hgen⟩ := hN
  refine ⟨_, map_mem_cycles h hz, fun w hw => ?_⟩
  obtain ⟨r, hr, hb⟩ := hgen _ (map_mem_cycles g hw)
  refine ⟨r, hr, ?_⟩
  have := add_mem (map_mem_boundaries h hb) (hgh w hw)
  rwa [map_sub, map_smul, sub_add_sub_cancel] at this

variable {R : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier} {e : A.carrier} (h : IsOddCell φ f e)
  {M : SemifreeModule R}

include h in
/-- If one class generates the homology of degree `n` on the derived zeros of `f`, then one class
generates the classes of degree `n - 1` that `f` kills. -/
theorem IsOddCell.exists_generator (hR : R.deg (-1) = ⊥)
    (hM : (M.baseChange φ).toDGModule.HasGenerator n) :
    ∃ z ∈ M.toDGModule.cycles (n - 1), f • z ∈ M.toDGModule.boundaries (n - 1) ∧
      ∀ v ∈ M.toDGModule.cycles (n - 1), f • v ∈ M.toDGModule.boundaries (n - 1) →
        ∃ r ∈ R.deg 0, r • z - v ∈ M.toDGModule.boundaries (n - 1) := by
  obtain ⟨(z : M.basis →₀ A.carrier), hz, hgen⟩ := hM
  have hdz : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _)) z = 0 := hz.2
  have hsnd := congrArg h.sndMap hdz
  rw [h.sndMap_extendD, map_zero, neg_eq_zero] at hsnd
  have hfst := congrArg h.fstMap hdz
  rw [h.fstMap_extendD, map_zero] at hfst
  refine ⟨h.sndMap z, ⟨fun i => ?_, hsnd⟩, mem_boundaries.2 ⟨-h.fstMap z, neg_mem fun i => ?_, ?_⟩,
    fun (v : M.basis →₀ R.carrier) hv hfv => ?_⟩
  · have := h.snd_mem (show z i ∈ A.deg (n - M.degree i) from hz.1 i)
    rwa [sub_right_comm] at this
  · rw [sub_add_cancel]
    exact h.fst_mem (hz.1 i)
  · exact (map_neg (extendD R M.differential) _).trans (neg_eq_of_add_eq_zero_right hfst)
  obtain ⟨(u : M.basis →₀ R.carrier), hu, hdu⟩ := mem_boundaries.1 hfv
  replace hdu : extendD R M.differential u = f • v := hdu
  have hdv : extendD R M.differential v = 0 := hv.2
  rw [sub_add_cancel] at hu
  have hz₀ : combine (φ := φ) (e := e) (extendD R M.differential (-u) + f • v)
      (-extendD R M.differential v) = 0 := by
    rw [map_neg, hdu, neg_add_cancel, hdv, neg_zero]
    exact h.finsupp_ext (by rw [h.fstMap_combine, map_zero]) (by rw [h.sndMap_combine, map_zero])
  obtain ⟨r, hr, hb⟩ := hgen (combine (φ := φ) (e := e) (-u) v)
    ⟨fun i => h.combine_mem M.degree (neg_mem hu) hv.1 i,
      (h.extendD_baseChange_combine (-u) v).trans hz₀⟩
  obtain ⟨(w : M.basis →₀ A.carrier), hw, hdw⟩ := mem_boundaries.1 hb
  replace hdw : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _)) w =
    r • z - combine (φ := φ) (e := e) (-u) v := hdw
  have e₁ := congrArg h.sndMap hdw
  have hs : h.snd r = 0 := by
    have := h.snd_mem hr
    rwa [zero_sub, hR] at this
  rw [h.sndMap_extendD, map_sub, h.sndMap_smul, h.sndMap_combine, hs, zero_smul, zero_add,
    Twist.twist_apply (h.fst_mem hr), Int.negOnePow_zero, Units.val_one, one_smul] at e₁
  refine ⟨h.fst r, h.fst_mem hr, mem_boundaries.2 ⟨-h.sndMap w, neg_mem fun i => ?_,
    (map_neg (extendD R M.differential) _).trans e₁⟩⟩
  have := h.snd_mem (show w i ∈ A.deg (n + 1 - M.degree i) from hw i)
  rwa [show n + 1 - M.degree i - 1 = n - 1 + 1 - M.degree i by ring] at this

end Generators

/-- The unit generates the homology of the algebra. -/
theorem unit_hasGenerator {k : Type u} [CommRing k] (R : CommDGAlgCat.{u} k) :
    (SemifreeModule.unit R.obj).toDGModule.HasGenerator 0 := by
  refine ⟨_, unitGenerator_mem R, fun w hw => ⟨_, (coefficient_mem_cycles R hw).1, ?_⟩⟩
  convert zero_mem ((SemifreeModule.unit R.obj).toDGModule.boundaries 0)
  refine sub_eq_zero.2 (Eq.trans ?_ (eq_single_unit R w).symm)
  exact (Finsupp.smul_single' _ _ _).trans (congrArg (Finsupp.single PUnit.unit) (mul_one _))

theorem DGModule.smul_mk_eq_iff {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    {M : DGModule R.obj} {n : ℤ} (a : zeroCycles R) (x y : M.cycles n) :
    CommDGAlgCat.toZeroHomology R a • (QuotientAddGroup.mk x : M.homology n) =
      QuotientAddGroup.mk y ↔ a.1 • x.1 - y.1 ∈ M.boundaries n :=
  QuotientAddGroup.eq_iff_sub_mem

open ClassicalPrestack Prestack

section Values

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- Along a map of dg points over `φ` the value of a sheaf at the target has the same properties,
among those passing to retracts, as the base change along `φ` of its value at the source. -/
theorem forall_valueTuple_iff_baseChange (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge w w')
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) {M : SemifreeModule R.1.obj}
    (hM : valueTuple Y F w = oneTuple R M) (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M) :
    (∀ a, P ((valueTuple Y F w').obj a).toDGModule) ↔ P (M.baseChange φ.hom).toDGModule := by
  obtain ⟨R', S', φ', M', he', hM', h⟩ := exists_valueTuple_baseChange e F
  have halg := he'.symm.trans he
  have h₀ : R' = R := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (0 : Fin 2)) halg
  have h₁ : S' = S := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (1 : Fin 2)) halg
  subst h₀ h₁
  obtain rfl : φ' = φ := by
    rw [← simplexMap_algebraEdge φ, ← simplexMap_algebraEdge φ']
    congr 1
  obtain rfl : M = M' := by
    injection hM.symm.trans hM' with _ _ h
    exact congrFun h (⟨0, Nat.one_pos⟩ : Fin 1)
  exact h P hP

end Values

variable {k : Type u} [Field k] [CharZero k]
  {F : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌}
  {M : SemifreeModule (polynomialDGAlgebra k 1).1.obj}
  (hM : valueTuple _ F (affineSpaceChart k 1) = oneTuple (polynomialDGAlgebra k 1) M)

include hM

/-- If the value of a crystal at the origin of the line is that of the structure crystal, one class
generates the homology in degree `-1` killed by the coordinate. -/
theorem exists_generator_coordinate
    (h : ∀ y, (∀ i, affineSpaceCoordinate i (classicalPointAt y) = 0) →
      Nonempty (hoObj ((underlyingEvaluation _ y).app _ F) ≅
        hoObj ((underlyingEvaluation _ y).app _ (structureSheaf _)))) :
    ∃ z : M.toDGModule.homology (-1),
      CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k 1 0) • z = 0 ∧
        ∀ v : M.toDGModule.homology (-1),
          CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k 1 0) • v = 0 →
            ∃ r : (polynomialDGAlgebra k 1).1.zeroHomology, r • z = v := by
  let x : Fin 1 → zeroCycles (polynomialDGAlgebra k 1).1 := fun _ => polynomialCoordinate k 1 0
  let S : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨koszulAlgebra x, isSemifree_koszulAlgebra (polynomialDGAlgebra k 1).2 _⟩
  let p : (polynomialDGAlgebra k 1).1 ⟶ S.1 := koszulIncl x
  obtain ⟨e, he⟩ := exists_edge_pointOfMap p
  obtain ⟨i⟩ := h (pointOfMap p) fun i => by
    obtain ⟨b, hb, hdb⟩ := exists_koszulGen x i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (affineSpaceCoordinate_pointOfMap p 0).trans
      ((toReducedComponents_eq_zero_iff S _).2 ⟨1, b, hb, by rw [pow_one]; exact hdb⟩)
  have hO : ∀ j, ((valueTuple _ (structureSheaf (affineSpacePrestack k 1).deRham)
      (pointOfMap p)).obj j).toDGModule.HasGenerator 0 := by
    rw [valueTuple_structureSheaf (T := S) (y := pointOfMap p) rfl]
    exact fun _ => unit_hasGenerator S.1
  have hgen : (M.baseChange p.hom).toDGModule.HasGenerator 0 :=
    (forall_valueTuple_iff_baseChange F e he hM (fun M => M.HasGenerator 0)
      fun g h hgh hN => hN.of_maps g h (hgh 0)).1
        (forall_tupleOf_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (fun M => M.HasGenerator 0)
          (fun g h hgh hN => hN.of_maps g h (hgh 0)) hO)
  have hodd : IsOddCell p.hom (polynomialCoordinate k 1 0).1 _ :=
    oneCell_isOddCell (polynomialCoordinate k 1 0).2.1 (polynomialCoordinate k 1 0).2.2
  obtain ⟨z, hz, hxz, hz'⟩ := hodd.exists_generator
    ((polynomialDGAlgebra k 1).2.deg_eq_bot (-1) (by omega)) hgen
  rw [zero_sub] at hz hxz hz'
  refine ⟨QuotientAddGroup.mk ⟨z, hz⟩, (DGModule.smul_mk_eq_iff _ ⟨z, hz⟩ 0).2 (by simpa using hxz),
    fun v hv => ?_⟩
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨r, hr, hb⟩ := hz' v.1 v.2 (by simpa using (DGModule.smul_mk_eq_iff _ v 0).1 hv)
  refine ⟨CommDGAlgCat.toZeroHomology _ ⟨r, hr, ?_⟩, (DGModule.smul_mk_eq_iff _ _ _).2 hb⟩
  have := (polynomialDGAlgebra k 1).1.obj.d_mem hr
  rwa [(polynomialDGAlgebra k 1).2.deg_eq_bot (0 - 1) (by omega)] at this

/-- If a crystal on the line vanishes off the origin, the coordinate acts nilpotently on each class
of its homology. -/
theorem exists_pow_coordinate_smul_eq_zero
    (h : ∀ y, Ideal.span (Set.range fun i => affineSpaceCoordinate i (classicalPointAt y)) = ⊤ →
      ∀ m a, ((tupleOf (sectionValue _ F y)).obj a).toDGModule.HomologyVanishes m) (m : ℤ)
    (v : M.toDGModule.homology m) :
    ∃ j : ℕ, CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k 1 0) ^ j • v = 0 := by
  let x : zeroCycles (polynomialDGAlgebra k 1).1 := polynomialCoordinate k 1 0
  let S : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨openPoint x, isSemifree_openPoint (polynomialDGAlgebra k 1).2 x⟩
  let p : (polynomialDGAlgebra k 1).1 ⟶ S.1 := openPointIncl x
  obtain ⟨e, he⟩ := exists_edge_pointOfMap p
  have hu : IsUnit (toReducedComponents S (zeroCyclesMap p x)) := by
    obtain ⟨b, hb⟩ := (isUnit_toZeroHomology_openPointIncl x).exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine .of_mul_eq_one (toReducedComponents S b) ?_
    rw [← map_mul, ← map_one (toReducedComponents S)]
    exact toReducedComponents_eq hb
  have h := h (pointOfMap p) (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩)
    ((congrArg IsUnit (affineSpaceCoordinate_pointOfMap p 0)).mpr hu))
  have ht : M.toDGModule.IsTorsionAt x.1 := isTorsionAt_of_baseChange_openPointIncl x M fun m =>
    (forall_valueTuple_iff_baseChange F e he hM (fun M => M.HomologyVanishes m)
      fun g h hgh hN => hN.of_maps g h hgh).1 (by
        have := h m
        rwa [sectionValue_eq_underlyingEvaluation] at this)
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨j, hj⟩ := ht m v.1 v.2
  refine ⟨j, ?_⟩
  rw [← map_pow]
  exact (DGModule.smul_mk_eq_iff (x ^ j) v 0).2 (by simpa using hj)

end DerivedGeometry
