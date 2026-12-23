import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.LanglandsTheory.Kashiwara.BoundedValues
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Crystals
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Koszul
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology

/-!
# Local cohomology at several functions

The local cohomology of a crystal with support in the common zeros of `n` functions on a prestack in
groupoids, one function after the other.  For the structure crystal it has homology in degree `-n`
alone where the functions form a regular sequence.

## Main results

* `DerivedGeometry.exists_localCohomology_family`: local cohomology at several functions.
* `DerivedGeometry.homologyVanishes_of_span_eq_top`: it vanishes where the functions have no common
  zero.
* `DerivedGeometry.homologyVanishes_iff_of_regular`: its homology where they are a regular sequence.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack LanglandsTheory.Kashiwara ClosedSupport ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The modules over the algebra of an object are an infinity-category. -/
theorem quasicategory_underlying_modProj (s : (DGAlgebra k) _⦋0⦌) :
    Quasicategory (underlying (modProj s) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  exact quasicategory_moduleCategory R

/-- Zero values have no homology. -/
theorem homologyVanishes_of_isZeroVertex {s : (DGAlgebra k) _⦋0⦌}
    {x : (underlying (modProj s) : SSet.{u + 1}) _⦋0⦌} (hx : IsZeroVertex _ x) (m : ℤ) :
    ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes m := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  have h := (mem_modulesWith_iff _).1 ((isZeroVertex_iff_mem_modulesWith _).1
    (isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)).symm hx))
  rw [fibreModule, Iso.symm_hom, Iso.inv_hom_id_app_apply] at h
  rw [show tupleOf x.1.1 = oneTuple R (moduleOf R x) from tupleOf_moduleCategoryIncl R x]
  exact fun _ => h m

variable {W : ClassicalPrestack k}

/-- **Local cohomology at several functions.** -/
theorem exists_localCohomology_family (M : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌) {n : ℕ}
    {f : Fin n → ∀ w : W.obj, W.p.obj w}
    (hf : ∀ i {v w : W.obj} (φ : v ⟶ w), (W.p.map φ).hom (f i v) = f i w) :
    ∃ N : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌,
      ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
        ((∃ i, IsUnit (f i (classicalPointAt c))) →
          IsZeroVertex _ ((underlyingEvaluation W.deRham c).app _ N)) ∧
        ((∀ i, f i (classicalPointAt c) = 0) →
          Nonempty (hoObj ((underlyingEvaluation W.deRham c).app _ N) ≅
            hoObj ((underlyingEvaluation W.deRham c).app _ M))) := by
  induction n with
  | zero => exact ⟨M, fun c => ⟨fun ⟨i, _⟩ => i.elim0, fun _ => ⟨Iso.refl _⟩⟩⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih (f := Fin.init f) fun i => hf i.castSucc
    obtain ⟨L, -, hL⟩ := exists_localCohomology (hf (Fin.last n)) N
    refine ⟨L, fun c => ⟨fun ⟨i, hi⟩ => ?_, fun h => ?_⟩⟩
    · by_cases hl : i = Fin.last n
      · exact (hL c).1 (hl ▸ hi)
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
        have hz := (hN c).1 ⟨j, hi⟩
        obtain ⟨e⟩ := (hL c).2 (.inr hz)
        have := quasicategory_underlying_modProj ((dgPoints.algebra W.deRham).app _ c)
        exact isZeroVertex_of_iso e.symm hz
    · obtain ⟨e⟩ := (hL c).2 (.inl (h _))
      obtain ⟨e'⟩ := (hN c).2 fun i => h i.castSucc
      exact ⟨e ≪≫ e'⟩

/-- A crystal that vanishes where some functions generate the unit ideal has values torsion at the
lifts of the elements of the ideal they generate. -/
theorem isTorsionAt_value {ι : Type*} {f : ι → ∀ w : W.obj, W.p.obj w}
    (hf : ∀ i {v w : W.obj} (φ : v ⟶ w), (W.p.map φ).hom (f i v) = f i w)
    {F : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
      Ideal.span (Set.range fun i => f i (classicalPointAt c)) = ⊤ →
        ∀ m j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m)
    {c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1.obj}
    (hM : valueTuple W.deRham F c = oneTuple _ M)
    {b : zeroCycles (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1}
    (hb : classicalValue c b ∈ Ideal.span (Set.range fun i => f i (classicalPointAt c))) :
    M.toDGModule.IsTorsionAt b.1 := by
  obtain ⟨y, g, hg, hy⟩ := exists_edge_homologyVanishes_baseChange F
    (CoherentNerve.eq_vertexOf_obj _) hM
    ⟨openPoint b, isSemifree_openPoint (algebraOf ((dgPoints.algebra W.deRham).app _ c)).2 b⟩
    (openPointIncl b)
  refine isTorsionAt_of_baseChange_openPointIncl b M fun m => hy m (hF y ?_ m)
  refine Ideal.eq_top_of_isUnit_mem _
    (x := (W.p.map (classicalHom g)).hom (classicalValue c b)) ?_ ?_
  · have h := Ideal.mem_map_of_mem (W.p.map (classicalHom g)).hom.toRingHom hb
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact (congrArg (fun t => _ ∈ Ideal.span (Set.range t))
      (funext fun i => hf i (classicalHom g))).mp h
  · rw [classicalValue_naturality]
    exact ((toZeroHomology_edgeAlgebraMap_iff (fun _ z => IsUnit z) _ _
      ((SSet.Edge.map_edge _ _).trans hg) b).2 (isUnit_toZeroHomology_openPointIncl b)).map
        (homologyClassicalValue y)

/-- Isomorphic values have vanishing homology in the same degrees. -/
theorem homologyVanishes_of_evaluation_iso {Y : Prestack k} {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : hoObj ((underlyingEvaluation Y y).app _ F) ≅
      hoObj ((underlyingEvaluation Y y).app _ G)) {m : ℤ}
    (hG : ∀ j, ((valueTuple Y G y).obj j).toDGModule.HomologyVanishes m) :
    ∀ j, ((valueTuple Y F y).obj j).toDGModule.HomologyVanishes m :=
  forall_tupleOf_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ (fun M => M.HomologyVanishes m)
    (fun g g' hg hN => hN.of_maps g g' hg) hG

/-- The value of the structure sheaf at a point is the algebra of the point. -/
theorem valueTuple_structureSheaf {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hT : (dgPoints.algebra Y).app _ y = algebraVertex T) :
    valueTuple Y (structureSheaf Y) y = unitTuple T :=
  (congrArg tupleOf (sectionValue_eq_underlyingEvaluation (structureSheaf Y) y)).symm.trans
    ((tupleOf_sectionValue_structureSheaf Y y).trans
      (congrArg (fun s => unitTuple (algebraOf s)) hT))

/-- Where the algebra of a point is reduced its functions are those of the point under it. -/
theorem bijective_homologyClassicalValue (c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌)
    (hc : IsReduced (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1.zeroHomology) :
    Function.Bijective (homologyClassicalValue c) := by
  constructor
  · refine (injective_iff_map_eq_zero (homologyClassicalValue c)).2 fun x hx => ?_
    have h := isNilpotent_of_homologyClassicalValue_eq_zero c x hx
    exact h.eq_zero
  · intro x
    obtain ⟨a, ha⟩ := surjective_classicalValue c x
    exact ⟨CommDGAlgCat.toZeroHomology _ a, ha⟩

/-- The ideals generated by some elements along a bijective map. -/
theorem mem_span_image_iff {A B ι : Type*} [CommRing A] [CommRing B] {E : Type*} [FunLike E A B]
    [RingHomClass E A B] {e : E} (he : Function.Bijective e) {a : ι → A} {b : ι → B}
    (h : ∀ i, e (a i) = b i) (s : Set ι) (x : A) :
    x ∈ Ideal.span (a '' s) ↔ e x ∈ Ideal.span (b '' s) := by
  have h : b '' s = (e : A →+* B) '' (a '' s) := by
    rw [Set.image_image]
    exact Set.image_congr fun i _ => (h i).symm
  rw [h, ← Ideal.map_span]
  exact (Ideal.apply_mem_of_equiv_iff (f := RingEquiv.ofBijective (e : A →+* B) he)).symm

omit [CharZero k] in
/-- The algebra at the end of an edge over a map. -/
theorem algebra_target_eq {Y : Prestack k} {c y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (g : SSet.Edge c y) {R T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ T.1}
    (hg : (dgPoints.algebra Y).app _ g.edge = (algebraEdge φ).edge) :
    (dgPoints.algebra Y).app _ y = algebraVertex T :=
  ((g.map (dgPoints.algebra Y)).tgt_eq.symm.trans (congrArg _
    ((SSet.Edge.map_edge _ _).trans hg))).trans (algebraEdge _).tgt_eq

section Values

variable {n : ℕ} {f : Fin n → ∀ w : W.obj, W.p.obj w}
  (hf : ∀ i {v w : W.obj} (φ : v ⟶ w), (W.p.map φ).hom (f i v) = f i w)
  (c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) {F : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}

include hf

/-- A crystal that vanishes where one of the functions is a unit vanishes where they generate the
unit ideal. -/
theorem homologyVanishes_of_span_eq_top
    (hF : ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌, (∃ i, IsUnit (f i (classicalPointAt c))) →
      IsZeroVertex _ ((underlyingEvaluation W.deRham c).app _ F))
    (h : Ideal.span (Set.range fun i => f i (classicalPointAt c)) = ⊤) (m : ℤ) :
    ∀ j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m := by
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (CoherentNerve.eq_vertexOf_obj _)
  choose a ha using fun i => surjective_classicalValue c (f i (classicalPointAt c))
  rw [hM]
  refine fun _ => DGModule.isAcyclic_of_span_eq_top (f := a) ?_ (fun i =>
    isTorsionAt_value (fun _ : Unit => hf i) (fun c hc => ?_) hM ?_) m
  · have := (span_toZeroHomology_eq_top_iff_classicalValue c (Set.range a)).2
    rw [← Set.range_comp, ← Set.range_comp] at this
    refine this ?_
    rw [← h]
    exact congrArg (fun t => Ideal.span (Set.range t)) (funext ha)
  · rw [Set.range_const, Ideal.span_singleton_eq_top] at hc
    exact homologyVanishes_of_isZeroVertex (hF c ⟨i, hc⟩)
  · exact Ideal.subset_span ⟨(), (ha i).symm⟩

variable {a : Fin n → zeroCycles (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1}
  (ha : ∀ i, classicalValue c (a i) = f i (classicalPointAt c))

include ha

/-- The functions vanish at a point over their Koszul algebra. -/
theorem eq_zero_of_koszulIncl {y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌} (g : SSet.Edge c y)
    (hg : (dgPoints.algebra W.deRham).app _ g.edge =
      (algebraEdge (S := ⟨koszulAlgebra a, isSemifree_koszulAlgebra (algebraOf _).2 a⟩)
        (koszulIncl a)).edge) (i : Fin n) :
    f i (classicalPointAt y) = 0 := by
  rw [← hf i (classicalHom g), ← ha, classicalValue_naturality,
    ← isNilpotent_toZeroHomology_iff_classicalValue]
  refine (toZeroHomology_edgeAlgebraMap_iff (fun _ z => IsNilpotent z) _ _
    ((SSet.Edge.map_edge _ _).trans hg) (a i)).2 ?_
  have h₀ : CommDGAlgCat.toZeroHomology (koszulAlgebra a)
      (zeroCyclesMap (koszulIncl a) (a i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (exists_koszulGen a i)
  exact h₀ ▸ IsNilpotent.zero

variable (hF₁ : ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
    Ideal.span (Set.range fun i => f i (classicalPointAt c)) = ⊤ →
      ∀ m j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m)
  (hF₂ : ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌, (∀ i, f i (classicalPointAt c) = 0) →
    Nonempty (hoObj ((underlyingEvaluation W.deRham c).app _ F) ≅
      hoObj ((underlyingEvaluation W.deRham c).app _ (structureSheaf W.deRham))))

include hF₂

include hF₁ in
/-- A crystal that vanishes where the functions generate the unit ideal and has the values of the
structure crystal where they are zero has no homology in a degree `m` where the Koszul algebra has
none in degree `m + n`. -/
theorem homologyVanishes_of_koszulAlgebra {m : ℤ}
    (h : (SemifreeModule.unit (koszulAlgebra a).obj).toDGModule.HomologyVanishes (m + n)) :
    ∀ j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m := by
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (CoherentNerve.eq_vertexOf_obj _)
  obtain ⟨y, g, hg, hy⟩ := exists_edge_homologyVanishes_baseChange F
    (CoherentNerve.eq_vertexOf_obj _) hM
    ⟨koszulAlgebra a, isSemifree_koszulAlgebra (algebraOf _).2 a⟩ (koszulIncl a)
  obtain ⟨e⟩ := hF₂ y (eq_zero_of_koszulIncl hf c ha g hg)
  rw [hM]
  refine fun _ => homologyVanishes_of_isTorsionAt M a
    (fun i => isTorsionAt_value hf hF₁ hM (Ideal.subset_span ⟨i, (ha i).symm⟩)) (hy _ ?_)
  refine homologyVanishes_of_evaluation_iso e ?_
  rw [valueTuple_structureSheaf (algebra_target_eq g hg)]
  exact fun _ => h

/-- Such a crystal is not zero where the Koszul algebra is not zero. -/
theorem not_forall_homologyVanishes [Nontrivial (koszulAlgebra a).zeroHomology] :
    ¬ ∀ m j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m := by
  intro h
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (CoherentNerve.eq_vertexOf_obj _)
  rw [hM] at h
  obtain ⟨y, g, hg, -⟩ := exists_edge_homologyVanishes_baseChange F
    (CoherentNerve.eq_vertexOf_obj _) hM
    ⟨koszulAlgebra a, isSemifree_koszulAlgebra (algebraOf _).2 a⟩ (koszulIncl a)
  obtain ⟨e⟩ := hF₂ y (eq_zero_of_koszulIncl hf c ha g hg)
  have hy := forall_homologyVanishes_valueTuple_of_edge F (R := algebraOf _)
    (S := ⟨koszulAlgebra a, isSemifree_koszulAlgebra (algebraOf _).2 a⟩) (koszulIncl a) hg
    (M := M) (by rw [g.src_eq]; exact hM) (fun m => h m (⟨0, Nat.one_pos⟩ : Fin 1)) 0
  rw [g.tgt_eq] at hy
  have hO := homologyVanishes_of_evaluation_iso e.symm hy
  rw [valueTuple_structureSheaf (algebra_target_eq g hg)] at hO
  exact not_unit_homologyVanishes (koszulAlgebra a) (hO (⟨0, Nat.one_pos⟩ : Fin 1))

end Values

/-- The Koszul algebra of lifts of a regular sequence. -/
theorem isHomologyQuotient_koszulIncl_of_classicalValue
    (c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌)
    (hc : ∀ q : ℤ, q ≠ 0 →
      Subsingleton ((algebraOf ((dgPoints.algebra W.deRham).app _ c)).1.homologyModule q))
    (hr : IsReduced (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1.zeroHomology) {r : ℕ}
    {t : Fin r → W.p.obj (classicalPointAt c)}
    (ht : ∀ j x, t j * x ∈ Ideal.span (t '' Set.Iio j) → x ∈ Ideal.span (t '' Set.Iio j))
    {a : Fin r → zeroCycles (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1}
    (ha : ∀ i, classicalValue c (a i) = t i) :
    IsHomologyQuotient (koszulIncl a) (Ideal.span (Set.range a)) := by
  refine isHomologyQuotient_koszulIncl hc a fun j x => ?_
  have h := mem_span_image_iff (a := CommDGAlgCat.toZeroHomology _ ∘ a)
    (bijective_homologyClassicalValue c hr) ha (Set.Iio j)
  have hj : homologyClassicalValue c (CommDGAlgCat.toZeroHomology _ (a j)) = t j := ha j
  rw [h, h, map_mul, hj]
  exact ht j _

section Regular

variable {n : ℕ} {f : Fin n → ∀ w : W.obj, W.p.obj w}
  (hf : ∀ i {v w : W.obj} (φ : v ⟶ w), (W.p.map φ).hom (f i v) = f i w)
  {F : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
  (hF₁ : ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
    Ideal.span (Set.range fun i => f i (classicalPointAt c)) = ⊤ →
      ∀ m j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m)
  (hF₂ : ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
    (∀ i, f i (classicalPointAt c) = 0) →
      Nonempty (hoObj ((underlyingEvaluation W.deRham c).app _ F) ≅
        hoObj ((underlyingEvaluation W.deRham c).app _ (structureSheaf W.deRham))))
  (c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌)
  (hc : ∀ q : ℤ, q ≠ 0 →
    Subsingleton ((algebraOf ((dgPoints.algebra W.deRham).app _ c)).1.homologyModule q))
  (hr : IsReduced (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1.zeroHomology)
  (hreg : ∀ (j : Fin n) (x : W.p.obj (classicalPointAt c)),
    f j (classicalPointAt c) * x ∈
        Ideal.span ((fun i => f i (classicalPointAt c)) '' Set.Iio j) →
      x ∈ Ideal.span ((fun i => f i (classicalPointAt c)) '' Set.Iio j))

include hf hF₁ hF₂ hc hr hreg

/-- Where the functions form a regular sequence the crystal has homology in degree `-n` alone. -/
theorem homologyVanishes_of_regular {m : ℤ} (hm : m ≠ -n) :
    ∀ j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m := by
  choose a ha using fun i => surjective_classicalValue c (f i (classicalPointAt c))
  have := hc (m + n) (by omega)
  have := (isHomologyQuotient_koszulIncl_of_classicalValue c hc hr hreg
    ha).subsingleton_homologyModule (m + n)
  exact homologyVanishes_of_koszulAlgebra hf c ha hF₁ hF₂ (unit_homologyVanishes _)

/-- Where moreover the functions have a common zero this homology is not zero. -/
theorem homologyVanishes_iff_of_regular
    (hz : Ideal.span (Set.range fun i => f i (classicalPointAt c)) ≠ ⊤) (m : ℤ) :
    (∀ j, ((valueTuple W.deRham F c).obj j).toDGModule.HomologyVanishes m) ↔ m ≠ -n := by
  have hv {m : ℤ} := homologyVanishes_of_regular hf hF₁ hF₂ c hc hr hreg (m := m)
  refine ⟨?_, hv⟩
  rintro h rfl
  choose a ha using fun i => surjective_classicalValue c (f i (classicalPointAt c))
  have := (isHomologyQuotient_koszulIncl_of_classicalValue c hc hr hreg
    ha).nontrivial_zeroHomology fun h' => hz ?_
  · refine not_forall_homologyVanishes hf c ha hF₂ fun m => ?_
    by_cases hm : m = -n
    · exact hm ▸ h
    · exact hv hm
  · rw [span_toZeroHomology_eq_top_iff_classicalValue, ← Set.range_comp] at h'
    exact (congrArg (fun t => Ideal.span (Set.range t)) (funext ha)).symm.trans h'

end Regular

end DerivedGeometry
