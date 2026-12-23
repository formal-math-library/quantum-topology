import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Kernel
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.SpreadSections

/-!
# Components of strict families over a split square-zero extension

Let `p : S → T` be a surjection with square-zero kernel and a section.  The values at coordinates
at a rational point, less their parts from `T`, retract the maps at the start of the levels onto
the coefficients in the kernel, extending the comparison of the split fibres.  So when the
sections of the coefficients have two components there are strict families over the cylinder with
constant end outside the component of the constant.

## Main definitions

* `DerivedGeometry.kernelValue`

## Main results

* `DerivedGeometry.exists_cylinderMaps_section_ne`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.RelativeNerve
open CoherentNerve (vertexOf homsFrom)
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl splitFibres kernelForms kernelTuples
  valueEquiv coefficientGroup underlyingSSet pointTensorMap)
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

section Projection

variable {S T : CommDGAlgCat.{u} k} (p : S ⟶ T) (s : T ⟶ S) (hs : s ≫ p = 𝟙 T) (z : CommAlgCat.{u} k)

omit [Algebra ℚ k] in
include hs in
/-- A cycle less its part from the quotient is in the kernel. -/
theorem sub_section_mem_kernelForms {d : SimplexCategoryᵒᵖ}
    {y : ((tensorForms (ordinaryTensor z S)).obj d).obj.carrier}
    (hy : y ∈ ((tensorForms (ordinaryTensor z S)).obj d).obj.deg 0)
    (hdy : ((tensorForms (ordinaryTensor z S)).obj d).obj.d y = 0) :
    y - ((tensorFormsHom (ordinaryTensorMap z (p ≫ s))).app d).hom.toAlgHom y ∈
      kernelForms (ordinaryTensorMap z p) d := by
  let E := (tensorFormsHom (ordinaryTensorMap z (p ≫ s))).app d
  let Q := (tensorFormsHom (ordinaryTensorMap z p)).app d
  refine mem_kernelCycles.2 ⟨sub_mem hy (E.hom.map_mem hy), ?_, ?_⟩
  · rw [map_sub, ← E.hom.map_d, hdy, map_zero, sub_zero]
  · have h : E ≫ Q = Q := by
      rw [← NatTrans.comp_app, ← tensorFormsHom_comp]
      exact congrArg (fun f => (tensorFormsHom f).app d) ((tensorMap_comp _ _ _ _).symm.trans
        (congrArg₂ tensorMap (Category.comp_id _)
          ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hs).trans (Category.comp_id p)))))
    rw [map_sub]
    exact sub_eq_zero.2 (congrArg (fun f => f.hom.toAlgHom y) h).symm

omit [Algebra ℚ k] in
/-- The part from the quotient of an element in the kernel is zero. -/
theorem section_eq_zero_of_kernel {d : SimplexCategoryᵒᵖ}
    {y : ((tensorForms (ordinaryTensor z S)).obj d).obj.carrier}
    (hy : ((tensorFormsHom (ordinaryTensorMap z p)).app d).hom.toAlgHom y = 0) :
    ((tensorFormsHom (ordinaryTensorMap z (p ≫ s))).app d).hom.toAlgHom y = 0 := by
  have h : (tensorFormsHom (ordinaryTensorMap z (p ≫ s))).app d =
      (tensorFormsHom (ordinaryTensorMap z p)).app d ≫
        (tensorFormsHom (ordinaryTensorMap z s)).app d := by
    rw [← NatTrans.comp_app, ← tensorFormsHom_comp]
    exact congrArg (fun f => (tensorFormsHom f).app d)
      ((congrArg₂ tensorMap (Category.comp_id _).symm rfl).trans (tensorMap_comp _ _ _ _))
  rw [h]
  exact (congrArg ((tensorFormsHom (ordinaryTensorMap z s)).app d).hom.toAlgHom hy).trans
    (map_zero _)

end Projection

variable {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
    c S (F.map f p) = f.hom (c R p))
  {A B : CommDGAlgCat.{u} k} (p : A ⟶ B) (s : B ⟶ A) (hs : s ≫ p = 𝟙 B)
  {H : Type u} [CommRing H] [Algebra k H] {r : ℕ}
  (q : (polynomialDGAlgebra k r).1 ⟶ semifreeResolution (CommDGAlgCat.ofAlgebra k H))

/-- The value at a coordinate of a map at the start, less its part from the quotient. -/
def kernelCoordinate (z : SheetsOf (coordinateSheets hmap)) {d : SimplexCategoryᵒᵖ}
    (φ : ((Levels.inclusion (CoordinatePoints hmap) 0 ⋙
      cylinderMaps p hmap (resolvedOfAlgebra k H)).obj z).obj d) (i : Fin r) :
    kernelForms (ordinaryTensorMap ((sheetsIncl (coordinateSheets hmap)).obj z).alg p) d :=
  ⟨(q ≫ mapsUnderFormsEquiv _ (ordinaryTensor ((sheetsIncl (coordinateSheets hmap)).obj z).alg A)
      d φ.down).hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin r) k) -
    ((tensorFormsHom (ordinaryTensorMap _ (p ≫ s))).app d).hom.toAlgHom
      ((q ≫ mapsUnderFormsEquiv _ (ordinaryTensor ((sheetsIncl (coordinateSheets hmap)).obj z).alg A)
        d φ.down).hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin r) k)),
    sub_section_mem_kernelForms p s hs _ (mem_zeroCycles_of_hom _
      (MvPolynomial.X i : MvPolynomial (Fin r) k)).1
      (mem_zeroCycles_of_hom _ (MvPolynomial.X i : MvPolynomial (Fin r) k)).2⟩

/-- **The values at the coordinates in the kernel.** -/
def kernelValue :
    Levels.inclusion (CoordinatePoints hmap) 0 ⋙ cylinderMaps p hmap (resolvedOfAlgebra k H) ⟶
      sheetsIncl (coordinateSheets hmap) ⋙ coefficientGroup (kernelTuples p r) ⋙
        underlyingSSet where
  app z :=
    { app := fun d => ↾fun φ =>
        (valueEquiv p r _ d).symm fun i => kernelCoordinate hmap p s hs q z φ i
      naturality := fun d d' θ => by
        ext φ
        refine (valueEquiv p r _ d').injective (funext fun i => ?_)
        refine (congrFun ((valueEquiv p r _ d').apply_symm_apply _) i).trans ?_
        refine Eq.trans ?_ ((LanglandsStatement.FormalLine.valueEquiv_map p r _ θ _ i).trans
          (congrArg (LanglandsStatement.FormalLine.kernelFormsMap _ θ)
            (congrFun ((valueEquiv p r _ d).apply_symm_apply
              fun i => kernelCoordinate hmap p s hs q z φ i) i))).symm
        refine Subtype.ext ?_
        let a := mapsUnderFormsEquiv _ (ordinaryTensor
          ((sheetsIncl (coordinateSheets hmap)).obj z).alg A) d φ.down
        let T := (tensorForms (ordinaryTensor
          ((sheetsIncl (coordinateSheets hmap)).obj z).alg A)).map θ
        let E := tensorFormsHom (ordinaryTensorMap
          ((sheetsIncl (coordinateSheets hmap)).obj z).alg (p ≫ s))
        let X : (polynomialDGAlgebra k r).1.obj.carrier :=
          (MvPolynomial.X i : MvPolynomial (Fin r) k)
        refine (congrArg (fun b => (q ≫ b).hom.toAlgHom X -
          (E.app d').hom.toAlgHom ((q ≫ b).hom.toAlgHom X))
            (mapsUnderFormsEquiv_map (R := semifreeResolution (CommDGAlgCat.ofAlgebra k H))
              θ φ.down)).trans ?_
        change T.hom.toAlgHom ((q ≫ a).hom.toAlgHom X) -
          (E.app d').hom.toAlgHom (T.hom.toAlgHom ((q ≫ a).hom.toAlgHom X)) =
          T.hom.toAlgHom ((q ≫ a).hom.toAlgHom X -
            (E.app d).hom.toAlgHom ((q ≫ a).hom.toAlgHom X))
        rw [map_sub]
        exact congrArg (_ - ·) (congrArg (fun f => f.hom.toAlgHom ((q ≫ a).hom.toAlgHom X))
          (E.naturality θ)) }
  naturality z w g := by
    ext d φ
    refine (valueEquiv p r _ d).injective (funext fun i => Subtype.ext ?_)
    refine (congrArg Subtype.val (congrFun ((valueEquiv p r _ d).apply_symm_apply _) i)).trans ?_
    refine Eq.trans ?_ (LanglandsStatement.FormalLine.valueEquiv_transfer p r
      ((sheetsIncl (coordinateSheets hmap)).map g) d _ i).symm
    let f := (sheetsIncl (coordinateSheets hmap)).map g
    let a := mapsUnderFormsEquiv _ (ordinaryTensor
      ((sheetsIncl (coordinateSheets hmap)).obj z).alg A) d φ.down
    let T := (tensorFormsHom (pointTensorMap A f)).app d
    let E := fun v : SheetsOf (coordinateSheets hmap) => (tensorFormsHom (ordinaryTensorMap
      ((sheetsIncl (coordinateSheets hmap)).obj v).alg (p ≫ s))).app d
    let X : (polynomialDGAlgebra k r).1.obj.carrier :=
      (MvPolynomial.X i : MvPolynomial (Fin r) k)
    refine Eq.trans ?_ (congrArg T.hom.toAlgHom (congrArg Subtype.val
      (congrFun ((valueEquiv p r _ d).apply_symm_apply
        fun i => kernelCoordinate hmap p s hs q z φ i) i))).symm
    have hg : mapsUnderFormsEquiv _ _ d (((Levels.inclusion (CoordinatePoints hmap) 0 ⋙
        cylinderMaps p hmap (resolvedOfAlgebra k H)).map g).app d φ).down = a ≫ T := by
      refine (mapsUnderFormsEquiv_postcomp _ d φ.down).trans (congrArg (fun m => a ≫ m) ?_)
      exact congrArg (fun m => (tensorFormsHom m).app d)
        (congrArg₂ tensorMap rfl ((arrowModel p).map_id _))
    refine (congrArg (fun b => (q ≫ b).hom.toAlgHom X -
      (E w).hom.toAlgHom ((q ≫ b).hom.toAlgHom X)) hg).trans ?_
    change T.hom.toAlgHom ((q ≫ a).hom.toAlgHom X) -
      (E w).hom.toAlgHom (T.hom.toAlgHom ((q ≫ a).hom.toAlgHom X)) =
      T.hom.toAlgHom ((q ≫ a).hom.toAlgHom X - (E z).hom.toAlgHom ((q ≫ a).hom.toAlgHom X))
    rw [map_sub]
    exact congrArg (_ - ·) (congrArg (fun m => m.hom.toAlgHom ((q ≫ a).hom.toAlgHom X))
      (tensorFormsHom_square (pointTensorMap A f) (pointTensorMap A f)
        (LanglandsStatement.FormalLine.pointTensorMap_natural (p ≫ s) f) d))

include hs in
/-- **Strict families over the cylinder with constant end outside the component of the
constant**, when the sections of the coefficients have two components. -/
theorem exists_cylinderMaps_section_ne [Algebra.Smooth k H]
    (hp : Function.Surjective p.hom.toAlgHom)
    (hsq : ∀ a b, p.hom.toAlgHom a = 0 → p.hom.toAlgHom b = 0 → a * b = 0)
    (hH : ∀ ε : H →ₐ[k] k, Nontrivial (RingHom.ker ε).Cotangent)
    (hC : ∀ n, 0 < n → ¬Subsingleton (SSet.π₀ (mapOver
      (𝟙 (nerve (SheetsOf (coordinateSheets hmap)))) (Export.relativeNerve.proj
        (sheetsIncl (coordinateSheets hmap) ⋙ coefficientGroup (kernelTuples p n) ⋙
          underlyingSSet)))))
    (u : ((semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).obj
      (groundIndex k)) _⦋0⦌) :
    let R := SSet.mapπ₀ (mapOver.precomp SSet.ι₁ rfl
      (Export.relativeNerve.proj (cylinderMaps p hmap (resolvedOfAlgebra k H))) :
        mapOver (indexCylinder (CoordinatePoints hmap)) _ ⟶ _)
    let x₀ := SSet.π₀.mk (SSet.yonedaEquiv (constantSectionsOn
      (cylinderConstant p hmap (resolvedOfAlgebra k H) u)
      (indexCylinder (CoordinatePoints hmap))))
    (R ⁻¹' {R x₀}).Nontrivial := by
  intro R x₀
  obtain ⟨εH, hu⟩ := exists_eq_homVertex_resolutionPointMap u.down
  replace hu : u = ULift.up (homVertex (resolutionPointMap εH (groundAlgebra k))) :=
    ULift.ext _ _ hu
  obtain ⟨n, f, b, hb⟩ := LanglandsStatement.FormalLine.exists_cotangentLifts εH
  obtain ⟨q, hq⟩ := exists_coordinateMap (k := k) fun i => (f i : H)
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    have := hH εH
    have : Subsingleton (RingHom.ker εH).Cotangent :=
      ⟨fun x y => b.repr.injective (Subsingleton.elim _ _)⟩
    exact false_of_nontrivial_of_subsingleton (RingHom.ker εH).Cotangent
  let J := coordinateSheets hmap
  let G := sheetsIncl J ⋙ splitFibres εH p ⋙ SSet.uliftFunctor.{u + 1, u}
  let C' := sheetsIncl J ⋙ coefficientGroup (kernelTuples p n) ⋙ underlyingSSet
  let α := splitFibresStart hmap p εH
  let v : G ⟶ C' := Functor.whiskerLeft (sheetsIncl J)
    (LanglandsStatement.FormalLine.splitFibresValue p f q hq)
  have hv : α ≫ kernelValue hmap p s hs q = v := by
    ext z d φ
    refine (valueEquiv p n _ d).injective (funext fun i => Subtype.ext ?_)
    refine (congrArg Subtype.val (congrFun ((valueEquiv p n _ d).apply_symm_apply _) i)).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val
      (congrFun ((valueEquiv p n _ d).apply_symm_apply _) i)).symm
    have hmem := LanglandsStatement.FormalLine.variableValue_mem p f q hq
      ((sheetsIncl J).obj z) ((fibrePrecomp _ _ q).app d φ.down) i
    refine Eq.trans ?_ (variableValue_fibrePrecomp _ _ q (fun _ => rfl) φ.down i).symm
    rw [variableValue_fibrePrecomp _ _ q (fun _ => rfl) φ.down i] at hmem
    exact (congrArg (_ - ·) (section_eq_zero_of_kernel p s _
      (mem_kernelCycles.1 hmem).2.2)).trans (sub_zero _)
  have hw : HigherCat.IsWeakEquivalence
      (mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat v) (Monadicity.nerveMapNat_proj v)) :=
    Monadicity.isWeakEquivalence_postcomp_nerveMapNat
      (fun z => LanglandsStatement.FormalLine.kanComplex_splitFibres εH p hp _)
      (LanglandsStatement.FormalLine.kanComplex_coefficientDiagram J _)
      (fun z => LanglandsStatement.FormalLine.isWeakEquivalence_splitFibresValue p f q hq hsq b hb
        _) _
  have hinj : Function.Injective (SSet.mapπ₀ (mapOver.postcomp (𝟙 _)
      (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α))) := by
    refine Function.Injective.of_comp (f := SSet.mapπ₀ (mapOver.postcomp (𝟙 _)
      (Monadicity.nerveMapNat (kernelValue hmap p s hs q))
      (Monadicity.nerveMapNat_proj (kernelValue hmap p s hs q)))) ?_
    have h : mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α) ≫
        mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat (kernelValue hmap p s hs q))
          (Monadicity.nerveMapNat_proj _) =
        mapOver.postcomp (𝟙 (nerve (SheetsOf J))) (Monadicity.nerveMapNat v)
          (Monadicity.nerveMapNat_proj v) := by
      simp only [← hv]
      apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
        mapOver.whiskerLeft_postcomp_ev, reassoc_of% mapOver.whiskerLeft_postcomp_ev]
      rfl
    convert hw.bijective_mapπ₀.1 using 1
    funext a
    rw [← h, SSet.mapπ₀_comp_apply]
    rfl
  exact exists_indexCylinder_section_ne α (splitFibresStart_const hmap p εH) _
    (splitFibresPoint hmap p εH) (splitFibresPoint_comp hmap p εH hu) hinj fun h =>
      hC n hn hw.bijective_mapπ₀.2.subsingleton

end DerivedGeometry

end
