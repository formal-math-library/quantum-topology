import Canon.Lemmas.DerivedGeometry.DG.FormDegree
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingFibration
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingSquare
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.KernelCyclesTensor
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsDiagram
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Split fibres over the points of the de Rham line are coefficients

Let `p : S ⟶ T` have a square-zero kernel and `H` be a smooth algebra with `r` coordinates at a
rational point. Over a point `z` of the de Rham line the fibre at the point of the maps out of
the resolution of `H` along `z.alg ⊗ p` is, naturally in `z` and up to equivalence, `z.alg` tensor
the simplicial module of `r`-tuples of cycles of degree zero in the kernel of `p` with forms.
For `C ⊕ N[j] → C` with `j` at least two this module vanishes below dimension two.

## Main definitions

* `DerivedGeometry.fibreSquareMap`: the map of fibres of a square of algebras.
* `LanglandsStatement.FormalLine.splitFibres`: the diagram of fibres.
* `LanglandsStatement.FormalLine.kernelTuples`: the coefficients.
* `LanglandsStatement.FormalLine.splitFibresValue`: the comparison.

## Main results

* `LanglandsStatement.FormalLine.isWeakEquivalence_splitFibresValue`
* `LanglandsStatement.FormalLine.subsingleton_kernelTuples_squareZeroShift`
-/

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat
open scoped TensorProduct

namespace DerivedGeometry

universe u

variable {k : Type u} [CommRing k] {R S T S' T' : CommDGAlgCat.{u} k} {p : S ⟶ T} {p' : S' ⟶ T'}

/-- A square of algebras, with forms. -/
theorem tensorFormsHom_square (a : S ⟶ S') (b : T ⟶ T') (h : a ≫ p' = p ≫ b)
    (d : SimplexCategoryᵒᵖ) :
    (tensorFormsHom a).app d ≫ (tensorFormsHom p').app d =
      (tensorFormsHom p).app d ≫ (tensorFormsHom b).app d := by
  rw [← NatTrans.comp_app, ← tensorFormsHom_comp, h, tensorFormsHom_comp, NatTrans.comp_app]

variable {u₀ : R ⟶ T} {u₁ : R ⟶ T'}

/-- **The map of fibres of a square of algebras.** -/
def fibreSquareMap (a : S ⟶ S') (b : T ⟶ T') (h : a ≫ p' = p ≫ b) (hu : u₀ ≫ b = u₁) :
    (fibre (mapsPostcomp R p) (homVertex u₀) : SSet.{u}) ⟶
      (fibre (mapsPostcomp R p') (homVertex u₁) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibre (mapsPostcomp R p) (homVertex u₀)).ι ≫ mapsPostcomp R a) (by
    rintro d _ ⟨φ, rfl⟩
    refine (mem_fibre_homVertex p' u₁ _).2 ?_
    refine (congrArg (· ≫ (tensorFormsHom p').app d) (mapsUnderFormsEquiv_postcomp a d φ.1)).trans
      ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (tensorFormsHom_square a b h d)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((mem_fibre_homVertex p u₀ φ.1).1 φ.2)).trans ?_)
    rw [← hu, Category.assoc, Category.assoc, constants_tensorFormsHom])

/-- The map of fibres on simplices. -/
theorem fibreHom_fibreSquareMap (a : S ⟶ S') (b : T ⟶ T') (h : a ≫ p' = p ≫ b)
    (hu : u₀ ≫ b = u₁) {d : SimplexCategoryᵒᵖ}
    (φ : (fibre (mapsPostcomp R p) (homVertex u₀) : SSet.{u}).obj d) :
    fibreHom ((fibreSquareMap a b h hu).app d φ) = fibreHom φ ≫ (tensorFormsHom a).app d :=
  mapsUnderFormsEquiv_postcomp a d φ.1

/-- The square of identities gives the identity. -/
theorem fibreSquareMap_id (a : S ⟶ S) (b : T ⟶ T) (h : a ≫ p = p ≫ b) (hu : u₀ ≫ b = u₀)
    (ha : a = 𝟙 S) : fibreSquareMap a b h hu = 𝟙 _ := by
  subst ha
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun φ => fibre_ext ?_
  refine (fibreHom_fibreSquareMap _ _ _ _ φ).trans ?_
  rw [tensorFormsHom_id]
  exact Category.comp_id _

/-- A composite of squares gives the composite. -/
theorem fibreSquareMap_comp {S'' T'' : CommDGAlgCat.{u} k} {p'' : S'' ⟶ T''} {u₂ : R ⟶ T''}
    (a : S ⟶ S') (b : T ⟶ T') (h : a ≫ p' = p ≫ b) (hu : u₀ ≫ b = u₁) (a' : S' ⟶ S'')
    (b' : T' ⟶ T'') (h' : a' ≫ p'' = p' ≫ b') (hu' : u₁ ≫ b' = u₂) (c : S ⟶ S'') (e : T ⟶ T'')
    (hc : c ≫ p'' = p ≫ e) (he : u₀ ≫ e = u₂) (hac : c = a ≫ a') :
    fibreSquareMap c e hc he = fibreSquareMap a b h hu ≫ fibreSquareMap a' b' h' hu' := by
  subst hac
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun φ => fibre_ext ?_
  refine (fibreHom_fibreSquareMap _ _ _ _ φ).trans ?_
  refine Eq.trans ?_ ((fibreHom_fibreSquareMap a' b' h' hu' _).trans
    (congrArg (· ≫ _) (fibreHom_fibreSquareMap a b h hu φ))).symm
  rw [tensorFormsHom_comp, NatTrans.comp_app, Category.assoc]

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The fibres of the maps out of a semifree algebra along a surjection are Kan complexes. -/
theorem kanComplex_fibre_mapsPostcomp [Algebra ℚ k] (hR : IsSemifree R)
    (hp : Function.Surjective p.hom.toAlgHom) (v : (mapsUnderForms R T : SSet.{u}) _⦋0⦌) :
    SSet.KanComplex (fibre (mapsPostcomp R p) v : SSet.{u}) := by
  have := fibration_mapsPostcomp p hR hp
  have hv := isPullback_fibre_point (mapsPostcomp R p) v
  have : Fibration (SSet.stdSimplex.isTerminalObj₀.from (fibre (mapsPostcomp R p) v : SSet.{u})) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback hv
      ((SSet.modelCategoryQuillen.fibration_iff (mapsPostcomp R p)).1 inferInstance))
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  exact (isFibrant_iff_of_isTerminal
    (SSet.stdSimplex.isTerminalObj₀.from (fibre (mapsPostcomp R p) v : SSet.{u}))
    SSet.stdSimplex.isTerminalObj₀).2 inferInstance

end DerivedGeometry

namespace LanglandsStatement.FormalLine

open DerivedGeometry DerivedGeometry.DeRhamLine CommDGAlgCat

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Algebra k H]
  {S T : CommDGAlgCat.{u} k} (εH : H →ₐ[k] k) (p : S ⟶ T)

/-- The map of algebras of a map of points, in degree zero. -/
abbrev pointAlgMap {z w : LinePoint k} (f : z ⟶ w) : ofAlgebra k z.alg ⟶ ofAlgebra k w.alg :=
  (ofAlgebraFunctor k).map (CommAlgCat.ofHom f.toAlgHom)

/-- The map of a tensor product with a map of points. -/
abbrev pointTensorMap (S : CommDGAlgCat.{u} k) {z w : LinePoint k} (f : z ⟶ w) :
    ordinaryTensor z.alg S ⟶ ordinaryTensor w.alg S :=
  tensorMap (pointAlgMap f) (𝟙 S)

omit [Algebra ℚ k] in
/-- Composites of maps of points on tensor products. -/
theorem pointTensorMap_comp {z w v : LinePoint k} (f : z ⟶ w) (g : w ⟶ v) :
    pointTensorMap S (f ≫ g) = pointTensorMap S f ≫ pointTensorMap S g := by
  refine Eq.trans (congrArg₂ tensorMap ?_ (Category.comp_id (𝟙 S)).symm)
    (tensorMap_comp (pointAlgMap f) (𝟙 S) (pointAlgMap g) (𝟙 S))
  rfl

omit [Algebra ℚ k] in
/-- Maps of points commute with the map. -/
theorem pointTensorMap_natural {z w : LinePoint k} (f : z ⟶ w) :
    pointTensorMap S f ≫ ordinaryTensorMap w.alg p =
      ordinaryTensorMap z.alg p ≫ pointTensorMap T f := by
  exact (tensorMap_comp _ _ _ _).symm.trans
    ((congrArg₂ tensorMap ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp p).trans (Category.comp_id p).symm)).trans (tensorMap_comp _ _ _ _))

/-- The point is preserved by maps. -/
theorem resolutionPointMap_comp {A B : CommDGAlgCat.{u} k} (g : A ⟶ B) :
    resolutionPointMap εH A ≫ g = resolutionPointMap εH B :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => by
    refine (congrArg g.hom.toAlgHom (resolutionPointMap_apply εH A x)).trans ?_
    exact (g.hom.toAlgHom.commutes _).trans (resolutionPointMap_apply εH B x).symm))

/-- The fibre at the point over a point of the line. -/
abbrev splitFibre (z : LinePoint k) : SSet.{u} :=
  (fibre (mapsPostcomp (semifreeResolution (ofAlgebra k H)) (ordinaryTensorMap z.alg p))
    (homVertex (resolutionPointMap εH (ordinaryTensor z.alg T))) : SSet.{u})

/-- **The diagram of fibres at the point.** -/
def splitFibres : LinePoint k ⥤ SSet.{u} where
  obj z := splitFibre εH p z
  map f := fibreSquareMap (pointTensorMap S f) (pointTensorMap T f) (pointTensorMap_natural p f)
    (resolutionPointMap_comp εH _)
  map_id _ := fibreSquareMap_id _ _ _ _ tensorMap_id
  map_comp f g := fibreSquareMap_comp _ _ _ _ _ _ _ _ _ _ _ _ (pointTensorMap_comp f g)

/-- The cycles of degree zero in the kernel with forms. -/
abbrev kernelForms {A B : CommDGAlgCat.{u} k} (q : A ⟶ B) (d : SimplexCategoryᵒᵖ) :
    Submodule k ((tensorForms A).obj d).obj.carrier :=
  kernelCycles ((tensorFormsHom q).app d) 0

/-- The cycles in the kernel along a simplicial operator. -/
abbrev kernelFormsMap {A B : CommDGAlgCat.{u} k} (q : A ⟶ B) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') : kernelForms q d →ₗ[k] kernelForms q d' :=
  kernelCyclesMap ((tensorForms A).map θ) ((tensorForms B).map θ) ((tensorFormsHom q).naturality θ)

variable (r : ℕ)

/-- **The coefficients: tuples of cycles of degree zero in the kernel with forms.** -/
def kernelTuples : SimplicialObject (ModuleCat.{u + 1} k) where
  obj d := ModuleCat.of k (ULift.{u + 1} (Fin r → kernelForms p d))
  map θ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    (kernelFormsMap p θ).compLeft (Fin r) ∘ₗ ULift.moduleEquiv.toLinearMap)
  map_id d := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine ULift.down_injective (funext fun i => Subtype.ext ?_)
    exact congrArg (fun g => g.hom.toAlgHom (v.down i).1) ((tensorForms S).map_id d)
  map_comp θ θ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine ULift.down_injective (funext fun i => Subtype.ext ?_)
    exact congrArg (fun g => g.hom.toAlgHom (v.down i).1) ((tensorForms S).map_comp θ θ')

/-- A tensor with a tuple is a tuple of cycles with coefficients. -/
def valueEquiv (z : LinePoint k) (d : SimplexCategoryᵒᵖ) :
    z.alg ⊗[k] ((kernelTuples p r).obj d : Type (u + 1)) ≃ₗ[k]
      (Fin r → kernelForms (ordinaryTensorMap z.alg p) d) :=
  LinearEquiv.lTensor z.alg ULift.moduleEquiv ≪≫ₗ
    TensorProduct.piRight k k z.alg (fun _ : Fin r => kernelForms p d) ≪≫ₗ
      LinearEquiv.piCongrRight fun _ => LinearEquiv.ofBijective
        (kernelCyclesTensor z.alg ((polynomialForms k).obj d) p 0)
        (bijective_kernelCyclesTensor z.alg _ p 0)

omit [Algebra ℚ k] in
/-- The tuple of a pure tensor. -/
theorem valueEquiv_tmul (z : LinePoint k) (d : SimplexCategoryᵒᵖ) (a : z.alg)
    (v : ((kernelTuples p r).obj d : Type (u + 1))) (i : Fin r) :
    valueEquiv p r z d (a ⊗ₜ v) i =
      kernelCyclesTensor z.alg ((polynomialForms k).obj d) p 0 (a ⊗ₜ v.down i) := by
  simp [valueEquiv]
  rfl

omit [Algebra ℚ k] in
/-- The tuples are natural in the simplex. -/
theorem valueEquiv_map (z : LinePoint k) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : z.alg ⊗[k] ((kernelTuples p r).obj d : Type (u + 1))) (i : Fin r) :
    valueEquiv p r z d' (LinearMap.lTensor z.alg ((kernelTuples p r).map θ).hom x) i =
      kernelFormsMap (ordinaryTensorMap z.alg p) θ (valueEquiv p r z d x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a v =>
    rw [LinearMap.lTensor_tmul, valueEquiv_tmul, valueEquiv_tmul]
    refine Subtype.ext (Eq.symm ?_)
    refine Eq.trans ?_ (kernelCyclesTensor_natural (p := p) (n := 0) (𝟙 z.alg)
      ((polynomialForms k).map θ) a (v.down i) (kernelFormsMap p θ (v.down i)) rfl)
    show ((tensorForms (ordinaryTensor z.alg S)).map θ).hom.toAlgHom _ = _
    rw [CategoryTheory.Functor.map_id, tensorMap_id]
    rfl

omit [Algebra ℚ k] in
/-- The tuples are natural in the point. -/
theorem valueEquiv_transfer {z w : LinePoint k} (f : z ⟶ w) (d : SimplexCategoryᵒᵖ)
    (x : z.alg ⊗[k] ((kernelTuples p r).obj d : Type (u + 1))) (i : Fin r) :
    (valueEquiv p r w d (transfer _ f x) i).1 =
      ((tensorFormsHom (pointTensorMap S f)).app d).hom.toAlgHom (valueEquiv p r z d x i).1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply, ZeroMemClass.coe_zero]
  | add x y hx hy => simp only [map_add, Pi.add_apply, Submodule.coe_add, hx, hy]
  | tmul a v =>
    rw [transfer_tmul, valueEquiv_tmul, valueEquiv_tmul]
    refine (kernelCyclesTensor_natural (p := p) (n := 0) (CommAlgCat.ofHom f.toAlgHom)
      (𝟙 ((polynomialForms k).obj d)) a (v.down i) (v.down i) ?_).symm
    rw [tensorMap_id]
    rfl

variable {εH r} (f : Fin r → RingHom.ker εH)
  (q : (polynomialDGAlgebra k r).1 ⟶ semifreeResolution (ofAlgebra k H))
  (hq : ∀ i, (resolutionProj (ofAlgebra k H)).hom.toAlgHom
    (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin r) k)) = (f i : H))

include hq in
/-- The point kills the coordinates. -/
theorem resolutionPointMap_coordinate (A : CommDGAlgCat.{u} k) (i : Fin r) :
    (resolutionPointMap εH A).hom.toAlgHom
      (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin r) k)) = 0 := by
  rw [resolutionPointMap_apply, hq, RingHom.mem_ker.1 (f i).2, map_zero]

/-- The fibre of the maps out of the polynomial algebra on the coordinates. -/
abbrev coordinateFibre (z : LinePoint k) : SSet.{u} :=
  (fibre (mapsPostcomp (polynomialDGAlgebra k r).1 (ordinaryTensorMap z.alg p))
    (homVertex (q ≫ resolutionPointMap εH (ordinaryTensor z.alg T))) : SSet.{u})

include hq in
/-- The values of a simplex at the variables are cycles in the kernel. -/
theorem variableValue_mem (z : LinePoint k) {d : SimplexCategoryᵒᵖ}
    (ψ : (coordinateFibre p q z).obj d) (i : Fin r) :
    variableValue (ordinaryTensorMap z.alg p) (resolutionPointMap εH _) q ψ i ∈
      kernelForms (ordinaryTensorMap z.alg p) d := by
  refine mem_kernelCycles.2 ⟨(mem_zeroCycles_of_hom (fibreHom ψ)
    (MvPolynomial.X i : MvPolynomial (Fin r) k)).1, (mem_zeroCycles_of_hom (fibreHom ψ)
    (MvPolynomial.X i : MvPolynomial (Fin r) k)).2, ?_⟩
  refine (congrArg (fun G : (polynomialDGAlgebra k r).1 ⟶ _ =>
    G.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin r) k)) (fibreHom_comp ψ)).trans ?_
  exact (congrArg (constants _ d).hom.toAlgHom
    (resolutionPointMap_coordinate f q hq _ i)).trans (map_zero _)

/-- The values at the variables, as coefficients. -/
def coordinateValue (z : LinePoint k) :
    SSet.uliftFunctor.{u + 1, u}.obj (coordinateFibre (εH := εH) p q z) ⟶
      underlyingSSet.obj ((coefficientGroup (kernelTuples p r)).obj z) where
  app d := ↾fun ψ => (valueEquiv p r z d).symm fun i => ⟨_, variableValue_mem p f q hq z ψ.down i⟩
  naturality d d' θ := by
    ext ψ
    refine (valueEquiv p r z d').injective (funext fun i => ?_)
    refine (congrFun ((valueEquiv p r z d').apply_symm_apply _) i).trans ?_
    refine Eq.trans ?_ ((valueEquiv_map p r z θ _ i).trans (congrArg (kernelFormsMap _ θ)
      (congrFun ((valueEquiv p r z d).apply_symm_apply
        fun i => ⟨_, variableValue_mem p f q hq z ψ.down i⟩) i))).symm
    exact Subtype.ext (variableValue_map _ _ q θ ψ.down i)

/-- **The values at the variables are the coefficients.** -/
theorem isIso_coordinateValue (z : LinePoint k) : IsIso (coordinateValue p f q hq z) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ⟨?_, fun x => ?_⟩
  · intro ψ ψ' h
    refine ULift.ext _ _ (eq_of_variableValue _ _ q fun i => ?_)
    exact congrArg Subtype.val (congrFun ((valueEquiv p r z d).symm.injective h) i)
  · let v := valueEquiv p r z d x
    obtain ⟨ψ, hψ⟩ := exists_variableValue_eq (d := d) (ordinaryTensorMap z.alg p)
      (resolutionPointMap εH _) q (resolutionPointMap_coordinate f q hq _)
      (fun i => ⟨(v i).1, (mem_kernelCycles.1 (v i).2).1, (mem_kernelCycles.1 (v i).2).2.1⟩)
      (fun i => (mem_kernelCycles.1 (v i).2).2.2)
    refine ⟨⟨ψ⟩, (valueEquiv p r z d).injective ?_⟩
    exact ((valueEquiv p r z d).apply_symm_apply _).trans (funext fun i => Subtype.ext (hψ i))

/-- **The comparison of the fibres with the coefficients.** -/
def splitFibresValue :
    splitFibres εH p ⋙ SSet.uliftFunctor.{u + 1, u} ⟶
      coefficientGroup (kernelTuples p r) ⋙ underlyingSSet where
  app z := SSet.uliftFunctor.{u + 1, u}.map (fibrePrecomp _ _ q) ≫ coordinateValue p f q hq z
  naturality z w g := by
    ext d φ
    refine (valueEquiv p r w d).injective (funext fun i => Subtype.ext ?_)
    refine (congrArg Subtype.val (congrFun ((valueEquiv p r w d).apply_symm_apply _) i)).trans ?_
    refine Eq.trans ?_ (valueEquiv_transfer p r g d _ i).symm
    refine Eq.trans ?_ (congrArg ((tensorFormsHom (pointTensorMap S g)).app d).hom.toAlgHom
      (congrArg Subtype.val (congrFun ((valueEquiv p r z d).apply_symm_apply _) i))).symm
    refine (variableValue_fibrePrecomp _ _ q (fun _ => rfl) _ i).trans
      (Eq.trans ?_ (congrArg ((tensorFormsHom (pointTensorMap S g)).app d).hom.toAlgHom
        (variableValue_fibrePrecomp _ _ q (fun _ => rfl) φ.down i)).symm)
    exact congrArg (fun G : semifreeResolution (ofAlgebra k H) ⟶ _ => G.hom.toAlgHom
      (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin r) k))) (fibreHom_fibreSquareMap
      (pointTensorMap S g) (pointTensorMap T g) (pointTensorMap_natural p g)
      (resolutionPointMap_comp εH _) φ.down)

/-- **The fibres at the point are the coefficients, up to equivalence.** -/
theorem isWeakEquivalence_splitFibresValue [Algebra.Smooth k H]
    (hp : ∀ a b, p.hom.toAlgHom a = 0 → p.hom.toAlgHom b = 0 → a * b = 0)
    (b : Module.Basis (Fin r) k (RingHom.ker εH).Cotangent)
    (hb : ∀ i, b i = (RingHom.ker εH).toCotangent (f i)) (z : LinePoint k) :
    HigherCat.IsWeakEquivalence ((splitFibresValue p f q hq).app z) := by
  have h := isWeakEquivalence_fibrePrecomp_resolution εH f b hb (ordinaryTensorMap z.alg p)
    (ordinaryTensorMap_mul_eq_zero z.alg hp) q hq
  have := isIso_coordinateValue p f q hq z
  exact ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 h))).comp
      (HigherCat.isWeakEquivalence_of_isIso _)

omit [Algebra ℚ k] in
/-- For a flat algebra the map on tensors stays surjective. -/
theorem surjective_ordinaryTensorMap (hp : Function.Surjective p.hom.toAlgHom) (z : LinePoint k) :
    Function.Surjective (ordinaryTensorMap z.alg p).hom.toAlgHom := by
  intro y
  obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective z.alg (g := p.hom.toAlgHom.toLinearMap) hp
    ((GradedTensorProduct.of k (ofAlgebra k z.alg).obj.deg T.obj.deg).symm y)
  refine ⟨GradedTensorProduct.of k (ofAlgebra k z.alg).obj.deg S.obj.deg x, ?_⟩
  refine Eq.trans ?_ ((GradedTensorProduct.of k (ofAlgebra k z.alg).obj.deg
    T.obj.deg).apply_symm_apply y)
  rw [← hx]
  clear hx
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact map_zero (ordinaryTensorMap z.alg p).hom.toAlgHom
  | add v v' hv hv' =>
    simp only [map_add, ← hv, ← hv']
    exact map_add (ordinaryTensorMap z.alg p).hom.toAlgHom _ _
  | tmul a s => rfl

variable (εH) in
/-- The fibres at the point are Kan complexes when the map is onto. -/
theorem kanComplex_splitFibres (hp : Function.Surjective p.hom.toAlgHom) (z : LinePoint k) :
    SSet.KanComplex ((splitFibres εH p ⋙ SSet.uliftFunctor.{u + 1, u}).obj z) :=
  (SSet.Ulift.kanComplex_iff _).2 (kanComplex_fibre_mapsPostcomp
    (isSemifree_semifreeResolution _) (surjective_ordinaryTensorMap p hp z) _)

variable (r) (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
  [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ}

omit [Algebra ℚ k] in
/-- The projection of a shifted extension is onto. -/
theorem surjective_squareZeroShiftFst :
    Function.Surjective (squareZeroShiftFst k C N j).hom.toAlgHom :=
  fun c => ⟨TrivSqZeroExt.inl c, rfl⟩

omit [Algebra ℚ k] in
/-- A form tensor an element above the dimension has no part of degree zero. -/
theorem homogeneousPart_tm_eq_zero {X : CommDGAlgCat.{u} k} {m : ℕ} (hj : (m : ℤ) < j)
    {s : X.obj.carrier} (hs : s ∈ X.obj.deg j)
    (w : ((polynomialForms k).obj (op ⦋m⦌)).obj.carrier) :
    homogeneousPart (tensor X ((polynomialForms k).obj (op ⦋m⦌))) 0 (tm s w) = 0 := by
  induction w using DirectSum.Decomposition.inductionOn
      ((polynomialForms k).obj (op ⦋m⦌)).obj.deg with
  | zero => rw [tm_zero]; exact map_zero _
  | add w w' h h' => rw [tm_add]; exact (map_add _ _ _).trans (by rw [h, h', add_zero])
  | @homogeneous a w =>
    by_cases ha : j + a = 0
    · have hw : (w.1 : PolynomialForm k m) ∈ PolynomialForm.deg k m a := w.2
      obtain hw | ⟨i, hi, hw⟩ := PolynomialForm.mem_deg_iff.1 hw
      · exact (congrArg _ ((congrArg (tm s) hw).trans (tm_zero s))).trans (map_zero _)
      · rw [PolynomialForm.form_eq_bot (by omega)] at hw
        exact (congrArg _ ((congrArg (tm s) ((Submodule.mem_bot k).1 hw)).trans
          (tm_zero s))).trans (map_zero _)
    · exact (homogeneousPart_of_mem (tm_mem hs w.2) 0).trans (if_neg ha)

omit [Algebra ℚ k] in
/-- A cycle of degree zero with forms in the kernel of a shift above the dimension is zero. -/
theorem kernelForms_squareZeroShift_eq_zero (m : ℕ) (hj : (m : ℤ) < j)
    (x : kernelForms (squareZeroShiftFst k C N j) (op ⦋m⦌)) : x = 0 := by
  let p₀ := squareZeroShiftFst k C N j
  let X := squareZeroShift k C N j
  let K := LinearMap.ker p₀.hom.toAlgHom.toLinearMap
  obtain ⟨h₁, -, h₃⟩ := mem_kernelCycles.1 x.2
  obtain ⟨u, hu⟩ := (Module.Flat.rTensor_exact (PolynomialForm k m)
    (LinearMap.exact_subtype_ker_map p₀.hom.toAlgHom.toLinearMap)
      (formsCoefficients X m x.1)).1 ((formsCoefficients_tensorFormsHom p₀ x.1).symm.trans
        ((congrArg (formsCoefficients _ m) h₃).trans (map_zero _)))
  let L : K ⊗[k] PolynomialForm k m →ₗ[k] ((tensorForms X).obj (op ⦋m⦌)).obj.carrier :=
    (homogeneousPart ((tensorForms X).obj (op ⦋m⦌)) 0) ∘ₗ
      (formsCoefficients X m).symm.toLinearMap ∘ₗ LinearMap.rTensor (PolynomialForm k m) K.subtype
  have hL : L = 0 := TensorProduct.ext' fun s w => homogeneousPart_tm_eq_zero hj
    (X := X) ⟨fun _ => LinearMap.mem_ker.1 s.2, fun h => absurd rfl h⟩ w
  refine Subtype.ext ((mem_iff_homogeneousPart.1 h₁).symm.trans ?_)
  refine Eq.trans (congrArg (homogeneousPart _ 0) ?_) (LinearMap.congr_fun hL u)
  exact ((formsCoefficients X m).symm_apply_apply x.1).symm.trans
    (congrArg (formsCoefficients X m).symm hu.symm)

omit [Algebra ℚ k] in
/-- **The coefficients of a shift vanish below its degree.** -/
theorem subsingleton_kernelTuples_squareZeroShift (m : ℕ) (hj : (m : ℤ) < j) :
    Subsingleton ((kernelTuples (squareZeroShiftFst k C N j) r).obj (op ⦋m⦌)) :=
  ⟨fun _ _ => ULift.down_injective
    (funext fun _ => (kernelForms_squareZeroShift_eq_zero C N m hj _).trans
      (kernelForms_squareZeroShift_eq_zero C N m hj _).symm)⟩

end LanglandsStatement.FormalLine

end
