import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.ChartGenerator
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SupportedQuasiIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorHomCochains

/-!
# Tensoring cochains with sections, out of the free module on an open

The comparison `T ⊗ Hom(L, I) ⟶ Hom(L, T ⊗ I)`, followed by a map `b : T ⊗ I ⟶ J` of complexes
with two actions, takes `t ⊗ z` to the cochain `z` tensored with `t` and mapped by `b`. At the free
module on an open `U` it is so `b` on the second action in the values on the generator, hence a
quasi-isomorphism over `U` when `b` is one and `T ⊗ -` is exact.

These are the statements of `SixOperations.TensorHomGenerator`, with the composite written out.
The values are computed through adjuncts and the steps are separate lemmas, so that the kernel
compares functors and not the complexes they produce.

## Main results

* `LanglandsSatake.map_tensorHomComparison_postcomp_generator`
* `LanglandsSatake.quasiIso_supported_tensorHomComparison_postcomp_generator`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement
  CochainComplex

universe u

namespace LanglandsSatake

open ClassicalLanglands ClassicalLanglands.RelativeBimodule

/-- The adjunct of the adjunct of a transformation into complexes, degree by degree. -/
theorem homEquiv_transpose_f {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} {hF : F.PreservesZeroMorphisms}
    {G : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S} [F.Additive] [G.Additive] (adj : F ⊣ G)
    {J : Type*} [Category* J] {P : J ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    {P' : J ⥤ CochainComplex (SheafOfModules.{u} S') ℤ}
    (τ : P ⟶ P' ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ))
    {σ : P ⋙ @Functor.mapHomologicalComplex _ _ _ _ _ _ _ F hF (ComplexShape.up ℤ) ⟶ P'}
    (hσ : σ = adj.transposeComplexNatTrans τ) (j : J) (n : ℤ) :
    adj.homEquiv ((P.obj j).X n) ((P'.obj j).X n) ((σ.app j).f n) = (τ.app j).f n := by
  subst hσ
  exact (adj.homEquiv _ _).apply_symm_apply _

/-- A composite of transformations of functors into complexes, evaluated on a section. -/
theorem comp_app_f_apply {Z : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {J : Type*} [Category* J] {P P' P'' : J ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    {σ : P ⟶ P'} (τ : P' ⟶ P'') {j : J} {n : ℤ} {U : Opens Z}
    {x : ((P.obj j).X n).val.obj (op U)} {y : ((P'.obj j).X n).val.obj (op U)}
    (hxy : ((σ.app j).f n).val.app (op U) x = y) :
    (((σ ≫ τ).app j).f n).val.app (op U) x = ((τ.app j).f n).val.app (op U) y :=
  congrArg (((τ.app j).f n).val.app (op U)) hxy

/-- An exact functor may be moved out of the homology of a map before a further functor. -/
theorem isIso_map_homologyMap_map {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {C : Type*} [Category* C] (F : SheafOfModules.{u} S' ⥤ C)
    {K L : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ)} (g : K ⟶ L) (i : ℤ)
    (h : IsIso (F.map (G.map (HomologicalComplex.homologyMap g i)))) :
    IsIso (F.map (HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g) i)) :=
  (NatIso.isIso_map_iff (Functor.isoWhiskerRight (G.mapHomologicalComplexHomologyIso i) F) g).2 h

/-- An additive functor keeps its quasi-isomorphisms when the degrees are moved. -/
theorem quasiIso_map_reindexMap {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [G.Additive]
    {K L : CochainComplex (SheafOfModules.{u} S) ℤ} (g : K ⟶ L) (n : ℤ)
    (h : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (reindexMap g n)) :=
  quasiIso_reindexMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g) n

section Functor

variable {Z : TopCat.{u}} {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (G : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ) ⥤
    HomologicalComplex (SheafOfModules.{u} S') (ComplexShape.up ℤ))
  {K L M N : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ)}

/-- Composing with the inverse of an isomorphism keeps quasi-isomorphisms after a functor. -/
theorem quasiIso_map_comp_inv_of (a : K ⟶ L) (e : M ≅ L) (ha : QuasiIso (G.map a)) :
    QuasiIso (G.map (a ≫ e.inv)) := by
  have : IsIso (G.map e.inv) := Functor.map_isIso G _
  rw [G.map_comp]
  infer_instance

/-- A map equal to a quasi-isomorphism after a functor is one, under other names of its ends.
Proved by `rfl`, the hypotheses compare the ends, not the values of the functor. -/
theorem quasiIso_map_congr {L' M' : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ)}
    {b : L ⟶ M} {b' : L' ⟶ M'} (hb : QuasiIso (G.map b)) (hL : L = L') (hM : M = M')
    (h : HEq b b') : QuasiIso (G.map b') := by
  subst hL hM h
  exact hb

/-- The middle of three maps is a quasi-isomorphism after a functor when the composite and the
first are, if the last is an isomorphism. -/
theorem quasiIso_map_middle (a : K ⟶ L) {b : L ⟶ M} {c : M ⟶ N} {r : K ⟶ N}
    (e : a ≫ b ≫ c = r) (h : QuasiIso (G.map r)) (ha : QuasiIso (G.map a)) (hc : IsIso c) :
    QuasiIso (G.map b) := by
  subst e
  have : IsIso (G.map c) := Functor.map_isIso G _
  rw [G.map_comp, G.map_comp] at h
  have := quasiIso_of_comp_left (G.map a) (G.map b ≫ G.map c)
  exact quasiIso_of_comp_right (G.map b) (G.map c)

end Functor

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}

/-- A map out of the tensor product is its adjunct on the values of sections. -/
theorem tensorValue_of_homEquiv {N : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} (inverseImageRing f R.obj)} {g : T.sheafTensorOnSheaves.obj N ⟶ M}
    {a : N ⟶ T.sheafHom.obj M} (ha : T.sheafTensorAdjunction.homEquiv N M g = a)
    {U : Opens X} (t : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    g.val.app (op U) (T.tensorValue N t x) =
      (show T.homSections M.val U from a.val.app (op U) x).1 ⟨U, le_refl U⟩ t := by
  subst ha
  exact (congrArg
    (fun ψ => (show T.homSections M.val U from ψ.val.app (op U) x).1 ⟨U, le_refl U⟩ t)
    (T.sheafTensorAdjunction.homEquiv_unit (f := g))).symm

/-- Maps out of a tensor product agreeing on the values of sections are equal. -/
theorem sheafTensor_hom_ext {N : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} (inverseImageRing f R.obj)} {g g' : T.sheafTensorOnSheaves.obj N ⟶ M}
    (h : ∀ (U : Opens X) (t : T.carrier.obj (op U)) (x : N.val.obj (op U)),
      g.val.app (op U) (T.tensorValue N t x) = g'.val.app (op U) (T.tensorValue N t x)) :
    g = g' := by
  refine (T.sheafTensorAdjunction.homEquiv N M).injective ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun x => T.homSections_ext fun V t => ?_))
  have key : ∀ e : T.sheafTensorOnSheaves.obj N ⟶ M,
      (show T.homSections M.val U.unop from
          (T.sheafTensorAdjunction.homEquiv N M e).val.app U x).1 V t =
        e.val.app (op V.1) (T.tensorValue N t (resHom N (show V.1 ≤ U.unop from V.2) x)) :=
    fun e => by
      refine Eq.trans ?_ (tensorValue_of_homEquiv (g := e) rfl t _).symm
      exact (congrArg (fun ψ : T.homSections M.val V.1 => ψ.1 ⟨V.1, le_refl V.1⟩ t)
        (PresheafOfModules.naturality_apply (T.sheafTensorAdjunction.homEquiv N M e).val
          (homOfLE (show V.1 ≤ U.unop from V.2)).op x)).symm
  exact (key g).trans ((h V.1 t _).trans (key g').symm)

variable (T) in
/-- An exact tensor product keeps quasi-isomorphisms over an open. -/
theorem quasiIso_supported_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves] {U : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L)
    (hg : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      g)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) := by
  refine (quasiIso_supported_iff _).2 fun i x hx => ?_
  have h := (quasiIso_supported_iff g).1 hg i x hx
  have h' : IsIso ((stalkAb (inverseImageRing f R.obj) x).map
      (T.sheafTensorOnSheaves.map (HomologicalComplex.homologyMap g i))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (isStalkLocalAlong_sheafTensor T _ x
      ((ConcreteCategory.isIso_iff_bijective _).1 h))
  exact isIso_map_homologyMap_map T.sheafTensorOnSheaves (stalkAb (inverseImageRing f R.obj) x) g i
    h'

section Generator

variable {S E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' : A ⟶ E'} {ψ : S ⟶ E'}
  (hcomm : ∀ V r s, φ'.hom.app V r * ψ.hom.app V s = ψ.hom.app V s * φ'.hom.app V r)
  (I' : CochainComplex (SheafOfModules.{u} E') ℤ) (U : Opens X)

/-- Over `U` a complex maps by a quasi-isomorphism to the homomorphisms out of the free module on
`U`, restricting to `U` in the values on the generator. -/
theorem exists_generator_lift :
    ∃ ω : reindex (((SheafOfModules.restrictScalars ψ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I') 0 ⟶
          SheafHomComplex.complex hcomm I' (SheafHomComplex.generatorComplex A U 0),
      ω ≫ SheafHomComplex.generatorValue hcomm I' (U := U) 0 =
          reindexMap (complexToDirectImage U _) 0 ∧
        QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ω) := by
  let G := (sectionsSupportedInFunctor (R := S) U).mapHomologicalComplex (ComplexShape.up ℤ)
  let v := SheafHomComplex.generatorValue hcomm I' (U := U) 0
  let w := complexToDirectImage U (((SheafOfModules.restrictScalars ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I')
  have hv : IsIso v :=
    inferInstanceAs (IsIso (SheafHomComplex.generatorValue hcomm I' (U := U) 0))
  refine ⟨reindexMap w 0 ≫ (@asIso _ _ _ _ v hv).inv, (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (@asIso _ _ _ _ v hv).inv_hom_id).trans (Category.comp_id _)), ?_⟩
  have := isIso_supported_complexToDirectImage U (((SheafOfModules.restrictScalars
    ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I')
  exact quasiIso_map_comp_inv_of G (reindexMap w 0) (@asIso _ _ _ _ v hv)
    (quasiIso_map_reindexMap _ w 0 inferInstance)

/-- A map which, after a quasi-isomorphism over `U`, restricts to `U` in the values on the
generator a quasi-isomorphism over `U`, is one. -/
theorem quasiIso_supported_of_generatorValue {L K₀ : CochainComplex (SheafOfModules.{u} S) ℤ}
    {c : K₀ ⟶ ((SheafOfModules.restrictScalars ψ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I'}
    (hc : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map c))
    {a : reindex K₀ 0 ⟶ L}
    (ha : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map a))
    {q : L ⟶ SheafHomComplex.complex hcomm I' (SheafHomComplex.generatorComplex A U 0)}
    (e : a ≫ q ≫ SheafHomComplex.generatorValue hcomm I' (U := U) 0 =
      reindexMap (c ≫ complexToDirectImage U _) 0) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      q) := by
  let G := (sectionsSupportedInFunctor (R := S) U).mapHomologicalComplex (ComplexShape.up ℤ)
  have := isIso_supported_complexToDirectImage U (((SheafOfModules.restrictScalars
    ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I')
  have h₁ : QuasiIso (G.map (c ≫ complexToDirectImage U _)) := by
    rw [G.map_comp]
    infer_instance
  exact quasiIso_map_middle G a e
    (quasiIso_map_reindexMap _ (c ≫ complexToDirectImage U _) 0 h₁) ha
    inferInstance

end Generator

variable (T) in
/-- An exact tensor product keeps complexes acyclic over an open. -/
theorem acyclic_supported_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves] {U : Opens X}
    (C : CochainComplex (SheafOfModules.{u} A) ℤ)
    (h : (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      C).Acyclic) :
    (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)).Acyclic := by
  have h₁ := quasiIso_supported_map_sheafTensor T (0 : C ⟶ C)
    (HomologicalComplex.quasiIso_of_acyclic _ h h)
  rw [Functor.map_zero, Functor.map_zero] at h₁
  exact @HomologicalComplex.acyclic_of_quasiIso_zero _ _ _ _ _ _ h₁

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {I : CochainComplex (SheafOfModules.{u} E) ℤ}
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
  (b : ((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
  (L : CochainComplex (SheafOfModules.{u} A) ℤ) (n : ℤ)

/-- The comparison is the adjunct of tensoring cochains with sections. -/
theorem tensorHomComparison_eq : tensorHomComparison @hT h hφ hπ I =
    T.sheafTensorAdjunction.transposeComplexNatTrans (tensorCochainNatTrans @hT h hφ hπ I) := rfl

/-- The comparison on the value of a section is the cochain tensored with it. -/
theorem tensorHomComparison_tensorValue {W : Opens X} (t : T.carrier.obj (op W))
    (z : SheafHomComplex.Sections I L n φ W) :
    (((tensorHomComparison @hT h hφ hπ I).app (op L)).f n).val.app (op W)
        (T.tensorValue (((SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I).obj
          (op L)).X n) t z) = tensorCochainValue @hT h hφ hπ I L (le_refl W) z t :=
  tensorValue_of_homEquiv (g := ((tensorHomComparison @hT h hφ hπ I).app (op L)).f n)
    (homEquiv_transpose_f (F := T.sheafTensorOnSheaves) T.sheafTensorAdjunction
      (tensorCochainNatTrans @hT h hφ hπ I) (tensorHomComparison_eq @hT h hφ hπ) (op L) n) t z

/-- Followed by a map of targets it is that cochain, mapped. -/
theorem tensorHomComparison_postcomp_tensorValue {W : Opens X} (t : T.carrier.obj (op W))
    (z : SheafHomComplex.Sections I L n φ W) :
    (((tensorHomComparison @hT h hφ hπ I ≫
      SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
        (op L)).f n).val.app (op W) (T.tensorValue
          (((SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I).obj (op L)).X n)
            t z) =
      (((SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
        (op L)).f n).val.app (op W) (tensorCochainValue @hT h hφ hπ I L (le_refl W) z t) :=
  comp_app_f_apply (SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b)
    (tensorHomComparison_tensorValue @hT h hφ hπ L n t z)

variable (U : Opens X)

/-- The value on the generator of a cochain tensored with a section and mapped by `b`. -/
theorem valueAt_tensorCochainValue_comp {W : Opens X} (t : T.carrier.obj (op W)) {a m : ℤ}
    (hm : 0 + a = m)
    (z : SheafHomComplex.Sections I (SheafHomComplex.generatorComplex A U 0) a φ W)
    (x : (I.X m).val.obj (op W))
    (hz : SheafHomComplex.valueAt I W z m hm = restrictSection (I.X m) inf_le_right x) :
    SheafHomComplex.valueAt J W ((tensorCochainValue hT h hφ hπ I _ (le_refl W) z t).comp
        (HomComplex.Cochain.ofHom (SheafHomComplex.targetMap b W)) (add_zero a)) m hm =
      restrictSection (J.X m) (inf_le_right : U ⊓ W ≤ W)
        ((b.f m).val.app (op W) (show ((secondTensor hT h hφ hπ).obj (I.X m)).val.obj (op W) from
          T.tensorValue ((SheafOfModules.restrictScalars π).obj (I.X m)) t x)) := by
  let N := (SheafOfModules.restrictScalars π).obj (I.X m)
  let y : (I.X m).val.obj (op (W ⊓ U)) :=
    (z.v 0 m hm).val.app (op U) (SheafHomComplex.generator U 0)
  have hv : ((tensorCochainValue hT h hφ hπ I _ (le_refl W) z t).comp
        (HomComplex.Cochain.ofHom (SheafHomComplex.targetMap b W)) (add_zero a)).v 0 m hm =
      (z.v 0 m hm ≫ (SheafHomComplex.targetRestrict φ I (le_refl W) ≫
        tensorTarget hT h hφ hπ I t).f m) ≫ (SheafHomComplex.targetMap b W).f m := by
    rw [HomComplex.Cochain.comp_zero_cochain_v, tensorCochainValue_v, HomComplex.Cochain.ofHom_v]
  refine (congrArg (fun g : (SheafHomComplex.generatorComplex A U 0).X 0 ⟶
      (SheafHomComplex.target (pairFirst γ (α.pullback f)) J W).X m =>
    restrictSection (J.X m) (le_inf inf_le_right inf_le_left : U ⊓ W ≤ W ⊓ U)
      (g.val.app (op U) (SheafHomComplex.generator U 0))) hv).trans ?_
  refine (restrictSection_app (b.f m) _ _).trans ?_
  refine Eq.trans ?_ (restrictSection_app (b.f m) (inf_le_right : U ⊓ W ≤ W) _).symm
  refine congrArg ((b.f m).val.app (op (U ⊓ W))) ?_
  refine (resHom_tensorValue (T := T) (N := N) (le_inf inf_le_right inf_le_left : U ⊓ W ≤ W ⊓ U)
    _ _).trans ?_
  refine Eq.trans ?_ (resHom_tensorValue (T := T) (N := N) (inf_le_right : U ⊓ W ≤ W) t x).symm
  refine congrArg₂ (fun s r => T.tensorValue N s r) (T.res_comp _ _ t).symm ?_
  exact ((restrictSection_restrictSection (I.X m) _ _ y).trans hz)

/-- At the free module on `U` the comparison followed by `b` is `b` on the second action. -/
theorem map_tensorHomComparison_postcomp_generator
    (e : (T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((SheafOfModules.restrictScalars π).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (he : ∀ q, e.f q = (secondTensorIso hT h hφ hπ).inv.app (I.X q))
    (ω : reindex (((SheafOfModules.restrictScalars π).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) 0 ⟶
      SheafHomComplex.complex (fun V => h.map_mul_comm hφ hπ V.unop) I
        (SheafHomComplex.generatorComplex A U 0))
    (hω : ω ≫ SheafHomComplex.generatorValue (fun V => h.map_mul_comm hφ hπ V.unop) I (U := U) 0 =
      reindexMap (complexToDirectImage U _) 0) :
    (T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map ω ≫
        (tensorHomComparison @hT h hφ hπ I ≫
          SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
            (op (SheafHomComplex.generatorComplex A U 0)) ≫
          SheafHomComplex.generatorValue (pairFirst_mul_pairSecond γ (α.pullback f)) J (U := U) 0 =
      reindexMap (e ≫ ((SheafOfModules.restrictScalars
          (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).map b ≫
        complexToDirectImage U _) 0 := by
  refine HomologicalComplex.hom_ext _ _ fun a => sheafTensor_hom_ext fun W t x => ?_
  let z : SheafHomComplex.Sections I (SheafHomComplex.generatorComplex A U 0) a φ W :=
    (ω.f a).val.app (op W) x
  have hz : SheafHomComplex.valueAt I W z (0 + a) rfl =
      restrictSection (I.X (0 + a)) inf_le_right x :=
    congrArg (fun g => g.val.app (op W) x) (congrArg (fun g => HomologicalComplex.Hom.f g a) hω)
  refine Eq.trans ?_ ((valueAt_tensorCochainValue_comp hT h hφ hπ b U t rfl z x hz).trans ?_)
  · exact (congrArg (fun s => (SheafHomComplex.generatorValueX
      (pairFirst_mul_pairSecond γ (α.pullback f)) J (U := U) 0 a).val.app (op W)
        (((((tensorHomComparison @hT h hφ hπ I ≫ SheafHomComplex.postcomp
          (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
            (op (SheafHomComplex.generatorComplex A U 0))).f a)).val.app (op W) s))
      (map_tensorValue (T := T) (ω.f a) t x)).trans
      (congrArg ((SheafHomComplex.generatorValueX (pairFirst_mul_pairSecond γ (α.pullback f)) J
        (U := U) 0 a).val.app (op W))
          (tensorHomComparison_postcomp_tensorValue @hT h hφ hπ b _ a t z))
  · exact congrArg (fun m => restrictSection (J.X (0 + a)) (inf_le_right : U ⊓ W ≤ W)
      ((b.f (0 + a)).val.app (op W) (m.val.app (op W) (T.tensorValue _ t x)))) (he (0 + a)).symm

/-- The tensor product of the second action, followed by `b`, is a quasi-isomorphism over `U`
when `b` is one. -/
theorem exists_secondTensor_quasiIso
    (hb : QuasiIso (((SheafOfModules.restrictScalars
      (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).map b)) :
    ∃ e : (T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((SheafOfModules.restrictScalars π).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I),
      (∀ q, e.f q = (secondTensorIso hT h hφ hπ).inv.app (I.X q)) ∧
        QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (e ≫ ((SheafOfModules.restrictScalars
            (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).map b)) := by
  let c := ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
    (ComplexShape.up ℤ)).map b
  let G' := (sectionsSupportedInFunctor (R := inverseImageRing f R.obj) U).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let e : (T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((SheafOfModules.restrictScalars π).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    { f := fun q => (secondTensorIso hT h hφ hπ).inv.app (I.X q)
      comm' := fun p q _ => ((secondTensorIso hT h hφ hπ).inv.naturality (I.d p q)).symm }
  have he' : ∀ q, IsIso (e.f q) := fun q => ((secondTensorIso hT h hφ hπ).app (I.X q)).isIso_inv
  have he : IsIso e := HomologicalComplex.Hom.isIso_of_components e
  have hc : QuasiIso (G'.map (e ≫ c)) := by
    have := Functor.map_isIso G' e
    have := SheafHomComplex.quasiIso_supported_map (U := U) c hb
    rw [G'.map_comp]
    infer_instance
  exact ⟨e, fun _ => rfl, hc⟩

include hπ in
/-- **At the free module on `U` it is a quasi-isomorphism over `U`.** -/
theorem quasiIso_supported_tensorHomComparison_postcomp_generator
    [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves]
    (hb : QuasiIso (((SheafOfModules.restrictScalars
      (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).map b)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((tensorHomComparison @hT h hφ hπ I ≫
        SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
          (op (SheafHomComplex.generatorComplex A U 0)))) := by
  obtain ⟨e, he, hc⟩ := exists_secondTensor_quasiIso hT h hφ hπ b U hb
  obtain ⟨ω, hω, hω'⟩ := exists_generator_lift (fun V => h.map_mul_comm hφ hπ V.unop) I U
  have hq := map_tensorHomComparison_postcomp_generator @hT h hφ hπ b U e he ω hω
  refine quasiIso_map_congr _ (quasiIso_supported_of_generatorValue
    (pairFirst_mul_pairSecond γ (α.pullback f)) J U hc
    (quasiIso_supported_map_sheafTensor T ω hω') (hq.trans (by rw [Category.assoc]))) ?_ ?_ ?_ <;>
    rfl

end LanglandsSatake

end
