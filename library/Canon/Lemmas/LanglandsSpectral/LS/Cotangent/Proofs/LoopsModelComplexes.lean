import Canon.Lemmas.HigherCat.FibrewiseComparison
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsModelLocality
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspensionComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SingleDegree

/-!
# The loops model of a linear deformation functor

For a linear deformation functor with the modules `L₋`, `L₀`, `L₁` the loops model is local over
complexes, its components on a module in degree `-1`, `0` or `1` are the maps out of the module of
that index, it is connected above degree one and has contractible loops in degree `-1`.

## Main results

* `LanglandsSpectral.IsLocalOverModules.isLocalOverComplexes_loopsModel`.
* `LanglandsSpectral.IsLinearDeformationFunctor.exists_generator_negOne`, with the degrees `0`
  and `1`.
* `LanglandsSpectral.IsLinearDeformationFunctor.subsingleton_loopsModel_high`.
* `LanglandsSpectral.IsLinearDeformationFunctor.isWeakEquivalence_toUnit_loops_negOne`.
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.mapOver DerivedGeometry
open scoped ZeroObject

namespace LanglandsSpectral

/-- **The loops at a section over a contractible fibre are contractible.** -/
theorem isWeakEquivalence_toUnit_loops_fibre {B : SSet.{u}} [Quasicategory B] {D : Over B}
    (hD : leftFibrations D.hom) (s : Over.mk (𝟙 B) ⟶ D) (b : B _⦋0⦌)
    (hb : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0]) b)))) :
    HigherCat.IsWeakEquivalence
      (toUnit (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b))) := by
  have hid : leftFibrations (Over.mk (𝟙 B)).hom := (SSet.leftHornInclusions.rlp).id_mem _
  have : IsIso (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
  let x : Δ[0] ⟶ pullback D.hom (SSet.const (X := Δ[0]) b) :=
    inv (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) ≫
      SSet.pullbackFibreMap s.left (Over.w s) (SSet.const (X := Δ[0]) b)
  have := kanComplex_fibre_of_leftFibration hD b
  have := kanComplex_fibre_of_leftFibration hid b
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have hx : HigherCat.IsWeakEquivalence x := HigherCat.IsWeakEquivalence.of_comp_right hb
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
      HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)
  have hloops : HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)) := by
    have := HigherCat.isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence hx (SSet.yonedaEquiv x)
    rwa [HigherCat.hoFiber, HigherCat.const_yonedaEquiv] at this
  refine (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback s s b))).2 ?_
  refine (HigherCat.isWeakEquivalence_toUnit_iff
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_of_isIso
        (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)))
      (HigherCat.isWeakEquivalence_of_isIso
        (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)))
      (HigherCat.isWeakEquivalence_id _) ?_ ?_)).2 hloops
  all_goals simp [x]

/-- Bijections out of one element pass along isomorphisms of functors. -/
theorem exists_generator_of_iso {C : Type*} [Category C] {C' : Type*} [Category C'] {C'' : Type*}
    [Category C''] {T : C' ⥤ Type w} {T' : C'' ⥤ Type w} {F : C ⥤ C'} {F' : C ⥤ C''}
    (e : F ⋙ T ≅ F' ⋙ T') {L : C}
    (h : ∃ u : T.obj (F.obj L), ∀ V, Function.Bijective fun a : L ⟶ V => T.map (F.map a) u) :
    ∃ u : T'.obj (F'.obj L), ∀ V, Function.Bijective fun a : L ⟶ V => T'.map (F'.map a) u := by
  obtain ⟨u, hu⟩ := h
  refine ⟨e.hom.app L u, fun V => ?_⟩
  have : (fun a : L ⟶ V => T'.map (F'.map a) (e.hom.app L u)) =
      (e.app V).toEquiv ∘ fun a : L ⟶ V => T.map (F.map a) u :=
    funext fun a => (NatTrans.naturality_apply e.hom a u).symm
  rw [this]
  exact (Equiv.bijective _).comp (hu V)

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

/-- Linear components are the transports of one component along the maps. -/
theorem exists_generator_of_hasLinearComponents (hD : leftFibrations D.hom)
    {T : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)} {L : ModuleCat.{u} K}
    (h : HasLinearComponents D T L) :
    ∃ u : (componentsFunctor hD).obj (T.obj L), ∀ V,
      Function.Bijective fun a : L ⟶ V => (componentsFunctor hD).map (T.map a) u := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ L (𝟙 L), fun V => (congrArg Function.Bijective (funext fun a => ?_)).mp (φ V).bijective⟩
  obtain ⟨x, hx⟩ := π₀.mk_surjective (φ L (𝟙 L))
  obtain ⟨x', hx'⟩ := Transports.exists_right hD (moduleClass (T.map a)) x
  rw [← hx, componentsFunctor_map_mk hD _ hx', hφ L V a (𝟙 L) x x' hx hx', Category.id_comp]

/-- The loops at a section form a left fibration. -/
theorem leftFibrations_sectionLoops (hD : leftFibrations D.hom)
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    leftFibrations (pathFibreProduct s s).hom :=
  pathFibreProduct.leftFibrations_hom s s ((SSet.leftHornInclusions.rlp).id_mem _)
    ((SSet.leftHornInclusions.rlp).id_mem _) hD

/-- The components of the loops model are those of the loops at the deloopings. -/
def loopsModelComponentsIso (h : IsLocalOverModules D)
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    componentsFunctor (h.leftFibrations_loopsModel s) ≅
      deloopedModules K ⋙ componentsFunctor (leftFibrations_sectionLoops h.leftFibration s) :=
  componentsPullbackIso (leftFibrations_sectionLoops h.leftFibration s) (deloopedModules K)

/-- The delooping of the zero complex is zero. -/
theorem isZero_deloopedModules {Z : ChainComplex (ModuleCat.{u} K) ℤ} (hZ : IsZero Z) :
    IsZero ((deloopedModules K).obj Z) := by
  have hX : ∀ j, Subsingleton (Z.X j) := fun j =>
    ModuleCat.subsingleton_of_isZero ((HomologicalComplex.eval _ _ j).map_isZero hZ)
  change IsZero ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse.obj
    (deloopedChains.obj Z))
  refine Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _
    fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  match n with
  | 0 => exact Subtype.ext ((hX _).elim _ _)
  | n + 1 => exact (hX _).elim _ _

/-- **The loops model is local over complexes.** -/
theorem IsLocalOverModules.isLocalOverComplexes_loopsModel (h : IsLocalOverModules D)
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    IsLocalOverComplexes (loopsModel s) where
  leftFibration := h.leftFibrations_loopsModel s
  inverts f hf := @IsLocalOverModules.isLocalAlong_loopsModel_quasiIso _ _ _ _ h s _ _ f hf
  square hS := h.isLocalAlong_loopsModel_square s hS
  zero {Z} hZ := by
    refine (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
      (pullbackFibre (deloopedModules K) (pathFibreProduct s s) Z))).2 ?_
    refine isWeakEquivalence_toUnit_loops_fibre h.leftFibration s _ ?_
    have hc : IsZero ((Functor.const SimplexCategoryᵒᵖ).obj (0 : ModuleCat.{u} K)) :=
      Functor.isZero _ fun _ => isZero_zero _
    exact (h.isWeakEquivalence_toUnit_iff_of_quasiIso (hc.iso (isZero_deloopedModules hZ)).hom
      inferInstance).1 (h.zero (isZero_zero _))

variable {Lm L₀ L₁ : ModuleCat.{u} K} (h : IsLinearDeformationFunctor D Lm L₀ L₁)
  (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D)
include h

/-- **The components in degree minus one.** -/
theorem IsLinearDeformationFunctor.exists_generator_negOne :
    ∃ u : (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).obj
        (negOneComplexes.obj Lm),
      ∀ V, Function.Bijective fun a : Lm ⟶ V =>
        (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).map
          (negOneComplexes.map a) u :=
  exists_generator_of_iso (F := Functor.const SimplexCategoryᵒᵖ)
    (F' := negOneComplexes (R := (K : Type u)))
    (T := componentsFunctor (leftFibrations_sectionLoops h.leftFibration s))
    (T' := componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s))
    (Functor.isoWhiskerRight (negOneDeloopedIso K).symm _ ≪≫
      Functor.isoWhiskerLeft negOneComplexes (loopsModelComponentsIso h.isLocalOverModules s).symm)
    (exists_generator_of_hasLinearComponents
      (leftFibrations_sectionLoops h.leftFibration s) (h.componentsLoops s))

/-- The components at normalised chains are those of the functor. -/
theorem IsLinearDeformationFunctor.exists_generator_normalised
    {T : ModuleCat.{u} K ⥤ ChainComplex (ModuleCat.{u} K) ℤ}
    {T' : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)} (e : T ≅ T' ⋙ normalisedChains K)
    {L : ModuleCat.{u} K} (hL : HasLinearComponents D T' L) :
    ∃ u : (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).obj (T.obj L),
      ∀ V, Function.Bijective fun a : L ⟶ V =>
        (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).map (T.map a) u :=
  exists_generator_of_iso (F := T') (F' := T) (T := componentsFunctor h.leftFibration)
    (T' := componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s))
    (Functor.isoWhiskerLeft T' (deloopingComponentsIso h.isLocalOverModules s ≪≫
        Functor.isoWhiskerLeft (normalisedChains K)
          (loopsModelComponentsIso h.isLocalOverModules s).symm) ≪≫
      Functor.isoWhiskerRight e.symm
        (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)))
    (exists_generator_of_hasLinearComponents h.leftFibration hL)

/-- **The components in degree zero.** -/
theorem IsLinearDeformationFunctor.exists_generator_zero :
    ∃ u : (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).obj
        (zeroComplexes.obj L₀),
      ∀ V, Function.Bijective fun a : L₀ ⟶ V =>
        (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).map
          (zeroComplexes.map a) u :=
  h.exists_generator_normalised s (zeroNormalisedIso K) h.componentsZero

/-- **The components in degree one.** -/
theorem IsLinearDeformationFunctor.exists_generator_one :
    ∃ u : (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).obj
        (oneComplexes.obj L₁),
      ∀ V, Function.Bijective fun a : L₁ ⟶ V =>
        (componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)).map
          (oneComplexes.map a) u :=
  h.exists_generator_normalised s (oneNormalisedIso K) h.componentsOne

omit h s in
/-- A connective complex without differential is the normalised chains of a simplicial module. -/
theorem nonempty_iso_normalisedChains (V : ℕ → ModuleCat.{u} K) :
    ∃ M : SimplicialObject (ModuleCat.{u} K),
      Nonempty ((normalisedChains K).obj M ≅ zeroDiffComplex (connectiveFamily V)) := by
  let C : ChainComplex (ModuleCat.{u} K) ℕ := { X := V, d := fun _ _ => 0 }
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  refine ⟨e.inverse.obj C,
    ⟨(natDegrees.extendFunctor _).mapIso (e.counitIso.app C) ≪≫ ?_⟩⟩
  refine HomologicalComplex.Hom.isoOfComponents (fun i => match i with
    | Int.ofNat n => C.extendXIso natDegrees (rfl : natDegrees.f n = Int.ofNat n)
    | Int.negSucc n => (C.isZero_extend_X natDegrees (Int.negSucc n) fun j hj =>
        nomatch (hj : Int.ofNat j = Int.negSucc n)).iso
          (ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1}))) fun i j _ => ?_
  match i, j with
  | Int.ofNat m, Int.ofNat n =>
    refine comp_zero.trans ((congrArg (· ≫ _) ?_).trans zero_comp).symm
    change (C.extend natDegrees).d _ _ = 0
    rw [HomologicalComplex.extend_d_eq C natDegrees (show natDegrees.f m = Int.ofNat m from rfl)
      (show natDegrees.f n = Int.ofNat n from rfl)]
    exact (congrArg (_ ≫ ·) zero_comp).trans comp_zero
  | Int.negSucc m, _ =>
    exact (C.isZero_extend_X natDegrees (Int.negSucc m) fun j hj =>
      nomatch (hj : Int.ofNat j = Int.negSucc m)).eq_of_src _ _
  | Int.ofNat _, Int.negSucc n =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- **The loops model is connected above degree one.** -/
theorem IsLinearDeformationFunctor.subsingleton_loopsModel_high (V : ℕ → ModuleCat.{u} K) :
    Subsingleton (π₀ (objectFibre (loopsModel s)
      (zeroDiffComplex (connectiveFamily (prependFamily (prependFamily V)))))) := by
  let E := zeroDiffComplex (connectiveFamily (prependFamily (prependFamily V)))
  obtain ⟨M, ⟨e⟩⟩ := nonempty_iso_normalisedChains (K := K) (prependFamily (prependFamily V))
  have hexact : ∀ i < 2, ((normalisedChains K).obj M).ExactAt i := fun i hi => by
    refine HomologicalComplex.ExactAt.of_iso ?_ e.symm
    refine HomologicalComplex.ExactAt.of_isZero ?_
    match i, hi with
    | Int.ofNat 0, _ => exact ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})
    | Int.ofNat 1, _ => exact ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})
    | Int.ofNat (n + 2), hi => exact absurd hi (by simp; omega)
    | Int.negSucc _, _ => exact ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})
  have : Subsingleton ((componentsFunctor h.leftFibration).obj M) := h.connected M hexact
  let c := componentsFunctor (h.isLocalOverModules.leftFibrations_loopsModel s)
  let b : (componentsFunctor h.leftFibration).obj M ≅ c.obj E :=
    (deloopingComponentsIso h.isLocalOverModules s ≪≫ Functor.isoWhiskerLeft (normalisedChains K)
      (loopsModelComponentsIso h.isLocalOverModules s).symm).app M ≪≫ c.mapIso e
  exact b.toEquiv.symm.subsingleton

/-- **In degree minus one the loops model has contractible loops.** -/
theorem IsLinearDeformationFunctor.isWeakEquivalence_toUnit_loops_negOne (A : ModuleCat.{u} K)
    (x : Δ[0] ⟶ objectFibre (loopsModel s) (negOneComplexes.obj A)) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)) := by
  let B : SSet.{u + 1} := nerve (SimplicialObject (ModuleCat.{u} K))
  let P := pathFibreProduct s s
  have hP : leftFibrations P.hom := leftFibrations_sectionLoops h.leftFibration s
  let M := (deloopedModules K).obj (negOneComplexes.obj A)
  let N := (Functor.const SimplexCategoryᵒᵖ).obj A
  have := kanComplex_fibre_of_leftFibration (h.isLocalOverModules.leftFibrations_loopsModel s)
    (objectVertex (negOneComplexes.obj A))
  have := kanComplex_fibre_of_leftFibration hP (moduleVertex M)
  have := kanComplex_fibre_of_leftFibration hP (moduleVertex N)
  refine HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_of_isIso (pullbackFibre (deloopedModules K) P _)) (fun y => ?_) x
  have := kanComplex_fibre_of_leftFibration hP (nerveEquiv.symm M)
  have := kanComplex_fibre_of_leftFibration hP (nerveEquiv.symm N)
  let f : N ⟶ M := ((negOneDeloopedIso K).app A).inv
  let p := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  have h₀ := (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).1
  have h₁ := (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).2
  have := hP.kanComplex_mapOver p
  have hinv : InfinityCat.IsInvertibleEdge (nerve.edgeMk f) := isInvertibleEdge_edgeMk_of_isIso f
  let a : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 _)) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have he₁ : HigherCat.IsWeakEquivalence (evalTo P.hom (p := p) h₁) :=
    mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hP h₁ a
      (InfinityCat.leftAnodyne_vertexZero 1)
      (InfinityCat.isInvertibleEdge_of_edge_eq
        (show SSet.yonedaEquiv p = (nerve.edgeMk f).edge from Equiv.apply_symm_apply _ _).symm hinv)
  exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' he₁ (fun z =>
    HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence
      (isWeakEquivalence_evalTo (p := p) hP h₀ (InfinityCat.leftAnodyne_vertexZero 1))
      (h.discreteLoops s A) z) y

end LanglandsSpectral

end
