import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBaseChange
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.HomotopicRestriction

/-!
# Restricted Koszul duals on a chart, kernel-light

Base change of a resolution of a restricted Koszul dual along a flat map is a resolution of the
restricted Koszul dual of the graded module of the chart.
These are kernel-light forms of the lemmas of
`Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ChartValue`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.bijective_zeroHomologyMap_of_equiv`:
  degree zero homology of an equivalence.
* `LanglandsTheory.KoszulCharts.exists_basisInverse`: inverse on a basis.
* `LanglandsTheory.KoszulCharts.exists_chartResolution`: the resolution on the chart.
-/

universe u

open CategoryTheory DirectSum

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry

/-- A bijective map of dg modules has an inverse. -/
theorem exists_inverse_of_bijective {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}
    {M N : DGModule A} (f : M ⟶ N) (hf : Function.Bijective f.toLinearMap) :
    ∃ g : N ⟶ M, ∀ x, g.toLinearMap (f.toLinearMap x) = x := by
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have he : ∀ x, e.symm (f.toLinearMap x) = x := e.symm_apply_apply
  refine ⟨⟨e.symm.toLinearMap, fun {d y} hy => ?_, fun y => ?_⟩, he⟩
  · obtain ⟨x, rfl⟩ := hf.2 y
    have key : ∀ z : M.carrier,
        f.toLinearMap (M.component d z) = N.component d (f.toLinearMap z) := fun z => by
      induction z using DGModule.induction_on with
      | h₀ => simp only [map_zero]
      | hmem m w hw =>
        rcases eq_or_ne m d with rfl | hm
        · rw [M.component_of_mem hw, N.component_of_mem (f.map_mem hw)]
        · rw [M.component_of_mem_ne hw hm, N.component_of_mem_ne (f.map_mem hw) hm, map_zero]
      | hadd z w hz hw => simp only [map_add, hz, hw]
    show e.symm (f.toLinearMap x) ∈ M.deg d
    rw [he, ← hf.1 ((key x).trans (N.component_of_mem hy))]
    exact M.component_mem d x
  · obtain ⟨x, rfl⟩ := hf.2 y
    show e.symm (N.d (f.toLinearMap x)) = M.d (e.symm (f.toLinearMap x))
    rw [← f.map_d, he, he]

open DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C]

/-- A map to an exterior algebra that is an equivalence on classes of degree zero is bijective on
homology rings of degree zero. -/
theorem bijective_zeroHomologyMap_of_equiv {R : CommDGAlgCat.{u} k} {W : Type u} [AddCommGroup W]
    [Module C W] [Module k W] [IsScalarTower k C W] (ρ : R ⟶ exteriorDG k C W)
    (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C W) (e (CommDGAlgCat.toZeroHomology R a))) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap ρ) := by
  have h : ∀ x, CommDGAlgCat.zeroHomologyMap ρ x = (e.trans (exteriorZeroHomology k C W)) x :=
    fun x => by
      obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective x
      exact congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext (hρ a))
  rw [show ⇑(CommDGAlgCat.zeroHomologyMap ρ) = e.trans (exteriorZeroHomology k C W) from funext h]
  exact AlgEquiv.bijective _

section GradedAction

open DerivedGeometry.SupportConditions.GradedAction

variable {E W : Type u} [AddCommGroup E] [Module C E] [AddCommGroup W] [Module C W] [Module k W]
  [IsScalarTower k C W] {n : ℕ}

/-- **The Koszul dual goes bijectively to that of the family of a basis.** -/
theorem exists_basisInverse (F : GradedAction C E) (b : Module.Basis (Fin n) C E)
    (pair : W →ₗ[C] Module.Dual C E) :
    ∃ g : F.koszulDual pair k ⟶ ((F.toFamily b).grading.koszulDual k).restrictScalars
        (exteriorMap (AlgHom.id k C) (coordinates b pair).toAddMonoidHom
          (coordinates_smul b pair)).hom,
      ∀ η, g.toLinearMap (F.fromFamilies b η) = η :=
  exists_inverse_of_bijective (F.basisHom b pair) (F.bijective_fromFamilies b)

variable [Algebra ℚ k] {C' E' W' : Type u} [CommRing C'] [Algebra k C'] [AddCommGroup E']
  [Module C' E'] [AddCommGroup W'] [Module C' W'] [Module k W'] [IsScalarTower k C' W']
  {F : GradedAction C E} {F' : GradedAction C' E'} {pair : W →ₗ[C] Module.Dual C E}
  {g : C →ₐ[k] C'} {e : E →ₛₗ[g.toRingHom] E'}

set_option synthInstance.maxHeartbeats 100000 in
/-- **The value on a chart.**  The base change of a resolution of a restricted Koszul dual
resolves the restricted Koszul dual of the polynomial module of a basis after a flat base change
of the scalars, when the maps to the exterior algebras agree up to a path. -/
theorem exists_chartResolution (φ : Hom F F' g.toRingHom e) (hg : g.toRingHom.Flat)
    (he : g.toRingHom.IsBaseChangeMap e.toAddMonoidHom)
    (hv : ∀ m, g.toRingHom.IsBaseChangeMap (φ.app m).toAddMonoidHom)
    (pair' : W' →ₗ[C'] Module.Dual C' E') (w : W →+ W') (hw : ∀ c x, w (c • x) = g c • w x)
    (hpair : ∀ z x, pair' (w z) (e x) = g (pair z x)) (b : Module.Basis (Fin n) C' E')
    {R R' : CommDGAlgCat.{u} k} {ψ : R ⟶ R'} (hψ : CommDGAlgCat.IsFlatMap ψ)
    (ρ : R ⟶ exteriorDG k C W) (hρ : Function.Bijective (CommDGAlgCat.zeroHomologyMap ρ))
    (ρ' : R' ⟶ exteriorDG k C' (Fin n → C'))
    (hρ' : Function.Bijective (CommDGAlgCat.zeroHomologyMap ρ'))
    (H : R ⟶ PathForms.obj (exteriorDG k C' (Fin n → C')))
    (h₀ : H ≫ PathForms.eval _ 0 = ρ ≫ exteriorMap g w hw ≫
      exteriorMap (AlgHom.id k C') (coordinates b pair').toAddMonoidHom (coordinates_smul b pair'))
    (h₁ : H ≫ PathForms.eval _ 1 = ψ ≫ ρ')
    {X : SemifreeModule R.obj} (q : X.toDGModule ⟶ (F.koszulDual pair k).restrictScalars ρ.hom)
    (hq : DGModule.quasiIsomorphisms R.obj q) :
    ∃ q' : (X.baseChange ψ.hom).toDGModule ⟶
        ((F'.toFamily b).grading.koszulDual k).restrictScalars ρ'.hom,
      DGModule.quasiIsomorphisms R'.obj q' := by
  let π := exteriorMap (k := k) (AlgHom.id k C') (coordinates b pair').toAddMonoidHom
    (coordinates_smul b pair')
  let Ξ := exteriorMap g w hw ≫ π
  let G := ((F'.toFamily b).grading.koszulDual k)
  obtain ⟨u, hu⟩ := exists_basisInverse (k := k) F' b pair'
  let fK : F.koszulDual pair k ⟶ (F'.koszulDual pair' k).restrictScalars (exteriorMap g w hw).hom :=
    DGModule.homOfAddHom φ.carrierMap.toAddMonoidHom
      (fun a y => φ.carrierMap_act w hw hpair a y) (fun hy => φ.carrierMap_mem hy)
      fun y => φ.carrierMap_d y
  let f : F.koszulDual pair k ⟶ G.restrictScalars Ξ.hom :=
    fK ≫ DGModule.restrictHom (exteriorMap g w hw).hom u
  refine exists_quasiIso_baseChange_of_path hψ Ξ hρ hρ' H h₀ h₁ f (fun d => ?_) q hq
  let c := exteriorZeroHomology k C W
  let c' := exteriorZeroHomology k C' (Fin n → C')
  let : Module C (F.koszulDual pair k).carrier := inferInstanceAs (Module C F.Carrier)
  let : Module C' G.carrier :=
    inferInstanceAs (Module C' (Finset (Fin n) → (F'.toFamily b).Total))
  let eB : (Finset (Fin n) → (F'.toFamily b).Total) ≃ₗ[C'] F'.Carrier :=
    LinearEquiv.ofBijective (F'.fromFamilies b) (F'.bijective_fromFamilies b)
  let gc : F.Carrier →ₛₗ[g.toRingHom] (Finset (Fin n) → (F'.toFamily b).Total) :=
    eB.symm.toLinearMap.comp φ.carrierMap
  refine DGModule.isSemilinearBaseChange_homologyMapAlong_of_flat Ξ f hg c.toRingEquiv
    c'.toRingEquiv (fun a => ⟨exteriorScalars k C W a, rfl, fun y => ?_⟩)
    (fun a => ⟨exteriorScalars k C' (Fin n → C') a, rfl, fun y => ?_⟩) (fun a => ?_) gc
    (fun y => ?_) ?_ d
  · change (F.exteriorAction pair).act (algebraMap C (ExteriorAlgebra C W) a) y = a • y
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  · change (F'.toFamily b).grading.exteriorAction.act
      (algebraMap C' (ExteriorAlgebra C' (Fin n → C')) a) y = a • y
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  · show CommDGAlgCat.zeroHomologyMap (exteriorMap g w hw ≫ π) (c a) = c' (g a)
    refine Eq.trans ?_ ((congrArg (CommDGAlgCat.zeroHomologyMap π)
      (zeroHomologyMap_exteriorMap g w hw a)).trans
        (zeroHomologyMap_exteriorMap (AlgHom.id k C') _ (coordinates_smul b pair') (g a)))
    obtain ⟨z, hz⟩ := DG.toZeroHomology_surjective (c a)
    rw [← hz]
    rfl
  · change eB.symm (φ.carrierMap y) = u.toLinearMap (φ.carrierMap y)
    obtain ⟨η, hη⟩ := (F'.bijective_fromFamilies b).2 (φ.carrierMap y)
    rw [← hη]
    exact (eB.symm_apply_apply η).trans (hu η).symm
  · have hb := φ.isBaseChangeMap_carrierMap he hv
    exact
      { map_smul := fun r y => map_smulₛₗ gc r y
        existsUnique := fun P _ _ v hv' => by
          obtain ⟨l, hl, hlu⟩ := hb.existsUnique P v hv'
          refine ⟨l ∘ₗ eB.toLinearMap, fun y => ?_, fun l' hl' => ?_⟩
          · show l (eB (eB.symm (φ.carrierMap y))) = v y
            rw [eB.apply_symm_apply]
            exact hl y
          · have h := hlu (l' ∘ₗ eB.symm.toLinearMap) fun y => hl' y
            rw [← h]
            refine LinearMap.ext fun η => ?_
            show l' η = l' (eB.symm (eB η))
            rw [eB.symm_apply_apply] }

end GradedAction


end LanglandsTheory.KoszulCharts
