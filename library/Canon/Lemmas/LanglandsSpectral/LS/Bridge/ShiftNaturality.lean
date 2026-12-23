import Canon.Lemmas.DerivedGeometry.Postnikov.SplitFunctorial
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftModel
import Canon.Lemmas.LanglandsSpectral.LS.Closed.SemilinearModules

/-!
# `K ⊕ ΣV` among the cycles, naturally in semilinear maps

Maps out of `K ⊕ ΣV` agree when they agree on `K` and on the generator, so the comparison with
the cycles of `(K ⊕ V[1]) ⊗ Ω(Δ^•)` commutes with semilinear maps of the coefficients.

## Main results

* `LanglandsSpectral.suspendedAlgebra_hom_ext`;
* `LanglandsSpectral.comp_shiftSimplicialMap_eq`,
  `LanglandsSpectral.semilinearExtensions_comp_shiftSimplicialMap`.
-/

universe u

open CategoryTheory Simplicial Opposite TrivSqZeroExt DerivedGeometry

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k] {T K : CommAlgCat.{u} k} {V V' : Type u}
  [AddCommGroup V] [Module k V] [Module T V] [Module Tᵐᵒᵖ V] [IsCentralScalar T V]
  [IsScalarTower k T V] [AddCommGroup V'] [Module k V'] [Module K V'] [Module Kᵐᵒᵖ V']
  [IsCentralScalar K V'] [IsScalarTower k K V']

omit [Module k V] [Module Tᵐᵒᵖ V] [IsCentralScalar T V] [IsScalarTower k T V] in
/-- **Maps out of `T ⊕ ΣV` agree when they agree on `T` and on the generator.** -/
theorem suspendedAlgebra_hom_ext {A : SimplicialObject (CommAlgCat.{u} k)}
    {p q : suspendedAlgebra T V ⟶ A}
    (hinl : ∀ d (r : T), (p.app d).hom (inl r : TrivSqZeroExt T _) =
      (q.app d).hom (inl r : TrivSqZeroExt T _))
    (hgen : ∀ v : V,
      (p.app _).hom (inr ((suspendedGenerator (ModuleCat.of T V)).hom v) : TrivSqZeroExt T _) =
        (q.app _).hom (inr ((suspendedGenerator (ModuleCat.of T V)).hom v) : TrivSqZeroExt T _)) :
    p = q := by
  let M := (suspendedModules T).obj (ModuleCat.of T V)
  let c : ∀ d, T →+* A.obj d := fun d =>
    (p.app d).hom.toRingHom.comp (TrivSqZeroExt.inlHom T (M.obj d))
  let : ∀ d, Module T (A.obj d) := fun d => Module.compHom _ (c d)
  have hc : ∀ {d e} (θ : d ⟶ e) (r : T), (A.map θ).hom (c d r) = c e r := fun {d e} θ r =>
    (NatTrans.naturality_apply p θ (inl r : TrivSqZeroExt T _)).symm.trans
      (congrArg (p.app e).hom (TrivSqZeroExt.map_inl (M.map θ).hom r))
  let U : SimplicialObject (ModuleCat.{u} T) :=
    { obj := fun d => ModuleCat.of T (A.obj d)
      map := fun {d e} θ => ModuleCat.ofHom
        { toFun := (A.map θ).hom
          map_add' := map_add (A.map θ).hom
          map_smul' := fun r x => (map_mul (A.map θ).hom (c d r) x).trans
            (congrArg (· * _) (hc θ r)) }
      map_id := fun d => ModuleCat.hom_ext (LinearMap.ext fun x => Functor.map_id_apply A d x)
      map_comp := fun θ θ' => ModuleCat.hom_ext
        (LinearMap.ext fun x => Functor.map_comp_apply A θ θ' x) }
  let lin : ∀ f : suspendedAlgebra T V ⟶ A, (∀ d (r : T),
      (f.app d).hom (inl r : TrivSqZeroExt T _) = c d r) → (M ⟶ U) := fun f hf =>
    { app := fun d => ModuleCat.ofHom
        { toFun := fun m => (f.app d).hom (inr m : TrivSqZeroExt T _)
          map_add' := fun m n => (congrArg (f.app d).hom (inr_add T m n)).trans
            (map_add (f.app d).hom _ _)
          map_smul' := fun r m => (congrArg (f.app d).hom (inl_mul_inr r m).symm).trans
            ((map_mul (f.app d).hom _ _).trans (congrArg (· * _) (hf d r))) }
      naturality := fun d e θ => ModuleCat.hom_ext (LinearMap.ext fun m =>
        (congrArg (f.app e).hom (TrivSqZeroExt.map_inr (M.map θ).hom m).symm).trans
          (NatTrans.naturality_apply f θ (inr m : TrivSqZeroExt T _))) }
  have h : lin p (fun _ _ => rfl) = lin q (fun d r => (hinl d r).symm) :=
    suspended_hom_ext (ModuleCat.hom_ext (LinearMap.ext hgen))
  refine NatTrans.ext (funext fun d => CommAlgCat.hom_ext (AlgHom.ext fun z => ?_))
  refine Eq.trans (congrArg (p.app d).hom (inl_fst_add_inr_snd_eq z).symm) (Eq.trans ?_
    (congrArg (q.app d).hom (inl_fst_add_inr_snd_eq z)))
  exact (map_add (p.app d).hom _ _).trans ((congrArg₂ (· + ·) (hinl d _)
    congr((($h).app d).hom z.snd)).trans (map_add (q.app d).hom _ _).symm)

variable (γ : T ⟶ K) (ψ : V →+ V') (hψ : ∀ (t : T) (v : V), ψ (t • v) = γ.hom t • ψ v)

include hψ in
/-- A semilinear map takes scalars to their images. -/
theorem map_shiftNat_shiftScalars (d : SimplexCategoryᵒᵖ) (r : T) :
    ((cycleAlgebraMap (shiftNat γ.hom ψ hψ 1)).app d).hom (shiftScalars T V d r) =
      shiftScalars K V' d (γ.hom r) := by
  refine Subtype.ext ((CommDGAlgCat.tensorMapLinear_tm (shiftNat γ.hom ψ hψ 1) (𝟙 _) _ _).trans ?_)
  exact congrArg (fun c : (squareZeroShift k K V' 1).obj.carrier => CommDGAlgCat.tm c _)
    (TrivSqZeroExt.ext (x := extensionMap γ.hom ψ hψ (inl r : TrivSqZeroExt T V))
      (y := (inl (γ.hom r) : TrivSqZeroExt K V'))
      ((fst_extensionMap _ _ hψ _).trans ((congrArg γ.hom (fst_inl V r)).trans
        (fst_inl V' _).symm))
      ((snd_extensionMap _ _ hψ _).trans ((congrArg ψ (snd_inl V r)).trans
        ((map_zero ψ).trans (snd_inl V' _).symm))))

/-- A semilinear map takes the forms on the interval to their images. -/
theorem map_shiftNat_shiftInterval (v : V) :
    ((cycleAlgebraMap (shiftNat γ.hom ψ hψ 1)).app _).hom (shiftInterval T V v).1 =
      (shiftInterval K V' (ψ v)).1 := by
  refine Subtype.ext ?_
  show CommDGAlgCat.tensorMapLinear (shiftNat γ.hom ψ hψ 1) (𝟙 ((polynomialForms k).obj (op ⦋1⦌)))
      (CommDGAlgCat.tm (shiftModuleElt T V v) (PolynomialForm.relativeClass k 1)) =
    CommDGAlgCat.tm (shiftModuleElt K V' (ψ v)) (PolynomialForm.relativeClass k 1)
  refine (CommDGAlgCat.tensorMapLinear_tm (shiftNat γ.hom ψ hψ 1) (𝟙 _) _ _).trans
    (congrArg (fun a => CommDGAlgCat.tm a _) ?_)
  exact TrivSqZeroExt.ext (x := extensionMap γ.hom ψ hψ (inr v : TrivSqZeroExt T V))
    (y := (inr (ψ v) : TrivSqZeroExt K V'))
    ((fst_extensionMap _ _ hψ _).trans ((congrArg γ.hom (fst_inr T v)).trans
      ((map_zero γ.hom).trans (fst_inr K _).symm)))
    ((snd_extensionMap _ _ hψ _).trans ((congrArg ψ (snd_inr T v)).trans (snd_inr K _).symm))

/-- **The comparison commutes with semilinear maps.** -/
theorem comp_shiftSimplicialMap_eq (F : suspendedAlgebra T V ⟶ suspendedAlgebra K V')
    (hinl : ∀ d (r : T), (F.app d).hom (inl r : TrivSqZeroExt T _) =
      (inl (γ.hom r) : TrivSqZeroExt K _))
    (hgen : ∀ v : V,
      (F.app _).hom (inr ((suspendedGenerator (ModuleCat.of T V)).hom v) : TrivSqZeroExt T _) =
        (inr ((suspendedGenerator (ModuleCat.of K V')).hom (ψ v)) : TrivSqZeroExt K _)) :
    F ≫ shiftSimplicialMap K V' =
      shiftSimplicialMap T V ≫ cycleAlgebraMap (shiftNat γ.hom ψ hψ 1) := by
  refine suspendedAlgebra_hom_ext (fun d r => ?_) fun v => ?_
  · exact (congrArg ((shiftSimplicialMap K V').app d).hom (hinl d r)).trans
      ((shiftSimplicialMap_inl K V' d (γ.hom r)).trans ((congrArg
        ((cycleAlgebraMap (shiftNat γ.hom ψ hψ 1)).app d).hom
          (shiftSimplicialMap_inl T V d r)).trans
          (map_shiftNat_shiftScalars γ ψ hψ d r)).symm)
  · exact (congrArg ((shiftSimplicialMap K V').app _).hom (hgen v)).trans
      ((shiftSimplicialMap_generator K V' (ψ v)).trans ((congrArg
        ((cycleAlgebraMap (shiftNat γ.hom ψ hψ 1)).app _).hom
          (shiftSimplicialMap_generator T V v)).trans
            (map_shiftNat_shiftInterval γ ψ hψ v)).symm)

/-- **The extensions of a semilinear map of suspended modules commute with the comparisons.** -/
theorem semilinearExtensions_comp_shiftSimplicialMap
    (β : (suspendedModules T).obj (ModuleCat.of T V) ⟶
      (suspendedModules K).obj (ModuleCat.of K V') ⋙ scalarsAlong γ)
    (hβ : ∀ v : V, (β.app _).hom ((suspendedGenerator (ModuleCat.of T V)).hom v) =
      (suspendedGenerator (ModuleCat.of K V')).hom (ψ v)) :
    semilinearExtensions β ≫ shiftSimplicialMap K V' =
      shiftSimplicialMap T V ≫ cycleAlgebraMap (shiftNat γ.hom ψ hψ 1) := by
  refine comp_shiftSimplicialMap_eq γ ψ hψ _ (fun d r => ?_) fun v => ?_
  · exact TrivSqZeroExt.ext
      (x := ((semilinearExtensions β).app d).hom (inl r : TrivSqZeroExt T _))
      (y := (inl (γ.hom r) : TrivSqZeroExt K _))
      ((congrArg γ.hom (fst_inl _ r)).trans (fst_inl _ _).symm)
      ((congrArg (β.app d).hom (snd_inl _ r)).trans ((map_zero _).trans (snd_inl _ _).symm))
  · exact TrivSqZeroExt.ext
      (x := ((semilinearExtensions β).app _).hom
        (inr ((suspendedGenerator (ModuleCat.of T V)).hom v) : TrivSqZeroExt T _))
      (y := (inr ((suspendedGenerator (ModuleCat.of K V')).hom (ψ v)) : TrivSqZeroExt K _))
      ((congrArg γ.hom (fst_inr T _)).trans ((map_zero γ.hom).trans (fst_inr K _).symm))
      ((congrArg (β.app _).hom (snd_inr T _)).trans ((hβ v).trans (snd_inr K _).symm))

end LanglandsSpectral

end
