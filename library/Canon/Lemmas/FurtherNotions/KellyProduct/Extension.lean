/-
Cocontinuous extension along a functor with fully faithful nerve.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.FurtherNotions.KellyProduct.Nerve
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain

/-!
# Extending functors along a functor with fully faithful nerve

Let `V : D ⥤ M` be a functor from a small category to a `k`-linear category whose nerve is fully
faithful.

* `FurtherNotions.KellyProduct.exists_extension`: a functor `Ψ : D ⥤ L` to a cocomplete category is the
  restriction of a cocontinuous linear functor `M ⥤ L` when each presheaf `Hom (Ψ -, l)` is of the
  form `Hom (V -, m)`.
* `FurtherNotions.KellyProduct.essImage_nerve_comp`: this condition is necessary when `M` is locally
  presentable.
* `FurtherNotions.KellyProduct.isCocontDense`: when `M` is locally presentable, transformations of
  cocontinuous linear functors on `M` are the same as transformations of their restrictions.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

namespace FurtherNotions.KellyProduct

variable {k : Type u} [Field k] {D : Type u} [SmallCategory D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A functor `Ψ` on the source of a functor `V` with fully faithful nerve extends along `V` to a
cocontinuous linear functor as soon as the presheaves `Hom (Ψ -, l)` are represented along `V`. -/
theorem exists_extension [HasColimitsOfSize.{u, u} L] (V : D ⥤ M) [(nerve k V).Full]
    [(nerve k V).Faithful] (Ψ : D ⥤ L)
    (h : ∀ l, (nerve k V).essImage ((nerve k Ψ).obj l)) :
    ∃ E : M ⥤ L, IsCocontinuousLinear k E ∧ Nonempty (V ⋙ E ≅ Ψ) := by
  let R : L ⥤ M := Functor.essImage.liftFunctor (nerve k Ψ) (nerve k V) h
  let i : R ⋙ nerve k V ≅ nerve k Ψ := Functor.essImage.liftFunctorCompIso _ _ h
  have := isRightAdjoint_nerve k Ψ
  let E : M ⥤ L := nerve k V ⋙ (nerve k Ψ).leftAdjoint
  let adj : E ⊣ R := (Adjunction.ofIsRightAdjoint (nerve k Ψ)).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (nerve k V)) (Functor.FullyFaithful.id L)
    E.rightUnitor.symm ((Functor.leftUnitor _).trans i.symm)
  have : (R ⋙ nerve k V).Additive := Functor.additive_of_iso i.symm
  have : (R ⋙ nerve k V).Linear k := Functor.linear_of_iso k i.symm
  have : R.Additive := ⟨fun {_ _ f g} => (nerve k V).map_injective
    (((R ⋙ nerve k V).map_add (f := f) (g := g)).trans ((nerve k V).map_add).symm)⟩
  have : R.Linear k := ⟨fun f c => (nerve k V).map_injective
    (((R ⋙ nerve k V).map_smul c f).trans ((nerve k V).map_smul c _).symm)⟩
  refine ⟨E, ⟨adj.left_adjoint_additive, TensorCat.linear_leftAdjoint adj,
    adj.leftAdjoint_preservesColimits⟩, ⟨?_⟩⟩
  let α : (V ⋙ E).op ⋙ coyoneda ≅ Ψ.op ⋙ coyoneda :=
    NatIso.ofComponents (fun d => NatIso.ofComponents
      (fun l => ((adj.homEquiv (V.obj d.unop) l).trans
        ((i.app l).app d).toLinearEquiv.toEquiv).toIso)
      (fun {l l'} g => by
        ext φ
        have h₁ := adj.homEquiv_naturality_right φ g
        have h₂ := congrArg (fun t => t.app d (adj.homEquiv (V.obj d.unop) l φ))
          (i.hom.naturality g)
        change (i.hom.app l').app d (adj.homEquiv (V.obj d.unop) l' (φ ≫ g)) = _
        rw [h₁]
        exact h₂))
      (fun {d d'} f => by
        ext l φ
        have h₁ := adj.homEquiv_naturality_left (V.map f.unop) φ
        have h₂ := congrArg (fun t => t (adj.homEquiv (V.obj d.unop) l φ))
          ((i.hom.app l).naturality f)
        change (i.hom.app l).app d' (adj.homEquiv (V.obj d'.unop) l (E.map (V.map f.unop) ≫ φ)) = _
        rw [h₁]
        exact h₂)
  exact NatIso.removeOp (Functor.fullyFaithfulCancelRight coyoneda α.symm)

/-- The nerve of a functor followed by a left adjoint. -/
noncomputable def nerveCompIso (V : D ⥤ M) {F : M ⥤ L} {R : L ⥤ M} (adj : F ⊣ R) [F.Additive]
    [F.Linear k] : nerve k (V ⋙ F) ≅ R ⋙ nerve k V :=
  have := TensorCat.linear_rightAdjoint (k := k) adj
  NatIso.ofComponents
    (fun l => NatIso.ofComponents
      (fun d => LinearEquiv.toModuleIso
        { adj.homAddEquiv (V.obj d.unop) l with
          map_smul' := fun c φ => by
            change adj.homEquiv _ _ (c • φ) = c • adj.homEquiv _ _ φ
            rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_smul, Linear.comp_smul] })
      (fun {d d'} f => by
        ext φ
        exact adj.homEquiv_naturality_left (V.map f.unop) φ))
    (fun {l l'} g => by
      ext d φ
      exact adj.homEquiv_naturality_right φ g)

/-- The nerve of the composite with a cocontinuous linear functor is represented. -/
theorem essImage_nerve_comp [IsLocallyPresentable.{u} M] (V : D ⥤ M) {F : M ⥤ L}
    (hF : IsCocontinuousLinear k F) (l : L) :
    (nerve k V).essImage ((nerve k (V ⋙ F)).obj l) := by
  have := hF.1
  have := hF.2.1
  have := hF.2.2
  have := F.isLeftAdjoint_of_isLocallyPresentable
  exact ⟨_, ⟨((nerveCompIso V (Adjunction.ofIsLeftAdjoint F)).app l).symm⟩⟩

omit [Preadditive M] [Preadditive L] in
/-- The conjugate of a transformation of left adjoints, on morphisms. -/
theorem comp_conjugateEquiv_app {F G : M ⥤ L} {RF RG : L ⥤ M} (adjF : F ⊣ RF) (adjG : G ⊣ RG)
    (γ : F ⟶ G) {m : M} {l : L} (φ : m ⟶ RG.obj l) :
    φ ≫ (conjugateEquiv adjG adjF γ).app l =
      adjF.homEquiv m l (γ.app m ≫ (adjG.homEquiv m l).symm φ) := by
  apply (adjF.homEquiv m l).symm.injective
  rw [Equiv.symm_apply_apply, adjF.homEquiv_counit, F.map_comp, Category.assoc,
    conjugateEquiv_counit, adjG.homEquiv_counit, γ.naturality_assoc]

open BraidedDualizability.TensDual in
/-- A functor with fully faithful nerve is dense for cocontinuous functors. -/
theorem isCocontDense [IsLocallyPresentable.{u} M] (V : D ⥤ M) [(nerve k V).Full]
    [(nerve k V).Faithful] : IsCocontDense k V := by
  intro L _ _ _ _ F G hF hG
  have := hF.1
  have := hF.2.1
  have := hF.2.2
  have := hG.1
  have := hG.2.1
  have := hG.2.2
  have := F.isLeftAdjoint_of_isLocallyPresentable
  have := G.isLeftAdjoint_of_isLocallyPresentable
  let adjF := Adjunction.ofIsLeftAdjoint F
  let adjG := Adjunction.ofIsLeftAdjoint G
  refine ⟨fun γ γ' h => (conjugateEquiv adjG adjF).injective (NatTrans.ext (funext fun l =>
    (nerve k V).map_injective ?_)), fun τ => ?_⟩
  · ext d φ
    have h' := congrArg (fun t => t.app d.unop) h
    exact (comp_conjugateEquiv_app adjF adjG γ (m := V.obj d.unop) φ).trans
      ((congrArg (fun t => adjF.homEquiv _ _ (t ≫ (adjG.homEquiv _ _).symm φ)) h').trans
        (comp_conjugateEquiv_app adjF adjG γ' (m := V.obj d.unop) φ).symm)
  · let β : G.rightAdjoint ⋙ nerve k V ⟶ F.rightAdjoint ⋙ nerve k V :=
      (nerveCompIso V adjG).inv ≫ Functor.whiskerLeft (linearYoneda k L)
        ((Functor.whiskeringLeft Dᵒᵖ Lᵒᵖ (ModuleCat.{u} k)).map (NatTrans.op τ)) ≫
          (nerveCompIso V adjF).hom
    let ρ : G.rightAdjoint ⟶ F.rightAdjoint :=
      ((Functor.FullyFaithful.ofFullyFaithful (nerve k V)).whiskeringRight L).preimage β
    have hρ (l : L) : (nerve k V).map (ρ.app l) = β.app l :=
      congrArg (fun t => t.app l)
        (((Functor.FullyFaithful.ofFullyFaithful (nerve k V)).whiskeringRight L).map_preimage β)
    refine ⟨(conjugateEquiv adjG adjF).symm ρ, NatTrans.ext (funext fun d => ?_)⟩
    apply (adjF.homEquiv (V.obj d) (G.obj (V.obj d))).injective
    have h := comp_conjugateEquiv_app adjF adjG ((conjugateEquiv adjG adjF).symm ρ)
      (adjG.unit.app (V.obj d))
    have h' : adjG.unit.app (V.obj d) ≫ ρ.app (G.obj (V.obj d)) = adjF.homEquiv _ _ (τ.app d ≫
        (adjG.homEquiv _ _).symm (adjG.unit.app (V.obj d))) :=
      congrArg (fun t => t.app (op d) (adjG.unit.app (V.obj d))) (hρ (G.obj (V.obj d)))
    rw [Equiv.apply_symm_apply, h', adjG.homEquiv_counit, adjG.left_triangle_components] at h
    simpa using h.symm

end FurtherNotions.KellyProduct
