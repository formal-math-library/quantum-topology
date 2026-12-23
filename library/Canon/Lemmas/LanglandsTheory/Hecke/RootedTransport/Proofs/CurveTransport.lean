import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots

/-!
# Universal left adjointability of transports of chains with roots on the curve

Points of the chains over the source with a root at the lift of a cut descend to reduced algebras
of finite type with those of the chains.  Forgetting the other roots and base change then give
universal left adjointability of the transport of chains with roots from that of chains.

## Main results

* `LanglandsTheory.Hecke.exists_descended_rootedTarget`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_rootedCurveTransport`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProductSnd)

namespace LanglandsTheory.Hecke

section Descent

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ σ : ModuleOperation.{u + 1}} [Subsingleton (GlobalCut σ)] (c : GlobalCut σ) (f : ρ ⟶ σ)

/-- A descended chain with a descended root gives a descended point of the target. -/
theorem exists_hom_rootedTarget {x : (rootedTarget f L).obj} {a : (curveFibre X G ρ).obj}
    (φ : a ⟶ x.fst) {V : SquareRootPoint L}
    (μ : V ⟶ x.snd.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj x.snd) c))
    (κ : (cutFunctor (c.lift f)).obj a ⟶ V.point) [IsIso κ]
    (h : κ ≫ μ.point = (cutFunctor (c.lift f)).map φ ≫ targetCut f c x) :
    ∃ z : (rootedTarget f L).obj, z.fst = a ∧ Nonempty (z ⟶ x) := by
  let b := (curveTransport X G f).obj a
  obtain ⟨N, hN, sq, hs, n, hn⟩ := exists_squareRootPoint_push V
    (b := (cutFunctor c).obj b) (inv κ ≫ transportCut f c a)
  let N₀ : RootAt L ((cutFunctor c).obj b) := ⟨N, hN, sq, hs⟩
  let R : ∀ D, RootAt L ((cutFunctor D).obj b) := fun D => Subsingleton.elim c D ▸ N₀
  obtain ⟨m, hm⟩ := exists_withRootsHom b R c
  let e : V ⟶ (withRoots b R).1.rootPoint (cutAt b c) := n ≫ m
  have he : e.point = inv κ ≫ transportCut f c a :=
    (SquareRootPoint.comp_point _ _).trans
      ((congrArg₂ (· ≫ ·) hn hm).trans (Category.comp_id _))
  let φσ : b ⟶ (forgetCurveRoots L σ).obj x.snd :=
    (curveTransport X G f).map φ ≫ x.iso.hom
  have hφσ : e.point ≫ (cutFunctor c).map φσ = μ.point := by
    refine (congrArg (· ≫ _) he).trans ((Category.assoc _ _ _).trans ((IsIso.inv_comp_eq κ).2 ?_))
    refine (congrArg (transportCut f c a ≫ ·) ((cutFunctor c).map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    refine ((congrArg (· ≫ _) (transportCut_naturality f c φ)).trans (Category.assoc _ _ _)).trans ?_
    exact h.symm
  obtain ⟨u, hu, -⟩ := (existsUnique_pointFactor e μ _ hφσ).exists
  obtain ⟨ψ, hψ, -⟩ := exists_rootHom_eq_at c (a := withRoots b R) (b := x.snd) φσ u hu
  let z : (rootedTarget f L).obj :=
    { fst := a
      snd := withRoots b R
      iso := Iso.refl b
      isHomLift := IsHomLift.id (BasedFunctor.w_obj (curveTransport X G f) a) }
  exact ⟨z, rfl, ⟨{ fst := φ, snd := ψ, w := hψ.symm.trans (Category.id_comp _).symm }⟩⟩

include c in
/-- **Points of the target descend** to reduced algebras of finite type with chains. -/
theorem exists_descended_rootedTarget
    (hdesc : ∀ a : (curveFibre X G ρ).obj, IsReduced ((curveFibre X G ρ).p.obj a) →
      ∃ v : (curveFibre X G ρ).obj, Nonempty (v ⟶ a) ∧
        Algebra.FiniteType k ((curveFibre X G ρ).p.obj v) ∧
        IsReduced ((curveFibre X G ρ).p.obj v))
    (x : (rootedTarget f L).obj) (hx : IsReduced ((rootedTarget f L).p.obj x)) :
    ∃ v : (rootedTarget f L).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k ((rootedTarget f L).p.obj v) ∧
      IsReduced ((rootedTarget f L).p.obj v) := by
  obtain ⟨v, ⟨χ⟩, hv, -⟩ := hdesc x.fst hx
  have ht := isIso_targetCut f c x
  let P := x.snd.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj x.snd) c)
  have : Module.Invertible ((bunStack X G).p.obj P.point) P.root := P.invertible
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule ((bunStack X G).p.obj P.point) P.root).FG)
  obtain ⟨V, μ, π, hVft, hinj, hπ, -⟩ := P.exists_descend_families
    ((cutFunctor (c.lift f)).map χ ≫ targetCut f c x) hv T T hT hT
  obtain ⟨a, l, hl⟩ := (curveFibre X G ρ).exists_lift v ((bunStack X G).p.map π)
  have hA : (curveFibre X G ρ).p.obj a = (bunStack X G).p.obj V.point :=
    @IsHomLift.codomain_eq _ _ _ _ (curveFibre X G ρ).p _ _ _ _ _ l hl
  have hl' : (bunStack X G).p.map ((cutFunctor (c.lift f)).map l) ≫ eqToHom hA =
      (bunStack X G).p.map π := by
    refine (congrArg (· ≫ eqToHom hA)
      (@IsHomLift.fac' _ _ _ _ (curveFibre X G ρ).p _ _ _ _ _ l hl)).trans ?_
    exact (eqToHom_conj_comp_eqToHom _ _ rfl _ _).trans (Category.id_comp _)
  obtain ⟨κ, ⟨hκ, hlκ⟩, -⟩ := ClassicalPrestack.existsUnique_factor (bunStack X G)
    ((cutFunctor (c.lift f)).map l) π (eqToHom hA) hl'
  have : IsIso κ := isIso_of_isIso_map κ (isIso_of_eqToHom_map hκ)
  let ω : (cutFunctor (c.lift f)).obj a ⟶ (cutFunctor (c.lift f)).obj x.fst :=
    κ ≫ μ.point ≫ @inv _ _ _ _ (targetCut f c x) ht
  have hlω : (cutFunctor (c.lift f)).map l ≫ ω = (cutFunctor (c.lift f)).map χ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlκ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hπ).trans ?_)))
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (@IsIso.hom_inv_id _ _ _ _ _ ht)).trans (Category.comp_id _))
  obtain ⟨φ, ⟨hφ, hlφ⟩, -⟩ := ClassicalPrestack.existsUnique_factor (curveFibre X G ρ) l χ
    ((bunStack X G).p.map ω)
    (((bunStack X G).p.map_comp _ _).symm.trans (congrArg (bunStack X G).p.map hlω))
  have hω : (cutFunctor (c.lift f)).map φ = ω :=
    point_ext_of_comp ((cutFunctor (c.lift f)).map l) hφ
      ((((cutFunctor (c.lift f)).map_comp l φ).symm.trans
        (congrArg (cutFunctor (c.lift f)).map hlφ)).trans hlω.symm)
  obtain ⟨z, hz, hzx⟩ := exists_hom_rootedTarget c f φ μ κ (by
    refine Eq.trans ?_ (congrArg (· ≫ targetCut f c x) hω.symm)
    exact ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (μ.point ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ ht)).trans
        (Category.comp_id _))))).symm)
  have hzp : (rootedTarget f L).p.obj z = (bunStack X G).p.obj V.point :=
    (congrArg (curveFibre X G ρ).p.obj hz).trans hA
  refine ⟨z, hzx, hzp.symm ▸ hVft, hzp.symm ▸ ?_⟩
  have : IsReduced ((bunStack X G).p.obj ((cutFunctor (c.lift f)).obj x.fst)) := hx
  refine isReduced_of_injective ((bunStack X G).p.map (μ.point ≫ @inv _ _ _ _
    (targetCut f c x) ht)).hom.toRingHom ?_
  rw [(bunStack X G).p.map_comp]
  exact (@ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ _
    (@Functor.map_isIso _ _ _ _ _ _ (bunStack X G).p _ (@IsIso.inv_isIso _ _ _ _ _ ht))).1.comp hinj

end Descent

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ σ : ModuleOperation.{u + 1}} [Subsingleton (GlobalCut σ)] (c : GlobalCut σ) (f : ρ ⟶ σ)

include c in
/-- **Transport of chains with roots on the curve is universally left adjointable** with that of
chains, when the target has one cut and chains over reduced algebras descend. -/
theorem isUniversallyLeftAdjointable_rootedCurveTransport
    (hdesc : ∀ a : (curveFibre X G ρ).obj, IsReduced ((curveFibre X G ρ).p.obj a) →
      ∃ v : (curveFibre X G ρ).obj, Nonempty (v ⟶ a) ∧
        Algebra.FiniteType k ((curveFibre X G ρ).p.obj v) ∧
        IsReduced ((curveFibre X G ρ).p.obj v))
    (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (curveTransport X G f))) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (rootedCurveTransport L f)) := by
  classical
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : Finite (GlobalNode ρ) := Finite.of_injective (fun n => (n.inputs, n.punctured))
    fun a b h => GlobalNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {D : GlobalCut ρ // D ≠ c.lift f}
  let cut : Fin n → GlobalCut ρ := fun i => (e.symm i).1
  have hcut : Function.Injective cut := fun i j h => e.symm.injective (Subtype.ext h)
  have hrange : ∀ D, D ∈ Set.range cut ↔ D ≠ c.lift f := fun D =>
    ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2,
      fun h => ⟨e ⟨D, h⟩, congrArg Subtype.val (e.symm_apply_apply ⟨D, h⟩)⟩⟩
  have hΦ := isUniversallyLeftAdjointable_deRhamMap_of_rootFamily (curveRootFamily (L := L) f cut)
    (fun x hx => exists_descended_rootedTarget c f hdesc x hx)
    fun y _ _ Q => isFiniteAt_curveRootFamily c f cut hcut hrange y Q
  have e' : (toRootedTarget f).comp (fiberProductSnd (curveTransport X G f)
      ((forgetCurveRoots L σ).comp (BasedFunctor.id (curveFibre X G σ).toBasedCategory))) =
      rootedCurveTransport L f := rfl
  rw [← e', LanglandsTheory.Hecke.deRhamMap_comp]
  exact Prestack.IsUniversallyLeftAdjointable.comp (fun A t => hΦ.isLeftAdjointableAt_field _)
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hU (forgetCurveRoots L σ))

end LanglandsTheory.Hecke

end
