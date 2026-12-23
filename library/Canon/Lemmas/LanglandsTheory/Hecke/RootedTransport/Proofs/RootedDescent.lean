import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots

/-!
# Chains on the curve with one root descend

Over an operation with one cut, chains with roots over reduced algebras descend to algebras of
finite type when the chains without roots do: the root descends with them.

## Main results

* `LanglandsTheory.Hecke.exists_descended_rootedCurveFibre`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}} [Subsingleton (GlobalCut ρ)] (c : GlobalCut ρ)

include c in
/-- **Chains with roots over an operation with one cut descend** with the chains. -/
theorem exists_descended_rootedCurveFibre
    (hdesc : ∀ a : (curveFibre X G ρ).obj, IsReduced ((curveFibre X G ρ).p.obj a) →
      ∃ v : (curveFibre X G ρ).obj, Nonempty (v ⟶ a) ∧
        Algebra.FiniteType k ((curveFibre X G ρ).p.obj v) ∧
        IsReduced ((curveFibre X G ρ).p.obj v))
    (x : (rootedCurveFibre L ρ).obj) (hx : IsReduced ((rootedCurveFibre L ρ).p.obj x)) :
    ∃ v : (rootedCurveFibre L ρ).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj v) ∧
      IsReduced ((rootedCurveFibre L ρ).p.obj v) := by
  obtain ⟨v, ⟨χ⟩, hv, -⟩ := hdesc ((forgetCurveRoots L ρ).obj x) hx
  let P := x.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj x) c)
  have : Module.Invertible ((bunStack X G).p.obj P.point) P.root := P.invertible
  obtain ⟨T, hT⟩ :=
    (Module.Finite.fg_top : (⊤ : Submodule ((bunStack X G).p.obj P.point) P.root).FG)
  obtain ⟨V, μ, π, hVft, hinj, hπ, -⟩ :=
    P.exists_descend_families ((cutFunctor c).map χ) hv T T hT hT
  obtain ⟨a, l, hl⟩ := (curveFibre X G ρ).exists_lift v ((bunStack X G).p.map π)
  have hA : (curveFibre X G ρ).p.obj a = (bunStack X G).p.obj V.point :=
    @IsHomLift.codomain_eq _ _ _ _ (curveFibre X G ρ).p _ _ _ _ _ l hl
  have hl' : (bunStack X G).p.map ((cutFunctor c).map l) ≫ eqToHom hA =
      (bunStack X G).p.map π := by
    refine (congrArg (· ≫ eqToHom hA)
      (@IsHomLift.fac' _ _ _ _ (curveFibre X G ρ).p _ _ _ _ _ l hl)).trans ?_
    exact (eqToHom_conj_comp_eqToHom _ _ rfl _ _).trans (Category.id_comp _)
  obtain ⟨κ, ⟨hκ, hlκ⟩, -⟩ := ClassicalPrestack.existsUnique_factor (bunStack X G)
    ((cutFunctor c).map l) π (eqToHom hA) hl'
  have : IsIso κ := isIso_of_isIso_map κ (isIso_of_eqToHom_map hκ)
  have hlω : (cutFunctor c).map l ≫ κ ≫ μ.point = (cutFunctor c).map χ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ.point) hlκ).trans hπ)
  obtain ⟨φ, ⟨hφ, hlφ⟩, -⟩ := ClassicalPrestack.existsUnique_factor (curveFibre X G ρ) l χ
    ((bunStack X G).p.map (κ ≫ μ.point))
    (((bunStack X G).p.map_comp _ _).symm.trans (congrArg (bunStack X G).p.map hlω))
  have hω : (cutFunctor c).map φ = κ ≫ μ.point :=
    point_ext_of_comp ((cutFunctor c).map l) hφ
      ((((cutFunctor c).map_comp l φ).symm.trans
        (congrArg (cutFunctor c).map hlφ)).trans hlω.symm)
  obtain ⟨N, hN, sq, hs, n, hn⟩ := exists_squareRootPoint_push V
    (b := (cutFunctor c).obj a) (inv κ)
  let N₀ : RootAt L ((cutFunctor c).obj a) := ⟨N, hN, sq, hs⟩
  let R : ∀ D, RootAt L ((cutFunctor D).obj a) := fun D => Subsingleton.elim c D ▸ N₀
  obtain ⟨m, hm⟩ := exists_withRootsHom a R c
  have he : (n ≫ m).point = inv κ := (SquareRootPoint.comp_point _ _).trans
    ((congrArg₂ (· ≫ ·) hn hm).trans (Category.comp_id _))
  obtain ⟨u, hu, -⟩ := (existsUnique_pointFactor (n ≫ m) μ ((cutFunctor c).map φ)
    ((congrArg (· ≫ (cutFunctor c).map φ) he).trans ((IsIso.inv_comp_eq κ).2 hω))).exists
  obtain ⟨ψ, -, -⟩ := exists_rootHom_eq_at c (a := withRoots a R) (b := x) φ u hu
  have hzp : (rootedCurveFibre L ρ).p.obj (withRoots a R) = (bunStack X G).p.obj V.point := hA
  refine ⟨withRoots a R, ⟨ψ⟩, hzp.symm ▸ hVft, hzp.symm ▸ ?_⟩
  have : IsReduced ((bunStack X G).p.obj P.point) := hx
  exact isReduced_of_injective ((bunStack X G).p.map μ.point).hom.toRingHom hinj

end LanglandsTheory.Hecke

end
