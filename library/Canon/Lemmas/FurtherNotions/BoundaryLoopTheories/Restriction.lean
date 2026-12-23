import Canon.CobordismSingularities.Structured.LoopTheories

/-!
# Restriction to empty free boundary and the orthogonal groups

The group `O(d)` acts on the framed theories with values in a looping as the subgroup of `O(d + 1)`
that fixes the last vector, the inward one.  So restriction of theories with free boundary to
manifolds with empty free boundary is equivariant along the inclusion of this subgroup.

## Main definitions and results

* `FurtherNotions.BoundaryLoopTheories.boundaryAction`, `framedAction`: the actions as maps.
* `FurtherNotions.BoundaryLoopTheories.framedLoopTheories_smul_restrict`: the action of the subgroup.
* `FurtherNotions.BoundaryLoopTheories.boundaryAction_comp_loopTheoriesRestriction`: restriction is
  equivariant.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismSingularities

namespace FurtherNotions.BoundaryLoopTheories

/-- A homomorphism of groups acting compatibly on a diagram restricts the translates of families of
maps. -/
theorem translate_restrict {D : Type} [SmallCategory D] {G H : SSet.{0}} [GrpObj G] [GrpObj H]
    (χ : G ⟶ H) (hχ : ∀ c (g : G.obj c), χ.app c (invApp G g) = invApp H (χ.app c g))
    {F C : D ⥤ SSet.{0}} [∀ X, ModObj G (F.obj X)] [∀ X, ModObj H (F.obj X)]
    (hF : ∀ (X : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj X).obj c),
      smulApp G (F.obj X) g x = smulApp H (F.obj X) (χ.app c g) x)
    {K : SSet.{0}} (γ : K ⟶ G) (φ : CoherentFamily F C K) :
    φ.translate H (γ ≫ χ) = φ.translate G γ := by
  funext m σ
  refine congrArg (· ≫ φ m σ) (NatTrans.ext (funext fun c => ?_))
  ext x
  refine Prod.ext ?_ rfl
  show smulApp H (F.obj σ.left) (invApp H (χ.app c (γ.app c x.2.2))) x.1 =
    smulApp G (F.obj σ.left) (invApp G (γ.app c x.2.2)) x.1
  rw [hF, hχ]

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The action of `O(d)` on the theories with free boundary, as a map. -/
noncomputable abbrev boundaryAction : orthogonalSing d ⊗ (boundaryLoopTheories k d e C).X ⟶
    (boundaryLoopTheories k d e C).X :=
  ModObj.smul (M := orthogonalSing d) (X := (boundaryLoopTheories k d e C).X)

/-- The action of `O(d + 1)` on the framed theories, as a map. -/
noncomputable abbrev framedAction : orthogonalSing (d + 1) ⊗ (framedLoopTheories k d e C).X ⟶
    (framedLoopTheories k d e C).X :=
  ModObj.smul (M := orthogonalSing (d + 1)) (X := (framedLoopTheories k d e C).X)

/-- A simplex `g` of `O(d)` acts on the framed theories as `diag(g, 1)` of `O(d + 1)` does. -/
theorem framedLoopTheories_smul_restrict {Δ : SimplexCategoryᵒᵖ} (g : (orthogonalSing d).obj Δ)
    (Z : (framedLoopTheories k d e C).X.obj Δ) :
    smulApp (orthogonalSing (d + 1)) (framedLoopTheories k d e C).X
        ((extSing.map (blockInclusion d)).app Δ g) Z =
      smulApp (orthogonalSing d) (framedLoopTheories k d e C).X g Z := by
  let : ∀ X, ModObj (orthogonalSing (d + 1))
      ((framedSuspension k d e ⋙ Mod.forget _).obj X) := fun X =>
    ((framedSuspensionOf k d e (PBordFrGamma.mod (d + 1) (d + 1))).obj X).mod
  let φ : CoherentFamily (framedSuspension k d e ⋙ Mod.forget _) (Functor.uncurry.obj C)
    (SSet.stdSimplex.obj Δ.unop) := Z.1
  let χ : C(Matrix.orthogonalGroup (Fin d) ℝ, Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :=
    blockInclusion d
  refine Subtype.ext ?_
  show φ.translate (orthogonalSing (d + 1))
      (SSet.yonedaEquiv.symm ((extSing.map (blockInclusion d)).app Δ g)) =
    φ.translate (orthogonalSing d) (SSet.yonedaEquiv.symm g)
  refine Eq.trans (congrArg (fun γ' => φ.translate (orthogonalSing (d + 1)) γ') ?_)
    (translate_restrict (extSing.map χ)
      (fun c g => ContinuousMap.ext fun _ => map_inv (blockInclusion d) _)
      (fun _ _ _ _ => rfl) (SSet.yonedaEquiv.symm g) φ)
  exact (SSet.yonedaEquiv_symm_comp (n := Δ.unop) g (extSing.map χ)).symm

/-- **Restriction to empty free boundary is equivariant** along the inclusion of `O(d)` in
`O(d + 1)`. -/
theorem boundaryAction_comp_loopTheoriesRestriction :
    boundaryAction k d e C ≫ loopTheoriesRestriction k d e C =
      (extSing.map (blockInclusion d) ⊗ₘ loopTheoriesRestriction k d e C) ≫
        framedAction k d e C := by
  refine NatTrans.ext (funext fun Δ => ?_)
  ext x
  refine ((isModHom_iff_smulApp (orthogonalSing d) _ _ _).1
    (isModHom_loopTheoriesRestriction k d e C) Δ x.1 x.2).trans ?_
  exact (framedLoopTheories_smul_restrict k d e C x.1 _).symm

end FurtherNotions.BoundaryLoopTheories
