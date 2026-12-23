/-
Every homotopy coherent map to a functor out of Segal's category is a restriction of one of them.
-/
import Canon.Lemmas.HigherCat.CobarEvaluation
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.HigherFusion.GappedBoundary.ResolutionInjective

/-!
# Evaluation out of the resolution

A functor `A` from Segal's category to n-uple simplicial spaces with Kan levels receives a homotopy
coherent map from its resolution, of which every homotopy coherent map to `A` is a restriction: the
restriction along its strict model.

## Main results

* `HigherCat.cobar.precomp_transpose_evaluation`: a homotopy coherent transformation is the
  restriction of evaluation out of the cobar resolution along its transpose.
* `HigherCat.symmMonoidalFun.objMap_precomp_toCobarGamma`: the same over Segal's category.
* `HigherCat.symmMonoidalFun.exists_forall_objMap_precomp_strictify`: the homotopy coherent map out
  of the resolution.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

universe u

namespace HigherCat

/-- A homotopy coherent transformation is the restriction of evaluation out of the cobar resolution
along its transpose. -/
theorem cobar.precomp_transpose_evaluation {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    (Z : coherentNat F G _⦋0⦌) :
    (coherentNat.precomp (cobar.transpose Z) G).app _ (cobar.evaluation G) = Z := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext r ⟨x, t, κ⟩
  refine congrArg ((Z.1 n σ).app r) (Prod.ext ?_ (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))))
  change (F.map (𝟙 σ.left)).app r ((F.obj σ.left).map (𝟙 r) x) = x
  rw [F.map_id]
  exact (F.obj σ.left).map_id_apply r x

open NUpleSimplicialSpace

variable {n : ℕ} {A F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The strict model of a homotopy coherent map, before the levels are replaced by Kan complexes. -/
def symmMonoidalFun.toCobarGamma (Z : (symmMonoidalFun F A).Obj) :
    F ⟶ symmMonoidalFun.cobarGamma A :=
  curryHom (symmMonoidalFun.pointCell F ≫ cobar.transpose Z)

/-- The strict model factors through the cobar resolution. -/
theorem symmMonoidalFun.toCobarGamma_comp (Z : (symmMonoidalFun F A).Obj) :
    symmMonoidalFun.toCobarGamma Z ≫ symmMonoidalFun.cobarToResolution A =
      symmMonoidalFun.strictify Z :=
  rfl

/-- The product with the walking cell of multi-index `(0, …, 0)` is the diagram itself. -/
theorem symmMonoidalFun.fst_comp_pointCell (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    fst _ _ ≫ symmMonoidalFun.pointCell F = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [symmMonoidalFun.pointCell]
  · simp only [symmMonoidalFun.pointCell, Category.assoc, lift_snd, Category.id_comp]
    ext d Δ ⟨x, ⟨c⟩⟩
    induction c using Quot.ind with
    | mk f => exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ f)

/-- A homotopy coherent map is a restriction of evaluation out of the cobar resolution. -/
theorem symmMonoidalFun.objMap_precomp_toCobarGamma (Z : (symmMonoidalFun F A).Obj) :
    objMap (symmMonoidalFun.precomp (symmMonoidalFun.toCobarGamma Z) A)
      (symmMonoidalFun.cobarEval A) = Z := by
  have h : (Functor.uncurry.map (symmMonoidalFun.toCobarGamma Z) ▷ _) ≫ fst _ _ ≫
      symmMonoidalFun.cobarGammaUncurry A = cobar.transpose Z := by
    have h' : Functor.uncurry.map (symmMonoidalFun.toCobarGamma Z) ≫
        symmMonoidalFun.cobarGammaUncurry A = symmMonoidalFun.pointCell F ≫ cobar.transpose Z :=
      NatTrans.ext (funext fun _ => Category.comp_id _)
    rw [whiskerRight_fst_assoc, h', reassoc_of% (symmMonoidalFun.fst_comp_pointCell F)]
  refine Eq.trans ?_ (cobar.precomp_transpose_evaluation Z)
  rw [← h, coherentNat.precomp_comp]
  rfl

/-- Into a functor with Kan levels there is a homotopy coherent map from its resolution of which
every homotopy coherent map is the restriction along its strict model. -/
theorem symmMonoidalFun.exists_forall_objMap_precomp_strictify
    (hA : ∀ m l, SSet.KanComplex ((A.obj m).obj l)) :
    ∃ E : (symmMonoidalFun (symmMonoidalFun.resolution A) A).Obj,
      ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun F A).Obj),
        objMap (symmMonoidalFun.precomp (symmMonoidalFun.strictify Z) A) E = Z := by
  let G := Functor.uncurry.obj A
  let j := Functor.uncurry.map (symmMonoidalFun.cobarToResolution A)
  have hj : ∀ d, SSet.anodyneExtensions (j.app d) := fun d =>
    anodyneExtensions_kanReplacementUnit_app ((cobar G).obj d)
  have : ∀ d, Mono (j.app d) := fun d => HigherFusion.mono_of_anodyneExtensions (hj d)
  have h := HigherFusion.coherentNat.rlp_monomorphisms_precomp j
    (fun d => isWeakEquivalence_kanReplacementUnit_app ((cobar G).obj d)) (G := G) fun d => hA _ _
  have sq : CommSq (initial.to (coherentNat (Functor.uncurry.obj (symmMonoidalFun.resolution A)) G))
      (initial.to (Δ[0] : SSet.{u})) (coherentNat.precomp j G) (SSet.yonedaEquiv.symm
        ((coherentNat.precomp (symmMonoidalFun.cobarGammaUncurry A) G).app _
          (cobar.evaluation G))) := ⟨initialIsInitial.hom_ext _ _⟩
  have := h (initial.to (Δ[0] : SSet.{u})) (MorphismProperty.monomorphisms.infer_property _)
  let E : coherentNat (Functor.uncurry.obj (symmMonoidalFun.resolution A)) G _⦋0⦌ :=
    SSet.yonedaEquiv sq.lift
  have hE : (coherentNat.precomp j G).app _ E =
      (coherentNat.precomp (symmMonoidalFun.cobarGammaUncurry A) G).app _
        (cobar.evaluation G) :=
    (SSet.yonedaEquiv_comp sq.lift _).symm.trans
      ((congrArg SSet.yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))
  refine ⟨(coherentNat.precomp (fst _ _) G).app _ E, fun Z => ?_⟩
  refine Eq.trans ?_ (symmMonoidalFun.objMap_precomp_toCobarGamma Z)
  change (coherentNat.precomp (Functor.uncurry.map (symmMonoidalFun.strictify Z) ▷ _) G).app _
      ((coherentNat.precomp (fst _ _) G).app _ E) =
    (coherentNat.precomp (Functor.uncurry.map (symmMonoidalFun.toCobarGamma Z) ▷ _) G).app _
      ((coherentNat.precomp (fst _ _ ≫ symmMonoidalFun.cobarGammaUncurry A) G).app _
        (cobar.evaluation G))
  have hc : ∀ {H H' H'' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (α : H'' ⟶ H')
      (β : H' ⟶ H) (x : coherentNat H G _⦋0⦌), (coherentNat.precomp α G).app (op ⦋0⦌)
        ((coherentNat.precomp β G).app (op ⦋0⦌) x) =
          (coherentNat.precomp (α ≫ β) G).app (op ⦋0⦌) x := fun α β x =>
    congrArg (fun t => t.app (op ⦋0⦌) x) (coherentNat.precomp_comp α β G).symm
  have hs : Functor.uncurry.map (symmMonoidalFun.strictify Z) =
      Functor.uncurry.map (symmMonoidalFun.toCobarGamma Z) ≫ j := by
    rw [← symmMonoidalFun.toCobarGamma_comp, Functor.map_comp]
  rw [hc, hc, whiskerRight_fst, whiskerRight_fst_assoc, hs, ← hc, ← hc, hE, ← hc, ← hc]

end HigherCat
