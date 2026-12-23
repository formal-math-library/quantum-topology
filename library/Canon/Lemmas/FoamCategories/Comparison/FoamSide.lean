/-
The foams into a shifted identity web as a functor on gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Comparison.BulletUnit
import Canon.Lemmas.FoamCategories.Comparison.UnitImage
import Canon.Lemmas.FoamCategories.Invariance.KilledWords

/-!
# The foam side of the comparison

For a foamation and a weight, the foams of `nFoam•` from the image of a 1-morphism without
unbounded weights to `q^j 1` form a contravariant functor.  When the foams on the identity web of
the weight are scalars, it kills the maps between different shifts of the identity and sees the
shift `-j` alone.

* `FoamCat.IsFoamation.foamsTo`: the functor.
* `FoamCat.IsFoamation.foamsTo_map_eq_zero`: it kills maps between different shifts.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The linear structure on the direct summands of sums of webs of `nFoam•`. -/
@[instance_reducible]
def bulletLinear (a : NFoam k n) :
    Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) :=
  letI : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  Idempotents.Karoubi.linear k

/-- The foams from the image of a 1-morphism to `q^j 1`. -/
def IsFoamation.foamsTo (h : IsFoamation n Φ) (lam : Fin m → ℤ) (j : ℤ) :
    (KilledHom (k := k) (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
      (Q := glQ k m) (c := glBubble k m) {nu | ¬ IsBounded n nu} lam lam)ᵒᵖ ⥤ ModuleCat.{u} k :=
  letI := bulletLinear (Φ.obj (glWeight k lam))
  (h.killedLift lam lam ⋙ toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).op ⋙
    (linearYoneda k _).obj ((toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
      (qIdentity (Φ.obj (glWeight k lam)) j))

instance IsFoamation.foamsTo_additive (h : IsFoamation n Φ) (lam : Fin m → ℤ) (j : ℤ) :
    (h.foamsTo lam j).Additive := by
  have := completedFunctor_additive Φ h.additive lam lam
  have : (h.killedLift lam lam).Additive :=
    liftObjectQuotient_additive (completedFunctor Φ lam lam)
      fun _ hz => h.id_completedFunctor_eq_zero hz
  let _ := bulletLinear (Φ.obj (glWeight k lam))
  refine ⟨fun {X Y f g} => ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  refine Eq.trans (congrArg (fun z => z ≫ φ) ?_) (Preadditive.add_comp
    (f := (toBullet _ _).map ((h.killedLift lam lam).map f.unop))
    (f' := (toBullet _ _).map ((h.killedLift lam lam).map g.unop)) (g := φ))
  exact (congrArg (toBullet _ _).map ((h.killedLift lam lam).map_add (f := f.unop)
    (g := g.unop))).trans (Functor.map_add _)

/-- The labels of a bounded weight. -/
theorem IsFoamation.eraseObject_label_obj (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) :
    eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) =
      some (eraseZeros (labels lam)) := by
  rw [h.obj_weight lam]
  exact (eraseObject_foamObj _ k lam).trans (if_pos hb)

/-- Foams on the identity web being scalars, the maps between different shifts of the identity
act by zero. -/
theorem IsFoamation.foamsTo_map_eq_zero (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) (hs : HasScalarEnd k n (eraseZeros (labels lam))) (j : ℤ) {s t : ℤ}
    (hst : s ≠ t)
    (f : killedWord (k := k) n [] lam lam rfl s ⟶ killedWord n [] lam lam rfl t) :
    (h.foamsTo lam j).map f.op = 0 := by
  obtain ⟨es⟩ := h.nonempty_completedFunctor_shiftedUnit hb s
  obtain ⟨et⟩ := h.nonempty_completedFunctor_shiftedUnit hb t
  set T := toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))
  have hzero : T.map ((h.killedLift lam lam).map f) = 0 := by
    have key := hs.qIdentity_hom_eq_zero (h.eraseObject_label_obj hb) (fun e => hst (by omega))
      (T.map es.inv ≫ T.map ((h.killedLift lam lam).map f) ≫ T.map et.hom)
    have e1 : T.map es.hom ≫ (T.map es.inv ≫ T.map ((h.killedLift lam lam).map f) ≫ T.map et.hom) ≫
        T.map et.inv = 0 := by rw [key, Limits.zero_comp, Limits.comp_zero]
    have hs' : T.map es.hom ≫ T.map es.inv = 𝟙 _ :=
      (T.map_comp _ _).symm.trans ((congrArg T.map es.hom_inv_id).trans (T.map_id _))
    have ht' : T.map et.hom ≫ T.map et.inv = 𝟙 _ :=
      (T.map_comp _ _).symm.trans ((congrArg T.map et.hom_inv_id).trans (T.map_id _))
    refine Eq.trans ?_ e1
    simp only [Category.assoc]
    erw [reassoc_of% hs', ht', Category.comp_id]
    rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  change T.map ((h.killedLift lam lam).map f) ≫ φ = 0
  rw [hzero]
  exact Limits.zero_comp

end FoamCat

end
