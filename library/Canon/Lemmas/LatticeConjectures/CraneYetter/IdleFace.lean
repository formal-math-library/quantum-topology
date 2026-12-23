/-
The junction on a face without strings.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleVertex
import Canon.Lemmas.LatticeConjectures.CraneYetter.UnitaryBundles

/-!
# A face without strings

A face of a tetrahedron at a vertex that does not contain the vertex carries no selected point:
its one junction at a label, carried to the unit beside the label, is the left unitor, with no
phase.

## Main results

* `LatticeConjectures.Modular.component_whiskerRight_noneNetBundle`,
  `LatticeConjectures.Modular.whiskerRight_noneNetBundle_coordinate`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The summand of two units beside a label, carried to one unit, is the left unitor. -/
theorem component_whiskerRight_unitPair {a : M}
    (x : ((𝟙_ T.Obj ⊗ 𝟙_ T.Obj) ⊗ simpleObj T a).carrier a) :
    component x ≫ (λ_ (𝟙_ T.Obj)).hom ▷ simpleObj T a = (λ_ (simpleObj T a)).inv := by
  refine simpleObj_hom_ext fun j => ?_
  obtain ⟨y, rfl⟩ := (leftUnitEquiv (simpleObj T a) a).symm.surjective j
  obtain rfl : y = gen T a := rfl
  obtain rfl : x = ⟨(T.one, a), (⟨(T.one, T.one), (gen T T.one, gen T T.one), T.unitR T.one⟩,
      gen T a), T.unitR a⟩ := by
    have h := (eq_of_junction_unitPair (T := T) ⟨a, a, ⟨(T.one, a),
      (⟨(T.one, T.one), (gen T T.one, gen T T.one), T.unitR T.one⟩, gen T a), T.unitR a⟩⟩).2
      ⟨a, a, x⟩ rfl
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  refine (component_comp_apply _ _ _).trans ((tensorMap_apply_self _ _ _ _ _ _ _ _).trans ?_)
  rw [if_pos rfl]
  refine Eq.trans (congrArg₂ (· * ·) ?_ (Matrix.one_apply_eq _)) ((one_mul _).trans ?_)
  · exact (Matrix.one_apply_eq (gen T T.one) : (1 : Matrix ((simpleObj T T.one).carrier T.one)
      ((simpleObj T T.one).carrier T.one) ℂ) _ _ = 1)
  · exact (show (1 : Matrix _ _ ℂ) (gen T a)
      (leftUnitEquiv (simpleObj T a) a ((leftUnitEquiv (simpleObj T a) a).symm (gen T a))) = 1
      from by rw [Equiv.apply_symm_apply, Matrix.one_apply_eq]).symm

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D} {lab : P → M} {e : E}

/-- The junction of an edge without selected points, carried to the unit. -/
theorem component_whiskerRight_noneNetBundle (h : bundleWord L act dir e = below []) {a : M}
    (x : (netBundle L act dir T lab e ⊗ simpleObj T a).carrier a) :
    component x ≫ (noneNetBundle T lab h).hom ▷ simpleObj T a = (λ_ (simpleObj T a)).inv := by
  have key : ∀ {w : Bool → List (Γ.SidePoint L.mid L.corner)} (hw : w = below [])
      (x : (wordBundle T (pointLabel L lab) w ⊗ simpleObj T a).carrier a),
      component x ≫ (eqToIso (congrArg (wordBundle T (pointLabel L lab)) hw) ≪≫
          noneBundle T (pointLabel L lab)).hom ▷ simpleObj T a =
        (λ_ (simpleObj T a)).inv := by
    rintro w rfl x
    rw [eqToIso_refl, Iso.refl_trans]
    exact component_whiskerRight_unitPair x
  exact key h x

/-- The same junction read backwards. -/
theorem whiskerRight_noneNetBundle_coordinate (h : bundleWord L act dir e = below []) {a : M}
    (x : (netBundle L act dir T lab e ⊗ simpleObj T a).carrier a) :
    (noneNetBundle T lab h).inv ▷ simpleObj T a ≫ coordinate x = (λ_ (simpleObj T a)).hom := by
  have h' := congrArg adjointHom (component_whiskerRight_noneNetBundle h x)
  rwa [adjointHom_comp, adjointHom_whiskerRight, adjointHom_component,
    isUnitaryIso_noneNetBundle (T := T) (lab := lab) h, adjointHom_leftUnitor_inv] at h'

end LatticeConjectures.Modular
