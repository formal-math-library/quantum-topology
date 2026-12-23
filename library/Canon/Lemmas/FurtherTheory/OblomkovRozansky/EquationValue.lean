import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationFunctors
import Canon.MatrixFactorization.Equivariant.Sections

/-!
# The differential of a push-forward

The push-forward from the zeros of an equation `x` has two copies of the factorization.  If the
square of the extended differential is the potential but for `x y`, then its differential is the sum
of the extended differential and the two products with `x` and `y`.

## Main results

* `FurtherTheory.Equation.koszul_diff_empty`: the differential.
* `FurtherTheory.Equation.nonempty_rightAdjoint_iso`: the right adjoint of the restriction to the
  zeros of an equation takes a factorization to its push-forward.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

/-- The value of a right adjoint is determined by a universal map. -/
theorem nonempty_iso_of_bijective {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {P : C} {Y : D} (c : L.obj P ⟶ Y)
    (h : ∀ X, Function.Bijective fun f : X ⟶ P => L.map f ≫ c) : Nonempty (R.obj Y ≅ P) := by
  have : IsIso (adj.homEquiv P Y c) := isIso_of_yoneda_map_bijective _ fun X => by
    simp only [← adj.homEquiv_naturality_left]
    exact (adj.homEquiv X Y).bijective.comp (h X)
  exact ⟨(asIso (adj.homEquiv P Y c)).symm⟩

namespace Equation

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  (E : Equation Z S) {F : S.Point → ℂ} (M : MixedFactorization Z fun z => F (E.toFun z))

theorem liftTotal_apply_empty (m : S.cochains M.carrier) (s : S.Point) :
    (E.liftTotal M m).1 ∅ s = E.liftDiff M ∅ s (m.1 ∅ s) := by
  have hce : S.ce M.rep m.1 ∅ s = 0 := by
    simp only [ce, ceOn, bracketForm, Finset.sum_apply, Pi.sub_apply, Forms.ext_apply]
    simp
  show S.ce M.rep m.1 ∅ s + S.act M.sign M.sign (E.liftDiff M) m.1 ∅ s = _
  rw [hce, zero_add, act_apply_empty]

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
  {y : S.Point → ℂ} (hy : y ∈ S.ring)
  (h : ∀ s v, E.liftDiff M ∅ s (E.liftDiff M ∅ s v) = (F s - E.eqn s * y s) • v)
include hy h

theorem curvature_apply_empty (v : M.carrier) (s : S.Point) :
    (E.curvature M hF (constC v)).1 ∅ s = -y s • v := by
  have hv : ∀ s, (constC v : S.cochains M.carrier).1 ∅ s = v := fun s => by
    rw [coe_constC, Forms.single_apply_self]
  let g : S.Point → M.carrier := fun s => (E.curvature M hF (constC v)).1 ∅ s + y s • v
  have hg : g ∈ regularMaps S.ring M.carrier :=
    add_mem ((E.curvature M hF (constC v)).2 ∅) (smul_vec_mem_regularMaps hy v)
  have key : ∀ s, E.eqn s • g s = 0 := fun s => by
    have e : E.eqn s • (E.curvature M hF (constC v)).1 ∅ s =
        (E.liftTotal M (E.liftTotal M (constC v))).1 ∅ s - F s • (constC v : S.cochains _).1 ∅ s :=
      congrFun (congrFun (congrArg Subtype.val (E.mulC_curvature M hF (constC v))) ∅) s
    rw [liftTotal_apply_empty, liftTotal_apply_empty, hv, h, ← sub_smul] at e
    rw [smul_add, e, smul_smul, ← add_smul]
    simp
  have h0 : (⟨Forms.single ∅ g, single_mem_cochains ∅ hg⟩ : S.cochains M.carrier) = 0 :=
    E.mulC_fn_injective (Subtype.ext (funext fun T => funext fun s => by
      rw [map_zero]
      show E.eqn s • Forms.single ∅ g T s = 0
      by_cases hT : T = ∅
      · rw [hT, Forms.single_apply_self, key]
      · rw [Forms.single_apply_ne hT]
        exact smul_zero _))
  have e := congrFun (congrFun (congrArg Subtype.val h0) ∅) s
  change Forms.single (∅ : Finset (Root n ℓ)) g ∅ s = 0 at e
  rw [Forms.single_apply_self] at e
  exact (eq_neg_of_add_eq_zero_left e).trans (neg_smul _ _).symm

/-- The differential of the push-forward. -/
theorem koszul_diff_empty (s : S.Point) (w : M.carrier × M.carrier) :
    (E.koszul M hF hF').diff ∅ s w = (E.liftDiff M ∅ s w.1 + E.eqn s • M.sign w.2,
      E.liftDiff M ∅ s w.2 + y s • M.sign w.1) := by
  have hl : ∀ v, ((E.liftTotal M - ceC M.rational : Module.End ℂ (S.cochains M.carrier))
      (constC v)).1 ∅ s = E.liftDiff M ∅ s v := fun v =>
    congrFun (congrFun (E.liftTotal_sub_constC M v) ∅) s
  have hs : ∀ m : S.cochains M.carrier, (signC M.sign m).1 ∅ s = M.sign (m.1 ∅ s) := fun m => by
    simp [Forms.totalSign]
  have hv : ∀ v, (constC v : S.cochains M.carrier).1 ∅ s = v := fun v => by
    rw [coe_constC, Forms.single_apply_self]
  refine Prod.ext ?_ ?_
  · have e := congrFun (congrFun (congrArg Subtype.val (E.fst_koszulTotal_sub M hF (constC w))) ∅) s
    rw [valueC_constC, valueC_constC] at e
    refine e.trans (congrArg₂ (· + ·) (hl w.1) ?_)
    exact congrArg (E.eqn s • ·) ((hs _).trans (congrArg M.sign (hv w.2)))
  · have e := congrFun (congrFun (congrArg Subtype.val (E.snd_koszulTotal_sub M hF (constC w))) ∅) s
    rw [valueC_constC, valueC_constC] at e
    refine e.trans ((congrArg₂ (· - ·) (hl w.2) ?_).trans (sub_neg_eq_add _ _))
    exact (hs _).trans ((congrArg M.sign (E.curvature_apply_empty M hF hy h w.1 s)).trans (by simp))

omit hy h

/-- The right adjoint of the restriction to the zeros of an equation takes a factorization to its
push-forward. -/
theorem nonempty_rightAdjoint_iso
    {R : LargeHomotopyCategory Z (fun z => F (E.toFun z)) (split := false) ⥤
      LargeHomotopyCategory S F (split := false)}
    (adj : E.incl.pullbackHomotopy ⊣ R) :
    Nonempty (R.obj ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj M) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        (E.koszul M hF hF')) := by
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  let q' : MixedFactorization Z (fun z => F (E.toFun z)) ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  refine nonempty_iso_of_bijective adj (q'.map (E.counit hF hF' M)) fun N =>
    ⟨fun f f' h => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := q.map_surjective f
    obtain ⟨f', rfl⟩ := q.map_surjective f'
    exact CategoryTheory.Quotient.sound _ (E.homotopic_of_comp_counit hF hF'
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))
  · obtain ⟨g, rfl⟩ := q'.map_surjective g
    obtain ⟨f, rfl⟩ := E.exists_comp_counit hF hF' g
    exact ⟨q.map f, rfl⟩

end Equation

namespace SplitEquation

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  (E : SplitEquation Z S) {F : S.Point → ℂ} (M : MixedFactorization Z fun z => F (E.toFun z))

/-- The differential is extended along the retraction. -/
theorem liftDiff_eq (T : Finset (Root n ℓ)) (s : S.Point) :
    E.liftDiff M T s = M.diff T (E.retract s) :=
  LinearMap.ext fun w => Equation.eq_of_dual fun φ => (E.dual_liftMap
    ((isHomogeneousFor_top M.homogeneous).regular T w) φ s).trans (E.lift_eq _ s)

/-- The differential of the push-forward, if the potential changes by `x y` along the retraction. -/
theorem koszul_diff_empty (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
    {y : S.Point → ℂ} (hy : y ∈ S.ring)
    (h : ∀ s, F s - F (E.toFun (E.retract s)) = E.eqn s * y s) (s : S.Point)
    (w : M.carrier × M.carrier) :
    (E.koszul M hF hF').diff ∅ s w = (M.diff ∅ (E.retract s) w.1 + E.eqn s • M.sign w.2,
      M.diff ∅ (E.retract s) w.2 + y s • M.sign w.1) := by
  rw [← E.liftDiff_eq]
  exact E.toEquation.koszul_diff_empty M hF hF' hy (fun s v => by
    rw [liftDiff_eq, diff_diff_empty M (const_mem_regularMaps v), ← h, sub_sub_cancel]) s w

end SplitEquation

end FurtherTheory
