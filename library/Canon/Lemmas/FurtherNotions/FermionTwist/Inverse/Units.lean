import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.UnionLaws

/-!
# Units for products of linear forms

## Main definitions

* `FurtherNotions.FlatTwist.oneForms T Y`: the identity map of the algebra of an object.
-/

open TopologicalSpace TensorProduct Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

variable {S' S : Supermanifold.{u}} {f : Hom S' S} {Y' : LineObject S'} {Y₀ Y₁ Y : LineObject S}
  {s : S.space}

/-- The identity map of the algebra of an object. -/
def oneForms (T : FlatTwist.{u}) (Y : LineObject S) : (T.forms Y.refl).FlatSection ⊤ :=
  ⟨fun _ => ⟨.id, fun _ _ => rfl⟩, fun s => (continuous_subtype_val.continuousAt.eventually
    (eventually_isMoved (T.left Y.refl) (T.left Y.refl) s.1)).mono fun _ h =>
      (move_dual h _).trans (h.ext fun x => h.equiv_apply _ x)⟩

variable {T : FlatTwist.{u}}

theorem ev_one (x : (T.obj Y.refl).fibre s) :
    (T.ev Y.refl).app s x ((T.oneForms Y).1 ⟨s, trivial⟩) = x :=
  rfl

theorem parity_oneForms : (T.forms Y.refl).parity s ((T.oneForms Y).1 ⟨s, trivial⟩) =
    (T.oneForms Y).1 ⟨s, trivial⟩ :=
  ev_ext fun x => (T.obj Y.refl).parity_parity s x

theorem map_oneForms {φ : LineBordism.Map f Y'.refl Y.refl} (h : φ.IsFibrewise) (t : S'.space) :
    (T.mapForms h).app t ((T.oneForms Y).1 ⟨f t, trivial⟩) = (T.oneForms Y').1 ⟨t, trivial⟩ := by
  refine ev_ext ((T.bijective_map h t).2.forall.2 fun x => (T.ev_map h t x _).trans ?_)
  exact T.map_eq_map (Map.eq_of_onSource φ.onTarget_eq) _ _ t x

theorem parity_oneForms' : (T.forms Y.refl).parity s ((T.oneForms Y).1 ⟨s, trivial⟩) =
    (-1 : ℤ) ^ 0 • (T.oneForms Y).1 ⟨s, trivial⟩ := by
  rw [parity_oneForms, pow_zero, one_smul]

theorem one_glueForms (B : LineBordism Y₀ Y₁) (φ : (T.forms B).fibre s) :
    (T.glueForms (isGluing_reflRight B)).app s ((T.oneForms Y₁).1 ⟨s, trivial⟩) φ = φ := by
  induction φ using induction_homogeneous ((T.forms B).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, hx, hx']
  | h p φ hφ =>
  refine forms_ext (g := isGluing_reflRight B) fun x y => ?_
  rw [ev_glueForms parity_oneForms' hφ, ev_one, right_refl, zero_mul, pow_zero, one_smul]
  exact (T.ev_left B x y φ).symm

theorem glueForms_one (B : LineBordism Y₀ Y₁) (φ : (T.forms B).fibre s) :
    (T.glueForms (isGluing_reflLeft B)).app s φ ((T.oneForms Y₀).1 ⟨s, trivial⟩) = φ := by
  induction φ using induction_homogeneous ((T.forms B).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h p φ hφ =>
  refine forms_ext (g := isGluing_reflLeft B) fun x y => ?_
  rw [ev_glueForms hφ parity_oneForms', ev_one, mul_zero, pow_zero, one_smul]
  rfl

/-- If the core of an object is empty, then the linear forms are the multiples of the identity. -/
theorem existsUnique_smul_oneForms (hY : IsEmpty Y.core.space) (φ : (T.forms Y.refl).fibre s) :
    ∃! c : ℝ, c • (T.oneForms Y).1 ⟨s, trivial⟩ = φ := by
  obtain ⟨c, hc, h⟩ := T.existsUnique_smul_one hY s
    ((T.ev Y.refl).app s ((T.one Y).1 ⟨s, trivial⟩) φ)
  refine ⟨c, ev_ext fun x => ?_, fun c' hc' => h c' ?_⟩
  · obtain ⟨d, rfl, -⟩ := T.existsUnique_smul_one hY s x
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ev_one, ← hc, smul_comm]
  · rw [← hc', map_smul, ev_one]

section Union

variable {Z₀ Z₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
  {φ : LineBordism.Map (.id S) Y.refl C} {ψ : LineBordism.Map (.id S) B C}

theorem one_unionForms (w : φ.IsUnion ψ) (h : ψ.IsFibrewise) (hY : IsEmpty Y.core.space)
    (α : (T.forms B).fibre s) : (T.mapForms h).app s
      ((T.unionForms w).app s ((T.oneForms Y).1 ⟨s, trivial⟩) α) = α := by
  refine ev_ext fun x => ?_
  induction x using induction_homogeneous ((T.obj B).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h p x hx =>
  have e := T.ev_map h s ((T.union w).app s ((T.one Y).1 ⟨s, trivial⟩) x)
    ((T.unionForms w).app s ((T.oneForms Y).1 ⟨s, trivial⟩) α)
  rw [T.one_union w h hY s x] at e
  refine (e.trans (congrArg ((T.onTarget h).app s)
    (ev_unionForms parity_oneForms' hx α _))).trans ?_
  rw [zero_mul, pow_zero, one_smul]
  exact T.one_union (Map.isUnion_ofObject w.2.1) _ hY s ((T.ev B).app s x α)

end Union

end FurtherNotions.FlatTwist

end
