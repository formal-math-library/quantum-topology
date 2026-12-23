/-
Simple objects and indecomposability of equivariant objects.
-/
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Finite
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Semisimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Generator
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction

/-!
# Simple objects of a bicategory with an induction

Let a pseudofunctor `I` come with retractions of every object `b` onto an induced one
`I (U b)`, as the induction to equivariant objects does.

* `HigherFusion.Reduction.finite_simple_of_induction`: there are then finitely many simple objects.
* `HigherFusion.Reduction.exists_hom_of_induction`: the translates of the image of a generator
  map to every nonzero object on the induced side.
* `HigherFusion.Reduction.MergeData.Equivariant.simple_id_of_translates`: an equivariant object
  covered by the translates of one simple summand has simple identity.
-/

universe w w' v u w₂ v₂ u₂ w₁ v₁ u₁

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {k : Type w} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- An object whose endomorphisms are scalars is simple in a semisimple category. -/
theorem simple_of_scalar_end {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [IsPresemisimple C] {X : C} (hX : ¬ IsZero X) (h : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    Simple X := by
  obtain ⟨S, hS, ⟨R⟩⟩ := exists_simple_retract hX
  obtain ⟨c, hc⟩ := h (R.r ≫ R.i)
  have h1 : c • 𝟙 S = 𝟙 S := by
    have e := congrArg (fun f => R.i ≫ f ≫ R.r) hc
    simpa [Linear.smul_comp, Linear.comp_smul] using e.symm
  have hid : R.r ≫ R.i = 𝟙 X := by
    by_cases hc1 : c = 1
    · rw [hc, hc1, one_smul]
    · exfalso
      have : (c - 1) • 𝟙 S = 0 := by rw [sub_smul, h1, one_smul, sub_self]
      exact Simple.not_isZero S ((IsZero.iff_id_eq_zero _).2
        ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc1)))
  exact Simple.of_iso ⟨R.r, R.i, hid, R.retract⟩

section Induction

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
  (I : M ⥤ᵖ N) (U : N → M) (e : ∀ b, PointRetraction (I.obj (U b)) b)

include k e in
/-- **Finitely many simple objects**, all being retracts of the image of one object. -/
theorem finite_simple_of_induction (hN : ∀ a b : N, Linear.IsFiniteSemisimple k (a ⟶ b))
    (hadj : ∀ {a b : N} (f : a ⟶ b), HasAdjoints f) {R : M} (r : ∀ X, PointRetraction R X) :
    Finite (Quot fun a b : {b : N // Simple (𝟙 b)} =>
      Nonempty (Bicategory.Equivalence a.1 b.1)) := by
  refine finite_equivalenceClasses_of_forall_exists_hom hN hadj (I.obj R) fun b hb => ?_
  let m := mapRetract I (r (U b))
  obtain ⟨t⟩ := nonempty_pointRetraction_trans
    ⟨I.map (r (U b)).point, I.map (r (U b)).back, m.i, m.r, m.retract⟩ (e b)
  exact ⟨t.point, fun h => Simple.not_isZero (𝟙 b)
    (isZero_of_retract ⟨t.sec, t.ret, t.sec_ret⟩ (isZero_comp_right k t.back h))⟩

variable {C : Type u} [Bicategory.{w', v} C] {MC : MonoidalBicategory C}
  (A : ModuleTwoCategory MC N) [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] [∀ a b : M, (I.mapFunctor a b).Additive]

include k e in
/-- **A generator from an induction**: every nonzero object receives a nonzero 1-morphism from a
translate of `I J`, when the `cJ c` generate and the values `c ▷ I J` are carried to their images
by equivalences. -/
theorem exists_hom_of_induction (hM : IsFiniteSemisimpleTwoCategory M k) {J : M}
    (cJ : C → M) (hgen : ∀ X : M, Simple (𝟙 X) → ∃ (c : C) (f : cJ c ⟶ X), ¬ IsZero f)
    (hχ : ∀ c, ∃ q : A.actObj c (I.obj J) ⟶ I.obj (cJ c), IsEquivalence q)
    (b : N) (hb : ¬ IsZero (𝟙 b)) : ∃ (c : C) (f : A.actObj c (I.obj J) ⟶ b), ¬ IsZero f := by
  obtain ⟨D⟩ := exists_simpleSummands hM (U b)
  let G : (U b ⟶ U b) ⥤ (b ⟶ b) :=
    I.mapFunctor (U b) (U b) ⋙ postcomp (I.obj (U b)) (e b).point ⋙ precomp b (e b).back
  have := postcomp_additive k (I.obj (U b)) (e b).point (b := I.obj (U b))
  have := precomp_additive k b (e b).back
  have : G.Additive := inferInstanceAs (I.mapFunctor (U b) (U b) ⋙
    postcomp (I.obj (U b)) (e b).point ⋙ precomp b (e b).back).Additive
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (G.obj (D.ρ i ≫ D.ι i)) := by
    by_contra! h
    exact hb (isZero_of_retract ⟨(e b).sec, (e b).ret, (e b).sec_ret⟩
      ((D.isZero_map_id G h).of_iso
        (whiskerLeftIso (e b).back ((λ_ _).symm ≪≫ whiskerRightIso (I.mapId (U b)).symm _))))
  let x : I.obj (D.obj i) ⟶ b := I.map (D.ι i) ≫ (e b).point
  have hx : ¬ IsZero x := fun h => hi <|
    (isZero_comp_right k ((e b).back) (isZero_comp_right k (I.map (D.ρ i)) h)).of_iso
      (whiskerLeftIso (e b).back (whiskerRightIso (I.mapComp _ _) _ ≪≫ α_ _ _ _))
  have := D.simple i
  have := (hM.isFiniteSemisimple (D.obj i) (D.obj i)).1
  obtain ⟨c, f, hf⟩ := hgen (D.obj i) (D.simple i)
  obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := hM.hasAdjoints f
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj hf)
  let m := mapRetract I (⟨f, g, s, adj.counit, hs⟩ : PointRetraction (cJ c) (D.obj i))
  obtain ⟨q, q', ⟨-⟩, ⟨ε⟩⟩ := hχ c
  refine ⟨c, q ≫ I.map f ≫ x, fun h => hx ?_⟩
  have hfx : IsZero (I.map f ≫ x) := (isZero_comp_right k q' h).of_iso
    ((λ_ _).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _)
  exact isZero_of_retract
    ((Retract.ofIso (λ_ x).symm).trans ((m.map (postcomp _ x)).trans (Retract.ofIso (α_ _ _ _))))
    (isZero_comp_right k (I.map g) hfx)

end Induction

section Translates

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {K : Type} [Mul K] {D : MergeData K M}
  [∀ g, (D.T g).IsLinear k]

namespace MergeData.Equivariant

variable (a : D.Equivariant) {j : M} (ι : j ⟶ a.obj) {s : K → M} (t : ∀ h, s h ⟶ a.obj)
  (v : ∀ h, s h ⟶ (D.T h).obj j) (htr : ∀ h, Nonempty (t h ≫ a.pt h ≅ v h ≫ (D.T h).map ι))
  (hcov : ∀ x : 𝟙 a.obj ⟶ 𝟙 a.obj, (∀ h, t h ◁ x = 0) → x = 0)

include k htr hcov in
omit [IsAlgClosed k] in
/-- A compatible endomorphism of the identity that vanishes on one summand vanishes on all its
translates. -/
theorem eq_zero_of_translates {x : 𝟙 a.obj ⟶ 𝟙 a.obj}
    (hx : Pointed.IsCompat (𝟙 a.toPointed) (𝟙 a.toPointed) x) (h0 : ι ◁ x = 0) : x = 0 := by
  refine hcov x fun h => ?_
  have := Pseudofunctor.IsLinear.additive (k := k) (F := D.T h) j a.obj
  have hT : (D.T h).map ι ◁ (D.T h).map₂ x = 0 := by
    have e : (D.T h).map₂ (ι ◁ x) = 0 := by
      rw [h0]
      exact ((D.T h).mapFunctor j a.obj).map_zero _ _
    rw [(D.T h).map₂_whisker_left, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at e
    exact e
  obtain ⟨i⟩ := htr h
  have hp : t h ◁ a.pt h ◁ (D.T h).map₂ x = 0 := by
    have e : (t h ≫ a.pt h) ◁ (D.T h).map₂ x = 0 := by
      have h1 : (v h ≫ (D.T h).map ι) ◁ (D.T h).map₂ x = 0 := by
        rw [comp_whiskerLeft, hT, HigherFusion.whiskerLeft_zero k, zero_comp, comp_zero]
      have h2 := whisker_exchange i.hom ((D.T h).map₂ x)
      rw [h1, comp_zero, Preadditive.IsIso.comp_right_eq_zero] at h2
      exact h2
    rw [comp_whiskerLeft, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at e
    exact e
  have hxp : t h ◁ (x ▷ a.pt h) = 0 := by
    have e : x ▷ a.pt h = (Pointed.idSq a.toPointed h).hom ≫ a.pt h ◁ (D.T h).map₂ x ≫
        (Pointed.idSq a.toPointed h).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact hx h
    rw [e, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, hp, zero_comp, comp_zero]
  have := isEquivalence_postcomp (a.pt_isEquivalence h) (s h)
  refine ((postcomposing (s h) a.obj _).obj (a.pt h)).map_injective ?_
  change (t h ◁ x) ▷ a.pt h = (0 : t h ≫ 𝟙 a.obj ⟶ t h ≫ 𝟙 a.obj) ▷ a.pt h
  rw [HigherFusion.zero_whiskerRight k, whisker_assoc, hxp, zero_comp, comp_zero]

include htr hcov in
omit [IsAlgClosed k] in
/-- **An equivariant object covered by the translates of a summand with scalar endomorphisms has
simple identity.** -/
theorem simple_id_of_translates (hι : ¬ IsZero ι) (hι' : ∀ f : ι ⟶ ι, ∃ c : k, f = c • 𝟙 ι)
    (hss : letI := homPreadditive k a a; IsPresemisimple (a ⟶ a)) :
    letI := homPreadditive k a a
    Simple (𝟙 a) := by
  let := homPreadditive k a a
  let := homLinear k a a
  have := hss
  refine simple_of_scalar_end (k := k) (fun h => hι ?_) fun γ => ?_
  · have h' : 𝟙 (𝟙 a.obj) = 0 := congrArg (fun η => η.1) ((IsZero.iff_id_eq_zero _).1 h)
    have := precomp_additive k a.obj ι
    exact ((precomp a.obj ι).map_isZero ((IsZero.iff_id_eq_zero _).2 h')).of_iso (ρ_ ι).symm
  · let x : 𝟙 a.obj ⟶ 𝟙 a.obj := γ.1
    obtain ⟨c, hc⟩ := hι' ((ρ_ ι).inv ≫ ι ◁ x ≫ (ρ_ ι).hom)
    have hc' : ι ◁ x = c • 𝟙 _ := by
      have e := congrArg (fun f => (ρ_ ι).hom ≫ f ≫ (ρ_ ι).inv) hc
      simpa [Linear.smul_comp, Linear.comp_smul] using e
    refine ⟨c, sub_eq_zero.1 (Pointed.hom₂_ext ?_)⟩
    refine eq_zero_of_translates (k := k) a ι t v htr hcov (γ - c • 𝟙 (𝟙 a) : 𝟙 a ⟶ 𝟙 a).2 ?_
    change ι ◁ (x - c • 𝟙 (𝟙 a.obj)) = 0
    have := precomp_additive k a.obj ι
    refine ((precomp a.obj ι).map_sub).trans ?_
    change ι ◁ x - ι ◁ (c • 𝟙 (𝟙 a.obj)) = 0
    rw [LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id, hc', sub_self]

end MergeData.Equivariant

end Translates

end HigherFusion.Reduction
