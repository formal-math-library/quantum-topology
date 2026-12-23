/-
Scalar functors on gl_m without unbounded weights compute the foam homology.
-/
import Canon.Lemmas.FoamCategories.Comparison.DualHomology
import Canon.Lemmas.FoamCategories.Comparison.FoamLinear
import Canon.Lemmas.FoamCategories.Comparison.FoamValues
import Canon.Lemmas.FoamCategories.Comparison.ProductFunctor
import Canon.Lemmas.FoamCategories.Comparison.ScalarFunctors
import Canon.Lemmas.FoamCategories.Comparison.TopWords

/-!
# The uniqueness argument

Let the foams on the identity web of a top weight be scalars.  A contravariant linear functor on
the hom category at this weight without unbounded weights that kills the maps between different
shifts of the identity, and has on them the values of a finite sum of foam functors, gives every
complex the sum of the foam homologies of the dual of its image.

* `FoamCat.IsFoamation.unitSurvives_of_hasScalarEnd`: the identity is not killed.
* `FoamCat.IsFoamation.nonempty_homology_of_scalar`: the comparison.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody HomologicalComplex

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- With scalar foams the identity of the weight is not killed. -/
theorem IsFoamation.unitSurvives_of_hasScalarEnd (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) (hs : HasScalarEnd k n (eraseZeros (labels lam))) :
    UnitSurvives k n lam := by
  intro t e
  obtain ⟨e'⟩ := h.nonempty_bullet_killedUnit hb t
  have := h.killedHomFunctor_additive lam lam
  have hz : 𝟙 ((toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
      ((h.killedLift lam lam).obj (killedWord (k := k) n [] lam lam rfl t))) = 0 := by
    have e0 : 𝟙 (killedWord (k := k) n [] lam lam rfl t) = 0 := e
    have e1 := congrArg (h.killedHomFunctor lam lam).map e0
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at e1
    exact (CategoryTheory.Functor.map_id _ _).symm.trans
      ((congrArg (toBullet _ _).map e1).trans (Functor.map_zero _ _ _))
  refine hs.id_qIdentity_ne_zero (a := Φ.obj (glWeight k lam)) (h.eraseObject_label_obj hb) (-t) ?_
  rw [← e'.inv_hom_id, ← Category.id_comp e'.hom, hz, Limits.zero_comp, Limits.comp_zero]

/-- A product of scalars on the members with a property and zero on the others. -/
theorem nonempty_linearEquiv_pi_subtype {B : Type} (p : B → Prop) [DecidablePred p]
    (M : B → Type u) [∀ b, AddCommGroup (M b)] [∀ b, Module k (M b)]
    (hp : ∀ b, p b → Nonempty (k ≃ₗ[k] M b)) (hn : ∀ b, ¬ p b → Subsingleton (M b)) :
    Nonempty ((∀ b, M b) ≃ₗ[k] ({b // p b} → k)) := by
  let e : ∀ b : {b // p b}, k ≃ₗ[k] M b := fun b => (hp b b.2).some
  refine ⟨LinearEquiv.ofLinearMap
    (LinearMap.pi fun b => (e b).symm.toLinearMap ∘ₗ LinearMap.proj b.1)
    (LinearMap.pi fun b => if hb : p b then (e ⟨b, hb⟩).toLinearMap ∘ₗ LinearMap.proj ⟨b, hb⟩
      else 0) (LinearMap.ext fun x => funext fun b => ?_)
    (LinearMap.ext fun x => funext fun b => ?_)⟩
  · simp [b.2]
  · by_cases hb : p b
    · simp [hb]
    · exact (hn b hb).elim _ _

/-- **The uniqueness argument.**  A contravariant linear functor that kills the maps between
different shifts of the identity and has their values in a finite sum of foam functors computes
the sum of the foam homologies of the dual. -/
theorem IsFoamation.nonempty_homology_of_scalar (h : IsFoamation n Φ) {lam : Fin m → ℤ}
    (hb : IsBounded n lam) (hs : HasScalarEnd k n (eraseZeros (labels lam)))
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam))
    (G : (killedWeight (k := k) n lam ⟶ killedWeight n lam)ᵒᵖ ⥤ ModuleCat.{u} k) [G.Additive]
    (hGl : ∀ (X Z : killedWeight (k := k) n lam ⟶ killedWeight n lam) (r : k) (f : X ⟶ Z),
      G.map (r • f).op = r • G.map f.op)
    (hG : ∀ ⦃s t : ℤ⦄, s ≠ t → ∀ f : killedWord (k := k) n [] lam lam rfl s ⟶
      killedWord n [] lam lam rfl t, G.map f.op = 0)
    {B : Type} [Fintype B] (jb : B → ℤ)
    (eG : ∀ t, Nonempty (G.obj (Opposite.op (killedWord (k := k) n [] lam lam rfl t)) ≃ₗ[k]
      ({b // jb b = -t} → k)))
    (K : BoundedHomComplex (completedObj Φ lam) (completedObj Φ lam))
    (L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam))
    (e : HomotopyEquiv K.1 (h.killedImage L).1) (i : ℤ) :
    Nonempty ((((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj (Opposite.op L.1))).homology i) ≃ₗ[k]
      ∀ b, dualFoamHomology (a := Φ.obj (glWeight k lam)) K.1 i (jb b)) := by
  classical
  have h0 := h.unitSurvives_of_hasScalarEnd hb hs
  let F : B → (killedWeight (k := k) n lam ⟶ killedWeight n lam)ᵒᵖ ⥤ ModuleCat.{u} k :=
    fun b => h.foamsTo lam (jb b)
  have : ∀ b, (F b).Additive := fun b => h.foamsTo_additive lam (jb b)
  have hgen : ∀ X : killedWeight (k := k) n lam ⟶ killedWeight n lam,
      ∃ P, HasMultiplicity (fun s : ℤ => killedWord (k := k) n [] lam lam rfl s) X P :=
    fun X => exists_hasMultiplicity_of_top h0 htop X.as
  have eY : ∀ t, Nonempty (
      (piFunctor F).obj (Opposite.op (killedWord (k := k) n [] lam lam rfl t)) ≅
        G.obj (Opposite.op (killedWord (k := k) n [] lam lam rfl t))) := fun t => by
    obtain ⟨e₁⟩ := nonempty_linearEquiv_pi_subtype (fun b => jb b = -t)
      (fun b => (F b).obj (Opposite.op (killedWord (k := k) n [] lam lam rfl t)))
      (fun b hjb => by
        obtain rfl : t = -(jb b) := by omega
        exact h.nonempty_foamsTo_unit hb hs (jb b))
      (fun b hjb => h.subsingleton_foamsTo_unit hb hs (jb b) t fun ht => hjb (by omega))
    obtain ⟨e₂⟩ := eG t
    exact ⟨(e₁.trans e₂.symm).toModuleIso⟩
  obtain ⟨η⟩ := nonempty_natIso_of_scalar_on_family (isTriangular_killedUnit lam) hgen
    (piFunctor F) G
    (fun X Z r f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b =>
      congrArg (fun g => g.hom (x b)) (h.foamsTo_map_smul lam (jb b) X Z r f)))
    hGl
    (fun s t hst f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b =>
      congrArg (fun g => g.hom (x b)) (h.foamsTo_map_eq_zero hb hs (jb b) hst f)))
    hG (fun t => (eY t).some)
  let M := (CochainComplex.opEquivalence _).functor.obj (Opposite.op L.1)
  obtain ⟨e₃⟩ := nonempty_homology_piFunctor F M i
  have e₄ := (HomologicalComplex.homologyFunctor _ _ i).mapIso
    ((NatIso.mapHomologicalComplex η.symm (ComplexShape.up ℤ)).app M)
  exact ⟨(e₄.toLinearEquiv.trans e₃).trans (LinearEquiv.piCongrRight fun b =>
    (h.nonempty_dualFoamHomology_iso K L e i (jb b)).some.symm.toLinearEquiv)⟩

end FoamCat

end
