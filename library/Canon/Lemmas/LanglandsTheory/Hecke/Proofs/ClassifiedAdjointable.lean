import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.IndProjectivePoints

/-!
# Prestacks in groupoids classified by ind-projective functors

Let a prestack in groupoids over the points of a reduced algebra of finite type be classified on
reduced algebras by a functor of sets ind-projective over that algebra: it has an invariant in the
functor, the points over one reduced algebra with one invariant are uniquely isomorphic, and every
value over a reduced algebra is an invariant.  Its de Rham map to the points of the algebra is
universally left adjointable, and its points over reduced algebras come from reduced algebras of
finite type.

## Main results

* `LanglandsTheory.Hecke.isEquivalence_fiber_toFunctor_of_classified`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_of_classified`
* `LanglandsTheory.Hecke.exists_descended_of_classified`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry
open LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k} {W : ClassicalPrestack k}
  {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}
  {c : ∀ w : W.obj, F.obj (W.p.obj w)}

omit [CharZero k] in
/-- A prestack classified on reduced algebras by a functor of sets is equivalent over reduced
algebras to the prestack of any functor in bijection with it. -/
theorem isEquivalence_fiber_toFunctor_of_classified {G : CommAlgCat.{u} k ⥤ Type u}
    (θ : ∀ A, F.obj A ≃ G.obj A)
    (hnat : ∀ {A B : CommAlgCat.{u} k} (g : A ⟶ B) (a : F.obj A),
      θ B (F.map g a) = G.map g (θ A a))
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : F.obj A,
      ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)
    (A : CommAlgCat.{u} k) (hA : IsReduced A) :
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (ClassicalPrestack.toFunctor (fun w => θ _ (c w))
        fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ))) A)).IsEquivalence := by
  set E := Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
    (ClassicalPrestack.toFunctor (fun w => θ _ (c w))
      fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ))) A)
  have hvert : ∀ {a a' : W.p.Fiber A} (m : a ⟶ a'),
      W.p.map m.1 = eqToHom (a.2.trans a'.2.symm) := fun {a a'} m =>
    (@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ (𝟙 A) _ m.2).trans (by simp)
  have : E.Faithful := ⟨fun {a a'} m n _ => Subtype.ext
    ((hiso (a.2.trans a'.2.symm) (a.2.symm ▸ hA)
      ((congrArg (fun g => F.map g (c a.1)) (hvert m).symm).trans (hc m.1))).unique
        (hvert m) (hvert n))⟩
  have : E.Full := ⟨fun {a a'} η => by
    have hη : η.1.1 = eqToHom (a.2.trans a'.2.symm) :=
      (@IsHomLift.fac' _ _ _ _ (ClassicalPrestack.ofFunctor G).p _ _ _ _ (𝟙 A) η.1 η.2).trans
        (by simp; rfl)
    have h : F.map (eqToHom (a.2.trans a'.2.symm)) (c a.1) = c a'.1 :=
      (θ _).injective ((hnat _ _).trans
        ((congrArg (fun g => G.map g (θ _ (c a.1))) hη.symm).trans η.1.2))
    obtain ⟨φ, hφ, -⟩ := hiso (a.2.trans a'.2.symm) (a.2.symm ▸ hA) h
    exact ⟨⟨φ, isHomLift_id_of_map_eq φ a.2 a'.2 hφ⟩,
      Subtype.ext (CategoryOfElements.ext _ _ _ (hφ.trans hη.symm))⟩⟩
  have : E.EssSurj := ⟨fun z => by
    obtain ⟨⟨A', x⟩, hA'⟩ := z
    obtain rfl : A' = A := hA'
    obtain ⟨w, e, he⟩ := hsurj A' hA ((θ A').symm x)
    subst e
    rw [eqToHom_refl, Functor.map_id_apply] at he
    have hx : θ _ (c w) = x := (congrArg (θ _) he).trans ((θ _).apply_symm_apply x)
    exact ⟨⟨w, rfl⟩, ⟨eqToIso (Subtype.ext (congrArg (Sigma.mk _) hx))⟩⟩⟩
  exact { }

/-- **A prestack classified by an ind-projective functor is ind-proper**: its de Rham map to the
points of the parameters is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_classified
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (hR : Algebra.FiniteType k R) (hR' : IsReduced R)
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hP : ∀ w : W.obj,
      (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c w)).down = ClassicalPrestack.valueAt P w)
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : F.obj A,
      ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap P) := by
  obtain ⟨G, π, θ, hnat, hπ, hU, -⟩ := exists_points_of_isIndProjectiveOnAlgebras hR hR' p hp
  let Ψ : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor G).toBasedCategory :=
    ClassicalPrestack.toFunctor (fun w => θ _ (c w))
      fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ))
  have hΨ := isEquivalence_fiber_toFunctor_of_classified θ hnat hc hiso hsurj
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have e : P = Ψ.comp (ClassicalPrestack.ofFunctorMap π) := by
    refine ClassicalPrestack.ext_of_valueAt fun w => ?_
    refine (hP w).symm.trans ?_
    change _ = (coyoneda.obj (op R)).map (𝟙 _) (π.app _ (θ _ (c w)))
    rw [CategoryTheory.Functor.map_id]
    exact (hπ _ _).symm
  rw [e, deRhamMap_comp']
  exact hU.of_square (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap Ψ hΨ)
    (Prestack.isPointwiseEquivalence_id _) (Category.comp_id _).symm

/-- **Reduced points of a prestack classified by an ind-projective functor descend** to reduced
algebras of finite type. -/
theorem exists_descended_of_classified (hR : Algebra.FiniteType k R) (hR' : IsReduced R)
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : F.obj A,
      ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)
    (w : W.obj) (hw : IsReduced (W.p.obj w)) :
    ∃ w' : W.obj, Nonempty (w' ⟶ w) ∧ Algebra.FiniteType k (W.p.obj w') ∧
      IsReduced (W.p.obj w') := by
  obtain ⟨-, -, -, -, -, -, hdesc⟩ := exists_points_of_isIndProjectiveOnAlgebras hR hR' p hp
  obtain ⟨B, g, b, hB, hB', hb⟩ := hdesc _ hw (c w)
  obtain ⟨w₀, e, he⟩ := hsurj B hB' b
  subst e
  rw [eqToHom_refl, Functor.map_id_apply] at he
  subst he
  obtain ⟨w₁, l, hl⟩ := W.exists_lift w₀ g
  have h₁ : W.p.obj w₁ = W.p.obj w := @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ g _ hl
  have hmap : W.p.map l ≫ eqToHom h₁ = g := by
    rw [@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ g _ hl]
    simp
  have h : F.map (eqToHom h₁) (c w₁) = c w := by
    rw [← hc l, ← Functor.map_comp_apply, hmap, hb]
  obtain ⟨φ, -, -⟩ := hiso h₁ (h₁.symm ▸ hw) h
  exact ⟨w₀, ⟨l ≫ φ⟩, hB, hB'⟩

end LanglandsTheory.Hecke

end
