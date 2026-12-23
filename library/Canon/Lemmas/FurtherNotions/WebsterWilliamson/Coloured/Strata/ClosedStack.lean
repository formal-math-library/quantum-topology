import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Canon.StatementNotions.WebsterWilliamson.OpenPart

/-!
# Closed substacks of a quotient stack

Ideals that are compatible with maps of algebras and with the action of the group are the equations
of a closed subspace. Its quotient is a closed substack. The charts of the stack restrict to charts
of the closed substack.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations S`: the equations.
* `WebsterWilliamson.QuotientStack.Equations.openPart E`: the open substack where they have no
  solution.
* `WebsterWilliamson.QuotientStack.Equations.closedStack E`: the closed substack.
* `WebsterWilliamson.QuotientStack.Equations.closedChart E F`: the restriction of charts.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- Equations on the space of a quotient stack that the group preserves: for each point the ideal
that they generate. -/
structure Equations {k : Type} [CommRing k] (S : QuotientStack k) where
  /-- The ideal at a point. -/
  ideal {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : Ideal A
  map_ideal {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A) : (ideal x).map f = ideal (mapPoint f x)
  ideal_smul_le {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A) :
    ideal (g • x) ≤ ideal x

namespace Equations

section Points

variable {k : Type} [CommRing k] {S : QuotientStack k} (E : Equations S) {A B : Type} [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B]

theorem ideal_smul (g : S.Group A) (x : S.Points A) : E.ideal (g • x) = E.ideal x :=
  (E.ideal_smul_le g x).antisymm (by simpa using E.ideal_smul_le g⁻¹ (g • x))

/-- The open substack where the equations have no solution. -/
def openPart : OpenPart S :=
  ⟨fun A _ _ ↦ ⟨{x | E.ideal x = ⊤}, fun g x h ↦ (E.ideal_smul g x).trans h⟩,
    fun A _ _ x ↦ ⟨E.ideal x, fun B _ _ f ↦ by rw [E.map_ideal]; rfl⟩⟩

/-- The closed substack. -/
def closedStack : QuotientStack k :=
  .mk S.group
    { obj A := {x : S.Points A // E.ideal x = ⊥}
      map f := ↾fun x ↦ ⟨mapPoint f.hom x.1, by rw [← E.map_ideal, x.2, Ideal.map_bot]⟩
      map_id A := by
        ext x
        exact mapPoint_id x.1
      map_comp f g := by
        ext x
        exact mapPoint_comp g.hom f.hom x.1 }
    (fun A ↦
      { smul (g : S.Group A) x := ⟨g • x.1, (E.ideal_smul g x.1).trans x.2⟩
        one_smul x := Subtype.ext (one_smul (S.Group A) x.1)
        mul_smul (g h : S.Group A) x := Subtype.ext (mul_smul g h x.1) })
    fun f g x ↦ Subtype.ext (mapPoint_smul f.hom g x.1)

theorem ideal_mapPoint_mk (x : S.Points A) :
    E.ideal (mapPoint (Ideal.Quotient.mkₐ k (E.ideal x)) x) = ⊥ := by
  rw [← E.map_ideal]
  exact Ideal.map_quotient_self _

/-- The restriction of a point to the closed subspace. -/
def closedPoint (x : S.Points A) : E.closedStack.Points (A ⧸ E.ideal x) :=
  ⟨mapPoint (Ideal.Quotient.mkₐ k (E.ideal x)) x, E.ideal_mapPoint_mk x⟩

/-- The restriction of a smooth point to the closed subspace is smooth over the closed substack. -/
theorem isSmooth_closedPoint {x : S.Points A} (hx : IsSmooth x) : IsSmooth (E.closedPoint x) := by
  intro B _ _ I hI y f (g : S.Group (B ⧸ I)) h
  let q := Ideal.Quotient.mkₐ k (E.ideal x)
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI y.1 (f.comp q) g
    ((congrArg (g • ·) (mapPoint_comp f q x)).trans (congrArg Subtype.val h))
  have h₀ (a : A) (ha : a ∈ E.ideal x) : f' a = 0 := by
    have h := Ideal.mem_map_of_mem f' ha
    rwa [E.map_ideal, ← E.ideal_smul g', h₃, y.2] at h
  refine ⟨Ideal.Quotient.liftₐ _ f' h₀, g', Ideal.Quotient.algHom_ext _ h₁, h₂, Subtype.ext ?_⟩
  refine Eq.trans (congrArg (g' • ·) ((mapPoint_comp _ q x).symm.trans ?_)) h₃
  exact congrArg (mapPoint · x) (Ideal.Quotient.liftₐ_comp _ f' h₀)

end Points

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (E : Equations S) (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

variable {F} in
theorem map_ideal_point {p q : Chart S F} (f : p ⟶ q) :
    (E.ideal q.point).map f.algHom = E.ideal p.point := by
  rw [E.map_ideal, ← f.translation_smul, E.ideal_smul]

variable {F} in
/-- The map of functions on the closed subschemes of charts. -/
def closedAlgHom {p q : Chart S F} (f : p ⟶ q) :
    q.ring ⧸ E.ideal q.point →ₐ[k] p.ring ⧸ E.ideal p.point :=
  Ideal.quotientMapₐ _ f.algHom (Ideal.map_le_iff_le_comap.1 (E.map_ideal_point f).le)

/-- The closed subschemes of the charts are charts of the closed substack. -/
def closedChart : Chart S F ⥤ Chart E.closedStack F where
  obj p := .mk (p.ring ⧸ E.ideal p.point) (E.closedPoint p.point)
    (E.isSmooth_closedPoint p.isSmooth) p.level
  map {p q} f := .mk (E.closedAlgHom f) f.power (fun c ↦ congrArg (Ideal.Quotient.mk _)
      (f.algHom_frobenius c)) (mapGroup (Ideal.Quotient.mkₐ k _) f.translation)
    (Subtype.ext ((mapPoint_smul _ f.translation p.point).symm.trans
      ((congrArg (mapPoint _) f.translation_smul).trans ((mapPoint_comp _ _ _).symm.trans
        (mapPoint_comp (E.closedAlgHom f) (Ideal.Quotient.mkₐ k (E.ideal q.point)) q.point)))))
    f.level_le
  map_id _ := Chart.Hom.ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl)) rfl
    (map_one (mapGroup (S := S) _))
  map_comp {p _ _} f g := Chart.Hom.ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl)) rfl
    ((map_mul (mapGroup (S := S) (Ideal.Quotient.mkₐ k (E.ideal p.point))) _ _).trans
      (congrArg (· * _) ((mapGroup_comp _ f.algHom g.translation).symm.trans
        (mapGroup_comp (E.closedAlgHom f) (Ideal.Quotient.mkₐ k _) g.translation))))

end Equations

end WebsterWilliamson.QuotientStack
