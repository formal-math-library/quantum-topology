import Canon.Lemmas.FurtherNotions.FermionTwist.Equivalence.FieldTheory
import Canon.Lemmas.FurtherNotions.FermionTwist.PointGluing
import Canon.Lemmas.FurtherNotions.FermionTwist.PointMaps
import Canon.Lemmas.FurtherNotions.FermionTwist.PointModules
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# The twist of Fock spaces is the fermionic twist

## Main definitions

* `FurtherNotions.fockFermion`: the data that make the twist of Fock spaces the fermionic twist.
-/

open TopologicalSpace Supermanifold
open scoped Manifold

noncomputable section

namespace FurtherNotions

open LineBordism.Over
open LineBordism (isGluing_reflRight outgoing_refl_comp)

variable {S S' : Supermanifold.{0}} (hS : S.IsPoint) (s : S.space)
  {A A₀ A₁ A₂ : LineObject.OverPoint S}

/-- The spinors on an object over a point as elements of its algebra. -/
def overSpinor (A : LineObject.OverPoint S) :
    A.1.Spinor →ₗ[ℝ] (fockTwist.overPoint.obj (refl A)).sections ⊤ :=
  fockSpinor hS s A.1

/-- The vacua of a bordism over a point. -/
def overVacuum (B : LineBordism.Over A₀ A₁) (k : ℕ) (hk : Module.rank ℝ B.closedSpinors = k) :
    (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] (fockTwist.overPoint.obj B).sections ⊤ :=
  fockVacuum hS s B.toLineBordism hk

theorem one_overPoint (A : LineObject.OverPoint S) :
    fockTwist.overPoint.one A = fockGlobal hS s A.1.refl (Fock.one _) :=
  flat_one_eq_fockGlobal hS s A.1

theorem isCliffordAlgebra_overSpinor (m : Gluing (refl A) (refl A) (refl A))
    (h : m.first = .id _) : A.1.IsCliffordAlgebra ((fockTwist.overPoint.glue m).app ⊤)
      (fockTwist.overPoint.one A) (overSpinor hS s A) := by
  obtain rfl := Gluing.eq_reflRight h
  rw [one_overPoint hS s]
  exact isCliffordAlgebra_fockSpinor hS s (isGluing_reflRight _) rfl (outgoing_refl_comp A.1)

theorem isFockModule_overVacuum {B : LineBordism.Over A₀ A₁}
    (m₀ : Gluing (refl A₀) (refl A₀) (refl A₀)) (m₁ : Gluing (refl A₁) (refl A₁) (refl A₁))
    (l : Gluing B (refl A₁) B) (r : Gluing (refl A₀) B B) (h₀ : m₀.first = .id _)
    (h₁ : m₁.first = .id _) (hl : l.first = .id _) (hr : r.second = .id _) (k : ℕ)
    (hk : Module.rank ℝ B.closedSpinors = k) :
    B.IsFockModule ((fockTwist.overPoint.glue m₀).app ⊤) (fockTwist.overPoint.one A₀)
      (overSpinor hS s A₀) ((fockTwist.overPoint.glue m₁).app ⊤) (fockTwist.overPoint.one A₁)
      (overSpinor hS s A₁) ((fockTwist.overPoint.glue l).app ⊤) ((fockTwist.overPoint.glue r).app ⊤)
      (overVacuum hS s B k hk) := by
  obtain rfl := Gluing.eq_reflRight h₀
  obtain rfl := Gluing.eq_reflRight h₁
  obtain rfl := Gluing.eq_reflRight hl
  obtain rfl := Gluing.eq_reflLeft hr
  rw [one_overPoint hS s, one_overPoint hS s]
  exact isFockModule_fockVacuum hS s B.toLineBordism hk

section Map

variable (hS' : S'.IsPoint) (s' : S'.space) {f : Supermanifold.Hom S' S}
  {A' A₀' A₁' : LineObject.OverPoint S'}

theorem map_overSpinor (φ : Map f (refl A') (refl A)) {U : Opens A.1.total.space}
    {b : A.1.total.functions U} {a a'} (ha : A.1.inclGerm.IsPullback b a.1)
    (ha' : (φ.onSource.germ.comp A'.1.inclGerm).IsPullback b a'.1) :
    (fockTwist.overPoint.map φ).app ⊤ (overSpinor hS s A a) = overSpinor hS' s' A' a' := by
  have := subsingleton_of_isPoint hS
  obtain rfl := Subsingleton.elim (f s') s
  exact map_fockSpinor hS' hS s' φ.isFibrewise ha ha'

theorem map_overVacuum {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : Map f B' B) {k : ℕ} (hk' hk) {p : B.closedSpinors →ₗ[ℝ] B'.closedSpinors}
    (hp : ∀ a, φ.onFamily.IsPullback a.1 (p a).1) (d) :
    (fockTwist.overPoint.map φ).app ⊤ (overVacuum hS s B k hk (d.compLinearMap p)) =
      overVacuum hS' s' B' k hk' d := by
  have := subsingleton_of_isPoint hS
  obtain rfl := Subsingleton.elim (f s') s
  exact map_fockVacuum hS' hS s' φ.isFibrewise hk' hk hp d

end Map

section Union

variable {A' A'' C₀ C₁ D₀ D₁ : LineObject.OverPoint S}

theorem union_overSpinor (w : Union (refl A) (refl A') (refl A'')) {U : Opens A''.1.total.space}
    {b : A''.1.total.functions U} {a a' a''} (h : A''.1.inclGerm.IsPullback b a''.1)
    (ha : (w.left.onSource.germ.comp A.1.inclGerm).IsPullback b a.1)
    (ha' : (w.right.onSource.germ.comp A'.1.inclGerm).IsPullback b a'.1) : overSpinor hS s A'' a'' =
      (fockTwist.overPoint.union w).app ⊤ (overSpinor hS s A a) (fockTwist.overPoint.one A') +
        (fockTwist.overPoint.union w).app ⊤ (fockTwist.overPoint.one A)
          (overSpinor hS s A' a') := by
  rw [one_overPoint hS s, one_overPoint hS s]
  exact union_fockSpinor hS s w.isUnion h ha ha'

theorem union_overVacuum {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁}
    {D : LineBordism.Over D₀ D₁} (w : Union B C D) {k l : ℕ} (hB hC hD)
    {p : D.closedSpinors →ₗ[ℝ] B.closedSpinors} {q : D.closedSpinors →ₗ[ℝ] C.closedSpinors}
    (hpq : ∀ a, w.left.onFamily.IsPullback a.1 (p a).1 ∧ w.right.onFamily.IsPullback a.1 (q a).1)
    {d₁ d₂ d} (hd : ∀ (a : Fin k → D.closedSpinors) (b : Fin l → D.closedSpinors),
      (∀ i, q (a i) = 0) → (∀ i, p (b i) = 0) → d (Fin.append a b) = d₁ (p ∘ a) * d₂ (q ∘ b)) :
    (fockTwist.overPoint.union w).app ⊤ (overVacuum hS s B k hB d₁) (overVacuum hS s C l hC d₂) =
      overVacuum hS s D (k + l) hD d :=
  union_fockVacuum hS s w.isUnion hB hC hD hpq hd

end Union

theorem glue_overSpinor_add (m : Gluing (refl A) (refl A) (refl A)) (h : m.first = .id _)
    (a b : A.1.Spinor) :
    (fockTwist.overPoint.glue m).app ⊤ (overSpinor hS s A a) (overSpinor hS s A b) +
      (fockTwist.overPoint.glue m).app ⊤ (overSpinor hS s A b) (overSpinor hS s A a) =
        (2 * pairing A.1 s (objectSpinors hS s A.1 a) (objectSpinors hS s A.1 b)) •
          fockTwist.overPoint.one A := by
  rw [one_overPoint hS s]
  exact glue_fockSpinor_add hS s m.isGluing h a b

theorem glue_overVacuum {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (l : Gluing B₁ (refl A₁) B₁)
    (m : Gluing (refl A₁) (refl A₁) (refl A₁)) (hl : l.first = .id _) (hm : m.first = .id _) {k : ℕ}
    (h₁ h₂ hk) (b : Fin k → A₁.1.Spinor) {d}
    (hd : ∀ (a : Fin k → B.closedSpinors) (a' : Fin k → A₁.1.Spinor) (M : Matrix (Fin k) (Fin k) ℝ),
      (∀ i, (g.first.comp (B₁.outgoing.comp A₁.1.inclGerm)).IsPullback (a i).1 (a' i).1) →
      (∀ i j, (fockTwist.overPoint.glue m).app ⊤ (overSpinor hS s A₁ (b i))
          (overSpinor hS s A₁ (a' j)) + (fockTwist.overPoint.glue m).app ⊤
            (overSpinor hS s A₁ (a' j)) (overSpinor hS s A₁ (b i)) =
              M i j • fockTwist.overPoint.one A₁) → d a = M.det) :
    (fockTwist.overPoint.glue g).app ⊤ (overVacuum hS s B₂ 0 h₂ (.constOfIsEmpty ℝ _ _ 1))
      ((List.ofFn b).foldr (fun x y => (fockTwist.overPoint.glue l).app ⊤ (overSpinor hS s A₁ x) y)
        (overVacuum hS s B₁ 0 h₁ (.constOfIsEmpty ℝ _ _ 1))) = overVacuum hS s B k hk d :=
  glue_fockVacuum hS s g.isGluing l.isGluing hl h₁ h₂ hk b fun a a' h =>
    hd a a' _ h fun _ _ => glue_overSpinor_add hS s m hm _ _

/-- The only point. -/
def point (hS : S.IsPoint) : S.space :=
  (Classical.choice hS.2.2).default

/-- The data that make the twist of Fock spaces the fermionic twist. -/
def fockFermion : Fermion fockTwist.overPoint where
  spinor hS := overSpinor hS (point hS)
  vacuum hS _ _ := overVacuum hS (point hS)
  hasDegree_spinor hS _ := parity_fockSpinor hS _
  hasDegree_vacuum hS _ _ B _ := parity_fockVacuum hS _ B.toLineBordism
  isCliffordAlgebra hS _ := isCliffordAlgebra_overSpinor hS _
  bijective_vacuum hS _ _ B h₀ h₁ _ := bijective_fockVacuum hS _ B.toLineBordism h₀ h₁
  isFockModule hS _ _ _ := isFockModule_overVacuum hS _
  map_spinor hS' hS _ _ _ φ _ _ _ _ := map_overSpinor hS _ hS' _ φ
  union_spinor hS _ _ _ w _ _ _ _ _ := union_overSpinor hS _ w
  map_vacuum hS' hS _ _ _ _ _ _ _ φ _ hk' hk _ := map_overVacuum hS _ hS' _ φ hk' hk
  union_vacuum hS _ _ _ _ _ _ _ _ _ w _ _ hB hC hD _ _ hpq _ _ _ :=
    union_overVacuum hS _ w hB hC hD hpq
  glue_vacuum hS _ _ _ _ _ _ g l m hl hm _ h₁ h₂ hk b _ :=
    glue_overVacuum hS _ g l m hl hm h₁ h₂ hk b

end FurtherNotions

end
