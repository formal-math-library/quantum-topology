import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheaf
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Functors of simplicial sets over a base glued from their values on simplices

Restrictions of a diagram of shape `B` to simplicial sets over `B` give functors on the simplicial
sets over `B`.  Such a functor is a sheaf on simplices if an element over `C ⟶ B` is the same as a
compatible family of elements over the simplices of `C`; the pairs of a map to `B` and an element
over it then form a sheaf on simplices, so that the induction on cells applies.

## Main definitions and results

* `SSet.IsSheafOnSimplicesOver`.
* `SSet.IsSheafOnSimplicesOver.exists_of_local`: induction on cells for constraints.
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {B : SSet.{u}}

/-- A contravariant functor of simplicial sets over `B` is a *sheaf on simplices* if every
compatible family of elements over the simplices of an object comes from a unique element over
it. -/
def IsSheafOnSimplicesOver (Ψ : (Over B)ᵒᵖ ⥤ Type w) : Prop :=
  ∀ (C : Over B) (x : ∀ (n : ℕ) (t : Δ[n] ⟶ C.left), Ψ.obj (op (Over.mk (t ≫ C.hom)))),
    (∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
      Ψ.map (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom)).op (x n t) =
        x m (θ ≫ t)) →
    ∃! a : Ψ.obj (op C), ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
      Ψ.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op a = x n t

namespace IsSheafOnSimplicesOver

variable {Ψ : (Over B)ᵒᵖ ⥤ Type w}

/-- Morphisms over `B` with the same underlying map act alike on equal pairs. -/
theorem map_eq_of_sigma_eq {A : Over B} {C : SSet.{u}} {r₁ r₂ : C ⟶ B}
    {q₁ : Ψ.obj (op (Over.mk r₁))} {q₂ : Ψ.obj (op (Over.mk r₂))}
    (h : (⟨r₁, q₁⟩ : Σ r : C ⟶ B, Ψ.obj (op (Over.mk r))) = ⟨r₂, q₂⟩)
    (g₁ : A ⟶ Over.mk r₁) (g₂ : A ⟶ Over.mk r₂) (hg : g₁.left = g₂.left) :
    Ψ.map g₁.op q₁ = Ψ.map g₂.op q₂ := by
  cases h
  rw [show g₁ = g₂ from Over.OverMorphism.ext hg]

/-- Morphisms over `B` with the same underlying map give equal pairs. -/
theorem sigma_map_eq {A : SSet.{u}} {s₁ s₂ : A ⟶ B} {X : Over B} (g₁ : Over.mk s₁ ⟶ X)
    (g₂ : Over.mk s₂ ⟶ X) (hg : g₁.left = g₂.left) (q : Ψ.obj (op X)) :
    (⟨s₁, Ψ.map g₁.op q⟩ : Σ s : A ⟶ B, Ψ.obj (op (Over.mk s))) = ⟨s₂, Ψ.map g₂.op q⟩ := by
  obtain rfl : s₁ = s₂ := (Over.w g₁).symm.trans ((congrArg (· ≫ X.hom) hg).trans (Over.w g₂))
  rw [show g₁ = g₂ from Over.OverMorphism.ext hg]

variable (Ψ) in
/-- The pairs of a map to `B` and an element over it. -/
def total : SSet.{u}ᵒᵖ ⥤ Type max u w where
  obj C := Σ s : C.unop ⟶ B, Ψ.obj (op (Over.mk s))
  map {C D} f := ↾fun p => ⟨f.unop ≫ p.1,
    Ψ.map (Over.homMk f.unop : Over.mk (f.unop ≫ p.1) ⟶ Over.mk p.1).op p.2⟩
  map_id C := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, q⟩
    refine (sigma_map_eq _ (𝟙 (Over.mk s)) rfl q).trans ?_
    rw [op_id, Functor.map_id_apply]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, q⟩
    refine (sigma_map_eq _ ((Over.homMk g.unop : Over.mk (g.unop ≫ f.unop ≫ s) ⟶
      Over.mk (f.unop ≫ s)) ≫ (Over.homMk f.unop : Over.mk (f.unop ≫ s) ⟶ Over.mk s))
        rfl q).trans ?_
    rw [op_comp, Functor.map_comp_apply]
    rfl

variable (hΨ : IsSheafOnSimplicesOver Ψ)

include hΨ

/-- Elements with the same values on all simplices are equal. -/
theorem hom_ext {C : Over B} {a b : Ψ.obj (op C)}
    (h : ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
      Ψ.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op a =
        Ψ.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op b) : a = b :=
  (hΨ C (fun _ t => Ψ.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op a) fun m n θ t => by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g => Ψ.map (Quiver.Hom.op g) a) (Over.OverMorphism.ext rfl)).unique
    (fun _ _ => rfl) fun n t => (h n t).symm

/-- The pairs of a map to `B` and an element over it are a sheaf on simplices. -/
theorem isSheafOnSimplices_total : IsSheafOnSimplices (total Ψ) := fun L x hx => by
  obtain ⟨s, hs, hs'⟩ := isSheafOnSimplices_yoneda B L (fun n t => (x n t).1)
    fun m n θ t => congrArg (fun p => p.1) (hx m n θ t)
  obtain ⟨a, ha, ha'⟩ := hΨ (Over.mk s) (fun n t => Ψ.map (Over.homMk (𝟙 _)
      ((Category.id_comp _).trans (hs n t).symm) :
    Over.mk (t ≫ s) ⟶ Over.mk (x n t).1).op (x n t).2) fun m n θ t => by
      rw [← Functor.map_comp_apply, ← op_comp]
      refine Eq.trans ?_ (map_eq_of_sigma_eq (A := Over.mk ((θ ≫ t) ≫ s)) (hx m n θ t)
        (Over.homMk (𝟙 _)
        ((Category.id_comp _).trans ?_)) _ rfl)
      · rw [← Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun g => Ψ.map (Quiver.Hom.op g) _) (Over.OverMorphism.ext ?_)
        exact (Category.comp_id θ).trans (Category.id_comp θ).symm
      · exact (congrArg (θ ≫ ·) (hs n t).symm).trans (Category.assoc _ _ _).symm
  refine ⟨⟨s, a⟩, fun n t => ?_, fun p hp => ?_⟩
  · refine (congrArg (Sigma.mk (t ≫ s)) (ha n t)).trans ?_
    refine (sigma_map_eq (s₁ := t ≫ s) (X := Over.mk (x n t).1) _ (𝟙 (Over.mk (x n t).1)) rfl
      (x n t).2).trans ?_
    rw [op_id, Functor.map_id_apply]
    rfl
  · obtain ⟨s', a'⟩ := p
    obtain rfl : s' = s := hs' _ fun n t => congrArg Sigma.fst (hp n t)
    refine congrArg (Sigma.mk s') (ha' _ fun n t => Eq.trans ?_
      (map_eq_of_sigma_eq (hp n t) (𝟙 (Over.mk (t ≫ s'))) _ rfl))
    exact (Functor.map_id_apply Ψ _ _).symm

/-- Induction on cells for constraints over `B`: if a condition on the elements over objects over
`L` passes to restrictions, can be checked on simplices, and extends from the boundary of every
non-degenerate simplex of `L`, then some element over `L` satisfies it. -/
theorem exists_of_local {L : Over B}
    (P : ∀ C : Over B, (C ⟶ L) → Ψ.obj (op C) → Prop)
    (hmap : ∀ {C D : Over B} (g : C ⟶ D) (v : D ⟶ L) (q : Ψ.obj (op D)),
      P D v q → P C (g ≫ v) (Ψ.map g.op q))
    (hlocal : ∀ (C : Over B) (v : C ⟶ L) (q : Ψ.obj (op C)),
      (∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
        P _ ((Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) ≫ v) (Ψ.map (Over.homMk t).op q)) →
      P C v q)
    (hfill : ∀ (n : ℕ) (x : L.left _⦋n⦌), x ∈ L.left.nonDegenerate n →
      ∀ (s : Δ[n] ⟶ B) (v : Over.mk s ⟶ L), v.left = yonedaEquiv.symm x →
      ∀ b, P _ ((Over.homMk ∂Δ[n].ι : Over.mk (∂Δ[n].ι ≫ s) ⟶ Over.mk s) ≫ v) b →
        ∃ c, Ψ.map (Over.homMk ∂Δ[n].ι : Over.mk (∂Δ[n].ι ≫ s) ⟶ Over.mk s).op c = b ∧
          P _ v c) :
    ∃ q, P L (𝟙 L) q := by
  let P' : ∀ C : SSet.{u}, (C ⟶ L.left) → (total Ψ).obj (op C) → Prop := fun C s p =>
    ∃ h : s ≫ L.hom = p.1, P (Over.mk p.1) (Over.homMk s h) p.2
  suffices ∃ p, P' L.left (𝟙 L.left) p by
    obtain ⟨⟨s, q⟩, h, hq⟩ := this
    obtain rfl : L.hom = s := (Category.id_comp _).symm.trans h
    exact ⟨q, hq⟩
  refine (isSheafOnSimplices_total hΨ).exists_of_local P' ?_ ?_ ?_
  · rintro C D f s ⟨s', q⟩ ⟨h, hq⟩
    refine ⟨(Category.assoc _ _ _).trans (congrArg (f ≫ ·) h), ?_⟩
    exact hmap (Over.homMk f : Over.mk (f ≫ s') ⟶ Over.mk s') _ _ hq
  · rintro C s ⟨s', q⟩ hs
    obtain rfl : s ≫ L.hom = s' := by
      refine (isSheafOnSimplices_yoneda B).hom_ext fun n t => ?_
      obtain ⟨h, -⟩ := hs n t
      exact (Category.assoc _ _ _).symm.trans h
    exact ⟨rfl, hlocal _ _ _ fun n t => (hs n t).choose_spec⟩
  · rintro n x hx ⟨s', b⟩ ⟨h, hb⟩
    obtain rfl : ∂Δ[n].ι ≫ yonedaEquiv.symm x ≫ L.hom = s' := (Category.assoc _ _ _).symm.trans h
    obtain ⟨c, hc, hc'⟩ := hfill n x hx (yonedaEquiv.symm x ≫ L.hom)
      (Over.homMk (yonedaEquiv.symm x)) rfl b hb
    exact ⟨⟨_, c⟩, congrArg (Sigma.mk _) hc, rfl, hc'⟩

end IsSheafOnSimplicesOver

end SSet
