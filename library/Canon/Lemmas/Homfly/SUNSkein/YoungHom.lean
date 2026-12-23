/-
The morphisms between the objects of Young diagrams in Blanchet's category.
-/
import Canon.Lemmas.Homfly.SUNSkein.Descent

/-!
# Morphisms between the objects of Young diagrams

In Blanchet's completed category the morphisms from `λ` to `μ` are the `y_λ f y_μ`, `f` a morphism
of the skein category between the rows of points `□_λ` and `□_μ`.  In `H^{N,K}` they are the same,
up to the negligible ones.

## Main results

* `Supplements.karoubi_ribbonTrace_f`: traces in the idempotent completion.
* `Supplements.exists_hom_negligibleCompletion`: the morphisms of its quotient by the negligible
  ones.
* `Supplements.exists_hom_young`: the morphisms between the objects of diagrams.
-/

open CategoryTheory MonoidalCategory

universe w v v' u u'

noncomputable section

namespace Supplements

section Completion

open Idempotents TensorCat

attribute [local instance] Karoubi.monoidalCategory Karoubi.braidedCategory
  Karoubi.rightRigidCategory Karoubi.linear Karoubi.monoidalPreadditiveB Karoubi.monoidalLinear
  Karoubi.toKaroubiBraided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The quantum trace of an endomorphism of the idempotent completion is that of its underlying
morphism. -/
theorem karoubi_ribbonTrace_f (θ : 𝟭 C ≅ 𝟭 C) {P : Karoubi C} (f : P ⟶ P) :
    Karoubi.Hom.f (ribbonTrace (Karoubi.natIsoId θ) f) = ribbonTrace θ f.f := by
  have hθ : PreservesTwist (toKaroubi C) θ (Karoubi.natIsoId θ) := fun X =>
    Karoubi.Hom.ext (Category.id_comp _).symm
  let i : P ⟶ (toKaroubi C).obj P.X := ⟨P.p, by simp⟩
  let r : (toKaroubi C).obj P.X ⟶ P := ⟨P.p, by simp⟩
  have e : f = i ≫ (toKaroubi C).map f.f ≫ r := Karoubi.Hom.ext (by simp [i, r])
  have e' : ((toKaroubi C).map f.f ≫ r) ≫ i = (toKaroubi C).map f.f :=
    Karoubi.Hom.ext (by simp [i, r])
  have h := (congrArg (ribbonTrace (Karoubi.natIsoId θ)) e).trans ((ribbonTrace_comm _ _ _).trans
    ((congrArg _ e').trans (ribbonTrace_map (toKaroubi C) hθ f.f)))
  refine (congrArg Karoubi.Hom.f h).trans ?_
  change 𝟙 _ ≫ ribbonTrace θ f.f ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A]

/-- **Morphisms of the purified idempotent completion.**  Let `F` be a fully faithful linear functor
to the quotient of the idempotent completion of `C` by the morphisms with vanishing trace pairing,
and let `F` send the objects `a i` to the images of idempotents `p i` of `C`.  Then the morphisms
from `a i` to `a j` are the `p i ≫ f ≫ p j`, up to those with vanishing trace pairing. -/
theorem exists_hom_negligibleCompletion {θ : 𝟭 C ≅ 𝟭 C} (I : TensorIdeal k (Karoubi C))
    (hI : ∀ {P Q : Karoubi C} (f : P ⟶ Q),
      f ∈ I.hom P Q ↔ ∀ g : Q ⟶ P, ribbonTrace (Karoubi.natIsoId θ) (f ≫ g) = 0)
    (F : A ⥤ I.Quotient) [hF : F.Full] [hF' : F.Faithful] [hFa : F.Additive] [hFl : F.Linear k]
    {ι : Type*} (a : ι → A) (P : ι → Karoubi C)
    (e : ∀ i, F.obj (a i) ≅ I.quotientFunctor.obj (P i)) :
    ∃ T : ∀ i j, ((P i).X ⟶ (P j).X) →ₗ[k] (a i ⟶ a j),
      (∀ i j, Function.Surjective (T i j)) ∧
      (∀ i j f, T i j f = 0 ↔
        ∀ g : (P j).X ⟶ (P i).X, ribbonTrace θ ((P i).p ≫ f ≫ (P j).p ≫ g) = 0) ∧
      (∀ i, T i i (𝟙 _) = 𝟙 _) ∧
      ∀ i j l f g, T i j f ≫ T j l g = T i l (f ≫ (P j).p ≫ g) := by
  let S : ∀ i j, ((P i).X ⟶ (P j).X) →ₗ[k] (P i ⟶ P j) := fun i j =>
    { toFun := fun f => ⟨(P i).p ≫ f ≫ (P j).p, by simp⟩
      map_add' := fun f g => Karoubi.Hom.ext (by simp)
      map_smul' := fun c f => Karoubi.Hom.ext (by
        change (P i).p ≫ (c • f) ≫ (P j).p = c • ((P i).p ≫ f ≫ (P j).p)
        rw [Linear.smul_comp, Linear.comp_smul]) }
  have hS : ∀ {i j} (g : P i ⟶ P j), S i j g.f = g := fun g => Karoubi.Hom.ext g.comm
  let T : ∀ i j, ((P i).X ⟶ (P j).X) →ₗ[k] (a i ⟶ a j) := fun i j =>
    { toFun := fun f => F.preimage ((e i).hom ≫ I.quotientFunctor.map (S i j f) ≫ (e j).inv)
      map_add' := fun f g => F.map_injective (by
        rw [F.map_preimage, map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
          Functor.map_add, F.map_preimage, F.map_preimage])
      map_smul' := fun c f => F.map_injective (by
        rw [F.map_preimage, map_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
          RingHom.id_apply, Functor.map_smul, F.map_preimage]) }
  have hT : ∀ {i j} (f : (P i).X ⟶ (P j).X),
      F.map (T i j f) = (e i).hom ≫ I.quotientFunctor.map (S i j f) ≫ (e j).inv := fun f =>
    F.map_preimage _
  refine ⟨T, fun i j h => ?_, fun i j f => ?_, fun i => F.map_injective ?_,
    fun i j l f g => F.map_injective ?_⟩
  · obtain ⟨g, hg⟩ := I.quotientFunctor_map_surjective (P i) (P j)
      ((e i).inv ≫ F.map h ≫ (e j).hom)
    refine ⟨g.f, F.map_injective ?_⟩
    rw [hT, hS, hg]
    simp
  · have h : T i j f = 0 ↔ S i j f ∈ I.hom (P i) (P j) := by
      rw [← I.quotientFunctor_map_eq_zero_iff, ← F.map_eq_zero_iff, hT]
      simp
    rw [h, hI]
    refine ⟨fun hf g => ?_, fun hf g => Karoubi.Hom.ext ?_⟩
    · have h1 := (karoubi_ribbonTrace_f θ _).symm.trans (congrArg Karoubi.Hom.f (hf (S j i g)))
      have h2 : (S i j f ≫ S j i g).f = ((P i).p ≫ f ≫ (P j).p ≫ g) ≫ (P i).p := by simp [S]
      rw [h2, ribbonTrace_comm, (P i).idem_assoc] at h1
      exact h1
    · refine (karoubi_ribbonTrace_f θ _).trans ((congrArg (ribbonTrace θ) ?_).trans (hf g.f))
      simp [S]
  · have h : S i i (𝟙 _) = 𝟙 (P i) := Karoubi.Hom.ext (by simp [S])
    rw [hT, F.map_id, h]
    simp
  · have h : S i l (f ≫ (P j).p ≫ g) = S i j f ≫ S j l g := Karoubi.Hom.ext (by simp [S])
    rw [F.map_comp, hT, hT, hT, h]
    simp

end Completion

open Homfly Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- **The morphisms between the objects of diagrams.**  With `□_μ` the row of one upward point for
each cell of `μ`, every morphism `f` of the skein category from `□_μ` to `□_ν` gives the morphism
`y_μ f y_ν` from `μ` to `ν`.  All morphisms of `H^{N,K}` from `μ` to `ν` arise so, and `f` gives zero
exactly when `y_μ f y_ν` is negligible: all its composites with morphisms from `□_ν` to `□_μ` have
quantum trace zero. -/
theorem exists_hom_young :
    ∃ T : ∀ μ ν : completionLabels s,
        (BraidRep.tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false])
            μ.1.cells.card ⟶
          BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) ν.1.cells.card) →ₗ[k]
        (young (k := k) (N := N) x s μ.1 ⟶ young (k := k) (N := N) x s ν.1),
      (∀ μ ν, Function.Surjective (T μ ν)) ∧
      (∀ μ ν f, T μ ν f = 0 ↔ ∀ g, TensorCat.ribbonTrace (CouponSkeinCategory.twist x s)
        (youngMorphism x s (CouponSkeinCategory.obj x s [false]) μ.1 ≫ f ≫
          youngMorphism x s (CouponSkeinCategory.obj x s [false]) ν.1 ≫ g) = 0) ∧
      (∀ μ, T μ μ (𝟙 _) = 𝟙 _) ∧
      ∀ μ ν ρ f g, T μ ν f ≫ T ν ρ g =
        T μ ρ (f ≫ youngMorphism x s (CouponSkeinCategory.obj x s [false]) ν.1 ≫ g) := by
  let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let E := fun μ : completionLabels s => BraidRep.tensorPow X μ.1.cells.card
  let y := fun μ : completionLabels s => (youngMorphism x s X μ.1 : E μ ⟶ E μ)
  have hy : ∀ μ, y μ ≫ y μ = y μ := fun μ =>
    youngMorphism_comp_self_of_mem x s X (CouponSkeinCategory.map_crossing x s) μ.2
  exact exists_hom_negligibleCompletion (sunNegligibleIdeal k N x s)
    (mem_sunNegligibleIdeal_iff x s) (toPurified k N x s) (hF := toPurified_full x s)
    (hF' := toPurified_faithful x s) (hFa := toPurified_additive x s)
    (hFl := toPurified_linear x s) (fun μ : completionLabels s => young x s μ.1)
    (fun μ => ⟨E μ, y μ, hy μ⟩) fun μ => eqToIso (young_obj x s μ.2 (hy μ))

end Supplements

end
