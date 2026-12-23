import Canon.Lemmas.InfinityCat.LeftStraighten.Family
import Mathlib.Logic.Equiv.Basic

/-!
# Relabelling families

The members of a family may be relabelled by any types in bijection with them, without changing
the total object up to isomorphism over the base.  Hence a family that is isomorphic to a given
one along a monomorphism can be made equal to it there.

## Main definitions and results

* `InfinityCat.LeftStraighten.Family.Iso`: fibrewise bijections that commute with the operators;
  `Iso.totalIso` is their isomorphism of total objects over the base.
* `Family.relabel`, `Family.relabelIso`: relabelling along bijections.
* `Family.exists_pull_eq`: prescribing a family along a monomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace InfinityCat.LeftStraighten.Family

variable {B B' : SSet.{u}}

/-- An isomorphism of families: bijections of the members over each simplex that commute with
the operators. -/
structure Iso (e e' : Family B) : Type u where
  /-- The bijection of the members over a simplex. -/
  equiv {d : SimplexCategoryᵒᵖ} (b : B.obj d) : e.Fibre b ≃ e'.Fibre b
  equiv_act {d d' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} (θ : d ⟶ d')
    (h : B.map θ b = b') (v : e.Fibre b) : equiv b' (e.act θ h v) = e'.act θ h (equiv b v)

namespace Iso

variable {e e' : Family B}

/-- The inverse of an isomorphism of families. -/
def symm (φ : Iso e e') : Iso e' e where
  equiv b := (φ.equiv b).symm
  equiv_act θ h v := by
    rw [Equiv.symm_apply_eq, φ.equiv_act, Equiv.apply_symm_apply]

/-- The restriction of an isomorphism of families along a map. -/
def pull (φ : Iso e e') (f : B' ⟶ B) : Iso (e.pull f) (e'.pull f) where
  equiv b := φ.equiv (f.app _ b)
  equiv_act θ _ v := φ.equiv_act θ _ v

/-- The map of total objects of an isomorphism of families. -/
def totalMap (φ : Iso e e') : e.total ⟶ e'.total where
  app _ := ↾fun p => ⟨p.1, φ.equiv p.1 p.2⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (Sigma.mk (B.map θ p.1)) (φ.equiv_act θ rfl p.2)

/-- Isomorphic families have isomorphic total objects. -/
def totalIso (φ : Iso e e') : e.total ≅ e'.total where
  hom := φ.totalMap
  inv := φ.symm.totalMap
  hom_inv_id := by
    ext d p
    exact congrArg (Sigma.mk p.1) ((φ.equiv p.1).symm_apply_apply p.2)
  inv_hom_id := by
    ext d p
    exact congrArg (Sigma.mk p.1) ((φ.equiv p.1).apply_symm_apply p.2)

@[reassoc (attr := simp)]
theorem totalMap_proj (φ : Iso e e') : φ.totalMap ≫ e'.proj = e.proj := rfl

@[reassoc (attr := simp)]
theorem totalIso_hom_proj (φ : Iso e e') : φ.totalIso.hom ≫ e'.proj = e.proj := rfl

end Iso

/-- Relabellings of the members of a family: types in bijection with them. -/
abbrev Labelling (e : Family B) : Type (u + 1) :=
  ∀ (d : SimplexCategoryᵒᵖ) (b : B.obj d), Σ T : Type u, T ≃ e.Fibre b

/-- A family relabelled along bijections of its members. -/
@[reducible]
def relabel (e : Family B) (P : e.Labelling) : Family B where
  Fibre {d} b := (P d b).1
  act {d d' b b'} θ h v := (P d' b').2.symm (e.act θ h ((P d b).2 v))
  act_id h v := by simp [e.act_id]
  act_act θ h θ' h' v := by simp [e.act_act]

/-- A relabelled family is isomorphic to the family. -/
def relabelIso (e : Family B) (P : e.Labelling) : Iso (e.relabel P) e where
  equiv {_} b := (P _ b).2
  equiv_act θ h v := by simp [relabel]

/-- A family relabelled along an isomorphism of families is the source of the isomorphism. -/
theorem relabel_eq {e e' : Family B} (φ : Iso e' e) :
    (e.relabel fun _ b => ⟨e'.Fibre b, φ.equiv b⟩) = e' := by
  cases e' with
  | mk F act _ _ =>
    simp only [relabel, mk.injEq, heq_eq_eq, true_and]
    funext d d' b b' θ h v
    rw [Equiv.symm_apply_eq, φ.equiv_act θ h v]

open Classical in
/-- **Prescribing a family along a monomorphism.** A family `e` whose restriction along a
monomorphism `i` is isomorphic to `e'` is isomorphic to a family whose restriction is `e'`, by an
isomorphism that extends the given one. -/
theorem exists_pull_eq (e : Family B) (i : B' ⟶ B) [Mono i] (e' : Family B')
    (φ : Iso e' (e.pull i)) :
    ∃ (e'' : Family B) (h : e''.pull i = e') (ψ : Iso e'' e),
      ψ.pull i = h ▸ φ := by
  have hi : ∀ d, Function.Injective (i.app d) := fun d => (mono_iff_injective _).1 inferInstance
  let P : e.Labelling := fun d b =>
    if h : ∃ a, i.app d a = b then
      ⟨e'.Fibre h.choose, (φ.equiv h.choose).trans
        (Equiv.ofBijective _ (e.transport_bijective h.choose_spec))⟩
    else ⟨e.Fibre b, Equiv.refl _⟩
  have hP : ∀ d (a : B'.obj d), P d (i.app d a) = ⟨e'.Fibre a, φ.equiv a⟩ := fun d a => by
    have h : ∃ a', i.app d a' = i.app d a := ⟨a, rfl⟩
    refine (dif_pos h).trans ?_
    generalize h.choose_spec = hs
    generalize h.choose = a' at hs
    obtain rfl := hi d hs
    refine congrArg (Sigma.mk _) (Equiv.ext fun v => ?_)
    exact e.transport_self rfl _
  refine ⟨e.relabel P, ?_⟩
  have key : ∀ (Q : (e.pull i).Labelling) (hQ : Q = fun d a => ⟨e'.Fibre a, φ.equiv a⟩),
      ∃ h : (e.pull i).relabel Q = e', (e.pull i).relabelIso Q = h ▸ φ := by
    rintro _ rfl
    refine ⟨relabel_eq φ, ?_⟩
    have aux : ∀ (x : Family B') (hx : x = e') (ψ : Iso x (e.pull i))
        (_ : ∀ (d : SimplexCategoryᵒᵖ) (a : B'.obj d), HEq (ψ.equiv a) (φ.equiv a)),
        ψ = hx ▸ φ := by
      rintro _ rfl ⟨f, hf⟩ hψ
      obtain ⟨g, hg⟩ := φ
      congr
      funext d a
      exact eq_of_heq (hψ d a)
    exact aux _ (relabel_eq φ) _ fun _ _ => HEq.rfl
  obtain ⟨h, hh⟩ := key (fun d a => P d (i.app d a)) (funext fun d => funext fun a => hP d a)
  exact ⟨h, e.relabelIso P, hh⟩

/-- A family isomorphic to a left family is left. -/
theorem IsLeft.of_iso {e e' : Family B} (he : e'.IsLeft) (φ : Iso e e') : e.IsLeft := by
  rw [IsLeft, ← φ.totalIso_hom_proj]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftHornInclusions.{u}.rlp _ _).2 he

end InfinityCat.LeftStraighten.Family
