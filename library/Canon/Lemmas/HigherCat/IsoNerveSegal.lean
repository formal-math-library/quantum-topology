import Canon.Lemmas.HigherCat.IsoNerveArrows
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Gluing of chains in the classification diagram of a category

The classification diagram `N(C, Iso C)` of a category `C` has for level `n` the nerve of the
groupoid of chains of `n` arrows of `C` and their isomorphisms. This file gives the two facts
from which its Segal condition follows.

The map from the level `n` to the level `0` that sends a chain to one of its vertices is a Kan
fibration: an isomorphism out of a vertex of a chain extends to an isomorphism of chains that
is the identity at the other vertices.

The level `m + n` is the fibre product of the levels `m` and `n` over the level `0`: a chain of
`k` isomorphisms of chains of `m + n` arrows is a chain of `m + n` arrows of the category of
chains of `k` arrows, and nerves of categories glue chains strictly.

## Main results

* `HigherCat.fibration_isoNerve_map_const`: the vertex maps are Kan fibrations.
* `HigherCat.isPullback_isoNerve_map_subinterval`: gluing of chains is a fibre product.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable (C : Type u) [Category.{v} C]

/-! ### Vertices of chains -/

section Vertex

/-- The functor from the groupoid of chains of `n` arrows of `C` to the groupoid of objects of
`C` sending a chain to its vertex `v`. -/
abbrev chainVertex (n : ℕ) (v : Fin (n + 1)) : Core (Fin (n + 1) ⥤ C) ⥤ Core (Fin 1 ⥤ C) :=
  (restrictChain C (SimplexCategory.const ⦋0⦌ ⦋n⦌ v)).core

/-- An isomorphism out of the vertex `v` of a chain of arrows of `C` is the component at `v` of
an isomorphism from that chain to a chain that differs from it at the vertex `v` only. -/
theorem exists_lift_chainVertex {n : ℕ} (v : Fin (n + 1)) (e : Core (Fin (n + 1) ⥤ C))
    (b : Core (Fin 1 ⥤ C)) (β : (chainVertex C n v).obj e ⟶ b) :
    ∃ (e' : Core (Fin (n + 1) ⥤ C)) (ε : e ⟶ e') (h : (chainVertex C n v).obj e' = b),
      (chainVertex C n v).map ε = β ≫ eqToHom h.symm := by
  classical
  let F : Fin (n + 1) ⥤ C := e.of
  let a : F.obj v ≅ b.of.obj 0 := β.iso.app 0
  let obj' : Fin (n + 1) → C := fun j => if j = v then b.of.obj 0 else F.obj j
  have hv : obj' v = b.of.obj 0 := if_pos rfl
  let ι : ∀ j, F.obj j ≅ obj' j := fun j =>
    if h : j = v then eqToIso (congrArg F.obj h) ≪≫ a ≪≫ eqToIso (if_pos h).symm
    else eqToIso (if_neg h).symm
  have hι : (ι v).hom = a.hom ≫ eqToHom hv.symm := by
    simp [ι]
  let F' : Fin (n + 1) ⥤ C := F.copyObj obj' ι
  have h' : (restrictChain C (SimplexCategory.const ⦋0⦌ ⦋n⦌ v)).obj F' = b.of :=
    ComposableArrows.ext₀ hv
  refine ⟨Core.mk F', ⟨F.isoCopyObj obj' ι⟩, congrArg Core.mk h', ?_⟩
  refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom,
    eqToHom_app]
  exact hι

/-- The map from the level `n` of the classification diagram of a category to its space of
objects that sends a chain to its vertex `v` is a Kan fibration. -/
theorem fibration_isoNerve_map_const (n : ℕ) (v : Fin (n + 1)) :
    Fibration ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op) :=
  fibration_nerveMap_of_exists_lift (chainVertex C n v) (exists_lift_chainVertex C v)

end Vertex

/-! ### Functors into a core -/

section CoreFunctor

variable {C} {J : Type*} [Category J] {D : Type*} [Category D]

/-- A functor into the core of a category is determined by its composite with the inclusion of
the core. -/
theorem comp_core_inclusion_injective {A A' : J ⥤ Core D}
    (h : A ⋙ Core.inclusion D = A' ⋙ Core.inclusion D) : A = A' := by
  refine CategoryTheory.Functor.ext (fun i => congrArg Core.mk (Functor.congr_obj h i))
    (fun i i' f => Core.hom_ext ?_)
  rw [coreCategory_comp_iso, coreCategory_comp_iso, Iso.trans_hom, Iso.trans_hom,
    core_eqToHom_iso_hom, core_eqToHom_iso_hom]
  exact Functor.congr_hom h f

/-- A functor that sends every arrow to an isomorphism, as a functor into the core of its
target. -/
noncomputable def liftCore (Φ : J ⥤ D) (h : ∀ {i i' : J} (f : i ⟶ i'), IsIso (Φ.map f)) :
    J ⥤ Core D where
  obj i := Core.mk (Φ.obj i)
  map f := ⟨@asIso _ _ _ _ (Φ.map f) (h f)⟩
  map_id i := Core.hom_ext (by simp)
  map_comp f g := Core.hom_ext (by simp)

end CoreFunctor

/-! ### The Segal condition -/

section Segal

/-- A `k`-simplex of the level `p` of the classification diagram of `C`, a chain of `k`
isomorphisms of chains of `p` arrows of `C`, as a chain of `p` arrows of the category of
chains of `k` arrows of `C`. -/
abbrev isoNerveTranspose {k p : ℕ} (A : Fin (k + 1) ⥤ Core (Fin (p + 1) ⥤ C)) :
    Fin (p + 1) ⥤ Fin (k + 1) ⥤ C :=
  (A ⋙ Core.inclusion _).flip

/-- Gluing of chains in the classification diagram of a category: the level `m + n` is the
fibre product of the levels `m` and `n` over the level `0`, along the last vertex of the first
chain and the first vertex of the second chain. -/
theorem isPullback_isoNerve_map_subinterval (m n : ℕ) :
    IsPullback ((isoNerve C).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      ((isoNerve C).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  have w : (isoNerve C).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
      (isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      (isoNerve C).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
        (isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      const_last_subinterval_eq]
  refine IsPullback.of_forall_isPullback_app (fun k => ?_)
  induction k using Opposite.rec with | _ k
  have hD := (isStrictSegal_iff_forall_isPullback (nerve (Fin (k.len + 1) ⥤ C))).1
    inferInstance m n
  rw [Limits.Types.isPullback_iff] at hD ⊢
  obtain ⟨-, hinj, hsurj⟩ := hD
  refine ⟨congrArg (fun φ => φ.app (op k)) w, ?_, ?_⟩
  · rintro A A' ⟨h₁, h₂⟩
    let A₀ : Fin (k.len + 1) ⥤ Core (Fin (m + n + 1) ⥤ C) := A
    let A₀' : Fin (k.len + 1) ⥤ Core (Fin (m + n + 1) ⥤ C) := A'
    have h := hinj (isoNerveTranspose C A₀) (isoNerveTranspose C A₀')
      ⟨congrArg (isoNerveTranspose C (k := k.len) (p := m)) h₁,
        congrArg (isoNerveTranspose C (k := k.len) (p := n)) h₂⟩
    exact comp_core_inclusion_injective (Functor.flip_injective h)
  · intro A₁ A₂ h
    let A₁' : Fin (k.len + 1) ⥤ Core (Fin (m + 1) ⥤ C) := A₁
    let A₂' : Fin (k.len + 1) ⥤ Core (Fin (n + 1) ⥤ C) := A₂
    obtain ⟨B, hB₁, hB₂⟩ := hsurj (isoNerveTranspose C A₁') (isoNerveTranspose C A₂')
      (congrArg (isoNerveTranspose C (k := k.len) (p := 0)) h)
    let B' : Fin (m + n + 1) ⥤ Fin (k.len + 1) ⥤ C := B
    have hiso : ∀ {i i' : Fin (k.len + 1)} (f : i ⟶ i'), IsIso (B'.flip.map f) := by
      intro i i' f
      have hj : ∀ j : Fin (m + n + 1), IsIso ((B'.flip.map f).app j) := by
        intro j
        change IsIso ((B'.obj j).map f)
        by_cases hjm : j.val ≤ m
        · let j₁ : Fin (m + 1) := ⟨j.val, by omega⟩
          have e := Functor.congr_obj hB₁ j₁
          have hj' : (SimplexCategory.toCat.map (SimplexCategory.subinterval (n := m + n) 0 m
              (by omega))).toFunctor.obj j₁ = j := Fin.ext (Nat.add_zero _)
          have e' : B'.obj j = (isoNerveTranspose C A₁').obj j₁ :=
            (congrArg B'.obj hj').symm.trans e
          rw [e']
          change IsIso ((A₁'.map f).iso.hom.app _)
          infer_instance
        · let j₂ : Fin (n + 1) := ⟨j.val - m, by omega⟩
          have e := Functor.congr_obj hB₂ j₂
          have hj' : (SimplexCategory.toCat.map (SimplexCategory.subinterval (n := m + n) m n
              le_rfl)).toFunctor.obj j₂ = j := Fin.ext (Nat.sub_add_cancel (by omega))
          have e' : B'.obj j = (isoNerveTranspose C A₂').obj j₂ :=
            (congrArg B'.obj hj').symm.trans e
          rw [e']
          change IsIso ((A₂'.map f).iso.hom.app _)
          infer_instance
      exact NatIso.isIso_of_isIso_app _
    refine ⟨liftCore B'.flip hiso, ?_, ?_⟩
    · exact comp_core_inclusion_injective (Functor.flip_injective hB₁)
    · exact comp_core_inclusion_injective (Functor.flip_injective hB₂)

end Segal

end HigherCat
