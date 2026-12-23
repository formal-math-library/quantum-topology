import Canon.Lemmas.HigherCat.AlgRowsTruncation
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Truncation as a right adjoint

The truncation of a multi-simplicial space, its levels whose last indices are `0`, is the largest
part of it that is constant in these indices: every map to it from an object that is constant in
the last `m` indices comes from exactly one map to its truncation.

## Main results

* `HigherCat.NUpleSimplicialSpace.nonempty_iso_truncation_iff`: a functor is isomorphic to the
  truncation exactly when it is right adjoint to the functor that makes a diagram constant in `m`
  new last indices.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k m : ℕ}

/-- A morphism from a multi-index `K` to a multi-index with last entries `0` is given by its first
components, which are arbitrary. -/
theorem bijective_takeFunctor_map (K : Fin (k + m) → SimplexCategory)
    (L : Fin k → SimplexCategory) :
    Function.Bijective fun g : K ⟶ (appendZeroFunctor k m).obj L =>
      (takeFunctor k m).map g ≫ (eqToHom (appendZeroFunctor_comp_takeFunctor k m)).app L := by
  have hl (i : Fin k) : (appendZeroFunctor k m).obj L (Fin.castAdd m i) = L i :=
    Functor.congr_obj (appendZeroFunctor_comp_eval_castAdd k m i) L
  have hr (i : Fin m) : (appendZeroFunctor k m).obj L (Fin.natAdd k i) = ⦋0⦌ :=
    Functor.congr_obj (appendZeroFunctor_comp_eval_natAdd k m i) L
  constructor
  · intro g g' h
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact congrFun ((cancel_mono _).1 h) i
    · rw [← cancel_mono (eqToHom (hr i))]
      exact SimplexCategory.isTerminalZero.hom_ext _ _
  · intro (w : ∀ i, K (Fin.castAdd m i) ⟶ L i)
    have he (i : Fin k) : (eqToHom (appendZeroFunctor_comp_takeFunctor k m)).app L i =
        eqToHom (hl i) := by
      rw [eqToHom_app, Functor.eqToHom_proj]
      rfl
    let u (j : Fin (k + m)) : K j ⟶ (appendZeroFunctor k m).obj L j :=
      Fin.addCases (fun i => w i ≫ eqToHom (hl i).symm)
        (fun i => SimplexCategory.isTerminalZero.from _ ≫ eqToHom (hr i).symm) j
    have hu (i : Fin k) : u (Fin.castAdd m i) = w i ≫ eqToHom (hl i).symm := Fin.addCases_left i
    refine ⟨u, funext fun i => ?_⟩
    change u (Fin.castAdd m i) ≫ (eqToHom (appendZeroFunctor_comp_takeFunctor k m)).app L i = w i
    rw [hu, he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Keeping the first entries of a multi-index is left adjoint to appending entries `0`. -/
noncomputable def takeAppendAdjunction (k m : ℕ) : takeFunctor k m ⊣ appendZeroFunctor k m :=
  Adjunction.mkOfHomEquiv
    { homEquiv K L := (Equiv.ofBijective _ (bijective_takeFunctor_map K L)).symm
      homEquiv_naturality_left_symm _ _ := by simp
      homEquiv_naturality_right f g := by
        obtain ⟨f, rfl⟩ := (bijective_takeFunctor_map _ _).2 f
        rw [Equiv.symm_apply_eq]
        simpa using congrArg ((takeFunctor k m).map f ≫ ·)
          ((eqToHom (appendZeroFunctor_comp_takeFunctor k m)).naturality g).symm }

namespace NUpleSimplicialSpace

/-- **Truncation is the right adjoint of extension.**  A functor from `(k + m)`-uple to `k`-uple
simplicial spaces is isomorphic to the truncation if and only if it is right adjoint to the functor
that makes a `k`-uple simplicial space constant in `m` new last indices.  So the truncation of `X`
is the largest part of `X` that is constant in these indices. -/
theorem nonempty_iso_truncation_iff
    (T : NUpleSimplicialSpace.{u} (k + m) ⥤ NUpleSimplicialSpace.{u} k) :
    Nonempty (T ≅ truncation k m) ↔
      Nonempty ((Functor.whiskeringLeft _ _ _).obj (takeFunctor k m).op ⊣ T) := by
  have a : (Functor.whiskeringLeft _ _ SSet.{u}).obj (takeFunctor k m).op ⊣ truncation k m :=
    (takeAppendAdjunction k m).op.whiskerLeft _
  exact ⟨fun ⟨e⟩ => ⟨a.ofNatIsoRight e.symm⟩, fun ⟨b⟩ => ⟨b.rightAdjointUniq a⟩⟩

end NUpleSimplicialSpace

end HigherCat
