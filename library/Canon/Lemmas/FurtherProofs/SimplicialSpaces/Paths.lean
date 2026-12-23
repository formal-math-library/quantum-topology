/-
The paths of the realisation of values at finite sets that glue.
-/
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Gluing

/-!
# Paths in the realisation

Let `A` be a functor from finite sets with all maps to simplicial sets whose values at sets with one
common element glue up to homotopy.  A simplex of `A {0, 1}` is a path in the realisation, from its
value at `0` to that at `1`, and all paths between values at points arise so, up to homotopy.

## Main definitions

* `FurtherProofs.FiniteSets.toPaths`: the paths of the simplices of `A {0, 1}`.

## Main results

* `FurtherProofs.FiniteSets.GluesUpToHomotopy.isWeakEquivalence_toPaths`: they are all paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen Published2.SharpMap AdditionalLemmas.PBordSegal
open CobordismSingularities.Pullback
open CobordismProgram.Bisimplicial (diag vertexToDiag)

namespace FurtherProofs.FiniteSets

variable (A : FiniteSetsᵒᵖ ⥤ SSet.{u})

/-- A simplex of `A {0, 1}` as a path in the realisation. -/
def edgeValue : Δ[1] ⊗ A.obj (op ⟨1⟩) ⟶ realisation A where
  app m := ↾fun x => (A.map (show ofSimplex.obj m.unop ⟶ ⟨1⟩ from
    fun i => SSet.stdSimplex.asOrderHom x.1 i).op).app m x.2
  naturality m m' θ := by
    ext ⟨t, x⟩
    refine (NatTrans.naturality_apply (A.map _) θ x).trans (congrArg ((A.obj _).map θ) ?_)
    exact (map_map_apply A (ofSimplex.map θ.unop) _ m x).symm

/-- An element of the index is moved where `t` is one. -/
theorem push_first (S : FiniteSets) {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m)
    (i : Fin ((ofSimplex.obj m.unop).last + 1)) : push S t (first _ S i) =
      if SSet.stdSimplex.asOrderHom t i = 0 then first _ S i else second _ S 0 :=
  desc_first _ _ i

/-- The index is moved to the point. -/
def slide : Δ[1] ⊗ diag.obj ((joinFunctor ⟨0⟩).op ⋙ A) ⟶ realisation A where
  app m := ↾fun x => (A.map (first (ofSimplex.obj m.unop) ⟨0⟩ ≫ push ⟨0⟩ x.1).op).app m x.2
  naturality m m' θ := by
    ext ⟨t, x⟩
    refine (NatTrans.naturality_apply (A.map _) θ _).trans (congrArg ((A.obj _).map θ) ?_)
    refine (map_map_apply A _ (extend ⟨0⟩ (ofSimplex.map θ.unop)) m x).trans
      (.trans ?_ (map_map_apply A (ofSimplex.map θ.unop) _ m x).symm)
    refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      ((congrArg (first _ ⟨0⟩ ≫ ·) (push_naturality ⟨0⟩ θ t)).trans ?_)
    exact congrArg (· ≫ push ⟨0⟩ t) (funext fun i => extend_first _ i)

/-- Homotopy fibre products with the identity project by a sharp map: it is a Kan fibration to a
product, followed by the projection of this product. -/
theorem isSharp_hoPullback_fst_id {W Y : SSet.{u}} [W.KanComplex] (g : Y ⟶ W) :
    IsSharp (hoPullback.fst (𝟙 W) g) := fun A B w hw => by
  let q := lift (hoPullback.fst (𝟙 W) g) (hoPullback.snd (𝟙 W) g)
  have : Fibration q := fibration_hoPullback_fst_snd (𝟙 W) g
  have hq : IsSharp q := isSharp_of_vertex fun _ _ _ _ _ _ _ _ _ sq sq' =>
    isWeakEquivalence_vertex_of_fibration sq sq'
  have e : hoPullback.fst (𝟙 W) g = q ≫ fst W Y := (lift_fst _ _).symm
  rw [e]
  let w' : Over.mk (A.hom ▷ Y) ⟶ Over.mk (B.hom ▷ Y) := Over.homMk (w.left ▷ Y)
    ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ Y) (Over.w w)))
  exact (isWeakEquivalence_baseChange_iff w
    ((IsPullback.of_hasPullback (B.hom ▷ Y) q).flip.paste_vert (isPullback_whiskerRight B.hom Y))
      ((isPullback_baseChange w' q).paste_vert (isPullback_whiskerRight w.left Y))).2
        (hq w' (hw.tensor_right Y))

variable {A} {W : SSet.{u}} {j : realisation A ⟶ W} {f : A.obj (op ⟨0⟩) ⟶ W}
  (h : ofPoint A ≫ j = f)

include h in
/-- The path of a simplex of `A {0, 1}` runs between its values at the two points. -/
theorem toPaths_condition (i : Fin 2) : A.map (point (S := ⟨1⟩) i).op ≫ f =
    MonoidalClosed.curry (edgeValue A ≫ j) ≫ pathSpace.ev W i := by
  rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← h, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ j) ?_
  ext m x
  exact map_map_apply A (toZero _) (point i) m x

/-- The space `A {0, 1}` mapped to the paths between points. -/
noncomputable def toPaths : A.obj (op ⟨1⟩) ⟶ hoPullback f f :=
  hoPullback.mk (A.map (point (S := ⟨1⟩) 0).op) (A.map (point (S := ⟨1⟩) 1).op)
    (MonoidalClosed.curry (edgeValue A ≫ j)) (toPaths_condition h 0) (toPaths_condition h 1)

/-- **The paths in the realisation** between points are the simplices of `A {0, 1}`. -/
theorem GluesUpToHomotopy.isWeakEquivalence_toPaths [W.KanComplex] (hA : GluesUpToHomotopy A)
    (hj : IsWeakEquivalence j) : IsWeakEquivalence (toPaths h) := by
  let D := diag.obj ((joinFunctor ⟨0⟩).op ⋙ A)
  let w : A.obj (op ⟨1⟩) ⟶ D := vertexToDiag ((joinFunctor ⟨0⟩).op ⋙ A)
  subst h
  let f := ofPoint A ≫ j
  have top : IsHomotopyPullback w (A.map (point (S := ⟨1⟩) 0).op) (diag.map (restrictFirst A ⟨0⟩))
      (ofPoint A) := by
    have e : first ⟨0⟩ ⟨0⟩ = point (S := ⟨1⟩) 0 := funext fun i => Fin.ext (by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      rfl)
    exact (congrArg (fun g : (⟨0⟩ : FiniteSets) ⟶ ⟨1⟩ => IsHomotopyPullback w (A.map g.op)
      (diag.map (restrictFirst A ⟨0⟩)) (ofPoint A)) e).mp (hA.isHomotopyPullback_vertexToDiag ⟨0⟩)
  have sq : ∀ (b : A.obj (op ⟨0⟩) ⟶ W) (e : b ≫ 𝟙 W = f ≫ 𝟙 W), IsPullback
      (hoPullback.map (f := b) (g := f) (f' := 𝟙 W) (g' := f) f (𝟙 _) (𝟙 W) e (by simp))
      (hoPullback.fst b f) (hoPullback.fst (𝟙 W) f) f := by
    intro b e
    obtain rfl : b = f ≫ 𝟙 W := by simpa using e
    exact isPullback_hoPullback_map_fst f (𝟙 W) f
  let α : D ⟶ hoPullback (𝟙 W) f := hoPullback.mk (diag.map (restrictFirst A ⟨0⟩) ≫ j)
    (restrictSecond A ⟨0⟩) (MonoidalClosed.curry (slide A ≫ j)) (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, Category.comp_id, ← Category.assoc]
      refine congrArg (· ≫ j) ?_
      ext m x
      exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i =>
        ((push_first _ _ i).trans (if_pos (by rfl))).symm)) (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ j) ?_
      ext m x
      refine (map_map_apply A (toZero _) _ m x).trans ?_
      refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i => ?_)
      refine ((push_first ⟨0⟩ ((pathSpace.incl D 1).app m x).1 i).trans (if_neg ?_)).symm
      exact show ¬(1 : Fin 2) = 0 by decide)
  have hα : IsWeakEquivalence α := by
    refine (isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 W) f).of_comp_right ?_
    rw [hoPullback.mk_snd]
    exact isWeakEquivalence_restrictSecond A ⟨0⟩
  refine top.isWeakEquivalence_of_map ((isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isSharp (isSharp_hoPullback_fst_id f) (sq f rfl).flip)) hα
      (isWeakEquivalence_id _) hj ?_ ?_ ?_ ?_
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst, toPaths,
        hoPullback.mk_fst_assoc]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ j) top.w).trans (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc, hoPullback.map_snd, hoPullback.mk_snd, toPaths,
        hoPullback.mk_snd_assoc, Category.comp_id]
      ext m x
      refine (map_map_apply A _ _ m x).trans ?_
      refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i => ?_)
      refine (extend_second _ i).trans (Fin.ext ?_)
      rw [Subsingleton.elim (α := Fin 1) i 0]
      rfl
    · rw [Category.assoc, Category.assoc, hoPullback.map_path, hoPullback.mk_path, toPaths,
        hoPullback.mk_path_assoc, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
        ← MonoidalClosed.curry_natural_left, ← Category.assoc]
      refine congrArg (fun g => MonoidalClosed.curry (g ≫ j)) ?_
      ext m ⟨t, x⟩
      refine (map_map_apply A _ _ m x).trans ?_
      refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i => ?_)
      refine (congrArg (extend ⟨0⟩ _) (push_first ⟨0⟩ t i)).trans ?_
      by_cases ht : SSet.stdSimplex.asOrderHom t i = 0
      · rw [if_pos ht]
        refine (extend_first _ i).trans (Fin.ext (.trans ?_ (congrArg Fin.val ht).symm))
        exact Nat.lt_one_iff.1 (Fin.isLt (n := 1) _)
      · rw [if_neg ht]
        exact (extend_second _ _).trans (Fin.eq_one_of_ne_zero _ ht).symm
  · exact (Category.comp_id _).trans (hoPullback.mk_fst _ _ _ _ _).symm
  · exact (hoPullback.mk_fst _ _ _ _ _).symm
  · exact (Category.id_comp _).symm

end FurtherProofs.FiniteSets
