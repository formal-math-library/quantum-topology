import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.AtomicFactors
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Universal arrows from the adjoint functor theorem

Let the opposite of a functor keep small colimits of presentable infinity-categories.  Then every
object has a universal arrow to a value of the functor.

## Main results

* `InfinityCat.exists_universal_op`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

section Opposite

variable {X : SSet.{u}} [Quasicategory X]

/-- Composites give composites in the opposite infinity-category. -/
theorem homMk_comp_op {a b c : X _⦋0⦌} {f : Edge a b} {g : Edge b c} {k : Edge a c}
    (h : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk k.toTruncated) :
    HomotopyCategory.homMk (opEdge g).toTruncated ≫ HomotopyCategory.homMk (opEdge f).toTruncated =
      HomotopyCategory.homMk (opEdge k).toTruncated := by
  have := JoyalHorn.quasicategory_op (S := X)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  refine (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk
    (opObjEquiv.symm s.simplex) ?_ ?_ ?_⟩
  · rw [op_δ, Equiv.apply_symm_apply]
    exact congrArg _ s.d₀
  · rw [op_δ, Equiv.apply_symm_apply]
    exact congrArg _ s.d₂
  · rw [op_δ, Equiv.apply_symm_apply]
    exact congrArg _ s.d₁

/-- Edges with one class in the opposite infinity-category have one class. -/
theorem homMk_eq_of_op {a b : X _⦋0⦌} {f g : Edge a b}
    (h : HomotopyCategory.homMk (opEdge f).toTruncated =
      HomotopyCategory.homMk (opEdge g).toTruncated) :
    HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk g.toTruncated := by
  have hi : opEdge (Edge.id b) = Edge.id _ := Edge.ext (op_σ X 0 (opObjEquiv.symm b)).symm
  have h' := homMk_comp_of_op (f := f) (g := Edge.id b) (k := g) (by
    rw [hi]
    exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans ((Category.id_comp _).trans h))
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm).trans h')

end Opposite

/-- **Universal arrows** to the values of a functor whose opposite keeps small colimits. -/
theorem exists_universal_op {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : Y ⟶ X}
    [Quasicategory (opFunctor.obj X)] [Quasicategory (opFunctor.obj Y)]
    (hY : IsPresentable.{w} (opFunctor.obj Y)) (hX : IsPresentable.{w} (opFunctor.obj X))
    (hF : PreservesSmallColimits.{w} (opFunctor.map F)) (x : X _⦋0⦌) :
    ∃ (y₀ : Y _⦋0⦌) (b : Edge x (F.app _ y₀)),
      (∀ (y : Y _⦋0⦌) (f : Edge x (F.app _ y)), ∃ v : Edge y₀ y,
        HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk (v.map F).toTruncated =
          HomotopyCategory.homMk f.toTruncated) ∧
      ∀ (y : Y _⦋0⦌) (v v' : Edge y₀ y),
        HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk (v.map F).toTruncated =
            HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk (v'.map F).toTruncated →
          HomotopyCategory.homMk v.toTruncated = HomotopyCategory.homMk v'.toTruncated := by
  obtain ⟨G, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := ⟨opFunctor.obj Y, inferInstance, hY⟩) (Y := ⟨opFunctor.obj X, inferInstance, hX⟩) _).1 hF
  let a := adj.homotopyCategoryAdjunction
  let x' : (opFunctor.obj X) _⦋0⦌ := opObjEquiv.symm x
  let g : (opFunctor.obj Y) _⦋0⦌ := G.hom.app _ x'
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := opFunctor.obj X)
    (x := (opFunctor.map F).app _ g) (y := x') (a.counit.app (hoObj x'))
  obtain ⟨b, rfl⟩ := exists_opEdge_eq c
  have key {y : Y _⦋0⦌} (v : Edge (opObjEquiv g) y) : (a.homEquiv (hoObj (opObjEquiv.symm y))
      (hoObj x')).symm (HomotopyCategory.homMk (opEdge v).toTruncated) =
        HomotopyCategory.homMk (opEdge (v.map F)).toTruncated ≫
          HomotopyCategory.homMk (opEdge b).toTruncated :=
    (a.homEquiv_counit _ _ _).trans (congrArg (_ ≫ ·) hc.symm)
  refine ⟨opObjEquiv g, b, fun y f => ?_, fun y v v' h => ?_⟩
  · obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (E := opFunctor.obj Y) (x := opObjEquiv.symm y)
      (y := g) (a.homEquiv (hoObj (opObjEquiv.symm y)) (hoObj x')
        (HomotopyCategory.homMk (opEdge f).toTruncated))
    obtain ⟨v, rfl⟩ := exists_opEdge_eq v
    exact ⟨v, homMk_comp_of_op ((key v).symm.trans ((congrArg _ hv).trans
      ((a.homEquiv _ _).symm_apply_apply _)))⟩
  · obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk b.toTruncated ≫
      HomotopyCategory.homMk (v.map F).toTruncated)
    exact homMk_eq_of_op ((a.homEquiv _ _).symm.injective ((key v).trans
      ((homMk_comp_op hk.symm).trans ((homMk_comp_op (h.symm.trans hk.symm)).symm.trans
        (key v').symm))))

/-- **Universal arrows** in the homotopy categories. -/
theorem exists_bijective_op {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : Y ⟶ X}
    [Quasicategory (opFunctor.obj X)] [Quasicategory (opFunctor.obj Y)]
    (hY : IsPresentable.{w} (opFunctor.obj Y)) (hX : IsPresentable.{w} (opFunctor.obj X))
    (hF : PreservesSmallColimits.{w} (opFunctor.map F)) (x : X _⦋0⦌) :
    ∃ (y₀ : Y _⦋0⦌) (b : hoObj x ⟶ hoObj (F.app _ y₀)), ∀ y : Y _⦋0⦌,
      Function.Bijective fun v : hoObj y₀ ⟶ hoObj y =>
        b ≫ (mapHomotopyCategory ((truncation 2).map F)).map v := by
  obtain ⟨y₀, b, h, h'⟩ := exists_universal_op hY hX hF x
  refine ⟨y₀, HomotopyCategory.homMk b.toTruncated, fun y => ⟨fun v v' e => ?_, fun f => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq v'
    exact h' y v v' e
  · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨v, hv⟩ := h y f
    exact ⟨HomotopyCategory.homMk v.toTruncated, hv⟩

/-- An endomorphism that keeps a universal arrow up to an automorphism is invertible. -/
theorem isIso_of_bijective {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {x : D} {y : C}
    {b : x ⟶ F.obj y} (hb : Function.Bijective fun v : y ⟶ y => b ≫ F.map v) {i : x ≅ x}
    {v : y ⟶ y} (h : i.hom ≫ b ≫ F.map v = b) : IsIso v := by
  obtain ⟨t, ht⟩ := hb.2 (i.hom ≫ b)
  dsimp only at ht
  refine ⟨t, hb.1 ?_, hb.1 ?_⟩
  · dsimp only
    rw [F.map_comp, F.map_id, Category.comp_id, ← Category.assoc, ← cancel_epi i.hom,
      ← Category.assoc, h, ht]
  · dsimp only
    rw [F.map_comp, F.map_id, Category.comp_id, ← Category.assoc, ht, Category.assoc, h]

end InfinityCat
