import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Full inclusions are fully faithful on homotopy categories

A monomorphism of quasicategories that contains every simplex all of whose vertices it contains is
bijective on the morphisms of the homotopy categories.

## Main results

* `InfinityCat.bijective_map_of_mono_of_full`: the bijection.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A monomorphism that contains every simplex with vertices in it is bijective on the morphisms of
homotopy categories. -/
theorem bijective_map_of_mono_of_full [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y) [Mono f]
    (hfull : ∀ (n : ℕ) (σ : Y _⦋n⦌),
      (∀ v : ⦋0⦌ ⟶ ⦋n⦌, Y.map v.op σ ∈ Set.range (f.app (op ⦋0⦌))) →
        σ ∈ Set.range (f.app (op ⦋n⦌)))
    (a b : X _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj X) a ⟶
        HomotopyCategory.mk b => (mapHomotopyCategory ((truncation 2).map f)).map m := by
  have hinj : ∀ (n : ℕ), Function.Injective (f.app (op ⦋n⦌)) := fun n =>
    (mono_iff_injective _).1 inferInstance
  have hedge : ∀ {x y : X _⦋0⦌} (g : Edge (f.app _ x) (f.app _ y)),
      ∃ e : Edge x y, e.map f = g := fun {x y} g => by
    obtain ⟨e, he⟩ := hfull 1 g.edge fun v => by
      obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
        ⟨_, SimplexCategory.eq_const_of_zero v⟩
      fin_cases i
      · refine ⟨x, g.src_eq.symm.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Y.map θ.op g.edge) ?_)⟩
        exact SimplexCategory.δ_one_eq_const
      · refine ⟨y, g.tgt_eq.symm.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Y.map θ.op g.edge) ?_)⟩
        exact SimplexCategory.δ_zero_eq_const
    refine ⟨Edge.mk e (hinj 0 ?_) (hinj 0 ?_), Edge.ext he⟩
    · rw [δ_naturality_apply, he]
      exact g.src_eq
    · rw [δ_naturality_apply, he]
      exact g.tgt_eq
  refine ⟨fun m m' h => ?_, fun m => ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    replace h := (mapHomotopyCategory_homMk _ e.toTruncated).symm.trans
      (h.trans (mapHomotopyCategory_homMk _ e'.toTruncated))
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map f) (Edge.id (f.app _ b))
      (e'.map f)).2 ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans h))
    obtain ⟨t, ht⟩ := hfull 2 s.simplex fun v => by
      obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ i :=
        ⟨_, SimplexCategory.eq_const_of_zero v⟩
      have hv : ∀ (j : Fin 3) (l : Fin 2) (g : Y _⦋1⦌),
          Y.δ j s.simplex = g → Fin.succAbove j l = i →
            Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op s.simplex =
              Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op g := by
        rintro j l g rfl hl
        refine Eq.trans ?_ (Functor.map_comp_apply Y _ _ _)
        refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ => Y.map θ.op s.simplex) ?_
        ext k
        exact congrArg Fin.val hl.symm
      fin_cases i
      · exact ⟨_, (NatTrans.naturality_apply f _ _).trans (hv 2 0 _ s.d₂ rfl).symm⟩
      · exact ⟨_, (NatTrans.naturality_apply f _ _).trans (hv 2 1 _ s.d₂ rfl).symm⟩
      · refine ⟨b, Eq.symm ((hv 0 1 _ s.d₀ rfl).trans ?_)⟩
        exact ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Y.map θ.op (Edge.id (f.app _ b)).edge)
          SimplexCategory.δ_zero_eq_const.symm).trans (Edge.id (f.app _ b)).tgt_eq)
    have hd : ∀ (j : Fin 3) (z : X _⦋1⦌), Y.δ j s.simplex = f.app _ z → X.δ j t = z :=
      fun j z hz => hinj 1 (((δ_naturality_apply f j t).trans (congrArg _ ht)).trans hz)
    have := (TwoCells.nonempty_compStruct_iff e (Edge.id b) e').1 ⟨Edge.CompStruct.mk t
      (hd 2 _ s.d₂) (hd 0 _ (s.d₀.trans (σ_naturality_apply f 0 b).symm)) (hd 1 _ s.d₁)⟩
    exact ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)).trans this
  · obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq (E := Y) (x := f.app _ a) (y := f.app _ b) m
    obtain ⟨e, rfl⟩ := hedge g
    exact ⟨HomotopyCategory.homMk e.toTruncated, mapHomotopyCategory_homMk _ _⟩

end InfinityCat
