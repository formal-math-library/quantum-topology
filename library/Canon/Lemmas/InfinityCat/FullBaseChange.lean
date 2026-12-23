import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.PrLExchange.SquarePasting

/-!
# Full parts of infinity-categories on homotopy categories

## Main results

* `InfinityCat.full_toBaseHo_of_isPullback`, `InfinityCat.faithful_toBaseHo_of_isPullback`: the base
  change to a full part of the base is full and faithful on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.HomotopyAction

namespace InfinityCat

variable {A Z B N : SSet.{u}} {j : A ⟶ Z} {a : A ⟶ B} {p : Z ⟶ N} {g : B ⟶ N}

/-- A map is a *full inclusion* if it is injective and contains the simplices whose vertices it
contains. -/
structure IsFullPart (g : B ⟶ N) : Prop where
  injective (n : ℕ) : Function.Injective (g.app (op ⦋n⦌))
  exists_app (n : ℕ) (σ : N _⦋n⦌) : (∀ i : Fin (n + 1), ∃ b, g.app _ b =
    N.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ) → ∃ β, g.app _ β = σ

variable (sq : IsPullback j a p g) (hg : IsFullPart g)
include sq hg

/-- Base changes of full inclusions are full inclusions. -/
theorem IsFullPart.of_isPullback : IsFullPart j where
  injective n x y h := app_ext_of_isPullback sq h (hg.injective n (by
    have e (z) : p.app _ (j.app _ z) = g.app (op ⦋n⦌) (a.app _ z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) z
    rw [← e, ← e, h]))
  exists_app n σ h := by
    obtain ⟨β, hβ⟩ := hg.exists_app n (p.app _ σ) fun i => by
      obtain ⟨x, hx⟩ := h i
      refine ⟨a.app _ x, ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x).symm.trans ?_
      exact (congrArg (p.app _) hx).trans (NatTrans.naturality_apply p _ σ)
    obtain ⟨x, hx, -⟩ := exists_app_of_isPullback sq σ β hβ.symm
    exact ⟨x, hx⟩

omit sq in
/-- Full inclusions are full on homotopy categories. -/
theorem IsFullPart.exists_edge {x y : B _⦋0⦌} (e : Edge (g.app _ x) (g.app _ y)) :
    ∃ e' : Edge x y, e'.map g = e := by
  obtain ⟨f, hf⟩ := hg.exists_app 1 e.edge fun i => by
    fin_cases i
    · refine ⟨x, e.src_eq.symm.trans ?_⟩
      exact congrArg (fun θ => N.map (Quiver.Hom.op θ) e.edge)
        (by decide : SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    · refine ⟨y, e.tgt_eq.symm.trans ?_⟩
      exact congrArg (fun θ => N.map (Quiver.Hom.op θ) e.edge)
        (by decide : SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  refine ⟨Edge.mk f (hg.injective 0 ?_) (hg.injective 0 ?_), Edge.ext hf⟩
  · rw [δ_naturality_apply, hf, e.src_eq]
  · rw [δ_naturality_apply, hf, e.tgt_eq]

omit sq in
/-- Full inclusions are full on homotopy categories. -/
theorem IsFullPart.full_toBaseHo [Quasicategory B] [Quasicategory N] : (toBaseHo g).Full where
  map_surjective {x y} f := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := N) (x := g.app _ x) (y := g.app _ y) f
    obtain ⟨e', rfl⟩ := hg.exists_edge e
    exact ⟨HomotopyCategory.homMk e'.toTruncated, rfl⟩

omit sq in
/-- Full inclusions are faithful on homotopy categories. -/
theorem IsFullPart.faithful_toBaseHo [Quasicategory B] [Quasicategory N] :
    (toBaseHo g).Faithful where
  map_injective {x y} f f' h := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := B) f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq (E := B) f'
    have h' : HomotopyCategory.homMk (e.map g).toTruncated =
      HomotopyCategory.homMk (e'.map g).toTruncated := h
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map g) (Edge.id (g.app _ y))
      (e'.map g)).2 (by
      rw [← h']
      exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
    have v (i b : Fin 3) (a : Fin 2) (h : SimplexCategory.const ⦋0⦌ ⦋2⦌ i =
        SimplexCategory.δ a ≫ SimplexCategory.δ b) :
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op s.simplex = N.δ a (N.δ b s.simplex) := by
      rw [h, op_comp, N.map_comp]
      rfl
    obtain ⟨t, ht⟩ := hg.exists_app 2 s.simplex fun i => by
      fin_cases i
      · refine ⟨x, ((v 0 2 1 (by decide)).trans ?_).symm⟩
        rw [s.d₂, (e.map g).src_eq]
      · refine ⟨y, ((v 1 2 0 (by decide)).trans ?_).symm⟩
        rw [s.d₂, (e.map g).tgt_eq]
      · refine ⟨y, ((v 2 0 0 (by decide)).trans ?_).symm⟩
        rw [s.d₀, (Edge.id (g.app _ y)).tgt_eq]
    have c : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk t
      (hg.injective 1 (by rw [δ_naturality_apply, ht, s.d₂]; rfl))
      (hg.injective 1 (by
        rw [δ_naturality_apply, ht, s.d₀]
        exact (σ_naturality_apply g 0 y).symm))
      (hg.injective 1 (by rw [δ_naturality_apply, ht, s.d₁]; rfl))
    refine Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff e (Edge.id y) e').1 ⟨c⟩)
    exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm

end InfinityCat
