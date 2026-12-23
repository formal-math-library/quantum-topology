import Canon.Lemmas.InfinityCat.KeepsHomUniversal
import Canon.Lemmas.InfinityCat.PrLDuality.Mate

/-!
# Squares in which terminal arrows are carried to terminal arrows

In a square of functors of quasicategories, carrying terminal arrows to terminal arrows is
keeping universal arrows of the homotopy categories, where terminal arrows exist.  This passes
to a square after an endomorphism through whose targets another square factors.

## Main results

* `InfinityCat.KeepsHomUniversal.of_exchange`, `InfinityCat.KeepsHomUniversal.isTerminalArrow`:
  the translation.
* `InfinityCat.IsHomUniversal.of_isIso`: arrows isomorphic to universal ones.
* `InfinityCat.KeepsHomUniversal.cancel`: the cancellation.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {C D C' D' C₀ D₀ : SSet.{u}}

/-- An arrow isomorphic over its target to a universal arrow is universal. -/
theorem IsHomUniversal.of_isIso [Quasicategory C] [Quasicategory D] {f : C ⟶ D} {c c' : C _⦋0⦌}
    {d : D _⦋0⦌} {β : Edge (f.app _ c) d} {β' : Edge (f.app _ c') d}
    (hβ' : IsHomUniversal f β') (m : Edge c c') [IsIso (HomotopyCategory.homMk m.toTruncated)]
    (s : Edge.CompStruct (m.map f) β' β) : IsHomUniversal f β := fun x => by
  let Φ := mapHomotopyCategory ((truncation 2).map f)
  let b' : Φ.obj (HomotopyCategory.mk c') ⟶ HomotopyCategory.mk d :=
    HomotopyCategory.homMk β'.toTruncated
  have hs : Φ.map (HomotopyCategory.homMk m.toTruncated) ≫ b' =
      HomotopyCategory.homMk β.toTruncated := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  refine Eq.mpr (congrArg Function.Bijective (funext fun φ => ?_))
    ((hβ' x).comp (asIso (HomotopyCategory.homMk m.toTruncated)).homToEquiv.bijective)
  exact (congrArg (Φ.map φ ≫ ·) hs.symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ b') (Φ.map_comp φ _).symm))

namespace KeepsHomUniversal

variable {b : C ⟶ D} {b' : C' ⟶ D'} {a : C ⟶ C'} {a' : D ⟶ D'}

/-- A square that carries terminal arrows carries universal arrows. -/
theorem of_exchange [Quasicategory C] [Quasicategory D] [Quasicategory C'] [Quasicategory D']
    (hex : HasTerminalArrows b) (hex' : HasTerminalArrows b')
    (hx : ∀ (c : C _⦋0⦌) (α : D _⦋1⦌), D.δ 1 α = b.app _ c → IsTerminalArrow b c α →
      IsTerminalArrow b' (a.app _ c) (a'.app _ α)) :
    KeepsHomUniversal b b' a a' := fun c _ α hα β hβ =>
  IsTerminalArrow.isHomUniversal hex' β
    (hβ.symm ▸ hx c α.edge α.src_eq (hα.isTerminalArrow_of_hasTerminalArrows hex))

/-- A square that carries universal arrows carries terminal arrows. -/
theorem isTerminalArrow [Quasicategory C] [Quasicategory D] [Quasicategory C'] [Quasicategory D']
    (h : KeepsHomUniversal b b' a a') (hex : HasTerminalArrows b) (hex' : HasTerminalArrows b')
    (w : b ≫ a' = a ≫ b') {c : C _⦋0⦌} {α : D _⦋1⦌} (h₁ : D.δ 1 α = b.app _ c)
    (hα : IsTerminalArrow b c α) : IsTerminalArrow b' (a.app _ c) (a'.app _ α) := by
  let A : Edge (b.app _ c) (D.δ 0 α) := Edge.mk α h₁ rfl
  exact IsHomUniversal.isTerminalArrow_of_hasTerminalArrows hex'
    (h A (IsTerminalArrow.isHomUniversal hex A hα)
      ((A.map a').ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) c) rfl) rfl)

/-- **Cancellation**: a square keeps universal arrows after an endomorphism `r` through which the
targets factor by a square `t`, if it does after `t`. -/
theorem cancel [Quasicategory C] [Quasicategory D] [Quasicategory C'] [Quasicategory D']
    {b₀ : C₀ ⟶ D₀} (hex : ∀ d : D₀ _⦋0⦌, ∃ (c : C₀ _⦋0⦌) (α : Edge (b₀.app _ c) d),
      IsHomUniversal b₀ α)
    {t : C₀ ⟶ C} {t' : D₀ ⟶ D} {r : C ⟶ C} {r' : D ⟶ D} {p : D ⟶ D₀} (hp : r' = p ≫ t')
    (wt : b₀ ≫ t' = t ≫ b) (wr : b ≫ r' = r ≫ b) (w : b ≫ a' = a ≫ b')
    (ht : KeepsHomUniversal b₀ b t t') (hr : KeepsHomUniversal b b r r')
    (hta : KeepsHomUniversal b₀ b' (t ≫ a) (t' ≫ a')) :
    KeepsHomUniversal b b' (r ≫ a) (r' ≫ a') := by
  subst hp
  intro c d α hα β hβ
  obtain ⟨c₀, α₀, hα₀⟩ := hex (p.app _ d)
  let β₀ : Edge (b.app _ (t.app _ c₀)) (t'.app _ (p.app _ d)) :=
    (α₀.map t').ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app wt (op ⦋0⦌)) c₀) rfl
  let β₁ : Edge (b.app _ (r.app _ c)) (t'.app _ (p.app _ d)) :=
    (α.map (p ≫ t')).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app wr (op ⦋0⦌)) c) rfl
  have hu₀ : IsHomUniversal b β₀ := ht α₀ hα₀ β₀ rfl
  obtain ⟨m, hm⟩ := (hu₀ _).2 (HomotopyCategory.homMk β₁.toTruncated)
  have hi := IsHomUniversal.isIso (hr α hα β₁ rfl) hu₀ m hm
  obtain ⟨M, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (M.map b) β₀ β₁).2 hm
  have hw := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x
  let γ₀ : Edge (b'.app _ (a.app _ (t.app _ c₀))) (a'.app _ (t'.app _ (p.app _ d))) :=
    (β₀.map a').ofEq (hw _) rfl
  let γ₁ : Edge (b'.app _ (a.app _ (r.app _ c))) (a'.app _ (t'.app _ (p.app _ d))) :=
    (β₁.map a').ofEq (hw _) rfl
  have : IsIso (HomotopyCategory.homMk (M.map a).toTruncated) :=
    @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory ((truncation 2).map a))
      (HomotopyCategory.homMk M.toTruncated) hi
  have hu₁ : IsHomUniversal b' γ₁ := @IsHomUniversal.of_isIso _ _ _ _ _ _ _ _ γ₁ γ₀
    (hta α₀ hα₀ γ₀ rfl) (M.map a) this ((s.map a').ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋1⦌)) M.edge) rfl rfl)
  exact hu₁.congr rfl hβ.symm

end KeepsHomUniversal

end InfinityCat
