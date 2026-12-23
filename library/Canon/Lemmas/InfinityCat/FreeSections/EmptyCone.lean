import Canon.Lemmas.InfinityCat.KanExtension.Cone
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Colimit cones on the empty category

The vertex of a colimit cone over `p` on a category without objects is initial over `p`, so a
vertex of a fibre that is one is initial in the homotopy category of the fibre.

## Main results

* `InfinityCat.FreeSections.isInitialOver_of_isColimitOver`
* `InfinityCat.FreeSections.existsUnique_hom_of_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.FreeSections

open NerveCone

variable {K : Type u} [Category.{0} K] [IsEmpty K]

/-- The position of an object of `K ⋆ [n]` in `[n]`, when `K` is empty. -/
def position {n : ℕ} (z : Join K (Fin (n + 1))) : Fin (n + 1) :=
  match z with
  | Join.left a => isEmptyElim a
  | Join.right i => i

/-- Every object is the one at its position. -/
theorem right_position {n : ℕ} (z : Join K (Fin (n + 1))) : Join.right (C := K) (position z) = z := by
  rcases z with k | i
  · exact isEmptyElim k
  · rfl

/-- Arrows go up. -/
theorem position_le {n : ℕ} {z z' : Join K (Fin (n + 1))} (f : z ⟶ z') :
    position z ≤ position z' := by
  cases f with
  | left a b g => exact isEmptyElim a
  | right a b g => exact leOfHom g
  | edge c d => exact isEmptyElim c

/-- The arrows are unique. -/
theorem subsingleton_emptyJoinHom {n : ℕ} (a b : Join K (Fin (n + 1))) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by
    rcases a with a | a
    · exact (IsEmpty.false a).elim
    · rcases b with b | b
      · exact (IsEmpty.false b).elim
      · exact congrArg ULift.up (Subsingleton.elim f.down g.down)⟩

/-- The simplex of `Δ[n]` under a chain. -/
def toSimplex (K : Type u) [Category.{0} K] [IsEmpty K] (n : ℕ) :
    nerve (Join K (Fin (n + 1))) ⟶ (Δ[n] : SSet.{u}) where
  app d := ↾fun x => stdSimplex.objMk
    ⟨fun i => position ((x : ComposableArrows (Join K (Fin (n + 1))) d.unop.len).obj i),
      fun _ _ h => position_le
        ((x : ComposableArrows (Join K (Fin (n + 1))) d.unop.len).map (homOfLE h))⟩
  naturality _ _ _ := rfl

/-- The chain of all the vertices. -/
def allVertices (K : Type u) [Category.{0} K] (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ nerve (Join K (Fin (n + 1))) :=
  SSet.yonedaEquiv.symm (Join.inclRight K (Fin (n + 1)))

theorem allVertices_toSimplex (n : ℕ) : allVertices K n ≫ toSimplex K n = 𝟙 _ := by
  ext d y
  change stdSimplex.objMk _ = y
  apply stdSimplex.objEquiv.injective
  ext i
  rfl

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- **The vertex of a colimit cone on the empty category is initial over the map.** -/
theorem isInitialOver_of_isColimitOver {F : nerve (Join K (Fin 1)) ⟶ X}
    (hF : IsColimitOver p F) :
    IsInitialOver p (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) := by
  intro n σ τ hστ h0
  let R : (nerve (Join K (Fin (n + 2)))).Subcomplex := rim K (n + 1)
  have hR : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (Join K (Fin (n + 2)))).obj d),
      x ∈ R.obj d ↔ (toSimplex K (n + 1)).app d x ∈
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := fun d x => by
    constructor
    · rintro ⟨l, hl⟩ hsurj
      obtain ⟨i, hi⟩ := hsurj l
      exact hl i ((right_position _).symm.trans (congrArg Join.right hi))
    · intro h
      obtain ⟨l, hl⟩ := not_forall.1 h
      exact ⟨l, fun i hi => hl ⟨i, congrArg position hi⟩⟩
  let a : (R : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
    Subcomplex.lift (R.ι ≫ toSimplex K (n + 1)) (by
      rintro d _ ⟨x, rfl⟩
      exact (hR d x.1).1 x.2)
  let b : (∂Δ[n + 1] : SSet.{u}) ⟶ (R : SSet.{u}) :=
    Subcomplex.lift ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ allVertices K (n + 1)) (by
      rintro d _ ⟨y, rfl⟩
      refine (hR d _).2 ?_
      exact (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d y.1)
        (allVertices_toSimplex (K := K) (n + 1))).symm ▸ y.2)
  have hba : b ≫ a = 𝟙 _ := by
    refine (cancel_mono (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Subcomplex.lift_ι _ _))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (allVertices_toSimplex _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hFa : toRim n ≫ a ≫ σ = F := by
    ext d x
    let v : (nerve (Join K (Fin 1))) _⦋0⦌ := nerveEquiv.symm (Join.right 0)
    obtain ⟨f, hf⟩ : ∃ f : d.unop ⟶ ⦋0⦌, (nerve (Join K (Fin 1))).map f.op v = x := by
      refine ⟨SimplexCategory.const _ _ 0, CategoryTheory.Functor.ext (fun i => ?_)
        fun _ _ _ => (subsingleton_emptyJoinHom _ _).elim _ _⟩
      exact (congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)).trans
        (right_position ((x : ComposableArrows (Join K (Fin 1)) d.unop.len).obj i))
    rw [← hf]
    refine (NatTrans.naturality_apply (toRim n ≫ a ≫ σ) f.op v).trans
      (Eq.trans ?_ (NatTrans.naturality_apply F f.op v).symm)
    refine congrArg (X.map f.op) (Eq.trans ?_ h0)
    refine congrArg (σ.app (op ⦋0⦌)) (Subtype.ext ?_)
    apply stdSimplex.objEquiv.injective
    ext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  obtain ⟨G, hG, hGp⟩ := hF n (a ≫ σ) (toSimplex K (n + 1) ≫ τ)
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hστ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ τ) (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))))) hFa
  refine ⟨allVertices K (n + 1) ≫ G, ?_, ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ G) (show b ≫ R.ι = _ from Subcomplex.lift_ι _ _).symm)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hG).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hba).trans (Category.id_comp _))))
  · rw [Category.assoc, hGp, reassoc_of% allVertices_toSimplex]

variable [InnerFibration p]

/-- **A vertex of a fibre that is the colimit of the empty family is initial** in its homotopy
category. -/
theorem existsUnique_hom_of_isColimitOver {s : D} {F : nerve (Join K (Fin 1)) ⟶ X}
    (hF : IsColimitOver p F) {a : (fibre p (nerveEquiv.symm s) : SSet.{u}) _⦋0⦌}
    (ha : F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1))) = a.1)
    (b : (fibre p (nerveEquiv.symm s) : SSet.{u}) _⦋0⦌) :
    Nonempty (Unique (hoObj a ⟶ hoObj b)) := by
  have : Quasicategory (fibre p (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre p _
  refine nonempty_unique_hom_of_isStronglyInitial fun n σ hσ => ?_
  obtain ⟨l, hl, hlp⟩ := isInitialOver_of_isColimitOver hF n
    (σ ≫ (fibre p (nerveEquiv.symm s)).ι) (SSet.const (nerveEquiv.symm s))
    ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (fibre_ι_comp p _)).trans
      ((comp_const _ _).trans (comp_const _ _).symm)))
    ((congrArg Subtype.val hσ).trans ha.symm)
  exact ⟨Subcomplex.lift l (range_le_fibre _ _ _ hlp),
    by rw [← cancel_mono (fibre p (nerveEquiv.symm s)).ι, Category.assoc, Subcomplex.lift_ι, hl]⟩

end InfinityCat.FreeSections
