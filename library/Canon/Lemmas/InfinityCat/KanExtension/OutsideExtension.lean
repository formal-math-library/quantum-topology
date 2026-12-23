import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity

/-!
# Relative right Kan extensions with given cones

A map on the chains in a class `Y` of objects of the opposite of `Q` extends to the nerve of `Q`
with any given limit cones at the objects outside `Y` that restrict to it (Lurie, *Higher topos
theory*, Lemma 4.3.2.13).

## Main definitions and results

* `InfinityCat.KanExtension.belowGiven`: a map on the chains in `Y`, read on the objects of `Y`
  under an object.
* `InfinityCat.KanExtension.exists_chainsIn_extension`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.JoinChains

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {Y : Qᵒᵖ → Prop} {X S : SSet.{max u v}}

/-- The objects of `Y` under an object form chains in `Y`. -/
theorem range_below_le (b : Qᵒᵖ) :
    Subcomplex.range (nerveMap (Join.inclLeft (Below Y b) (Fin 1) ⋙ outsideCone Y b)) ≤
      reverseSubcomplex (𝟭 Qᵒᵖ) (chainsIn Y) := by
  rintro d _ ⟨x, rfl⟩ i
  exact ((x : ComposableArrows (Below Y b) d.unop.len).obj i.rev).left.property

/-- A map on the chains in `Y`, read backwards on the objects of `Y` under `b`. -/
def belowGiven (b : Qᵒᵖ) (g : (chainsIn Y : SSet.{max u v}) ⟶ X) : nerve (Below Y b) ⟶ X.op :=
  Subcomplex.lift (nerveMap (Join.inclLeft (Below Y b) (Fin 1) ⋙ outsideCone Y b))
      (range_below_le b) ≫
    reverseRestrict (𝟭 Qᵒᵖ) (chainsIn Y) ≫ opFunctor.map g

/-- Reading backwards commutes with composition. -/
theorem dual_comp_opFunctor_map {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ Dᵒᵖ) {Z : SSet.{max u v}} (g : nerve D ⟶ X) (φ : X ⟶ Z) :
    dual F g ≫ opFunctor.map φ = dual F (g ≫ φ) := by
  rw [dual, dual, Functor.map_comp, Category.assoc]

/-- A map on all the chains restricts to its values on the objects of `Y` under `b`. -/
theorem belowGiven_ι_comp (b : Qᵒᵖ) (G : nerve Q ⟶ X) :
    belowGiven b ((chainsIn Y).ι ≫ G) =
      nerveMap (Join.inclLeft (Below Y b) (Fin 1) ⋙ outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G :=
  rfl

variable {q : X ⟶ S}

/-- The values over a map lie over it. -/
theorem belowGiven_comp (b : Qᵒᵖ) {g : (chainsIn Y : SSet.{max u v}) ⟶ X} {v : nerve Q ⟶ S}
    (hg : g ≫ q = (chainsIn Y).ι ≫ v) :
    belowGiven b g ≫ opFunctor.map q =
      nerveMap (Join.inclLeft (Below Y b) (Fin 1) ⋙ outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) v := by
  rw [← belowGiven_ι_comp, ← hg]
  rfl

/-- **Right Kan extensions with given cones.**  A map on the chains in `Y` extends with given
limit cones at the objects outside `Y` that restrict to it. -/
theorem exists_chainsIn_extension [InnerFibration q] (g : (chainsIn Y : SSet.{max u v}) ⟶ X)
    (v : nerve Q ⟶ S) (hg : g ≫ q = (chainsIn Y).ι ≫ v)
    (F : ∀ b, ¬ Y b → (nerve (Join (Below Y b) (Fin 1)) ⟶ X.op))
    (hFv : ∀ b hb, F b hb ≫ opFunctor.map q = nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) v)
    (hF : ∀ b hb, NerveCone.IsColimitOver (opFunctor.map q) (F b hb))
    (hFg : ∀ b hb, nerveMap (Join.inclLeft (Below Y b) (Fin 1)) ≫ F b hb = belowGiven b g) :
    ∃ G : nerve Q ⟶ X, (chainsIn Y).ι ≫ G = g ∧ G ≫ q = v ∧
      ∀ b hb, nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G = F b hb := by
  let pr : nerve (Q × Fin (0 + 1)) ⟶ nerve Q := nerveMap (CategoryTheory.Prod.fst _ _)
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (Q × Fin (0 + 1))).obj d),
      x ∈ (boundaryPart Y 0).obj d → pr.app d x ∈ (chainsIn Y).obj d := fun d x hx ↦
    hx.resolve_right fun ⟨_, hl⟩ ↦ hl 0 (Subsingleton.elim (α := Fin 1) _ _)
  let f : (boundaryPart Y 0 : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((boundaryPart Y 0).ι ≫ pr) (by rintro d _ ⟨x, rfl⟩; exact hmem d x.1 x.2) ≫ g
  obtain ⟨G', hG', hG'v, hG'c⟩ := exists_extension_dual_of_cones
    (isStairClosed_boundaryPart (Y := Y) (k := 0)) isConeClosed_boundaryPart f (pr ≫ v)
    (by rw [Category.assoc, hg]; rfl) (fun π hπ ↦ F (π.obj 0).1 hπ.1) (fun π hπ ↦ by
      obtain ⟨⟨b, t⟩, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = π :=
        ⟨π.obj 0, ComposableArrows.ext₀ rfl⟩
      obtain rfl : t = 0 := hπ.2
      refine (hFv b hπ.1).trans ?_
      ext d x
      refine congrArg opObjEquiv.symm (congrArg (v.app d) ?_)
      change (reversedChain _ _) = (reversedChain _ _) ⋙ CategoryTheory.Prod.fst _ _
      rw [coneFunctor_eq_outsideCone]
      rfl) (fun π hπ ↦ hF _ hπ.1) (fun π hπ d x hx ↦ by
      obtain ⟨⟨b, t⟩, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = π :=
        ⟨π.obj 0, ComposableArrows.ext₀ rfl⟩
      obtain rfl : t = 0 := hπ.2
      have hY := ((mem_reverse_boundaryPart_iff _).1 hx).resolve_right fun ⟨_, hl⟩ ↦
        hl 0 (Subsingleton.elim (α := Fin 1) _ _)
      obtain ⟨y, rfl⟩ := exists_comp_eq (Join.inclLeft (Below Y b) (Fin 1))
        (x : ComposableArrows (Join (Below Y b) (Fin 1)) d.unop.len) fun i ↦ by
          rcases hi : (x : ComposableArrows _ d.unop.len).obj i with a | l
          · exact ⟨a, rfl⟩
          · have h := hY i
            change Y ((coneFunctor Y _).obj ((x : ComposableArrows _ d.unop.len).obj i)).1 at h
            rw [hi] at h
            obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
            exact absurd h hπ.1
      refine (congrArg (fun φ ↦ φ.app d y) (hFg b hπ.1)).trans ?_
      refine congrArg opObjEquiv.symm (congrArg (g.app d) (Subtype.ext ?_))
      let π₀ : ComposableArrows (Qᵒᵖ × Fin (0 + 1)) 0 := ComposableArrows.mk₀ (b, 0)
      let c : Join (Below Y b) (Fin 1) ⥤ Qᵒᵖ × Fin (0 + 1) := coneFunctor Y π₀
      have hc : c = outsideCone Y b ⋙ Functor.prod' (𝟭 _) ((Functor.const _).obj 0) :=
        coneFunctor_eq_outsideCone Y b
      change _ = (reversedChain _ ((y ⋙ Join.inclLeft _ (Fin 1)) ⋙ c)) ⋙
        CategoryTheory.Prod.fst _ _
      rw [hc]
      rfl)
  let s : nerve Q ⟶ nerve (Q × Fin (0 + 1)) :=
    nerveMap (Functor.prod' (𝟭 Q) ((Functor.const _).obj 0))
  refine ⟨s ≫ G', ?_, ?_, fun b hb ↦ ?_⟩
  · ext d x
    exact congrArg (fun φ ↦ φ.app d ⟨s.app d x.1, Or.inl x.2⟩) hG'
  · rw [Category.assoc, hG'v]
    rfl
  · refine Eq.trans ?_ (hG'c (ComposableArrows.mk₀ (b, 0)) ⟨hb, rfl⟩)
    ext d x
    refine congrArg opObjEquiv.symm (congrArg (G'.app d) ?_)
    exact CategoryTheory.Functor.hext (fun i ↦ Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _))
      fun i j h ↦ heq_of_fst_eq (Subsingleton.elim (α := Fin 1) _ _)
        (Subsingleton.elim (α := Fin 1) _ _) rfl

end InfinityCat.KanExtension
