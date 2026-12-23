import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Additive
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps

/-!
# Grids as retracts of grids with one colour

In an enlargement by finite families every grid has a split monomorphism to a grid whose unit
squares all carry one object, so it is the first position of diagrams of grids all of whose
arrows are split monomorphisms and which carry one object afterwards.  A morphism into such a
diagram is determined by its values at the last position.

## Main results

* `HigherFusion.Grid.exists_obj_gap`: every family of objects is that of the unit squares of a
  grid.
* `HigherFusion.gridDiagram.exists_monochrome`: the diagrams into one colour.
* `HigherFusion.gridDiagram.hom_ext_last`: detection at the last position.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

namespace Grid

variable {a b : SimplexCategory}

/-- Every family of objects is that of the unit squares of a grid. -/
theorem exists_obj_gap (z : Fin a.len → Fin b.len → E) :
    ∃ Z : Grid E a b, ∀ r s, Nonempty ((gap r s).obj Z ≅ z r s) := by
  let := rowMonoidal E a
  choose R hR using fun s => Chain.exists_obj_edges (M := E) (n := a) fun r => z r s
  obtain ⟨Z, ⟨e⟩⟩ := Chain.exists_obj_edges (M := Chain E a) (n := b) R
  exact ⟨Z, fun r s => ⟨(Chain.eval E (Fin.castSucc_le_succ r)).mapIso (Pi.isoApp e s) ≪≫
    Pi.isoApp (hR s).some r⟩⟩

/-- A grid whose unit squares are retracts of one object has a split monomorphism to a grid
whose unit squares all carry that object. -/
theorem exists_splitMono_gap (X : Grid E a b) {z : E} (i : ∀ r s, (gap r s).obj X ⟶ z)
    [∀ r s, IsSplitMono (i r s)] :
    ∃ (Z : Grid E a b) (g : X ⟶ Z),
      (∀ r s, Nonempty ((gap r s).obj Z ≅ z)) ∧ IsSplitMono g := by
  obtain ⟨Z, hZ⟩ := exists_obj_gap (a := a) (b := b) fun _ _ => z
  obtain ⟨g, hg⟩ := exists_hom_gap fun r s => i r s ≫ (hZ r s).some.inv
  obtain ⟨p, hp⟩ := exists_hom_gap fun r s => (hZ r s).some.hom ≫ retraction (i r s)
  refine ⟨Z, g, hZ, IsSplitMono.mk' ⟨p, hom_ext_gap fun r s => ?_⟩⟩
  exact ((gap r s).map_comp g p).trans ((congrArg₂ (fun u v => u ≫ v) (hg r s) (hp r s)).trans
    ((by simp : (i r s ≫ (hZ r s).some.inv) ≫ (hZ r s).some.hom ≫ retraction (i r s) =
      𝟙 ((gap r s).obj X)).trans ((gap r s).map_id X).symm))

end Grid

namespace gridDiagram

variable {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} {x y : ((gridDiagram E).obj k : Cat)}

/-- Operators keep the arrows split monomorphisms. -/
theorem isSplitMono_map (f : k ⟶ k') (hx : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono (x.of.map l))
    ⦃t t' : Fin ((k'.unop 2).len + 1)⦄ (l : t ⟶ t') :
    IsSplitMono ((((gridDiagram E).map f).toFunctor.obj x).of.map l) :=
  have := hx ((f.unop 2).toOrderHom.monotone.functor.map l)
  inferInstanceAs (IsSplitMono ((Grid.restrict (f.unop 0) (f.unop 1)).map
    (x.of.map ((f.unop 2).toOrderHom.monotone.functor.map l))))

/-- Isomorphic diagrams both have split monomorphisms as arrows. -/
theorem isSplitMono_of_hom (f : x ⟶ y) (hx : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono (x.of.map l))
    ⦃t t' : Fin ((k.unop 2).len + 1)⦄ (l : t ⟶ t') : IsSplitMono (y.of.map l) := by
  have := hx l
  rw [show y.of.map l = f.iso.inv.app t ≫ x.of.map l ≫ f.iso.hom.app t' by simp]
  infer_instance

/-- Into a diagram whose arrows are split monomorphisms, morphisms that agree on the unit squares
of the last position agree. -/
theorem hom_ext_last {f g : x ⟶ y} (hy : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono (y.of.map l))
    (h : ∀ r s, (gap r s (Fin.last _)).map f = (gap r s (Fin.last _)).map g) : f = g := by
  refine Core.hom_ext (NatTrans.ext (funext fun t => ?_))
  have := hy (homOfLE (Fin.le_last t))
  rw [← cancel_mono (y.of.map (homOfLE (Fin.le_last t))), ← f.iso.hom.naturality,
    ← g.iso.hom.naturality, Grid.hom_ext_gap (f := f.iso.hom.app (Fin.last _))
      (g := g.iso.hom.app (Fin.last _)) h]

/-- In a level without steps in the last direction, diagrams with isomorphic grids are
isomorphic. -/
theorem nonempty_hom_of_iso (hk : (k.unop 2).len = 0) (e : x.of.obj 0 ≅ y.of.obj 0) :
    Nonempty (x ⟶ y) := by
  have h0 : ∀ t : Fin ((k.unop 2).len + 1), t = 0 := fun t => Fin.ext (by omega)
  exact ⟨⟨ComposableArrows.isoMk
    (fun t => x.of.mapIso (eqToIso (h0 t)) ≪≫ e ≪≫ y.of.mapIso (eqToIso (h0 t).symm))
    fun t ht => absurd ht (by omega)⟩⟩

end gridDiagram

section Enlargement

variable {C : Type} [SmallCategory C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **Every grid is the first position of a diagram in the enlargement whose arrows are split
monomorphisms and which carries one object on all unit squares afterwards.** -/
theorem gridDiagram.exists_monochrome (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (y : Grid C (k.unop 0) (k.unop 1)) :
    ∃ (z : Enlargement C) (x : ((gridDiagram (Enlargement C)).obj k : Cat)),
      Nonempty (x.of.obj 0 ≅ (Grid.map (Enlargement.incl C)).obj y) ∧
        (∀ r s (t : Fin (k.unop 2).len),
          Nonempty ((gridDiagram.gap r s t.succ).obj x ≅ z)) ∧
          ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono (x.of.map l) := by
  obtain ⟨z, i, p, hip⟩ := Enlargement.exists_splitMonos
    fun rs : Fin (k.unop 0).len × Fin (k.unop 1).len => (Grid.gap rs.1 rs.2).obj y
  obtain ⟨Z, g, hZ, hg⟩ := @Grid.exists_splitMono_gap (Enlargement C) _ _ _ _ _
    ((Grid.map (Enlargement.incl C)).obj y) z (fun r s => i (r, s))
    fun r s => IsSplitMono.mk' ⟨p (r, s), hip (r, s)⟩
  let q : Fin ((k.unop 2).len + 1) →o Fin 2 :=
    { toFun := Fin.cases 0 fun _ => 1
      monotone' := fun t t' h => by
        cases t using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ t => cases t' using Fin.cases with
          | zero => exact absurd h (not_le.2 (Fin.succ_pos t))
          | succ t' => exact le_rfl }
  refine ⟨z, Core.mk (q.monotone.functor ⋙ ComposableArrows.mk₁ g), ⟨Iso.refl _⟩,
    fun r s t => ⟨(hZ r s).some⟩, fun t t' l => ?_⟩
  have : ∀ (a b : Fin 2) (l : a ⟶ b), IsSplitMono ((ComposableArrows.mk₁ g).map l) := by
    intro a b l
    fin_cases a <;> fin_cases b
    · exact inferInstanceAs (IsSplitMono (𝟙 _))
    · exact hg
    · exact absurd (leOfHom l) (by decide)
    · exact inferInstanceAs (IsSplitMono (𝟙 _))
  exact this _ _ (q.monotone.functor.map l)

end Enlargement

end HigherFusion
