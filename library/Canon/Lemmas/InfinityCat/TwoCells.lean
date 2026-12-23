import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.SSet.EdgeExtension.Basic
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Homotopies as 2-cells of the homotopy 2-category of quasicategories

Mathlib's strict bicategory of quasicategories has as 2-cells the morphisms of the homotopy
categories of the simplicial sets of functors.  A map `X ⊗ Δ[1] ⟶ Y` between quasicategories gives
such a 2-cell, every 2-cell is of this form, a composite is witnessed by a map out of the prism,
and whiskering is composition with the functor.

## Main results

* `InfinityCat.TwoCells.twoCell`: the 2-cell of a homotopy.
* `InfinityCat.TwoCells.exists_twoCell_eq`: every 2-cell is one.
* `InfinityCat.TwoCells.twoCell_comp_twoCell_iff`: composites are witnessed by prisms.
* `InfinityCat.TwoCells.isIso_twoCell`: a homotopy with invertible components gives an invertible
  2-cell.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

namespace TwoCells

section HomotopyCategory

variable {E : SSet.{u}} [Quasicategory E]

open Truncated in
/-- Every morphism of the homotopy category of a quasicategory is the class of an edge. -/
theorem exists_homMk_eq {x y : E _⦋0⦌}
    (m : HomotopyCategory.mk (V := (truncation 2).obj E) x ⟶ HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, HomotopyCategory.homMk e.toTruncated = m := by
  have := quasicategory₂_truncation (E := E)
  let W : MorphismProperty ((truncation 2).obj E).HomotopyCategory := fun a b f =>
    ∃ e : Truncated.Edge (X := (truncation 2).obj E) a.as.as b.as.as, HomotopyCategory.homMk e = f
  have : W.IsMultiplicative :=
    { id_mem := fun a => ⟨Truncated.Edge.id _, HomotopyCategory.homMk_id _⟩
      comp_mem := fun {a b c} f g ⟨e, he⟩ ⟨e', he'⟩ => by
        subst he he'
        obtain ⟨⟨e'', s⟩⟩ := Truncated.Quasicategory₂.fill21 e e'
        exact ⟨e'', (HomotopyCategory.homMk_comp_homMk s).symm⟩ }
  have hW : W = ⊤ := HomotopyCategory.morphismProperty_eq_top fun e => ⟨e, rfl⟩
  exact (hW.symm.le m trivial : W m)

open Truncated in
/-- Two edges of a quasicategory compose to a third in the homotopy category exactly when a
`2`-simplex exhibits it. -/
theorem nonempty_compStruct_iff {x y z : E _⦋0⦌} (f : SSet.Edge x y) (g : SSet.Edge y z)
    (h : SSet.Edge x z) :
    Nonempty (SSet.Edge.CompStruct f g h) ↔
      HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
        HomotopyCategory.homMk h.toTruncated := by
  refine ⟨fun ⟨s⟩ => HomotopyCategory.homMk_comp_homMk s.toTruncated, fun e => ?_⟩
  have := quasicategory₂_truncation (E := E)
  let Φ : ((truncation 2).obj E).HomotopyCategory ⥤
      HomotopyCategory₂ ((truncation 2).obj E) :=
    HomotopyCategory.lift HomotopyCategory₂.mk (fun f => HomotopyCategory₂.homMk f)
      (fun _ => rfl) (fun s => s.homotopyCategory₂_fac)
  have hm : ∀ {a b : E _⦋0⦌} (d : SSet.Edge a b),
      Φ.map (HomotopyCategory.homMk d.toTruncated) = HomotopyCategory₂.homMk d.toTruncated :=
    fun d => HomotopyCategory.lift_map_homMk _ _ _ _ d.toTruncated
  have e' : HomotopyCategory₂.homMk f.toTruncated ≫ HomotopyCategory₂.homMk g.toTruncated =
      HomotopyCategory₂.homMk h.toTruncated :=
    (congrArg₂ (· ≫ ·) (hm f).symm (hm g).symm).trans
      ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map e).trans (hm h)))
  exact ⟨.ofTruncated (.ofHomotopyCategory₂Fac e')⟩

open Truncated in
omit [Quasicategory E] in
/-- Conjugating the class of an edge by equalities of vertices gives the class of the same
simplex. -/
theorem eqToHom_homMk_eqToHom {x₀ x₁ y₀ y₁ : E _⦋0⦌}
    (e : Truncated.Edge (X := (truncation 2).obj E) x₀ x₁)
    (e' : Truncated.Edge (X := (truncation 2).obj E) y₀ y₁) (h : e.edge = e'.edge)
    (h₀ : HomotopyCategory.mk (V := (truncation 2).obj E) y₀ = HomotopyCategory.mk x₀)
    (h₁ : HomotopyCategory.mk (V := (truncation 2).obj E) x₁ = HomotopyCategory.mk y₁) :
    eqToHom h₀ ≫ HomotopyCategory.homMk e ≫ eqToHom h₁ = HomotopyCategory.homMk e' := by
  obtain rfl : y₀ = x₀ := e'.src_eq.symm.trans ((congrArg _ h.symm).trans e.src_eq)
  obtain rfl : x₁ = y₁ := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Truncated.Edge.ext h
  simp

end HomotopyCategory

variable {X Y Z : SSet.{u}}

/-- The simplex of the simplicial set of maps that corresponds to a map out of `X ⊗ Δ[n]`. -/
def funSimplex {n : ℕ} (h : X ⊗ Δ[n] ⟶ Y) : (sHom X Y) _⦋n⦌ where
  app d f := ↾fun x => h.app d (x, stdSimplex.objEquiv.symm f.unop)
  naturality {c d} φ a := by
    ext x
    exact NatTrans.naturality_apply h φ ((x, stdSimplex.objEquiv.symm a.unop) : X.obj c × (Δ[n] : SSet.{u}).obj c)

/-- Every simplex of the simplicial set of maps corresponds to a map out of `X ⊗ Δ[n]`. -/
theorem exists_funSimplex_eq {n : ℕ} (s : (sHom X Y) _⦋n⦌) :
    ∃ h : X ⊗ Δ[n] ⟶ Y, funSimplex h = s := by
  refine ⟨{ app := fun d => ↾fun p => s.app d (stdSimplex.objEquiv p.2).op p.1
            naturality := fun c d φ => by
              ext p
              exact ConcreteCategory.congr_hom
                (s.naturality φ (stdSimplex.objEquiv p.2).op) p.1 }, ?_⟩
  apply Functor.functorHom_ext
  intro d f
  rfl

/-- A map out of `X ⊗ Δ[n]` is determined by its simplex. -/
theorem funSimplex_injective {n : ℕ} :
    Function.Injective (funSimplex : (X ⊗ Δ[n] ⟶ Y) → _) := by
  intro h h' e
  ext d p
  exact ConcreteCategory.congr_hom
    (Functor.HomObj.congr_app e d (stdSimplex.objEquiv p.2).op) p.1

/-- A face of the simplex of a map is the simplex of its restriction. -/
theorem δ_funSimplex {n : ℕ} (i : Fin (n + 2)) (h : X ⊗ Δ[n + 1] ⟶ Y) :
    (sHom X Y).δ i (funSimplex h) = funSimplex ((X ◁ stdSimplex.δ i) ≫ h) := by
  apply Functor.functorHom_ext
  intro d f
  rfl

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCat (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D D' : SSet.QCat.{u}}

instance quasicategory_sHom (C D : SSet.QCat.{u}) : Quasicategory (sHom C.obj D.obj) :=
  haveI := D.property
  inferInstanceAs (Quasicategory ((ihom C.obj).obj D.obj))

/-- The vertex of the simplicial set of maps of a functor. -/
abbrev vertex (f : C ⟶ D) : (sHom C.obj D.obj) _⦋0⦌ :=
  (CatEnrichedOrdinary.homEquiv f).as.as

/-- The vertex of a functor is the simplex of its composite with the projection. -/
theorem vertex_eq (f : C ⟶ D) : vertex f = funSimplex (fst C.obj Δ[0] ≫ f.hom) := rfl

/-- The edge of the simplicial set of maps of a homotopy. -/
def edgeOf {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) : SSet.Edge (vertex f) (vertex g) :=
  SSet.Edge.mk (funSimplex h)
    ((δ_funSimplex 1 h).trans (congrArg funSimplex
      (show (C.obj ◁ stdSimplex.δ 1) ≫ h = fst C.obj Δ[0] ≫ f.hom by
        rw [← h₀, ← Category.assoc]
        refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
        ext ⟨⟨d⟩⟩ p i
        exact congrArg (fun j => ((1 : Fin 2).succAbove j).val)
          (Subsingleton.elim (α := Fin 1) _ 0))))
    ((δ_funSimplex 0 h).trans (congrArg funSimplex
      (show (C.obj ◁ stdSimplex.δ 0) ≫ h = fst C.obj Δ[0] ≫ g.hom by
        rw [← h₁, ← Category.assoc]
        refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
        ext ⟨⟨d⟩⟩ p i
        exact congrArg (fun j => ((0 : Fin 2).succAbove j).val)
          (Subsingleton.elim (α := Fin 1) _ 0))))

/-- The 2-cell of a homotopy. -/
def twoCell {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) : f ⟶ g :=
  CatEnrichedOrdinary.Hom.mk (Truncated.HomotopyCategory.homMk (edgeOf h h₀ h₁).toTruncated)

/-- Every 2-cell is the 2-cell of a homotopy. -/
theorem exists_twoCell_eq {f g : C ⟶ D} (m : f ⟶ g) :
    ∃ h h₀ h₁, twoCell (f := f) (g := g) h h₀ h₁ = m := by
  obtain ⟨e, he⟩ := exists_homMk_eq (E := sHom C.obj D.obj) (x := vertex f) (y := vertex g)
    (CatEnrichedOrdinary.Hom.base m)
  obtain ⟨h, hh⟩ := exists_funSimplex_eq e.edge
  have key : ∀ (i : Fin 2) (k : C ⟶ D), (sHom C.obj D.obj).δ i e.edge = vertex k →
      (C.obj ◁ stdSimplex.δ i) ≫ h = fst C.obj Δ[0] ≫ k.hom := fun i k hk =>
    funSimplex_injective ((δ_funSimplex i h).symm.trans (by rw [hh]; exact hk))
  have h₀ : ι₀ ≫ h = f.hom := by
    have e₀ : CartesianMonoidalCategory.lift (𝟙 C.obj)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (C.obj ◁ stdSimplex.δ (1 : Fin 2)) = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨d⟩⟩ p i
      rfl
    rw [← e₀, Category.assoc, key 1 f e.src_eq, lift_fst_assoc, Category.id_comp]
  have h₁ : ι₁ ≫ h = g.hom := by
    have e₁ : CartesianMonoidalCategory.lift (𝟙 C.obj)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (C.obj ◁ stdSimplex.δ (0 : Fin 2)) = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨d⟩⟩ p i
      rfl
    rw [← e₁, Category.assoc, key 0 g e.tgt_eq, lift_fst_assoc, Category.id_comp]
  refine ⟨h, h₀, h₁, CatEnrichedOrdinary.Hom.ext _ _ ?_⟩
  rw [← he]
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext hh : (edgeOf h h₀ h₁).toTruncated = e.toTruncated)

/-- The composite of the 2-cells of two homotopies is the 2-cell of a third exactly when a map
out of the prism has the three of them as faces. -/
theorem twoCell_comp_twoCell_iff {f g k : C ⟶ D} (a b c : C.obj ⊗ Δ[1] ⟶ D.obj)
    (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom) (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = k.hom)
    (c₀ : ι₀ ≫ c = f.hom) (c₁ : ι₁ ≫ c = k.hom) :
    twoCell a a₀ a₁ ≫ twoCell b b₀ b₁ = twoCell c c₀ c₁ ↔
      ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, (C.obj ◁ stdSimplex.δ 2) ≫ σ = a ∧
        (C.obj ◁ stdSimplex.δ 0) ≫ σ = b ∧ (C.obj ◁ stdSimplex.δ 1) ≫ σ = c := by
  refine (Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (nonempty_compStruct_iff (edgeOf a a₀ a₁) (edgeOf b b₀ b₁) (edgeOf c c₀ c₁)).symm).trans
      ⟨fun ⟨s⟩ => ?_, fun ⟨σ, h₂, h₀, h₁⟩ => ?_⟩
  · exact congrArg CatEnrichedOrdinary.Hom.base h
  · exact CatEnrichedOrdinary.Hom.ext _ _ h
  · obtain ⟨σ, hσ⟩ := exists_funSimplex_eq s.simplex
    exact ⟨σ, funSimplex_injective ((δ_funSimplex 2 σ).symm.trans (hσ ▸ s.d₂)),
      funSimplex_injective ((δ_funSimplex 0 σ).symm.trans (hσ ▸ s.d₀)),
      funSimplex_injective ((δ_funSimplex 1 σ).symm.trans (hσ ▸ s.d₁))⟩
  · exact ⟨SSet.Edge.CompStruct.mk (funSimplex σ)
      ((δ_funSimplex 2 σ).trans (congrArg funSimplex h₂))
      ((δ_funSimplex 0 σ).trans (congrArg funSimplex h₀))
      ((δ_funSimplex 1 σ).trans (congrArg funSimplex h₁))⟩

/-- The 2-cell of the constant homotopy is the identity. -/
theorem twoCell_fst (f : C ⟶ D) (h₀ : ι₀ ≫ fst C.obj Δ[1] ≫ f.hom = f.hom)
    (h₁ : ι₁ ≫ fst C.obj Δ[1] ≫ f.hom = f.hom) :
    twoCell (fst C.obj Δ[1] ≫ f.hom) h₀ h₁ = 𝟙 f := by
  apply CatEnrichedOrdinary.Hom.ext
  refine Eq.trans (congrArg (fun d => Truncated.HomotopyCategory.homMk d) ?_)
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj (sHom C.obj D.obj)) (vertex f))
  refine Truncated.Edge.ext ?_
  apply Functor.functorHom_ext
  intro d p
  rfl

/-- Whiskering on the right with a functor composes the homotopy with it. -/
theorem twoCell_whiskerRight {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) (k : D ⟶ D') (h₀' : ι₀ ≫ h ≫ k.hom = (f ≫ k).hom)
    (h₁' : ι₁ ≫ h ≫ k.hom = (g ≫ k).hom) :
    Bicategory.whiskerRight (twoCell h h₀ h₁) k = twoCell (h ≫ k.hom) h₀' h₁' := by
  apply CatEnrichedOrdinary.Hom.ext
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  apply Functor.functorHom_ext
  intro d p
  rfl

/-- Whiskering on the left with a functor restricts the homotopy along it. -/
theorem whiskerLeft_twoCell {f g : D ⟶ D'} (h : D.obj ⊗ Δ[1] ⟶ D'.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) (k : C ⟶ D)
    (h₀' : ι₀ ≫ (k.hom ▷ Δ[1]) ≫ h = (k ≫ f).hom)
    (h₁' : ι₁ ≫ (k.hom ▷ Δ[1]) ≫ h = (k ≫ g).hom) :
    Bicategory.whiskerLeft k (twoCell h h₀ h₁) = twoCell ((k.hom ▷ Δ[1]) ≫ h) h₀' h₁' := by
  apply CatEnrichedOrdinary.Hom.ext
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  apply Functor.functorHom_ext
  intro d p
  rfl

/-- A 2-cell of a homotopy followed by an equality is the 2-cell of the same homotopy. -/
theorem twoCell_comp_eqToHom {f g g' : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (e : g = g') (h₁' : ι₁ ≫ h = g'.hom) :
    twoCell h h₀ h₁ ≫ eqToHom e = twoCell h h₀ h₁' := by
  subst e
  exact Category.comp_id _

/-- An equality followed by a 2-cell of a homotopy is the 2-cell of the same homotopy. -/
theorem eqToHom_comp_twoCell {f f' g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (e : f' = f) (h₀' : ι₀ ≫ h = f'.hom) :
    eqToHom e ≫ twoCell h h₀ h₁ = twoCell h h₀' h₁ := by
  subst e
  exact Category.id_comp _

/-- Two composable 2-cells of homotopies joined by an equality compose to an equality exactly
when the homotopies, read between the equal functors, compose to the identity. -/
theorem twoCell_eqToHom_twoCell_iff {f x y g k : C ⟶ D} {a b : C.obj ⊗ Δ[1] ⟶ D.obj}
    (ef : f = k) (ex : x = y) (eg : g = k) (p₀ : ι₀ ≫ a = f.hom) (p₁ : ι₁ ≫ a = x.hom)
    (q₀ : ι₀ ≫ b = y.hom) (q₁ : ι₁ ≫ b = g.hom) {z : C ⟶ D} (a₀ : ι₀ ≫ a = k.hom)
    (a₁ : ι₁ ≫ a = z.hom) (b₀ : ι₀ ≫ b = z.hom) (b₁ : ι₁ ≫ b = k.hom) :
    twoCell a p₀ p₁ ≫ eqToHom ex ≫ twoCell b q₀ q₁ = eqToHom (ef.trans eg.symm) ↔
      twoCell a a₀ a₁ ≫ twoCell b b₀ b₁ = 𝟙 k := by
  subst ef ex eg
  obtain rfl : z = x := ObjectProperty.hom_ext _ (a₁.symm.trans p₁)
  rw [eqToHom_refl, Category.id_comp]
  exact Iff.rfl

/-- A zigzag of a unit and a counit, for the left adjoint, is the identity exactly when a map out
of the prism has their whiskerings and the constant homotopy as faces. -/
theorem leftZigzag_twoCell_iff {F : C ⟶ D} {G : D ⟶ C} (u : C.obj ⊗ Δ[1] ⟶ C.obj)
    (c : D.obj ⊗ Δ[1] ⟶ D.obj) (u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom)
    (u₁ : ι₁ ≫ u = (F ≫ G).hom) (c₀ : ι₀ ≫ c = (G ≫ F).hom)
    (c₁ : ι₁ ≫ c = (𝟙 D : D ⟶ D).hom) :
    Bicategory.leftZigzag (twoCell u u₀ u₁) (twoCell c c₀ c₁) =
        (Bicategory.leftUnitor F).hom ≫ (Bicategory.rightUnitor F).inv ↔
      ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, (C.obj ◁ stdSimplex.δ 2) ≫ σ = u ≫ F.hom ∧
        (C.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ c ∧
        (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ F.hom := by
  have a₀ : ι₀ ≫ u ≫ F.hom = F.hom := by rw [← Category.assoc, u₀]; exact Category.id_comp _
  have a₁ : ι₁ ≫ u ≫ F.hom = ((F ≫ G) ≫ F : C ⟶ D).hom := by rw [← Category.assoc, u₁]; rfl
  have b₀ : ι₀ ≫ (F.hom ▷ Δ[1]) ≫ c = ((F ≫ G) ≫ F : C ⟶ D).hom := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, c₀]; rfl
  have b₁ : ι₁ ≫ (F.hom ▷ Δ[1]) ≫ c = F.hom := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, c₁]; exact Category.comp_id _
  rw [← twoCell_comp_twoCell_iff (f := F) (g := (F ≫ G) ≫ F) (k := F) _ _ _ a₀ a₁ b₀ b₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _), twoCell_fst F]
  dsimp only [Bicategory.leftZigzag, bicategoricalComp]
  rw [twoCell_whiskerRight u u₀ u₁ F (by rw [← Category.assoc, u₀]; rfl) a₁,
    whiskerLeft_twoCell c c₀ c₁ F (by rw [← Category.assoc, ι₀_comp, Category.assoc, c₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, c₁]; rfl)  ]
  refine Iff.trans (Iff.of_eq (congrArg₂ (· = ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)) ?_))
    (twoCell_eqToHom_twoCell_iff (Category.id_comp F) (Category.assoc F G F).symm
    (Category.comp_id F) _ _ _ _ a₀ a₁ b₀ b₁)
  · exact (congrArg₂ (· ≫ ·) (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F G F))
      (Bicategory.id_whiskerRight F (G ≫ F))).trans (Category.comp_id _)
  · exact (congrArg₂ (· ≫ ·) (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso F))
      (congrArg Iso.inv (Bicategory.Strict.rightUnitor_eqToIso F))).trans
      (eqToHom_trans (Category.id_comp F) (Category.comp_id F).symm)

/-- A zigzag of a unit and a counit, for the right adjoint, is the identity exactly when a map out
of the prism has their whiskerings and the constant homotopy as faces. -/
theorem rightZigzag_twoCell_iff {F : C ⟶ D} {G : D ⟶ C} (u : C.obj ⊗ Δ[1] ⟶ C.obj)
    (c : D.obj ⊗ Δ[1] ⟶ D.obj) (u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom)
    (u₁ : ι₁ ≫ u = (F ≫ G).hom) (c₀ : ι₀ ≫ c = (G ≫ F).hom)
    (c₁ : ι₁ ≫ c = (𝟙 D : D ⟶ D).hom) :
    Bicategory.rightZigzag (twoCell u u₀ u₁) (twoCell c c₀ c₁) =
        (Bicategory.rightUnitor G).hom ≫ (Bicategory.leftUnitor G).inv ↔
      ∃ τ : D.obj ⊗ Δ[2] ⟶ C.obj, (D.obj ◁ stdSimplex.δ 2) ≫ τ = (G.hom ▷ Δ[1]) ≫ u ∧
        (D.obj ◁ stdSimplex.δ 0) ≫ τ = c ≫ G.hom ∧
        (D.obj ◁ stdSimplex.δ 1) ≫ τ = fst D.obj Δ[1] ≫ G.hom := by
  have a₀ : ι₀ ≫ (G.hom ▷ Δ[1]) ≫ u = G.hom := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, u₀]; exact Category.comp_id _
  have a₁ : ι₁ ≫ (G.hom ▷ Δ[1]) ≫ u = ((G ≫ F) ≫ G : D ⟶ C).hom := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, u₁]; rfl
  have b₀ : ι₀ ≫ c ≫ G.hom = ((G ≫ F) ≫ G : D ⟶ C).hom := by rw [← Category.assoc, c₀]; rfl
  have b₁ : ι₁ ≫ c ≫ G.hom = G.hom := by rw [← Category.assoc, c₁]; exact Category.id_comp _
  rw [← twoCell_comp_twoCell_iff (f := G) (g := (G ≫ F) ≫ G) (k := G) _ _ _ a₀ a₁ b₀ b₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _), twoCell_fst G]
  dsimp only [Bicategory.rightZigzag, bicategoricalComp]
  rw [whiskerLeft_twoCell u u₀ u₁ G (by rw [← Category.assoc, ι₀_comp, Category.assoc, u₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, u₁]; rfl),
    twoCell_whiskerRight c c₀ c₁ G b₀ (by rw [← Category.assoc, c₁]; rfl)  ]
  refine Iff.trans (Iff.of_eq (congrArg₂ (· = ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)) ?_))
    (twoCell_eqToHom_twoCell_iff (Category.comp_id G) (Category.assoc G F G)
    (Category.id_comp G) _ _ _ _ a₀ a₁ b₀ b₁)
  · exact (congrArg₂ (· ≫ ·) (Bicategory.id_whiskerRight G (F ≫ G))
      (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F G))).trans (Category.id_comp _)
  · exact (congrArg₂ (· ≫ ·) (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso G))
      (congrArg Iso.inv (Bicategory.Strict.leftUnitor_eqToIso G))).trans
      (eqToHom_trans (Category.comp_id G) (Category.id_comp G).symm)

/-- The component of a homotopy at a vertex is the value at that vertex and the interval. -/
theorem component_eq_app (h : X ⊗ Δ[1] ⟶ Y) (k : X _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) =
      h.app (op ⦋1⦌) (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k,
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := rfl

/-- The component edge of a homotopy at a vertex, from the value of the one end to that of the
other. -/
def componentEdge {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) (k : C.obj _⦋0⦌) : SSet.Edge (f.hom.app _ k) (g.hom.app _ k) :=
  SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))
    ((δ_one_component _ _).trans (by rw [h₀]))
    ((δ_zero_component _ _).trans (by rw [h₁]))

/-- The component at a vertex of the constant homotopy is the degenerate edge. -/
theorem componentEdge_fst (f : C ⟶ D) (k : C.obj _⦋0⦌)
    (h₀ : ι₀ ≫ fst C.obj Δ[1] ≫ f.hom = f.hom) (h₁ : ι₁ ≫ fst C.obj Δ[1] ≫ f.hom = f.hom) :
    componentEdge (fst C.obj Δ[1] ≫ f.hom) h₀ h₁ k = SSet.Edge.id (f.hom.app _ k) :=
  SSet.Edge.ext (component_fst_comp f.hom k)

/-- A prism restricts at a vertex to a `2`-simplex on the component edges of its sides. -/
theorem nonempty_compStruct_componentEdge {f g j : C ⟶ D} {a b c : C.obj ⊗ Δ[1] ⟶ D.obj}
    {a₀ : ι₀ ≫ a = f.hom} {a₁ : ι₁ ≫ a = g.hom} {b₀ : ι₀ ≫ b = g.hom} {b₁ : ι₁ ≫ b = j.hom}
    {c₀ : ι₀ ≫ c = f.hom} {c₁ : ι₁ ≫ c = j.hom} {σ : C.obj ⊗ Δ[2] ⟶ D.obj}
    (h₂ : (C.obj ◁ stdSimplex.δ 2) ≫ σ = a) (h₀ : (C.obj ◁ stdSimplex.δ 0) ≫ σ = b)
    (h₁ : (C.obj ◁ stdSimplex.δ 1) ≫ σ = c) (k : C.obj _⦋0⦌) :
    Nonempty (SSet.Edge.CompStruct (componentEdge a a₀ a₁ k) (componentEdge b b₀ b₁ k)
      (componentEdge c c₀ c₁ k)) := by
  have face : ∀ (i : Fin 3) (d : C.obj ⊗ Δ[1] ⟶ D.obj), (C.obj ◁ stdSimplex.δ i) ≫ σ = d →
      D.obj.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ d) := fun i d hd => by
    refine (yonedaEquiv_δ_comp i _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← hd, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (lift_const_comp_whiskerLeft_δ k i).symm
  exact ⟨SSet.Edge.CompStruct.mk _ (face 2 a h₂) (face 0 b h₀) (face 1 c h₁)⟩

/-- A homotopy is an invertible transformation exactly when the classes of its component edges
are isomorphisms of the homotopy category. -/
theorem isInvertibleTransformation_iff_isIso {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) :
    InfinityCat.IsInvertibleTransformation h ↔ ∀ k, IsIso
      (Truncated.HomotopyCategory.homMk (componentEdge h h₀ h₁ k).toTruncated) := by
  have := D.property
  refine ⟨fun hh k => ?_, fun hh k => ?_⟩
  · obtain ⟨g', l', ⟨s⟩, ⟨t⟩⟩ :=
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := componentEdge h h₀ h₁ k) rfl (hh k)
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (SSet.isInvertibleEdge_of_left_right _ s t)
  · obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ (hh k)
    exact isInvertibleEdge_of_edge_eq (f := componentEdge h h₀ h₁ k) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A homotopy between functors of quasicategories with invertible components has a left inverse
up to a prism, again with invertible components. -/
theorem exists_twoCell_comp_eq_id {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) (hh : InfinityCat.IsInvertibleTransformation h) :
    ∃ h' h'₀ h'₁, twoCell (f := g) (g := f) h' h'₀ h'₁ ≫ twoCell h h₀ h₁ = 𝟙 g ∧
      InfinityCat.IsInvertibleTransformation h' := by
  have := D.property
  have two : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  let A : (C.obj ⊗ Δ[1] : SSet.{u}).Subcomplex := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage
    (snd C.obj Δ[1])
  have hmemA : ∀ {m} (q : (C.obj ⊗ Δ[1] : SSet.{u}).obj m), q ∈ A.obj m ↔
      (∀ l, stdSimplex.asOrderHom q.2 l = 0) ∨ ∀ l, stdSimplex.asOrderHom q.2 l = 1 := by
    intro m q
    change ¬ Function.Surjective (stdSimplex.asOrderHom q.2) ↔ _
    constructor
    · intro hs
      by_contra hc
      push Not at hc
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
      refine hs fun y => ?_
      fin_cases y
      · exact ⟨b, (two _).resolve_right hb⟩
      · exact ⟨a, (two _).resolve_left ha⟩
    · rintro (hc | hc) hs
      · obtain ⟨a, ha⟩ := hs 1
        exact absurd ((hc a).symm.trans ha) (by decide)
      · obtain ⟨a, ha⟩ := hs 0
        exact absurd ((hc a).symm.trans ha) (by decide)
  let U := Subcomplex.unionProd Λ[1, 1] A
  have hmem : ∀ {m} (x : (Δ[1] ⊗ (C.obj ⊗ Δ[1]) : SSet.{u}).obj m), x ∈ U.obj m ↔
      x.2 ∈ A.obj m ∨ ∀ l, stdSimplex.asOrderHom x.1 l = 1 := by
    intro m x
    refine (Subcomplex.mem_unionProd_iff _ _ x).trans (or_congr Iff.rfl ?_)
    rw [mem_horn_iff]
    refine ⟨fun hs l => ?_, fun hs hu => ?_⟩
    · by_contra hl
      refine hs (Set.eq_univ_of_forall fun y => ?_)
      by_cases hy : y = 1
      · exact Or.inr hy
      · exact Or.inl ⟨l, by omega⟩
    · rcases (hu ▸ Set.mem_univ 0 :
        (0 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom x.1) ∪ {1}) with ⟨l, hl⟩ | h'
      · exact absurd ((hs l).symm.trans hl) (by decide)
      · exact absurd h' (by decide)
  have hone : ∀ {m} (c : C.obj.obj m) (s : (Δ[1] : SSet.{u}).obj m),
      (∀ l, stdSimplex.asOrderHom s l = 1) → h.app m (c, s) = g.hom.app m c := by
    intro m c s hs
    have e : (c, s) = (ι₁ (X := C.obj)).app m c :=
      Prod.ext rfl (stdSimplex.ext _ _ fun l => (hs l).trans rfl)
    rw [e, ← h₁]
    rfl
  let G : (U : SSet.{u}) ⟶ D.obj :=
    { app := fun m => ↾fun x => if ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1
        then h.app m (x.1.2.1, x.1.1) else g.hom.app m x.1.2.1
      naturality := fun m m' θ => by
        ext x
        change (if ∀ l, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ x.1.2.2) l = 1
            then h.app m' (C.obj.map θ x.1.2.1, (Δ[1] : SSet.{u}).map θ x.1.1)
            else g.hom.app m' (C.obj.map θ x.1.2.1)) =
          D.obj.map θ (if ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1
            then h.app m (x.1.2.1, x.1.1) else g.hom.app m x.1.2.1)
        by_cases ht : ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1
        · rw [if_pos ht]
          refine (if_pos fun l => ht _).trans ?_
          exact NatTrans.naturality_apply h θ
            ((x.1.2.1, x.1.1) : C.obj.obj m × (Δ[1] : SSet.{u}).obj m)
        · rw [if_neg ht]
          refine Eq.trans ?_ (NatTrans.naturality_apply g.hom θ x.1.2.1)
          split_ifs with ht'
          · refine hone _ _ ?_
            rcases (hmem x.1).1 x.2 with hA | hs
            · rcases (hmemA x.1.2).1 hA with h0 | h1
              · exact absurd ((h0 _).symm.trans (ht' 0)) (by decide)
              · exact absurd h1 ht
            · exact fun l => hs _
          · rfl }
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension (K := D.obj) (A := A)
    (fun w => (hmemA w).2 (by
      have e : ∀ l, l = (0 : Fin 1) := fun l => Subsingleton.elim _ _
      by_cases hw : stdSimplex.asOrderHom w.2 0 = 0
      · exact Or.inl fun l => (congrArg _ (e l)).trans hw
      · exact Or.inr fun l => (congrArg _ (e l)).trans ((two _).resolve_left hw)))
    G (fun n b hb hbA x hx₀ hx₁ hx₂ => by
      have ht : ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1 := by
        intro l
        rw [hx₂]
        by_contra hl
        refine hbA ((hmemA b).2 (Or.inl fun i => ?_))
        have h₁ : stdSimplex.asOrderHom b.2 i ≤ stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) :=
          (stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)
        have h₂ : stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) ≠ 1 := fun e => hl e
        rw [(two _).resolve_right h₂] at h₁
        exact le_antisymm h₁ (Fin.zero_le _)
      have hid : x.1.1 = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := stdSimplex.ext _ _ fun l => by
        fin_cases l
        exacts [hx₀, hx₁]
      let k : C.obj _⦋0⦌ := C.obj.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.1
      have hc : x.1.2.1 = C.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k := by
        rw [hx₂, ← Functor.map_comp_apply, ← op_comp]
        rfl
      have hG : G.app _ x = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) :=
        (if_pos ht).trans
          ((congrArg (h.app _) (Prod.ext hc hid)).trans (component_eq_app h k).symm)
      obtain ⟨g', l', ⟨s⟩, ⟨t⟩⟩ := hh k
      rw [hG]
      exact SSet.isInvertibleEdge_of_left_right _ s t)
  have value : ∀ {m} (s : (Δ[1] : SSet.{u}).obj m) (q : (C.obj ⊗ Δ[1] : SSet.{u}).obj m)
      (hx : (s, q) ∈ U.obj m), φ.app m (s, q) =
        if ∀ l, stdSimplex.asOrderHom q.2 l = 1 then h.app m (q.1, s) else g.hom.app m q.1 :=
    fun s q hx => ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) ⟨(s, q), hx⟩
  have side₀ : ∀ {m} (s t : (Δ[1] : SSet.{u}).obj m) (c : C.obj.obj m),
      (∀ l, stdSimplex.asOrderHom t l = 0) → φ.app m (s, (c, t)) = g.hom.app m c := by
    intro m s t c ht
    refine (value s (c, t) ((hmem (s, (c, t))).2 (Or.inl ((hmemA _).2 (Or.inl ht))))).trans ?_
    exact if_neg fun ht' => absurd ((ht 0).symm.trans (ht' 0)) (by decide)
  have side₁ : ∀ {m} (s t : (Δ[1] : SSet.{u}).obj m) (c : C.obj.obj m),
      (∀ l, stdSimplex.asOrderHom t l = 1) → φ.app m (s, (c, t)) = h.app m (c, s) := by
    intro m s t c ht
    exact (value s (c, t) ((hmem (s, (c, t))).2 (Or.inl ((hmemA _).2 (Or.inr ht))))).trans
      (if_pos ht)
  have bottom : ∀ {m} (s t : (Δ[1] : SSet.{u}).obj m) (c : C.obj.obj m),
      (∀ l, stdSimplex.asOrderHom s l = 1) → φ.app m (s, (c, t)) = g.hom.app m c := by
    intro m s t c hs
    refine (value s (c, t) ((hmem (s, (c, t))).2 (Or.inr hs))).trans ?_
    split_ifs
    exacts [hone c s hs, rfl]
  let top : C.obj ⊗ Δ[1] ⟶ D.obj :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ
  let diag : C.obj ⊗ Δ[1] ⟶ D.obj := lift (snd C.obj Δ[1]) (𝟙 _) ≫ φ
  have top₀ : ι₀ ≫ top = g.hom := by
    ext m c
    exact side₀ _ _ c fun l => rfl
  have top₁ : ι₁ ≫ top = f.hom := by
    rw [← h₀]
    ext m c
    exact side₁ _ _ c fun l => rfl
  have diag₀ : ι₀ ≫ diag = g.hom := by
    ext m c
    exact side₀ _ _ c fun l => rfl
  have diag₁ : ι₁ ≫ diag = g.hom := by
    ext m c
    exact bottom _ _ c fun l => rfl
  let prism : (Δ[2] ⟶ (Δ[1] : SSet.{u})) → (Δ[2] ⟶ (Δ[1] : SSet.{u})) →
      (C.obj ⊗ Δ[2] ⟶ D.obj) := fun a b =>
    lift (snd _ _ ≫ a) (lift (fst _ _) (snd _ _ ≫ b)) ≫ φ
  have hσ : ∀ (i : Fin 3) (j : Fin 2) (v : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = v) → ∀ l,
        stdSimplex.asOrderHom ((stdSimplex.σ (n := 1) j).app m
          ((stdSimplex.δ (n := 1) i).app m t)) l = v := fun i j v m t hr l => hr _
  have hid : ∀ (i : Fin 3) (j : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = r) →
        (stdSimplex.σ (n := 1) j).app m ((stdSimplex.δ (n := 1) i).app m t) = t :=
    fun i j m t hr => stdSimplex.ext _ _ fun l => hr _
  have e₁ := (twoCell_comp_twoCell_iff (f := g) (g := f) (k := g) top h diag top₀ top₁ h₀ h₁
    diag₀ diag₁).2 ⟨prism (stdSimplex.σ 0) (stdSimplex.σ 1), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (stdSimplex.ext _ _ fun l =>
        hσ 2 0 0 q.2 (by decide) l) (Prod.ext rfl (hid 2 1 q.2 (by decide)))), by
      ext m q
      refine (side₁ _ _ q.1 (hσ 0 1 1 q.2 (by decide))).trans ?_
      exact congrArg (fun t => h.app m (q.1, t)) (hid 0 0 q.2 (by decide)), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (hid 1 0 q.2 (by decide))
        (Prod.ext rfl (hid 1 1 q.2 (by decide))))⟩
  have e₂ := (twoCell_comp_twoCell_iff (f := g) (g := g) (k := g) (fst C.obj Δ[1] ≫ g.hom)
    (fst C.obj Δ[1] ≫ g.hom) diag (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) diag₀ diag₁).2 ⟨prism (stdSimplex.σ 1) (stdSimplex.σ 0), by
      ext m q
      exact side₀ _ _ q.1 (hσ 2 0 0 q.2 (by decide)), by
      ext m q
      exact bottom _ _ q.1 (hσ 0 1 1 q.2 (by decide)), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (hid 1 1 q.2 (by decide))
        (Prod.ext rfl (hid 1 0 q.2 (by decide))))⟩
  rw [twoCell_fst g, Category.id_comp] at e₂
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (twoCell_comp_twoCell_iff (f := g) (g := f) (k := g) top h
    (fst C.obj Δ[1] ≫ g.hom) top₀ top₁ h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
      (e₁.trans (e₂.symm.trans (twoCell_fst g _ _).symm))
  refine ⟨top, top₀, top₁, e₁.trans e₂.symm,
    (isInvertibleTransformation_iff_isIso top top₀ top₁).2 fun k => ?_⟩
  have := (isInvertibleTransformation_iff_isIso h h₀ h₁).1 hh k
  obtain ⟨s⟩ := nonempty_compStruct_componentEdge (a₀ := top₀) (a₁ := top₁) (b₀ := h₀) (b₁ := h₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hσ₂ hσ₀ hσ₁ k
  have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  rw [componentEdge_fst] at e
  exact IsIso.of_isIso_fac_right (e.trans (Truncated.HomotopyCategory.homMk_id _))

/-- A homotopy between functors of quasicategories with invertible components gives an invertible
2-cell of the homotopy 2-category. -/
theorem isIso_twoCell {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) (hh : InfinityCat.IsInvertibleTransformation h) :
    IsIso (twoCell h h₀ h₁) := by
  obtain ⟨h', h'₀, h'₁, e, hh'⟩ := exists_twoCell_comp_eq_id h h₀ h₁ hh
  obtain ⟨h'', h''₀, h''₁, e', -⟩ := exists_twoCell_comp_eq_id h' h'₀ h'₁ hh'
  have : twoCell h'' h''₀ h''₁ = twoCell h h₀ h₁ := by
    rw [← Category.comp_id (twoCell h'' h''₀ h''₁), ← e, ← Category.assoc, e', Category.id_comp]
  exact ⟨twoCell h' h'₀ h'₁, by rw [← this]; exact e', e⟩

/-- A homotopy whose class is an isomorphism of the homotopy 2-category has invertible
components. -/
theorem isInvertibleTransformation_of_isIso_twoCell {f g : C ⟶ D}
    (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom)
    [IsIso (twoCell h h₀ h₁)] : InfinityCat.IsInvertibleTransformation h := by
  obtain ⟨b, b₀, b₁, hb⟩ := exists_twoCell_eq (inv (twoCell h h₀ h₁))
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (twoCell_comp_twoCell_iff h b (fst C.obj Δ[1] ≫ f.hom) h₀ h₁ b₀ b₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [hb, IsIso.hom_inv_id, twoCell_fst])
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := (twoCell_comp_twoCell_iff b h (fst C.obj Δ[1] ≫ g.hom) b₀ b₁ h₀ h₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [hb, IsIso.inv_hom_id, twoCell_fst])
  intro k
  obtain ⟨s⟩ := nonempty_compStruct_componentEdge (a₀ := h₀) (a₁ := h₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hσ₂ hσ₀ hσ₁ k
  obtain ⟨t⟩ := nonempty_compStruct_componentEdge (a₀ := b₀) (a₁ := b₁) (b₀ := h₀) (b₁ := h₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hτ₂ hτ₀ hτ₁ k
  rw [componentEdge_fst] at s t
  exact isInvertibleEdge_of_edge_eq (f := componentEdge h h₀ h₁ k) rfl ⟨_, _, ⟨s⟩, ⟨t⟩⟩

end TwoCells

end InfinityCat
