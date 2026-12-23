import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.HigherCat.SquareLoops

/-!
# Change of the point of a square with contractible sides

The identification of the components of the corner of a square with contractible sides with
classes of loops of the base depends on the chosen point up to conjugation by the class of a path
between two choices.

## Main results

* `HigherCat.π₀LoopClass_squareLoopsEquiv_comp`: conjugation.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Opposite

noncomputable section

namespace HigherCat

variable {A L R M : SSet.{u}} {a : A ⟶ L} {b : A ⟶ R} {f : L ⟶ M} {g : R ⟶ M}

/-- The class of an edge with another name of its end. -/
theorem edgeHom_comp_eqToHom {X : SSet.{u}} {x y y' : X _⦋0⦌} (e : SSet.Edge x y) (h : y = y')
    (h' : hoVertex y = hoVertex y') : edgeHom e ≫ eqToHom h' = edgeHom (e.ofEq rfl h) := by
  subst h
  exact Category.comp_id _

/-- The class of an edge with another name of its start. -/
theorem eqToHom_comp_edgeHom {X : SSet.{u}} {x x' y : X _⦋0⦌} (e : SSet.Edge x' y) (h : x' = x)
    (h' : hoVertex x = hoVertex x') : eqToHom h' ≫ edgeHom e = edgeHom (e.ofEq h rfl) := by
  subst h
  exact Category.id_comp _

/-- The class of the image of a loop among the sides is that of the loop. -/
theorem pathClass_loopsToSides (w : a ≫ f = b ≫ g) (z : Δ[0] ⟶ A)
    (v : (hoPullback (z ≫ a ≫ f) (z ≫ a ≫ f)) _⦋0⦌)
    (hx : (hoPullback.fst f g).app _ ((loopsToSides w z rfl).app _ v) = SSet.yonedaEquiv (z ≫ a))
    (hy : (hoPullback.snd f g).app _ ((loopsToSides w z rfl).app _ v) = SSet.yonedaEquiv (z ≫ b))
    (e : hoVertex (g.app _ (SSet.yonedaEquiv (z ≫ b))) =
      hoVertex (SSet.yonedaEquiv (z ≫ a ≫ f))) :
    pathClass ((loopsToSides w z rfl).app _ v) hx hy ≫ eqToHom e = loopClass v := by
  have h : g.app _ (SSet.yonedaEquiv (z ≫ b)) = SSet.yonedaEquiv (z ≫ a ≫ f) := by
    rw [← SSet.yonedaEquiv_comp, w, Category.assoc]
  refine (edgeHom_comp_eqToHom _ h e).trans (congrArg edgeHom (SSet.Edge.ext ?_))
  change SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm ((loopsToSides w z rfl).app _ v) ≫
      hoPullback.path f g)) =
    SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm v ≫ hoPullback.path _ _))
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, loopsToSides, hoPullback.map_path,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Morphisms of the homotopy category of a weakly contractible Kan complex are unique. -/
theorem hoHom_eq_of_contractible [SSet.KanComplex L] (hL : IsWeakEquivalence (toUnit L))
    {x y : Δ[0] ⟶ L} (α β : hoVertex (SSet.yonedaEquiv x) ⟶ hoVertex (SSet.yonedaEquiv y)) :
    α = β := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨s, rfl⟩ := (bijective_π₀LoopClass x y).2 α
  obtain ⟨t, rfl⟩ := (bijective_π₀LoopClass x y).2 β
  let t₀ : L ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from L
  have ht₀ : IsWeakEquivalence t₀ := IsWeakEquivalence.of_comp_right
    isWeakEquivalence_toUnit_stdSimplex_zero
    ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr hL)
  have hp : IsWeakEquivalence (pathsMap t₀ x y) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id Δ[0]) ht₀ _ _
  have point : ∀ {p q : (Δ[0] : SSet.{u}) _⦋0⦌} (m m' : hoVertex p ⟶ hoVertex q), m = m' := by
    intro p q m m'
    obtain rfl := eq_of_point p q
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m'
    exact (edgeHom_of_point e).trans (edgeHom_of_point e').symm
  exact congrArg _ (hp.bijective_mapπ₀.1 ((bijective_π₀LoopClass _ _).1
    (point (p := SSet.yonedaEquiv (x ≫ t₀)) (q := SSet.yonedaEquiv (y ≫ t₀)) _ _)))

variable [SSet.KanComplex L] [SSet.KanComplex R] [SSet.KanComplex M] (w : a ≫ f = b ≫ g)
  (hw : IsWeakEquivalence (hoPullback.lift w)) (hL : IsWeakEquivalence (toUnit L))
  (hR : IsWeakEquivalence (toUnit R))

/-- **Change of the point.** Along an edge between two choices of the point the classes of loops
are conjugate by that of its image. -/
theorem π₀LoopClass_squareLoopsEquiv_comp (z z' : Δ[0] ⟶ A)
    (D : SSet.Edge (SSet.yonedaEquiv z) (SSet.yonedaEquiv z')) (c : SSet.π₀ A) :
    π₀LoopClass _ _ (squareLoopsEquiv w hw hL hR z (q := z ≫ a ≫ f) rfl c) ≫
        edgeHom ((D.map (a ≫ f)).ofEq (SSet.yonedaEquiv_comp _ _).symm
          (SSet.yonedaEquiv_comp _ _).symm) =
      edgeHom ((D.map (a ≫ f)).ofEq (SSet.yonedaEquiv_comp _ _).symm
          (SSet.yonedaEquiv_comp _ _).symm) ≫
        π₀LoopClass _ _ (squareLoopsEquiv w hw hL hR z' (q := z' ≫ a ≫ f) rfl c) := by
  obtain ⟨v, hv⟩ :=
    SSet.π₀.mk_surjective (squareLoopsEquiv w hw hL hR z (q := z ≫ a ≫ f) rfl c)
  obtain ⟨v', hv'⟩ :=
    SSet.π₀.mk_surjective (squareLoopsEquiv w hw hL hR z' (q := z' ≫ a ≫ f) rfl c)
  rw [← hv, ← hv', π₀LoopClass_mk, π₀LoopClass_mk]
  have hs : SSet.π₀.mk ((loopsToSides w z rfl).app _ v) =
      SSet.π₀.mk ((loopsToSides w z' rfl).app _ v') := by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hv, hv', mapπ₀_loopsToSides_squareLoopsEquiv,
      mapπ₀_loopsToSides_squareLoopsEquiv]
  have legs : ∀ (y : Δ[0] ⟶ A) (u : (hoPullback (y ≫ a ≫ f) (y ≫ a ≫ f)) _⦋0⦌),
      (hoPullback.fst f g).app _ ((loopsToSides w y rfl).app _ u) = SSet.yonedaEquiv (y ≫ a) ∧
      (hoPullback.snd f g).app _ ((loopsToSides w y rfl).app _ u) =
        SSet.yonedaEquiv (y ≫ b) := fun y u => by
    constructor
    · change (loopsToSides w y rfl ≫ hoPullback.fst f g).app _ u = _
      rw [loopsToSides, hoPullback.map_fst, NatTrans.comp_app_apply, eq_of_point
        ((hoPullback.fst _ _).app _ u) (SSet.yonedaEquiv (𝟙 Δ[0])), ← SSet.yonedaEquiv_comp,
        Category.id_comp]
    · change (loopsToSides w y rfl ≫ hoPullback.snd f g).app _ u = _
      rw [loopsToSides, hoPullback.map_snd, NatTrans.comp_app_apply, eq_of_point
        ((hoPullback.snd _ _).app _ u) (SSet.yonedaEquiv (𝟙 Δ[0])), ← SSet.yonedaEquiv_comp,
        Category.id_comp]
  obtain ⟨α, β, h⟩ := (π₀_mk_eq_iff_pathClass (legs z v).1 (legs z v).2 (legs z' v').1
    (legs z' v').2).1 hs
  have ha : α = edgeHom ((D.map a).ofEq (SSet.yonedaEquiv_comp z a).symm
      (SSet.yonedaEquiv_comp z' a).symm) := hoHom_eq_of_contractible hL _ _
  have hb : β = edgeHom ((D.map b).ofEq (SSet.yonedaEquiv_comp z b).symm
      (SSet.yonedaEquiv_comp z' b).symm) := hoHom_eq_of_contractible hR _ _
  have eg : ∀ y : Δ[0] ⟶ A, hoVertex (g.app _ (SSet.yonedaEquiv (y ≫ b))) =
      hoVertex (SSet.yonedaEquiv (y ≫ a ≫ f)) := fun y => by
    rw [← SSet.yonedaEquiv_comp, w, Category.assoc]
  have hγ : (hoMap g).map β ≫ eqToHom (eg z') = eqToHom (eg z) ≫
      edgeHom ((D.map (a ≫ f)).ofEq (SSet.yonedaEquiv_comp _ _).symm
        (SSet.yonedaEquiv_comp _ _).symm) := by
    subst hb
    rw [hoMap_edgeHom]
    refine (edgeHom_comp_eqToHom _ (by rw [← SSet.yonedaEquiv_comp, w, Category.assoc]) _).trans
      (Eq.trans ?_
        (eqToHom_comp_edgeHom _ (by rw [← SSet.yonedaEquiv_comp, w, Category.assoc]) _).symm)
    exact congrArg edgeHom (SSet.Edge.ext (congrArg (fun φ => φ.app _ D.edge) w).symm)
  have hv₀ := pathClass_loopsToSides w z v (legs z v).1 (legs z v).2 (eg z)
  have hv₁ := pathClass_loopsToSides w z' v' (legs z' v').1 (legs z' v').2 (eg z')
  refine ((congrArg (· ≫ _) hv₀.symm).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) hγ.symm).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom (eg z')) h).trans
    (Category.assoc _ _ _))).trans ?_
  exact congrArg₂ (· ≫ ·) (by subst ha; rfl) hv₁

end HigherCat

end
