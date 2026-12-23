import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Comparison
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Reading

/-!
# The ribbon category of double loops

For a pointed space `(X, o)` the maps of cells, pulled back along pictures, are a ribbon
(∞,1)-category on the double delooping of the groupoid of double loops of `X`.  The delooping has
adjoints: a double loop and the same loop run backwards in the second direction are adjoint, by
the pullbacks of the loop along the maps of simplices that fold four steps onto one.

## Main definitions and results

* `HigherFusion.MapsExample.hasAdjoints_delooping`: the delooping has adjoints.
* `HigherFusion.MapsExample.ribbon X o`: the ribbon category.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat
open scoped FundamentalGroupoid ContinuousMap

noncomputable section

namespace HigherFusion.MapsExample

variable {X : Type} [TopologicalSpace X] (o : X)

/-- The product with the map of simplices under a map of vertices. -/
def foldSpan {n : ℕ} (φ : Fin (n + 1) → Fin 2) :
    C(Simplex 1 × Simplex n, Simplex 1 × Simplex 1) :=
  (ContinuousMap.id _).prodMap ⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩

/-- A double loop folded along a map of vertices in the second direction. -/
def fold {n : ℕ} (φ : Fin (n + 1) → Fin 2) : C(GridMaps X o ⦋1⦌ ⦋1⦌, GridMaps X o ⦋1⦌ ⦋n⦌) :=
  PointedMaps.pre (foldSpan φ) fun _ hp => hp.imp id fun h => mapsTo_vertices φ h

variable {o}

/-- The 2-morphisms of a fold. -/
def foldCell {n : ℕ} (g : GridMaps X o ⦋1⦌ ⦋1⦌) (φ : Fin (n + 1) → Fin 2) :
    ((((delooping X o).cells 2) _⦋n⦌) _⦋0⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨fold o φ g⟩ : FundamentalGroupoid (GridMaps X o ⦋1⦌ ⦋n⦌))

/-- An operator takes a fold to the fold of the composite map of vertices. -/
theorem map_foldCell {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (g : GridMaps X o ⦋1⦌ ⦋1⦌)
    (φ : Fin (n + 1) → Fin 2) :
    ((((delooping X o).cells 2).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (foldCell g φ) =
      foldCell g (φ ∘ θ.toOrderHom) := by
  refine ComposableArrows.ext₀ (FundamentalGroupoid.ext (PointedMaps.ext fun p => ?_))
  exact congrArg g.eval (Prod.ext (stdSimplex.map_id_apply _)
    (stdSimplex.map_comp_apply (θ.toOrderHom : Fin (k + 1) → Fin (n + 1)) φ p.2))

/-- The double loop run backwards in the second direction. -/
def backwards (g : GridMaps X o ⦋1⦌ ⦋1⦌) : GridMaps X o ⦋1⦌ ⦋1⦌ :=
  fold o ![1, 0] g

/-- Backwards twice is the double loop. -/
theorem backwards_backwards (g : GridMaps X o ⦋1⦌ ⦋1⦌) : backwards (backwards g) = g := by
  refine PointedMaps.ext fun p => congrArg g.eval (Prod.ext rfl ?_)
  refine (stdSimplex.map_comp_apply ![1, 0] ![1, 0] p.2).trans ?_
  rw [show (![1, 0] : Fin 2 → Fin 2) ∘ ![1, 0] = id from funext fun i => by fin_cases i <;> rfl]
  exact stdSimplex.map_id_apply _

/-- The 2-morphism of a double loop. -/
def loopCell (g : GridMaps X o ⦋1⦌ ⦋1⦌) : ((((delooping X o).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  foldCell g ![0, 1]

/-- Every 2-morphism is that of a double loop. -/
theorem exists_loopCell (f : ((((delooping X o).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ∃ g, f = loopCell g := by
  let x : FundamentalGroupoid (GridMaps X o ⦋1⦌ ⦋1⦌) :=
    (f : ComposableArrows (FundamentalGroupoid (GridMaps X o ⦋1⦌ ⦋1⦌)) 0).obj 0
  refine ⟨x.as, ComposableArrows.ext₀ (FundamentalGroupoid.ext (PointedMaps.ext fun p => ?_))⟩
  refine congrArg x.as.eval (Prod.ext rfl ?_)
  rw [show (![0, 1] : Fin 2 → Fin 2) = id from funext fun i => by fin_cases i <;> rfl]
  exact (stdSimplex.map_id_apply p.2).symm

/-- The 2-morphism of the backward double loop. -/
theorem loopCell_backwards (g : GridMaps X o ⦋1⦌ ⦋1⦌) :
    loopCell (backwards g) = foldCell g ![1, 0] := by
  refine ComposableArrows.ext₀ (FundamentalGroupoid.ext (PointedMaps.ext fun p => ?_))
  refine congrArg g.eval (Prod.ext rfl ((stdSimplex.map_comp_apply ![0, 1] ![1, 0] p.2).trans ?_))
  rw [show (![1, 0] : Fin 2 → Fin 2) ∘ ![0, 1] = ![1, 0] from
    funext fun i => by fin_cases i <;> rfl]
  rfl

/-- A double loop is adjoint to the backward one. -/
theorem isAdjointPair_loopCell (g : GridMaps X o ⦋1⦌ ⦋1⦌) :
    AdmitsAdjoints.IsAdjointPair ((delooping X o).cells 2) (loopCell g)
      (loopCell (backwards g)) := by
  let φ : Fin 5 → Fin 2 := ![1, 0, 1, 0, 1]
  let C := (delooping X o).cells 2
  have hedge : ∀ a b : Fin 5, a ≤ b →
      edgeOf C (foldCell g φ) a b = foldCell g ![φ a, φ b] := fun a b h => by
    unfold edgeOf
    rw [map_foldCell]
    exact congrArg (foldCell g) (funext fun i => by
      fin_cases i <;> simp [SimplexCategory.mkOfLe, sup_of_le_right h])
  have htri : ∀ a b c : Fin 5, a ≤ b → b ≤ c →
      triangleOf C (foldCell g φ) a b c = foldCell g ![φ a, φ b, φ c] := fun a b c h h' => by
    unfold triangleOf
    rw [map_foldCell]
    exact congrArg (foldCell g) (funext fun i => by
      fin_cases i <;> simp [SimplexCategory.mkOfLeComp, sup_of_le_right h, sup_of_le_right h'])
  have hδ0 : ∀ p q r : Fin 2, ((C.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (foldCell g ![p, q, r]) =
      foldCell g ![q, r] := fun p q r =>
    (map_foldCell _ _ _).trans (congrArg (foldCell g) (funext fun i => by fin_cases i <;> rfl))
  have hδ1 : ∀ p q r : Fin 2, ((C.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (foldCell g ![p, q, r]) =
      foldCell g ![p, r] := fun p q r =>
    (map_foldCell _ _ _).trans (congrArg (foldCell g) (funext fun i => by fin_cases i <;> rfl))
  have hδ2 : ∀ p q r : Fin 2, ((C.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) (foldCell g ![p, q, r]) =
      foldCell g ![p, q] := fun p q r =>
    (map_foldCell _ _ _).trans (congrArg (foldCell g) (funext fun i => by fin_cases i <;> rfl))
  have hδσ : ∀ p q : Fin 2, ((C.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((C.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (foldCell g ![p, q])) = foldCell g ![p, p] :=
    fun p q => ((congrArg (((C.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) (map_foldCell _ _ _)).trans
      (map_foldCell _ _ _)).trans (congrArg (foldCell g) (funext fun i => by fin_cases i <;> rfl))
  refine ⟨foldCell g φ, (unitCounitCell_iff_adjunctionArrows _).2 ?_,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, (hedge 1 2 (by decide)).symm⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩⟩
  · rw [htri 3 3 4 (by decide) (by decide), htri 1 3 4 (by decide) (by decide),
      htri 1 2 4 (by decide) (by decide), htri 1 2 2 (by decide) (by decide),
      htri 0 1 1 (by decide) (by decide), htri 0 1 3 (by decide) (by decide),
      htri 0 2 3 (by decide) (by decide), htri 2 2 3 (by decide) (by decide),
      htri 0 1 2 (by decide) (by decide), htri 2 3 4 (by decide) (by decide),
      hedge 3 4 (by decide), hedge 1 2 (by decide), hedge 0 1 (by decide), hedge 2 3 (by decide)]
    exact adjunctionArrows_of_faces C _ _ _ _ _ _ _ _ _ _ _ (foldCell g ![0, 0])
      (foldCell g ![1, 1]) (hδ0 _ _ _) (hδ2 _ _ _) (hδ2 _ _ _) (hδ0 _ _ _)
      ((congrArg (fun t => ((C.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((C.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t)) (hδ0 _ _ _)).trans (hδσ _ _))
      (hδ0 _ _ _) (hδ2 _ _ _) (hδ1 _ _ _) (hδ2 _ _ _) (hδ0 _ _ _) (hδ1 _ _ _) (hδ1 _ _ _)
      (hδ0 _ _ _) (hδ1 _ _ _) (hδ1 _ _ _) (hδ2 _ _ _)
  · exact ((hedge 2 3 (by decide)).trans (loopCell_backwards g).symm).symm

variable (X o) in
/-- The double delooping of the double loops has adjoints. -/
theorem hasAdjoints_delooping : HasAdjoints (delooping X o) := by
  intro j hj hj' f
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · let C := (delooping X o).cells 1
    have : Subsingleton (GridMaps X o ⦋1⦌ ⦋0⦌) := subsingleton_gridMaps (Or.inr rfl)
    have hsub : ∀ a b : ((C _⦋1⦌) _⦋0⦌) _⦋0⦌, a = b := fun a b =>
      ComposableArrows.ext₀ (FundamentalGroupoid.ext
        (Subsingleton.elim (α := GridMaps X o ⦋1⦌ ⦋0⦌) _ _))
    let x : ((C _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
      ComposableArrows.mk₀ (⟨PointedMaps.base o _⟩ : FundamentalGroupoid (GridMaps X o ⦋0⦌ ⦋0⦌))
    have hx : AdmitsAdjoints.IsAdjointPair C f f := by
      rw [hsub f (degenerateSimplex C 1 x)]
      exact exists_simplex_edges_degenerateSimplex C x (unitCounitCell_degenerateSimplex x) 1 2 2 3
    exact ⟨⟨f, hx⟩, ⟨f, hx⟩⟩
  · obtain ⟨g, rfl⟩ := exists_loopCell f
    refine ⟨⟨loopCell (backwards g), ?_⟩, ⟨_, isAdjointPair_loopCell g⟩⟩
    have := isAdjointPair_loopCell (backwards g)
    rwa [backwards_backwards] at this

variable (X o) in
/-- **The flagged ribbon category of double loops.** -/
def ribbon : RotatedPictureExtension where
  Y := delooping X o
  isPresentation := ⟨(isKMonoidal_delooping X o).1.1, (isKMonoidal_delooping X o).2 1 rfl,
    delooping X o, 𝟙 _, isDwyerKanEquivalence_id_hom _, isKMonoidal_delooping X o,
    hasAdjoints_delooping X o⟩
  G := values X o ⋙ nerveFunctor
  kanComplex J := kanComplex_nerve_of_groupoid (FundamentalGroupoid (CellMaps X o J.unop.cell))
  comparison := ⟨fun _ σ => compareMap o σ, isCoherent_compareMap X o⟩
  isWeakEquivalence_comparison J := by
    let U := FundamentalGroupoid.map ((evaluate (X := X) o (𝟙 J.unop)).comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (middle (𝟙 J.unop)))))
    have := isEquivalence_evaluate (X := X) o J.unop
    have hc : chainChoice (ComposableArrows.mk₀ J) 0 = middle (𝟙 J.unop) :=
      Subtype.ext (Prod.ext (ExtSimplex.map_id _) rfl)
    have hU : Functor.prod' (𝟭 (FundamentalGroupoid (CellMaps X o J.unop.cell)))
        ((Functor.const _).obj (0 : Fin 1)) ⋙ chainValue (X := X) o (ComposableArrows.mk₀ J) =
          U := by
      refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
      · exact congrArg (fun c => (⟨evaluate o (𝟙 J.unop) (x.as, c)⟩ :
          FundamentalGroupoid (GridMaps X o ⦋J.unop.cell.len 0⦌ ⦋J.unop.cell.len 1⦌))) hc
      · induction f using Quotient.inductionOn with
        | h γ =>
          change HEq ((FundamentalGroupoid.map (evaluate o (𝟙 J.unop))).map
            ((toProduct _ _).map ((⟦γ⟧, (choices (ComposableArrows.mk₀ J)).map (𝟙 0)) :
              ((x, _) : FundamentalGroupoid _ × FundamentalGroupoid _) ⟶ (y, _)))) _
          rw [CategoryTheory.Functor.map_id]
          change HEq (Path.Homotopic.Quotient.mk ((γ.prod (Path.refl _)).map
            (evaluate o (𝟙 J.unop)).continuous)) (Path.Homotopic.Quotient.mk (γ.map _))
          refine Path.Homotopic.hpath_hext fun t => ?_
          exact congrArg (fun c => evaluate o (𝟙 J.unop) (γ t, c)) hc
    have h : coherentNat.component
        (⟨fun _ σ => compareMap o σ, isCoherent_compareMap X o⟩ : (coherentNat
          (BoxCell.toPicture.op ⋙ values X o ⋙ nerveFunctor)
          (BoxCell.toIndex.op ⋙ delooping X o)) _⦋0⦌) J = nerveMap U := by
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
      refine Eq.trans ?_ (congrArg (fun G => p ⋙ G) hU)
      rfl
    exact h ▸ isWeakEquivalence_nerveMap_of_isEquivalence U

end HigherFusion.MapsExample

end
