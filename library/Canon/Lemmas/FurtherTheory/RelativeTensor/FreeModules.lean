import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.FurtherTheory.InfinityCat.PulledBackUnit
import Canon.Lemmas.FurtherTheory.ProductTensor.BarMap
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Balanced functors on free modules

An adjunction `F ⊣ U` of right modules has an underlying adjunction.  If `U` preserves colimits and
detects zero objects, then a balanced functor that vanishes on the image of `F` vanishes.

## Main results

* `FurtherTheory.exists_adjunction_underlying`
* `FurtherTheory.isZeroVertex_of_isBalancedCocontinuous`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {l : N ⟶ A}
  {M M₀ : SSet.QCat.{u}} {r : M.obj ⟶ A} {r₀ : M₀.obj ⟶ A} {F : M₀ ⟶ M} {U : M ⟶ M₀}
  {adj : InfinityCat.Adjunction F U}

/-- The underlying functors of an adjunction over `A` are adjoint. -/
theorem exists_adjunction_underlying (p : A ⟶ NDelta.{u} 1) (h : adj.IsOver r₀ r)
    {hM : Quasicategory (tensoredUnderlying p r : SSet.{u})}
    {hM₀ : Quasicategory (tensoredUnderlying p r₀ : SSet.{u})} :
    ∃ adj₀ : InfinityCat.Adjunction (C := ⟨_, hM₀⟩) (D := ⟨_, hM⟩)
        (ObjectProperty.homMk (fibreMap (p := r₀ ≫ p) (q := r ≫ p) F.hom
          (by rw [← Category.assoc, h.1]) (NDelta.pt fun _ => ⦋0⦌)))
        (ObjectProperty.homMk (fibreMap (p := r ≫ p) (q := r₀ ≫ p) U.hom
          (by rw [← Category.assoc, h.2.1]) (NDelta.pt fun _ => ⦋0⦌))),
      adj₀.unit ≫ (tensoredUnderlying p r₀).ι = (tensoredUnderlying p r₀).ι ▷ Δ[1] ≫ adj.unit := by
  let f₀ : (tensoredUnderlying p r₀ : SSet.{u}) ⟶ tensoredUnderlying p r :=
    fibreMap F.hom (by rw [← Category.assoc, h.1]) (NDelta.pt fun _ => ⦋0⦌)
  let u₀ : (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p r₀ :=
    fibreMap U.hom (by rw [← Category.assoc, h.2.1]) (NDelta.pt fun _ => ⦋0⦌)
  have hf₀ : f₀ ≫ (tensoredUnderlying p r).ι = (tensoredUnderlying p r₀).ι ≫ F.hom :=
    Subcomplex.lift_ι _ _
  have hu₀ : u₀ ≫ (tensoredUnderlying p r₀).ι = (tensoredUnderlying p r).ι ≫ U.hom :=
    Subcomplex.lift_ι _ _
  obtain ⟨adj₀, ha, -⟩ := exists_adjunction_of_isPullback (C' := ⟨_, hM₀⟩) (D' := ⟨_, hM⟩) h
    (isPullback_fibreMap_ι r₀ rfl (NDelta.pt fun _ => ⦋0⦌))
    (isPullback_fibreMap_ι r rfl (NDelta.pt fun _ => ⦋0⦌))
    (F' := ObjectProperty.homMk f₀) (G' := ObjectProperty.homMk u₀) hf₀
    ((cancel_mono (fibre p _).ι).1 (congrArg ((tensoredUnderlying p r₀).ι ≫ ·) h.1)) hu₀
    ((cancel_mono (fibre p _).ι).1 (congrArg ((tensoredUnderlying p r).ι ≫ ·) h.2.1))
  exact ⟨adj₀, ha⟩

/-- **Balanced functors that vanish on free modules vanish.** -/
theorem isZeroVertex_of_isBalancedCocontinuous [UnivLE.{w, u}] (h : adj.IsOver r₀ r)
    (hX : IsCoCartesianFibration (barToBase p r l))
    (hX₀ : IsCoCartesianFibration (barToBase p r₀ l))
    (hr₀ : IsCoCartesianFibration (r₀ ≫ p)) (hl : IsLeftTensored p l)
    (hM : SSet.IsStableCategory (tensoredUnderlying p r : SSet.{u}))
    (hMc : SSet.IsCocomplete.{w} (tensoredUnderlying p r : SSet.{u}))
    (hM₀ : SSet.IsStableCategory (tensoredUnderlying p r₀ : SSet.{u}))
    (hU : SSet.PreservesSmallColimits.{w} (fibreMap (p := r ≫ p) (q := r₀ ≫ p) U.hom
      (by rw [← Category.assoc, h.2.1]) (NDelta.pt fun _ => ⦋0⦌)))
    (hU₀ : ∀ x, IsZeroVertex (tensoredUnderlying p r₀ : SSet.{u}) ((fibreMap (p := r ≫ p)
      (q := r₀ ≫ p) U.hom (by rw [← Category.assoc, h.2.1]) (NDelta.pt fun _ => ⦋0⦌)).app _ x) →
        IsZeroVertex (tensoredUnderlying p r : SSet.{u}) x)
    {E : SSet.{u}} (hE : IsStableCategory E) {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G)
    (h₀ : ∀ v, IsZeroVertex E (G.app _ ((moduleBarMap l h.1).app _ v)))
    (v : (pullback r l) _⦋0⦌) : IsZeroVertex E (G.app _ v) := by
  have := hE.quasicategory
  have hMq := hM.quasicategory
  have hM₀q := hM₀.quasicategory
  have := hX.1
  have := hX₀.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)
  have := quasicategory_fibre (barToBase p r₀ l) (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨hGi, H, hH, hGH⟩ := hG
  obtain ⟨adj₀, -⟩ := exists_adjunction_underlying p h (hM := hMq) (hM₀ := hM₀q)
  obtain ⟨v₀, e, he⟩ := exists_isCoCartesianEdge_zero hX v
  obtain ⟨e₁⟩ := nonempty_hoIso_of_edge (e.map G)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hGi _ he))
  obtain ⟨e₂⟩ := vertexIso_app_of_areNaturallyEquivalent hGH v₀
  refine isZeroVertex_of_iso e₁.symm (isZeroVertex_of_iso e₂.symm ?_)
  obtain ⟨m, n, hmn⟩ : ∃ m n, (barEnds p r l).app _ v₀ = (m, n) := ⟨_, _, rfl⟩
  have hΦ (m) : (lift (𝟙 _) (SSet.const n) ≫ H).app _ m = H.app _ (m, n) :=
    congrArg (H.app _) (Prod.ext rfl (SSet.const_app_vertex n m))
  refine (congrArg (fun y => IsZeroVertex E (H.app _ y)) hmn).mpr
    ((hΦ m) ▸ isZeroVertex_app_of_rightAdjoint hM hM₀ hMc adj₀ hU hU₀ hE (hH.1 n) (fun x₀ => ?_) m)
  obtain ⟨_, _, g, -, hg⟩ := isEquivalence_barEnds_of_isLeftTensored hr₀ hl
  let v' := g.app _ (x₀, n)
  obtain ⟨e₃⟩ := vertexIso_app_of_areNaturallyEquivalent hg (x₀, n)
  let i' := fibreMap (moduleBarMap l h.1) (moduleBarMap_toBase (p := p) h.1)
    (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨e₄⟩ := vertexIso_app_of_areNaturallyEquivalent hGH (i'.app _ v')
  have h₄ := isZeroVertex_of_iso e₄ (h₀ v'.1)
  have h₅ := congrArg (fun φ => φ.app (op ⦋0⦌) v')
    (fibreMap_moduleBarMap_comp_barEnds (l := l) h.1 p)
  exact (hΦ _).symm ▸ isZeroVertex_of_iso ((hoFunctor.map (fibreMap (p := r₀ ≫ p) (q := r ≫ p) F.hom
    (by rw [← Category.assoc, h.1]) (NDelta.pt fun _ => ⦋0⦌) ▷ _ ≫ H)).toFunctor.mapIso e₃)
    ((congrArg (fun z => IsZeroVertex E (H.app _ z)) h₅).mp h₄)

end FurtherTheory
