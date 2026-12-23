import Canon.Bridge.Proofs.DerivedGeometry.Laft.CoconeModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.Localisations
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Localisation
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.SquareLocality

/-!
# Zariski squares

A function `r` on the points of a prestack over animated algebras gives a family of squares: a
point, its localisations at `r` and at `1 - r`, and the one at both.  Derived stacks are local along
these squares, and the corners keep truncated algebras and colimits.

## Main results

* `FurtherNotions.LocallyFiniteScheme.exists_zariskiSquares`: the family of squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.LeftLocalization
open SSet (ι₀ ι₁)

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Families of Zariski squares.** A function `r` on the points of a prestack has a family of
squares starting at the points, with `r` invertible at the left corners and `1 - r` at the right
ones.  Derived stacks are local along them, and their corners preserve truncated algebras and
colimits of shapes with an initial vertex. -/
theorem exists_zariskiSquares (hT : InfinityCat.IsEquivalence (toAnimated k)) {T : SSet.{u + 1}}
    {q : T ⟶ animatedAlgebras k} (hq : SSet.leftFibrations q)
    {r : ∀ x, pointRing (animatedAlgebras.piZero k) q x}
    (hr : IsNaturalElement (animatedAlgebras.piZero k) q r) :
    ∃ ψ : squareShape.{u} ⊗ T ⟶ T, atCorner ψ .star = 𝟙 T ∧
      (∀ t, IsUnit (r ((atCorner ψ (.of .left)).app _ t))) ∧
      (∀ t, IsUnit (1 - r ((atCorner ψ (.of .right)).app _ t))) ∧
      (∀ (W : Over (animatedAlgebras k)), IsDerivedStack W → ∀ t : T _⦋0⦌,
        Restricts (diagramAt (ψ ≫ q)
          (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) t) W) ∧
      (∀ i n t, IsTruncated n (q.app _ t) → IsTruncated n ((atCorner ψ i ≫ q).app _ t)) ∧
      ∀ (i : WithInitial WalkingCospan) (K : SSet.{u + 1}) (v : K _⦋0⦌), IsStronglyInitial v →
        HasColimitsOfShape K (animatedAlgebras k) → ∀ (h : K ⊗ Δ[1] ⟶ T) (x : T _⦋0⦌),
          IsColimitCocone h x →
            IsColimitCocone (h ≫ atCorner ψ i ≫ q) ((atCorner ψ i ≫ q).app _ x) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hq
  have hE : ∀ (s : (animatedAlgebras k) _⦋0⦌) (a : pointRing (animatedAlgebras.piZero k) (𝟙 _) s),
      ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge s t), e.edge ∈ {e | IsEtale e} ∧
        IsLocalisationAt (animatedAlgebras.piZero k) e a := fun s a => by
    obtain ⟨t, e, he, -, hu, h⟩ := exists_localisation_edge hT s a
    exact ⟨t, e, he, isCoCartesianEdge_of_isEtale hT he, hu, h⟩
  obtain ⟨U, hU, hUu, hUr, hUE, hUK⟩ := exists_localisation_unitLocus hE hq hr
  obtain ⟨V, hV, hVu, hVr, hVE, hVK⟩ := exists_localisation_unitLocus hE hq hr.one_sub
  refine ⟨squares U V, atCorner_star hU hV, fun t => ?_, fun t => ?_, fun W hW t => ?_,
    fun i n t ht => ?_, fun i K v hv hK => ?_⟩
  · rw [atCorner_left hV]
    exact hUu t
  · rw [atCorner_right hU]
    exact hVu t
  · exact restricts_squares hq hr hU hV hUr hVr hW.1
      (restricts_unitArrows_of_isDerivedStack hT hW) t
  · have key : ∀ {F : T ⊗ Δ[1] ⟶ T} (_ : ∀ x : T _⦋0⦌, ∃ (y : T _⦋0⦌) (e : SSet.Edge x y)
        (m : SSet.Edge y ((ι₁ ≫ F).app _ x)), (e.map q).edge ∈ {e | IsEtale e} ∧
          T.IsInvertibleEdge m.edge) (x : T _⦋0⦌) (_ : IsTruncated n (q.app _ x)),
        IsTruncated n (q.app _ ((ι₁ ≫ F).app _ x)) := fun h x hx => by
      obtain ⟨y, e, m, he, hm⟩ := h x
      exact .of_isInvertibleEdge (m.map q) (((InfinityCat.isInvertibleEdge_iff_edge m).2 hm).map q)
        fun l hl => subsingleton_homotopyGroup_of_isFlat (e.map q) he.1 l (hx l hl)
    exact atCorner_induction hU hV
      (C := fun F => ∀ x : T _⦋0⦌, IsTruncated n (q.app _ x) → IsTruncated n (q.app _ (F.app _ x)))
      (fun _ => id) (key hUE) (key hVE) (fun F G hF hG x hx => hG _ (hF x hx)) i t ht
  · have hC : InfinityCat.PreservesColimitsOfShape K (atCorner (squares U V) i) :=
      atCorner_induction hU hV (C := InfinityCat.PreservesColimitsOfShape K) (fun _ _ => id)
        (hUK K v hv hK) (hVK K v hv hK) (fun F G hF hG h x hx => hG _ _ (hF h x hx)) i
    exact fun h x hx => preservesColimitsOfShape_of_leftFibration
      (SSet.leftFibrations.isCoCartesianFibration hq) (SSet.leftFibrations.isCoCartesianEdge hq) hv
      hK _ _ (hC h x hx)

end FurtherNotions.LocallyFiniteScheme
