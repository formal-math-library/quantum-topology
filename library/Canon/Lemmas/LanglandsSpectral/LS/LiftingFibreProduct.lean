import Canon.Lemmas.HigherCat.DoubleCosets
import Canon.Lemmas.InfinityCat.PathFibreProduct.RelativeComponents
import Canon.Lemmas.LanglandsSpectral.LS.SplitPieces

/-!
# Connected deformations of fibre products along a map that lifts deformations

Let `f : X ⟶ V` lift deformations over `T ⊕ N[n]`: every deformation of the image of a point is
the image of a deformation of the point, compatibly with the identifications over `T`.  When the
deformations of `X`, `U` and `V` over `T ⊕ N[n + 1]` are connected, so are those of the fibre
product of `f` and any `g : U ⟶ V`: the loops of `V` over `T ⊕ N[n + 1]` come from `X`.  This
needs nothing of the deformations of `V` over `T ⊕ N[n]`.

## Main definitions

* `LanglandsSpectral.LiftsDeformations f n`: the condition on `f`.

## Main results

* `LanglandsSpectral.subsingleton_pieceFibre_end_pathFibreProduct`: at one point.
* `LanglandsSpectral.InjectiveOnShift.pathFibreProduct_of_lifts`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open HigherCat (hoMap hoVertex hoPullback loopAt)
open SSet (leftFibrations overFibreMap)

namespace LanglandsSpectral

/-- The homotopy fibre product of connected Kan complexes is connected when the first leg is onto
on the loops at one point. -/
theorem subsingleton_π₀_hoPullback_of_surjective_loops {A B C : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] [Subsingleton (SSet.π₀ A)]
    [Subsingleton (SSet.π₀ B)] (a : A ⟶ C) (b : B ⟶ C) (x : A _⦋0⦌)
    (hx : Function.Surjective fun α : hoVertex x ⟶ hoVertex x => (hoMap a).map α) :
    Subsingleton (SSet.π₀ (hoPullback a b)) := by
  refine ⟨fun s t => ?_⟩
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective s
  obtain ⟨Φ, hΦ, -, hrel⟩ :=
    HigherCat.exists_doubleCoset_map a b x ((hoPullback.snd a b).app _ v)
  obtain ⟨m, rfl⟩ := hΦ s
  obtain ⟨m', rfl⟩ := hΦ t
  obtain ⟨n, -, hn⟩ := (HigherCat.isIso_of_kanComplex m').out
  obtain ⟨α, hα⟩ := hx (m ≫ n)
  refine (hrel m m').2 ⟨α, 𝟙 _, ?_⟩
  refine ((congrArg (m ≫ ·) ((hoMap b).map_id _)).trans (Category.comp_id m)).trans ?_
  exact ((congrArg (· ≫ m') hα).trans
    ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hn).trans
      (Category.comp_id m)))).symm

/-- Being onto on the loops at a point passes to composites with equivalences. -/
theorem surjective_loops_comp {A B C : SSet.{u}} [SSet.KanComplex B] [SSet.KanComplex C]
    {f : A ⟶ B} {t : B ⟶ C} (ht : HigherCat.IsWeakEquivalence t) (x : A _⦋0⦌)
    (hx : Function.Surjective fun α : hoVertex x ⟶ hoVertex x => (hoMap f).map α) :
    Function.Surjective fun α : hoVertex x ⟶ hoVertex x => (hoMap (f ≫ t)).map α := by
  have := isEquivalence_hoMap ht
  intro γ
  have e := hoMap_comp f t
  obtain ⟨β, hβ⟩ := (hoMap t).map_surjective (X := (hoMap f).obj (hoVertex x))
    (Y := (hoMap f).obj (hoVertex x))
    (eqToHom (Functor.congr_obj e _).symm ≫ γ ≫ eqToHom (Functor.congr_obj e _))
  obtain ⟨α, rfl⟩ := hx β
  refine ⟨α, (Functor.congr_hom e α).trans ?_⟩
  rw [Functor.comp_map, hβ]
  simp

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- `f` lifts deformations over `T ⊕ N[n]`: on the piece at the apex of the square of `T ⊕ N[n]`
it is onto on components of relative fibres over every point over `T`. -/
def LiftsDeformations {P Q : Over (animatedAlgebras k : SSet.{u + 1})} (f : P ⟶ Q) (n : ℤ) :
    Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (x : Δ[0] ⟶ algebraFibre P (CommDGAlgCat.ofAlgebra k T)),
    Function.Surjective (SSet.mapπ₀ (relFibre.map
      (p := (objectSubcomplex.{u + 1} splitShape.A).ι ≫ resolvedDiagram (splitSquareOver k T N n))
      (v := objectVertex splitShape.star_mem_A)
      (resolvedDiagram_splitSquareOver_star T N n) x f))

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
  {X U V : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A left fibration local along the square has the loops of the end at the apex. -/
theorem hasLoopsAtEnd_splitShape {F : Over (animatedAlgebras k : SSet.{u + 1})}
    (hF : leftFibrations F.hom) (n : ℕ)
    (h : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N (n : ℤ)).squareCone) F) :
    splitShape.HasLoopsAtEnd (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) F where
  leftFibration := hF
  isLocal := isLocal_splitShape T N _ hF h
  left := isWeakEquivalence_evalTo_splitShape_left T N hF (Int.natCast_nonneg n)
  right := isWeakEquivalence_evalTo_splitShape_right T N hF _

/-- **A map lifting deformations at a point is onto on the loops one degree up.** -/
theorem surjective_loops_of_lifts {f : X ⟶ V} {n : ℕ}
    (hX : splitShape.HasLoopsAtEnd (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) X)
    (hV : splitShape.HasLoopsAtEnd (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) V)
    (x : Δ[0] ⟶ algebraFibre X (CommDGAlgCat.ofAlgebra k T))
    (hf : Function.Surjective (SSet.mapπ₀ (relFibre.map
      (p := (objectSubcomplex.{u + 1} splitShape.A).ι ≫
        resolvedDiagram (splitSquareOver k T N (n : ℤ)))
      (v := objectVertex splitShape.star_mem_A)
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) x f)))
    {y : Δ[0] ⟶ algebraFibre V (CommDGAlgCat.ofAlgebra k T)}
    (hy : x ≫ overFibreMap f _ = y)
    (z : Δ[0] ⟶ relFibre (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) X x) :
    let q := SSet.yonedaEquiv (z ≫ splitShape.toPiece
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) x splitShape.star_mem_E)
    Function.Surjective fun α : hoVertex q ⟶ hoVertex q => (hoMap (relFibre.mapTo
      (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
        resolvedDiagram (splitSquareOver k T N (n : ℤ)))
      (v := objectVertex splitShape.star_mem_E)
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) f hy)).map α := by
  subst hy
  intro q δ
  have := isThin_squareOverShape
  let hb := resolvedDiagram_splitSquareOver_star (k := k) T N (n : ℤ)
  let e := splitShape.yonedaEquiv_toPiece_mapTo hb f
    (rfl : x ≫ overFibreMap f _ = _) splitShape.star_mem_E z
  obtain ⟨t, ht⟩ := (splitShape.bijective_endLoopClass hb hV
    (z ≫ relFibre.mapTo hb f rfl)).2 (loopAt e e δ)
  obtain ⟨s, rfl⟩ := hf t
  refine ⟨splitShape.endLoopClass hb hX z s, (HigherCat.bijective_loopAt e e).1 ?_⟩
  exact (splitShape.endLoopClass_mapTo hb hX hV f rfl z s).trans ht

/-- **Connected deformations of a fibre product at a point** from those of the factors at its
projections, when the first map lifts deformations at the first one. -/
theorem subsingleton_pieceFibre_end_pathFibreProduct (f : X ⟶ V) (g : U ⟶ V)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (n : ℕ)
    (hlX : IsPostnikovLocal X) (hlV : IsPostnikovLocal V)
    (w : Δ[0] ⟶ algebraFibre (InfinityCat.pathFibreProduct f g) (CommDGAlgCat.ofAlgebra k T))
    (hx₁ : Subsingleton (SSet.π₀ (splitShape.pieceFibre
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) splitShape.star_mem_E X
      (w ≫ overFibreMap (InfinityCat.pathFibreProduct.fst f g) _))))
    (hx₂ : Subsingleton (SSet.π₀ (splitShape.pieceFibre
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) splitShape.star_mem_E U
      (w ≫ overFibreMap (InfinityCat.pathFibreProduct.snd f g) _))))
    (hf : Function.Surjective (SSet.mapπ₀ (relFibre.map
      (p := (objectSubcomplex.{u + 1} splitShape.A).ι ≫
        resolvedDiagram (splitSquareOver k T N (n : ℤ)))
      (v := objectVertex splitShape.star_mem_A)
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ))
      (w ≫ overFibreMap (InfinityCat.pathFibreProduct.fst f g) _) f))) :
    Subsingleton (SSet.π₀ (splitShape.pieceFibre
      (resolvedDiagram_splitSquareOver_star T N (n : ℤ)) splitShape.star_mem_E
      (InfinityCat.pathFibreProduct f g) w)) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  let hb := resolvedDiagram_splitSquareOver_star (k := k) T N (n : ℤ)
  let x₁ := w ≫ overFibreMap (InfinityCat.pathFibreProduct.fst f g) _
  let x₂ := w ≫ overFibreMap (InfinityCat.pathFibreProduct.snd f g) _
  have := relFibre.kanComplex (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
    resolvedDiagram (splitSquareOver k T N (n : ℤ))) (v := objectVertex splitShape.star_mem_E)
    hb x₁ hX
  have := relFibre.kanComplex (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
    resolvedDiagram (splitSquareOver k T N (n : ℤ))) (v := objectVertex splitShape.star_mem_E)
    hb x₂ hU
  have := relFibre.kanComplex (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
    resolvedDiagram (splitSquareOver k T N (n : ℤ))) (v := objectVertex splitShape.star_mem_E)
    hb (x₁ ≫ overFibreMap f _) hV
  have := relFibre.kanComplex (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
    resolvedDiagram (splitSquareOver k T N (n : ℤ))) (v := objectVertex splitShape.star_mem_E)
    hb (x₂ ≫ overFibreMap g _) hV
  obtain ⟨z⟩ := nonempty_relFibre_splitSquare T N (n : ℤ) hX x₁
  have hz := surjective_loops_of_lifts T N (hasLoopsAtEnd_splitShape T N hX n (hlX.split T N n))
    (hasLoopsAtEnd_splitShape T N hV n (hlV.split T N n)) x₁ hf rfl (SSet.yonedaEquiv.symm z)
  obtain ⟨τ, hτ, e, he, -⟩ := InfinityCat.pathFibreProduct.exists_relFibreHoPullback_transport
    (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫ resolvedDiagram
        (splitSquareOver k T N (n : ℤ)))
    (v := objectVertex splitShape.star_mem_E) hb (x := w) (x₁ := x₁) (x₂ := x₂) rfl rfl
    hX hU hV (f := f) (g := g) rfl rfl
  have := subsingleton_π₀_hoPullback_of_surjective_loops
    (relFibre.mapTo (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
        resolvedDiagram (splitSquareOver k T N (n : ℤ)))
      (v := objectVertex splitShape.star_mem_E) hb (x := x₁) f rfl ≫ τ)
    (relFibre.mapTo (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
        resolvedDiagram (splitSquareOver k T N (n : ℤ)))
      (v := objectVertex splitShape.star_mem_E) hb (x := x₂) g rfl) _
    (surjective_loops_comp hτ _ hz)
  exact he.bijective_mapπ₀.1.subsingleton

/-- **Connected deformations of a fibre product along a map lifting deformations.** -/
theorem InjectiveOnShift.pathFibreProduct_of_lifts (f : X ⟶ V) (g : U ⟶ V)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (n : ℕ)
    (hiX : InjectiveOnShift X ((n : ℤ) + 1)) (hiU : InjectiveOnShift U ((n : ℤ) + 1))
    (hf : LiftsDeformations f n)
    (hlX : IsPostnikovLocal X) (hlV : IsPostnikovLocal V) :
    InjectiveOnShift (InfinityCat.pathFibreProduct f g) ((n : ℤ) + 1) := by
  refine InjectiveOnShift.of_connected_pieceFibre_end (n := n)
    (F := InfinityCat.pathFibreProduct f g)
    (InfinityCat.pathFibreProduct.leftFibrations_hom f g hX hU hV) fun T _ _ N _ _ _ _ _ _ w => ?_
  exact subsingleton_pieceFibre_end_pathFibreProduct T N f g hX hU hV n hlX hlV w
    (hiX.connected_pieceFibre_end T N hX _).1 (hiU.connected_pieceFibre_end T N hU _).1 (hf T N _)

end LanglandsSpectral

end
