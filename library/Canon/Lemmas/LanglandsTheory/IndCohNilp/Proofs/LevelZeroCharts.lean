import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.SmoothPointQuasiSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SmoothLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.Homology.FiniteSetCochains

/-!
# Charts over level zero, kernel-light

Level one of a smooth point is the point up to an invertible edge, so charts transfer along
invertible edges with the primes they see.
These are kernel-light forms of the lemmas of
`Canon.Lemmas.DerivedGeometry.SupportConditions.LevelZeroCharts`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `LanglandsTheory.KoszulCharts.exists_invertible_edge_levelZero`: the invertible edge.
* `LanglandsTheory.KoszulCharts.exists_chartEdges_of_invertible`: the transferred charts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CommDGAlgCat (zeroHomologyMap)
open InfinityCat (IsStronglyInitial IsInvertibleEdge AreNaturallyEquivalent altSlice)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open InfinityCat

/-- Two strongly initial vertices are connected by an invertible edge. -/
theorem exists_invertible_edge_of_isStronglyInitial {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (hx : IsStronglyInitial x) (hy : IsStronglyInitial y) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  obtain ⟨e⟩ := hx.nonempty_edge y
  obtain ⟨e'⟩ := hy.nonempty_edge x
  obtain ⟨s⟩ := hx.nonempty_compStruct e e' (Edge.id x)
  obtain ⟨t⟩ := hy.nonempty_compStruct e' e (Edge.id y)
  refine ⟨e, (CoreKan.isInvertibleEdge_iff_isIso e).2
    ⟨Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) e'.toTruncated, ?_, ?_⟩⟩
  · exact ((TwoCells.nonempty_compStruct_iff e e' (Edge.id x)).1 ⟨s⟩).trans
      (Truncated.HomotopyCategory.homMk_id _)
  · exact ((TwoCells.nonempty_compStruct_iff e' e (Edge.id y)).1 ⟨t⟩).trans
      (Truncated.HomotopyCategory.homMk_id _)

end LanglandsTheory.KoszulCharts

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

open tuplePower (Index InjectiveIndex SmallIndex injectiveMaps pointIndex)

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **Level zero is the point.**  The smooth dg point of one element among the levels of a point
`y₀` has an invertible edge to `y₀`. -/
theorem exists_invertible_edge_levelZero {y₀ : Y.points _⦋0⦌}
    {c : ∀ S : Index, ((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj
      (op S.1)) _⦋0⦌} (hc : ∀ S, IsStronglyInitial (c S))
    {L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points}
    (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
      ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S)))
    {j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})}
    (hj : AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
      (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y)) :
    ∃ e : Edge ((dgPoints.point Y).app (op ⦋0⦌) (j.app (op ⦋0⦌)
        (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌)))).1) y₀,
      IsInvertibleEdge e := by
  have := Y.quasicategory_points
  let S₀ : FintypeCat.{0} := FintypeCat.ofSimplex.obj ⦋0⦌
  let S : SmallIndex.{u} := AsSmall.up.obj ⟨S₀, inferInstance⟩
  have : Subsingleton S₀ := inferInstanceAs (Subsingleton (Fin 1))
  -- the initial tuple of one element is the point
  let f := altSlice.forget (const y₀ : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  let s : S₀ := (0 : Fin 1)
  have := tuplePower.isIso_member (f := f) s
  have hu := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) y₀
  have hm : IsStronglyInitial ((tuplePower.member f s).app _ (c (AsSmall.down.obj S))) :=
    (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
      (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _) _).2 (hc _)
  have : InnerFibration f := (InfinityCat.altSlice.leftFibrations_forget _).innerFibration
  have := quasicategory_of_innerFibration f
  obtain ⟨l, hl⟩ := exists_invertible_edge_of_isStronglyInitial hm hu
  have h₁ : f.app _ ((tuplePower.member f s).app _ (c (AsSmall.down.obj S))) =
      L.app (op ⦋0⦌) (nerveEquiv.symm S) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (tuplePower.member_comp f s) _) _).trans
      (hL S).symm
  let l' : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm S)) y₀ :=
    (l.map f).ofEq h₁ (SSet.yonedaEquiv_const _)
  have hl' : IsInvertibleEdge l' :=
    InfinityCat.isInvertibleEdge_of_edge_eq (f := l.map f) (f' := l') rfl (hl.map f)
  -- the lift
  obtain ⟨H, h₀, h₁', hH⟩ := hj
  let a : (nerve InjectiveIndex.{u} : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm (pointIndex S₀)
  let m := InfinityCat.MapEdge.component H h₀ h₁' a
  have hm' : IsInvertibleEdge m := InfinityCat.isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))) rfl (hH a)
  obtain ⟨m', hm'i, -⟩ := exists_inverse_edge hm'
  have ha : (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L).app _ a =
      L.app (op ⦋0⦌) (nerveEquiv.symm S) :=
    congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let m'' := m'.ofEq rfl ha
  have hm''i : IsInvertibleEdge m'' :=
    InfinityCat.isInvertibleEdge_of_edge_eq (f := m') (f' := m'') rfl hm'i
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := Y.points)
    (homMk (V := (truncation 2).obj Y.points) m''.toTruncated ≫
      homMk (V := (truncation 2).obj Y.points) l'.toTruncated)
  have hi₁ := (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso m'').1 hm''i
  have hi₂ := (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso l').1 hl'
  exact ⟨e, (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso e).2
    (he.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hi₁ hi₂)⟩

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- An isomorphism between the rings of two points is one of any rings identified with them. -/
private theorem exists_algEquiv_of_isIso {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {A' B' : CommAlgCat.{u} k} (a : A ≃ₐ[k] A') (b : B ≃ₐ[k] B') (g : A' ⟶ B')
    [IsIso g] : ∃ θ : A ≃ₐ[k] B, ∀ x, b (θ x) = g.hom (a x) :=
  ⟨a.trans ((CommAlgCat.algEquivOfIso (asIso g)).trans b.symm), fun _ => b.apply_symm_apply _⟩

/-- **Charts pass along an invertible edge of points.**  Charts over a smooth dg point `y` give
charts over any smooth dg point with an invertible edge to `y`, and they still cover. -/
theorem exists_chartEdges_of_invertible (hT : InfinityCat.IsEquivalence (toAnimated k))
    {y' y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    {e : Edge ((dgPoints.point Y).app _ y'.1) ((dgPoints.point Y).app _ y.1)}
    (he : IsInvertibleEdge e) {ι : Type*}
    (yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : ∀ c, Edge y (yc c))
    (φ : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1)
    (hφ : ∀ c, (algebraEdge (φ c)).edge = (smoothPoints.algebra Y).app _ (f c).edge)
    (hcover : ∀ p, ∃ c,
      p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ c)).toRingHom)) :
    ∃ (f' : ∀ c, Edge y' (yc c))
      (φ' : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _ y')).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1),
      (∀ c, (algebraEdge (φ' c)).edge = (smoothPoints.algebra Y).app _ (f' c).edge) ∧
        ∀ p, ∃ c, p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ' c)).toRingHom) := by
  obtain ⟨hdq, hYq, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  let F (c : ι) : Edge y.1 (yc c).1 := (f c).map (smoothPoints Y).ι
  let G (c : ι) : Edge ((dgPoints.point Y).app _ y.1) ((dgPoints.point Y).app _ (yc c).1) :=
    (F c).map (dgPoints.point Y)
  have hG : ∀ c, animatedAlgebras.IsSmooth (Y.proj.app _ (G c).edge) := fun c => by
    have := ((f c).edge.2 (𝟙 _)).2.2
    rwa [op_id, Functor.map_id_apply] at this
  have lift : ∀ c, ∃ E : Edge y'.1 (yc c).1,
      homMk (V := (truncation 2).obj Y.points) (E.map (dgPoints.point Y)).toTruncated =
        homMk (V := (truncation 2).obj Y.points) e.toTruncated ≫
          homMk (V := (truncation 2).obj Y.points) (G c).toTruncated := fun c => by
    obtain ⟨E, hE⟩ := InfinityCat.TwoCells.exists_homMk_eq
      (E := (dgPoints Y : SSet.{u + 1})) (x := y'.1) (y := (yc c).1)
      (P.preimage (X := hoObj y'.1) (Y := hoObj (yc c).1)
        (homMk (V := (truncation 2).obj Y.points) e.toTruncated ≫
          homMk (V := (truncation 2).obj Y.points) (G c).toTruncated))
    exact ⟨E, (congrArg P.map hE).trans (P.map_preimage (X := hoObj y'.1) (Y := hoObj (yc c).1) _)⟩
  choose E hE using lift
  choose f' hf' using fun c => exists_smoothPoints_edge (E c)
    (isSmooth_of_homMk_comp e (G c) ((E c).map (dgPoints.point Y)) (hE c).symm
      (animatedAlgebras.isSmooth_of_isInvertibleEdge (e.map Y.proj) (he.map Y.proj)) (hG c))
  have hedge : ∀ c, (smoothPoints.algebra Y).app _ (f' c).edge =
      (dgPoints.algebra Y).app _ (E c).edge := fun c =>
    congrArg ((dgPoints.algebra Y).app (op ⦋1⦌)) (hf' c)
  choose φ' hφ' using fun c => exists_algebraEdge_eq (((E c).map (dgPoints.algebra Y)).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  refine ⟨f', φ', fun c => (hφ' c).trans (hedge c).symm, fun p => ?_⟩
  -- the rings under the points
  let π := animatedAlgebras.piZero k
  obtain ⟨e₁, -, he₁⟩ := exists_inverse_edge he
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e₁ e (Edge.id _)).2
    (he₁.trans (Truncated.HomotopyCategory.homMk_id _).symm)
  have hinv : pointMap π Y.proj e₁ ≫ pointMap π Y.proj e = 𝟙 _ := by
    rw [AffineOpenPoints.pointMap_comp π Y.proj s, pointMap, Edge.map_id]
    exact nerve.homEquiv_id _
  have hiso : IsIso (pointMap π Y.proj e) := by
    rw [InfinityCat.CoreKan.isInvertibleEdge_iff_isIso] at he
    obtain ⟨s'⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e e₁ (Edge.id _)).2
      ((IsIso.inv_eq_of_inv_hom_id he₁ ▸ IsIso.hom_inv_id _).trans
        (Truncated.HomotopyCategory.homMk_id _).symm)
    refine ⟨pointMap π Y.proj e₁, ?_, hinv⟩
    rw [AffineOpenPoints.pointMap_comp π Y.proj s', pointMap, Edge.map_id]
    exact nerve.homEquiv_id _
  obtain ⟨θ, hθ⟩ := exists_algEquiv_of_isIso (dgPoints.pointRingEquiv y'.1)
    (dgPoints.pointRingEquiv y.1) (pointMap π Y.proj e)
  have key : ∀ c, (zeroHomologyMap (φ' c)).toRingHom =
      (zeroHomologyMap (φ c)).toRingHom.comp θ.toRingEquiv.toRingHom := fun c => by
    refine RingHom.ext fun x => (dgPoints.pointRingEquiv (yc c).1).injective ?_
    obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e (G c)
      ((E c).map (dgPoints.point Y))).2 (hE c).symm
    refine (dgPoints.pointMap_pointRingEquiv (E c) (hφ' c).symm x).symm.trans ?_
    refine Eq.trans ?_ (dgPoints.pointMap_pointRingEquiv (F c) (hφ c).symm (θ x))
    rw [← AffineOpenPoints.pointMap_comp π Y.proj t, CommAlgCat.hom_comp, AlgHom.comp_apply, hθ]
  obtain ⟨c, q, hq⟩ := hcover (PrimeSpectrum.comap θ.symm.toRingEquiv.toRingHom p)
  refine ⟨c, q, ?_⟩
  refine (congrArg (fun ψ => PrimeSpectrum.comap ψ q) (key c)).trans
    ((PrimeSpectrum.comap_comp_apply _ _ q).trans ?_)
  refine (congrArg (PrimeSpectrum.comap θ.toRingEquiv.toRingHom) hq).trans ?_
  exact PrimeSpectrum.ext (Ideal.ext fun x =>
    Iff.of_eq (congrArg (· ∈ p.asIdeal) (θ.symm_apply_apply x)))

end LanglandsTheory.KoszulCharts

end
