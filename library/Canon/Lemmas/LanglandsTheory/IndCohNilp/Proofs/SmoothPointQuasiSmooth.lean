import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Conditions
import Canon.Lemmas.DerivedGeometry.SmoothPointFiniteness
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.RingTheory.FiniteTypeSource

/-!
# Quasi-smooth smooth points, kernel-light

Once an atlas has quasi-smooth members of finite type, every affine smooth over the prestack is
one too, since both properties ascend along smooth maps and descend along covers.
These are kernel-light forms of the lemmas of
`Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.

## Main results

* `LanglandsTheory.KoszulCharts.finiteType_isQuasiSmooth_of_edge`: ascent along an edge.
* `LanglandsTheory.KoszulCharts.finiteType_isQuasiSmooth_of_isSmoothPoint`: every smooth point.
* `LanglandsTheory.KoszulCharts.isQuasiSmoothStack_of_atlas`: the stack.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat
open InfinityCat (IsEquivalence IsInvertibleEdge)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

/-- A prime seen through isomorphisms by a composite of two morphisms is seen by the map of which
the first is the reading.  All maps are variables, so that this is checked without unfolding
them. -/
theorem mem_range_comap_of_equiv {K A C : Type u} [CommRing K] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] {X Y Z : CommAlgCat.{u} K} (eX : A ≃ₐ[K] X) (eY : C ≃ₐ[K] Y)
    (φ : A →ₐ[K] C) (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) (F : X ⟶ Z) (hF : F = f₁ ≫ f₂)
    (h₁ : ∀ c, f₁.hom (eX c) = eY (φ c)) {p : PrimeSpectrum A}
    (hp : PrimeSpectrum.comap eX.symm.toAlgHom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap F.hom.toRingHom)) :
    p ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) := by
  subst hF
  obtain ⟨q, hq⟩ := hp
  refine ⟨PrimeSpectrum.comap eY.toAlgHom.toRingHom (PrimeSpectrum.comap f₂.hom.toRingHom q),
    PrimeSpectrum.ext (Ideal.ext fun c => ?_)⟩
  refine Iff.trans ?_ (Iff.of_eq (congrArg (· ∈ p.asIdeal) (eX.symm_apply_apply c)))
  show f₂.hom (eY (φ c)) ∈ q.asIdeal ↔
    eX c ∈ (PrimeSpectrum.comap eX.symm.toAlgHom.toRingHom p).asIdeal
  rw [← hq, ← h₁]
  rfl

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}

/-- **Finite type and quasi-smoothness ascend along smooth maps of dg points.** -/
theorem finiteType_isQuasiSmooth_of_edge {x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : animatedAlgebras.IsSmooth (Y.proj.app _ ((dgPoints.point Y).app _ e.edge)))
    (h : Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x))) :
    Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ y)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ y)) := by
  let alg := dgPoints.algebra Y
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map alg).ofEq (algebraVertex_algebraOf _).symm
    (algebraVertex_algebraOf _).symm)
  obtain ⟨hflat, hs⟩ := isFlatMap_and_smooth_of_edge e hφ he
  have hft : Algebra.FiniteType k (algebraOf (alg.app _ y)).1.zeroHomology := by
    let := (zeroHomologyMap φ).toRingHom.toAlgebra
    have : IsScalarTower k (algebraOf (alg.app _ x)).1.zeroHomology
        (algebraOf (alg.app _ y)).1.zeroHomology :=
      IsScalarTower.of_algebraMap_eq fun c => ((zeroHomologyMap φ).commutes c).symm
    have : Algebra.Smooth (algebraOf (alg.app _ x)).1.zeroHomology
        (algebraOf (alg.app _ y)).1.zeroHomology := hs
    exact h.1.trans inferInstance
  refine ⟨hft, ?_⟩
  have := h.1
  have := hft
  rw [← mapZeroHomology_eq_zeroHomologyMap] at hs
  exact isQuasiSmoothAlgebra_of_smooth hflat hs (algebraOf _).2 (algebraOf _).2 h.2

omit [IsNoetherianRing k] in
/-- A prime of `H₀` of a dg point seen by an edge of points is seen by the map of algebras of any
edge of dg points through which that edge factors. -/
theorem mem_range_comap_zeroHomologyMap {x w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : Edge x w)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ E.edge) {t : Y.points _⦋0⦌}
    {j : Edge ((dgPoints.point Y).app _ w) t} {e : Edge ((dgPoints.point Y).app _ x) t}
    (T : Edge.CompStruct (E.map (dgPoints.point Y)) j e)
    {p : PrimeSpectrum (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology}
    (h : PrimeSpectrum.comap (dgPoints.piZeroEquiv x).symm.toAlgHom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom)) :
    p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap φ).toRingHom) := by
  have hcomp : pointMap (animatedAlgebras.piZero k) Y.proj e =
      pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y)) ≫
        pointMap (animatedAlgebras.piZero k) Y.proj j :=
    (nerve.homEquiv_comp (T.map (Y.proj ≫ animatedAlgebras.piZero k))).symm
  exact mem_range_comap_of_equiv (dgPoints.piZeroEquiv x) (dgPoints.piZeroEquiv w)
    (zeroHomologyMap φ) (pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y)))
    (pointMap (animatedAlgebras.piZero k) Y.proj j) (pointMap (animatedAlgebras.piZero k) Y.proj e)
    hcomp (dgPoints.pointMap_piZeroEquiv E hφ.symm (E.map (dgPoints.point Y)) rfl) h

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- An edge of points whose class is a composite of classes of smooth edges is smooth. -/
theorem isSmooth_of_homMk_comp [Quasicategory Y.points] {a b c : Y.points _⦋0⦌} (p : Edge a b)
    (q : Edge b c) (r : Edge a c)
    (h : homMk (V := (truncation 2).obj Y.points) p.toTruncated ≫
        homMk (V := (truncation 2).obj Y.points) q.toTruncated =
      homMk (V := (truncation 2).obj Y.points) r.toTruncated)
    (hp : animatedAlgebras.IsSmooth (Y.proj.app _ p.edge))
    (hq : animatedAlgebras.IsSmooth (Y.proj.app _ q.edge)) :
    animatedAlgebras.IsSmooth (Y.proj.app _ r.edge) := by
  obtain ⟨T⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff p q r).2 h
  let T' := T.map Y.proj
  have h' := isSmooth_δ_one T'.simplex (by rw [T'.d₂]; exact hp) (by rw [T'.d₀]; exact hq)
  rw [T'.d₁] at h'
  exact h'

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- An invertible edge of points has an invertible edge back whose class is its inverse. -/
theorem exists_inverse_edge [Quasicategory Y.points] {a b : Y.points _⦋0⦌} {j : Edge a b}
    (hj : IsInvertibleEdge j) : ∃ j' : Edge b a, IsInvertibleEdge j' ∧
      homMk (V := (truncation 2).obj Y.points) j'.toTruncated ≫
        homMk (V := (truncation 2).obj Y.points) j.toTruncated = 𝟙 _ := by
  have hji : IsIso (homMk (V := (truncation 2).obj Y.points) j.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
  obtain ⟨j', hj'⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := Y.points)
    (inv (homMk (V := (truncation 2).obj Y.points) j.toTruncated))
  refine ⟨j', ?_, by rw [hj', IsIso.inv_hom_id]⟩
  refine (InfinityCat.isInvertibleEdge_iff_edge _).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)
  rw [hj']
  infer_instance

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- An invertible edge of points is smooth. -/
theorem isSmooth_proj_of_isInvertibleEdge {a b : Y.points _⦋0⦌} {e : Edge a b}
    (he : IsInvertibleEdge e) : animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) :=
  animatedAlgebras.isSmooth_of_isInvertibleEdge (e.map Y.proj) (he.map Y.proj)

/-- **The affines smooth over a prestack with a quasi-smooth atlas are quasi-smooth.**  If every
member of a smooth atlas is equivalent to a dg point with a quasi-smooth algebra of finite type,
every smooth dg point has such an algebra. -/
theorem finiteType_isQuasiSmooth_of_isSmoothPoint (hT : IsEquivalence (toAnimated k))
    {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌} (hv : IsSmoothAtlas Y v)
    (hvqs : ∀ i, ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (j : Edge ((dgPoints.point Y).app _ w) (v i)), IsInvertibleEdge j ∧
        Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ∧
          DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ w)))
    {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hx : IsSmoothPoint Y ((dgPoints.point Y).app _ x)) :
    Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)) := by
  obtain ⟨hdq, hYq, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  obtain ⟨t, e, f, he, hf, hcover⟩ := exists_smooth_cover_of_isSmoothPoint hv hx
  choose w j hj using fun i => (isEquivalence_dgPoints_fst hT Y).exists_invertible_edge_to (t i)
  choose u g hg hft hqs using hvqs
  choose j' hj'i hj' using fun i => exists_inverse_edge (hj i)
  have lift : ∀ {a b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      (m : hoObj ((dgPoints.point Y).app _ a) ⟶ hoObj ((dgPoints.point Y).app _ b)),
      ∃ E : Edge a b,
        homMk (V := (truncation 2).obj Y.points) (E.map (dgPoints.point Y)).toTruncated = m :=
    fun {a b} m => by
      obtain ⟨E, hE⟩ := InfinityCat.TwoCells.exists_homMk_eq
        (E := (dgPoints Y : SSet.{u + 1})) (x := a) (y := b)
        (P.preimage (X := hoObj a) (Y := hoObj b) m)
      exact ⟨E, (congrArg P.map hE).trans (P.map_preimage (X := hoObj a) (Y := hoObj b) m)⟩
  -- the cover and the members, lifted to dg points
  choose E hE using fun i => lift (homMk (V := (truncation 2).obj Y.points) (e i).toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) (j' i).toTruncated)
  choose F hF using fun i => lift (homMk (V := (truncation 2).obj Y.points) (g i).toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) (f i).toTruncated ≫
      homMk (V := (truncation 2).obj Y.points) (j' i).toTruncated)
  have hEs : ∀ i, animatedAlgebras.IsSmooth (Y.proj.app _ ((E i).map (dgPoints.point Y)).edge) :=
    fun i => isSmooth_of_homMk_comp (e i) (j' i) ((E i).map (dgPoints.point Y)) (hE i).symm (he i)
      (isSmooth_proj_of_isInvertibleEdge (hj'i i))
  have hmem : ∀ i, Algebra.FiniteType k
      (algebraOf ((dgPoints.algebra Y).app _ (w i))).1.zeroHomology ∧
        DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ (w i))) := fun i => by
    obtain ⟨fj, hfj⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := Y.points)
      (homMk (V := (truncation 2).obj Y.points) (f i).toTruncated ≫
        homMk (V := (truncation 2).obj Y.points) (j' i).toTruncated)
    have hfjs := isSmooth_of_homMk_comp (f i) (j' i) fj hfj.symm (hf i)
      (isSmooth_proj_of_isInvertibleEdge (hj'i i))
    have hFs := isSmooth_of_homMk_comp (g i) fj ((F i).map (dgPoints.point Y))
      ((congrArg (_ ≫ ·) hfj).trans (hF i).symm) (isSmooth_proj_of_isInvertibleEdge (hg i)) hfjs
    exact finiteType_isQuasiSmooth_of_edge (F i) hFs ⟨hft i, hqs i⟩
  -- the maps of algebras
  let alg := dgPoints.algebra Y
  choose φ hφ using fun i => exists_algebraEdge_eq (((E i).map alg).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  have hmap : ∀ i, IsFlatMap (φ i) ∧ (zeroHomologyMap (φ i)).toRingHom.Smooth := fun i =>
    isFlatMap_and_smooth_of_edge (E i) (hφ i) (hEs i)
  have hsurj : ∀ p, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ i)).toRingHom) := fun p => by
    obtain ⟨i, hi⟩ := hcover
      (PrimeSpectrum.comap (dgPoints.piZeroEquiv x).symm.toAlgHom.toRingHom p)
    obtain ⟨T⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff ((E i).map (dgPoints.point Y))
      (j i) (e i)).2 ((congrArg (· ≫ _) (hE i)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hj' i)).trans (Category.comp_id _))))
    exact ⟨i, mem_range_comap_zeroHomologyMap (E i) (hφ i) T hi⟩
  have (i : ι) : Algebra.FiniteType k
      (algebraOf ((dgPoints.algebra Y).app _ (w i))).1.zeroHomology := (hmem i).1
  have : Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology :=
    RingHom.finiteType_of_smooth_cover (fun i => zeroHomologyMap (φ i)) (fun i => (hmap i).2) hsurj
  refine ⟨this, isQuasiSmoothAlgebra_of_smooth_cover (fun i => (hmap i).1) (fun i => ?_)
    (fun p => ?_) (algebraOf _).2 (fun i => (algebraOf _).2) fun i => (hmem i).2⟩
  · rw [mapZeroHomology_eq_zeroHomologyMap]
    exact (hmap i).2
  · obtain ⟨i, hi⟩ := hsurj p
    exact ⟨i, by rwa [mapZeroHomology_eq_zeroHomologyMap]⟩

/-- **A stack with an atlas by quasi-smooth affines is quasi-smooth.** -/
theorem isQuasiSmoothStack_of_atlas (hT : IsEquivalence (toAnimated k)) (hY : IsArtinStack Y)
    (hlaft : IsLocallyAlmostOfFiniteType Y) {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}
    (hv : IsSmoothAtlas Y v)
    (hvqs : ∀ i, ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (j : Edge ((dgPoints.point Y).app _ w) (v i)), IsInvertibleEdge j ∧
        DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ w))) :
    IsQuasiSmoothStack Y := by
  refine hY.isQuasiSmoothStack_iff.2 ⟨hlaft, fun y =>
    (finiteType_isQuasiSmooth_of_isSmoothPoint hT hv (fun i => ?_) ?_).2⟩
  · obtain ⟨w, j, hj, hqs⟩ := hvqs i
    have := Y.quasicategory_points
    obtain ⟨j', hj'i, -⟩ := exists_inverse_edge hj
    have hw : IsSmoothPoint Y ((dgPoints.point Y).app _ w) :=
      IsSmoothPoint.of_isInvertibleEdge (hv.1 i) j' hj'i
    exact ⟨w, j, hj, finiteType_zeroHomology_smoothPoints hlaft
      ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩, hqs⟩
  · have h := (y.2 (SimplexCategory.σ 0)).1
    rwa [show (dgPoints Y : SSet.{u + 1}).δ 1
        ((dgPoints Y : SSet.{u + 1}).map (SimplexCategory.σ 0).op y.1) = y.1 from
      (dgPoints Y : SSet.{u + 1}).δ_comp_σ_succ_apply (i := (0 : Fin 1)) y.1] at h

end LanglandsTheory.KoszulCharts

end
