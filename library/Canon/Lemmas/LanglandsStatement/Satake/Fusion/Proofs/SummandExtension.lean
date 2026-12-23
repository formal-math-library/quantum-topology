import Canon.Lemmas.LanglandsSatake.Torus.IndProjective
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.ClosedStructure
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.DiagonalLocus
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.PairSupports
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.SectionMaps
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SectionCovers
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SeparatedPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.PowerDiagonals

/-!
# Pushforwards along sections are intermediate extensions

Let `s` be a section of the Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` of a torus over the square
of a smooth connected curve.  The pushforward of `O[-2]` along `s` is perverse, and it is the
intermediate extension of its restriction to the pairs of different points of the curve.

## Main results

* `LanglandsStatement.mem_of_hasPointsIn`: points whose rational points lie in a cut-out locus.
* `LanglandsStatement.cutOut_range_pairSection`: the values of a section are cut out.
* `LanglandsStatement.exists_isIntermediateExtensionFrom`: the pushforward along a section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry InfinityCat SatakeTheory
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus
open ClassicalLanglands (dimensionLocus dimensionLocus_eq_top_of_smoothOfRelativeDimension)
open ClassicalLanglands.CurveBridge (quasiCompact_of_isSeparated)
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh structureSheaf
  underlyingPullback_structureSheaf)
open LanglandsTheory (hoPullback hoPullback_comp)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding isReduced_obj_classicalPointAt
  zeroCrystals)
open SatakeTheory.CoarseFunctor (hoPull isShift_underlyingPullback)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **A point of finite type whose rational points go to a set** lies in each cut-out locus that
contains this set. -/
theorem mem_of_hasPointsIn {W : ClassicalPrestack k} {S O Z : Set W.obj} (h : CutOut W S O)
    (hZ : ∀ b ∈ Z, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → b ∈ S) {a : W.obj}
    [Algebra.FiniteType k (W.p.obj a)] (ha : _root_.IsReduced (W.p.obj a))
    (haZ : HasPointsIn W a Z) : a ∈ S := by
  obtain ⟨t, ht⟩ := h a ha
  refine (ht a (𝟙 a) ha).1.2 fun x hx => by_contra fun hne => ?_
  rw [W.p.map_id] at hne
  have : Nontrivial (Localization.Away x) := not_subsingleton_iff_nontrivial.1 fun h' =>
    hne (ha.eq_zero _ ((IsLocalization.subsingleton_iff (M := .powers x)).1 h'))
  have : Algebra.FiniteType k (Localization.Away x) :=
    .trans (S := W.p.obj a) inferInstance (IsLocalization.finiteType_of_monoid_fg (.powers x) _)
  obtain ⟨f⟩ := exists_algHom_of_isAlgClosed (k := k) (R := Localization.Away x)
  obtain ⟨b, m, ⟨e⟩, hm⟩ := MainEquivalence.exists_hom_of_map (a := a)
    (P := fun {R} g => Nonempty (R ≅ CommAlgCat.of k k) ∧ g.hom x ≠ 0)
    (g := CommAlgCat.ofHom (f.comp (IsScalarTower.toAlgHom k (W.p.obj a) _)))
    ⟨⟨Iso.refl _⟩, ((IsLocalization.Away.algebraMap_isUnit x).map f).ne_zero⟩
  obtain ⟨c, hc, ⟨i⟩⟩ := haZ b ⟨e⟩ ⟨m⟩
  have key {b' : W.obj} (e' : W.p.obj b' ≅ CommAlgCat.of k k) : _root_.IsReduced (W.p.obj b') :=
    isReduced_of_injective _ (CommAlgCat.algEquivOfIso e').injective
  let e' := W.p.mapIso i.symm ≪≫ e
  exact hm ((ht b m (key e)).1.1 (h.mem_of_hom i.inv (key e') (key e) (hZ c hc ⟨e'⟩)) x hx)

variable {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- There are pairs of different points. -/
theorem nonempty_differentPairs :
    (differentPairs X : Set (power X (ULift.{u} Bool)).left).Nonempty := by
  obtain ⟨z, hz⟩ := exists_coord_ne (X := X)
  refine Set.nonempty_iff_ne_empty.2 fun h => hz ?_
  have : AlgebraicGeometry.IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of k)))
  exact coord_eq_of_range_subset (by simp [h])

variable [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **The values of a section of `Gr_{T,X²}` are cut out**, together with the points that avoid
them. -/
theorem cutOut_range_pairSection (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    CutOut (pairPrestack M X) (Set.range (pairSection s).obj)
      (avoiding _ (Set.range (pairSection s).obj)) := by
  have hX := smoothSeparatedFiniteType_power X
  have := hX.1
  have := hX.2.1
  have := quasiCompact_of_isSeparated X.hom
  refine cutOut_avoiding fun a => ?_
  obtain ⟨t, ht⟩ := (isIndProjectiveOnAlgebras_torus _).exists_finset_map_eq_iff
    (sectionPoint s (Point.x a.2)) a.2
  refine ⟨t, fun b φ => Iff.trans ?_ (ht b.1 φ.1)⟩
  let F := grassmannian X (torusScheme k M) (ULift.{u} Bool)
  rw [show F.map φ.1 (sectionPoint s (Point.x a.2)) = sectionPoint s (Point.x b.2) from
    (Point.map_map _ _ _).trans (congrArg (sectionPoint s) (congrArg Point.x φ.2)),
    show F.map φ.1 a.2 = b.2 from φ.2]
  refine ⟨?_, fun h => ⟨⟨b.1, Point.x b.2⟩, Sigma.ext rfl (heq_of_eq h)⟩⟩
  rintro ⟨c, rfl⟩
  exact congrArg (sectionPoint s) (x_sectionPoint s c.2)

/-- **The pushforward of `O[-2]` along a section of `Gr_{T,X²}`** is the intermediate extension of
its restriction to the pairs of different points. -/
theorem exists_isIntermediateExtensionFrom (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    ∃ (S O : Set (pairPrestack M X).obj)
      (N : StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)),
      CutOut (pairPrestack M X) S O ∧ CoversLocus (pairSection s) S ∧
        N.as.as ∈ zeroCrystals (pairPrestack M X) O ∧
        IsShift _ (-2) (structureSheaf _) ((hoPull (deRhamMap (pairSection s))).obj N).as.as ∧
        IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X))
          N.as.as := by
  let W : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_power X⟩
  have hW : dimensionLocus W.obj 2 = ⊤ := by
    simpa using dimensionLocus_power (X := X) (I := ULift.{u} Bool)
  have : IsIntegral W.obj.left := isIntegral_power
  have hcut := cutOut_range_pairSection s
  have hG := coversLocus_powerSection s
  have hff (a b : (schemePrestack W.obj).obj)
      (_ : _root_.IsReduced ((schemePrestack W.obj).p.obj b)) :=
    powerSection_map_bijective s a b
  obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh _) (-2)
    (structureSheaf (schemePrestack W.obj).deRham)
  obtain ⟨N, hN, ⟨j⟩⟩ := hG.exists_hoPullback_iso hff hcut (hoObj y)
  have e : IsShift _ (-2) (structureSheaf (schemePrestack W.obj).deRham)
      ((hoPullback (pairSection s)).obj N).as.as := (hy _).2 ⟨j.symm⟩
  refine ⟨_, _, N, hcut, hG, hN, e, isPerverse_of_coversLocus hW hcut hG hff hN e,
    fun K hK hKZ => subsingleton_hom_of_mem_zeroCrystals hW hcut hG hff hN e
      nonempty_differentPairs (fun _ hb => pairSection_mem_avoiding hb)
      ((mem_perverseCoconnective_iff_hasChartBound _ K).1 hK) (isSupportedIn_equalPairs_iff.1 hKZ),
    fun m y hy hyZ i hi => ?_⟩
  have := hy.1.isDomain
  have := hy.1.smooth
  have : Algebra.FiniteType k ((pairPrestack M X).p.obj (classicalPointAt y)) :=
    .equiv inferInstance (pointAlgebraEquiv (pairPrestack M X) y)
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have hyL : classicalPointAt y ∈ equalLocus M X := mem_of_hasPointsIn cutOut_equalLocus (by
    rintro _ ⟨z, hz, rfl⟩ -
    exact mem_equalLocus_iff.2 hz) (isReduced_obj_classicalPointAt y) hyZ
  let V : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨X, this, inferInstance, quasiCompact_of_isSeparated X.hom⟩
  have hV : dimensionLocus V.obj 1 = ⊤ :=
    dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := X) 1
  have e' : IsShift _ (-2) (structureSheaf (schemePrestack V.obj).deRham)
      ((hoPullback (diagonalSection s)).obj N).as.as := by
    have h := isShift_underlyingPullback (deRhamMap (ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map (tuple fun _ : ULift.{u} Bool => 𝟙 X)))) e
    rwa [underlyingPullback_structureSheaf] at h
  refine valueVanishes_of_coversLocus hV e' (L := (· ∈ equalLocus M X))
    (fun f => mem_equalLocus_of_hom f) cutOut_equalLocus ?_ hcut (fun f h c g => h c (f ≫ g)) hN
    (coversLocus_diagonalSection s)
    (fun b => (coord_diagonalSection s b _).trans (coord_diagonalSection s b _).symm) hy hyL
    (by push_cast; omega)
  rintro _ b f ⟨c, rfl⟩
  exact ⟨⟨b.1, (algSpec (CommRingCat.of k)).map f.1.op ≫ c.2⟩,
    Sigma.ext rfl (heq_of_eq ((Point.map_map _ _ _).symm.trans f.2))⟩

end LanglandsStatement

end
