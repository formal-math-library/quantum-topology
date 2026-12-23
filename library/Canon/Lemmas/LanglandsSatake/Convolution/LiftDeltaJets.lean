import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.ClassicalLanglands.DModule.PointModules
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.LanglandsSatake.Convolution.JetEmbeddingLocus
import Canon.Lemmas.LanglandsSatake.Convolution.LiftSupportPreimage
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLocalForm
import Canon.Lemmas.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The lift of the delta module at every level

The sections of `q^! δ` with support on the locus of loop graphs are the structure module of the
jets, shifted by their dimension: the fibre of the locus over the origin is the jets.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_structureModule_iso`: `c^! O = O[d]`.
* `LanglandsSatake.nonempty_graphLift_delta_iso`: the lift of delta is the jets.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement Pretriangulated

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  LanglandsSatake.smooth_rationalPoint zariskiTopologyPoints

/-- `c^! O = O[d]` along a map smooth of relative dimension `d`. -/
theorem nonempty_shriekPullback_structureModule_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom]
    (c : X ⟶ Y) [Smooth c.left] (d : ℕ) [SmoothOfRelativeDimension d c.left]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    Nonempty ((shriekPullback c).obj ((singleFunctor _ 0).obj (structureModule Y)) ≅
      ((singleFunctor _ 0).obj (structureModule X))⟦(d : ℤ)⟧) :=
  ⟨(shriekPullbackSmoothIso c d).app _ ≪≫ (shiftFunctor _ (d : ℤ)).mapIso
    ((derivedInverseImageSingleIso c 0).app _ ≪≫
      (singleFunctor _ 0).mapIso (transferPullbackEvalIso c))⟩

section Closed

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ V : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf V))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include P I in
/-- Along `X ⟶ T ⟶ B`, smooth of relative dimension `d` and then closed, the inverse image of
the direct image of the functions of `T` is the functions of `X`, shifted by `d`. -/
theorem nonempty_shriekPullback_push_structureModule_iso {X T B : SmoothVariety k} (c : X ⟶ T)
    (p : T ⟶ B) [IsClosedImmersion (toSchemeHom p)] (d : ℕ)
    [SmoothOfRelativeDimension d c.hom.left] :
    Nonempty ((shriekPullback (c ≫ p).hom).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule p.hom).obj (structureModule T.obj))) ≅
      ((singleFunctor _ 0).obj (structureModule X.obj))⟦(d : ℤ)⟧) := by
  have := X.property.1
  have := T.property.1
  have := X.property.2.2
  have : IsClosedImmersion p.hom.left := ‹IsClosedImmersion (toSchemeHom p)›
  have : Smooth c.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨ep⟩ := nonempty_pull_push_iso P I p
  obtain ⟨eM⟩ := nonempty_directImage_singleObj_iso p.hom (structureModule T.obj)
  obtain ⟨cc⟩ := I.operations.pullComp c p
  let O : Hol.{w} T := ⟨_, holonomicComplexes_single _ isHolonomicDModule_structureModule⟩
  obtain ⟨eO⟩ := nonempty_shriekPullback_structureModule_iso c.hom d
  exact ⟨(shriekPullback (c ≫ p).hom).mapIso eM.symm ≪≫
    (holonomicComplexes X.obj).ι.mapIso
      ((cc.app ((P.holPush p).obj O)).symm ≪≫ (P.holPull c).mapIso (ep.app O)) ≪≫ eO⟩

omit [IsAlgClosed k] in
/-- The cohomology in degree `-d` of the direct image along a closed immersion of a module shifted
by `d` is its pushforward. -/
theorem nonempty_homology_directImage_shift_iso {X Z : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Z.hom] (i : X ⟶ Z) [IsClosedImmersion i.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (d : ℕ) :
    Nonempty ((homologyFunctor _ (-(d : ℤ))).obj
        ((directImage i).obj (((singleFunctor _ 0).obj M)⟦(d : ℤ)⟧)) ≅
      (pushforwardDModule i).obj M) := by
  obtain ⟨e⟩ := nonempty_directImage_singleObj_iso i M
  exact ⟨(homologyFunctor _ (-(d : ℤ))).mapIso
      (((directImage i).commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso e) ≪≫
    ((homologyFunctor _ 0).shiftIso (d : ℤ) _ 0 (by omega)).app _ ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _⟩

omit [IsAlgClosed k] [∀ V : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf V))] in
/-- A pushforward from a point along a closed immersion vanishes off the point. -/
theorem isZero_restrict_pushforward_point {B : Over (Spec (CommRingCat.of k))} [Smooth B.hom]
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ B) [IsClosedImmersion p.left]
    (O : SheafOfModules.{u} (differentialOperatorSheaf
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))))
    (W : B.left.Opens) (hW : ∀ x, p.left x ∉ W) :
    IsZero ((restrictModules W (differentialOperatorSheaf B)).obj
      ((pushforwardDModule p).obj O)) := by
  refine (IsZero.iff_id_eq_zero _).2 <| SheafOfModules.hom_ext <| PresheafOfModules.hom_ext
    fun U => ModuleCat.hom_ext <| LinearMap.ext fun s => ?_
  have hz : IsZeroOn ((pushforwardDModule p).obj O) W :=
    (isZeroOn_pushforwardDModule_iff _ _).2 fun V hV => by
      obtain rfl : V = ⊥ := eq_bot_iff.2 fun x hx => (hW x (hV hx)).elim
      exact RationalPoint.subsingleton_sections_bot _
  have := hz (W.ι ''ᵁ U.unop) (fun y hy => by
    obtain ⟨x, -, rfl⟩ := hy
    exact x.2)
  exact Subsingleton.elim (α := dSections ((pushforwardDModule p).obj O) (W.ι ''ᵁ U.unop)) _ _

include P I in
/-- The functions of a closed `p : T ⟶ B`, lifted along `q : Z ⟶ B` with support on `E`, are the
functions of `X`, smooth over `T`, if `X` holds the closed points of `E` over `T`. -/
private theorem nonempty_lift_pushforward_iso {Z B X T : Over (Spec (CommRingCat.of k))}
    (hZ : smoothSeparated k Z) (hB : smoothSeparated k B) (hX : smoothSeparated k X)
    (hT : smoothSeparated k T) [Smooth Z.hom] [Smooth B.hom] [QuasiCompact Z.hom] [Smooth X.hom]
    [Smooth T.hom] (q : Z ⟶ B) (p : T ⟶ B) (i : X ⟶ Z) (c : X ⟶ T) (hc : c ≫ p = i ≫ q)
    (hp : IsClosedImmersion p.left) (hi : IsClosedImmersion i.left) (E : Closeds Z.left) (d : ℕ)
    (hd : SmoothOfRelativeDimension d c.left)
    {M : SheafOfModules.{u} (differentialOperatorSheaf T)} (hM : M = structureModule T)
    (hW : IsZero ((restrictModules ⟨(Set.range p.left)ᶜ,
      hp.isClosedEmbedding.isClosed_range.isOpen_compl⟩ (differentialOperatorSheaf B)).obj
        ((pushforwardDModule p).obj M)))
    (hE : ∀ x, i.left x ∈ E) (hpt : ∀ z : Z.left, IsClosed {z} → z ∈ E →
      q.left z ∈ Set.range p.left → z ∈ Set.range i.left) :
    Nonempty ((homologyFunctor _ (-(d : ℤ))).obj
        ((derivedSupportedSections E (differentialOperatorSheaf Z)).obj
          ((shriekPullback q).obj ((singleFunctor _ 0).obj ((pushforwardDModule p).obj M)))) ≅
      (pushforwardDModule i).obj (structureModule X)) := by
  obtain ⟨Z', rfl⟩ : ∃ Z' : SmoothVariety k, Z'.obj = Z := ⟨⟨Z, hZ⟩, rfl⟩
  obtain ⟨B', rfl⟩ : ∃ B' : SmoothVariety k, B'.obj = B := ⟨⟨B, hB⟩, rfl⟩
  obtain ⟨X', rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨T', rfl⟩ : ∃ T' : SmoothVariety k, T'.obj = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨q', rfl⟩ : ∃ q' : Z' ⟶ B', q'.hom = q := ⟨ObjectProperty.homMk q, rfl⟩
  obtain ⟨p', rfl⟩ : ∃ p' : T' ⟶ B', p'.hom = p := ⟨ObjectProperty.homMk p, rfl⟩
  obtain ⟨i', rfl⟩ : ∃ i' : X' ⟶ Z', i'.hom = i := ⟨ObjectProperty.homMk i, rfl⟩
  obtain ⟨c', rfl⟩ : ∃ c' : X' ⟶ T', c'.hom = c := ⟨ObjectProperty.homMk c, rfl⟩
  subst hM
  have hcp : c' ≫ p' = i' ≫ q' := by ext1; exact hc
  let D : Z'.obj.left.Opens := E.compl
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf Z'.obj)))
  obtain ⟨R, adjR, hR, -⟩ := exists_derived_restrictModules_adjunction.{w, u + 1} D
    (differentialOperatorSheaf Z'.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections adjR
    ((shriekPullback q'.hom).obj
      ((singleFunctor _ 0).obj ((pushforwardDModule p'.hom).obj (structureModule T'.obj))))
  have : IsClosedImmersion (toSchemeHom i') := hi
  have : IsClosedImmersion (toSchemeHom p') := hp
  obtain ⟨e⟩ := nonempty_sectionsSupport_iso_of_preimage P I q' D adjR
    ⟨(Set.range (toSchemeHom p'))ᶜ, hp.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    (holonomicComplexes_single _
      (isHolonomicDModule_pushforward p' isHolonomicDModule_structureModule)) hW _ δ hΔ
    (supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z'.obj) _) i'
    (fun x hx => hx (hE x)) fun y => by
      by_cases hy : pointImage y ∈ E
      swap
      · exact Or.inl hy
      by_cases hq : toSchemeHom q' (pointImage y) ∈ Set.range (toSchemeHom p')
      · refine Or.inr (Or.inr (hpt _ ?_ hy hq))
        have := (toSchemeHom y).isClosedEmbedding.isClosed_range
        rwa [show Set.range (toSchemeHom y) = {pointImage y} from
          Set.range_eq_singleton_iff.2 fun o => congrArg (toSchemeHom y)
            (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)] at this
      · exact Or.inr (Or.inl hq)
  obtain ⟨f⟩ := nonempty_shriekPullback_push_structureModule_iso P I c' p' d
  obtain ⟨g⟩ := nonempty_homology_directImage_shift_iso i'.hom (structureModule X'.obj) d
  rw [hcp] at f
  exact ⟨(homologyFunctor _ _).mapIso (e ≪≫ (directImage i'.hom).mapIso f) ≪≫ g⟩

end Closed

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (a N : ℕ)

include hG P in
/-- **The lift of delta is the structure module of the jets.** -/
theorem nonempty_graphLift_delta_iso [Smooth (affineJetScheme k H (2 * a)).hom] :
    Nonempty ((graphLift ρ a (a + N)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) ≅
      (pushforwardDModule (jetEmbedding ρ a N)).obj
        (DModule.structureSheaf (affineJetScheme k H (2 * a))).obj) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)), HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (differentialOperatorSheaf V)) := fun V => HasDerivedCategory.standard _
  have hp : IsClosedImmersion (ρ.loopPoint (K := k) (a + N) 1).left := by
    have := ρ.isProper_latticeAmbient (a + N) k
    have : IsSeparated (ρ.latticeAmbient (a + N) k).hom := inferInstance
    have : IsClosedImmersion ((ρ.loopPoint (K := k) (a + N) 1).left ≫
        (ρ.latticeAmbient (a + N) k).hom) := by
      rw [Over.w]
      have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
        rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
        infer_instance
      exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
    exact IsClosedImmersion.of_comp (ρ.loopPoint (K := k) (a + N) 1).left
      (ρ.latticeAmbient (a + N) k).hom
  have hZ : (graphLocus ρ a (a + N) : Set (graphAmbient ρ a (a + N)).left) =
      loopGraphLocus ρ a N := coe_graphLocus ρ a N
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  exact nonempty_lift_pushforward_iso hP I (Z := graphAmbient ρ a (a + N))
    (B := ρ.latticeAmbient (a + N) k) (X := affineJetScheme k H (2 * a))
    (T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))
    (graphVariety ρ a (a + N)).property (ambientVariety ρ (a + N)).property
    ⟨‹_›, inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
    ⟨LanglandsSatake.smooth_rationalPoint, inferInstanceAs (IsSeparated (Spec.map _)),
      inferInstanceAs (QuasiCompact (Spec.map _))⟩
    (graphLattice ρ a (a + N)) (ρ.loopPoint (K := k) (a + N) 1) (jetEmbedding ρ a N)
    (Over.homMk (affineJetScheme k H (2 * a)).hom (by
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = _
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      exact Category.comp_id _))
    (jetEmbedding_graphLattice ρ a N hG P).symm hp (isClosedImmersion_jetEmbedding ρ a N)
    (graphLocus ρ a (a + N)) (jetsDimension k H (2 * a)) (smoothOfRelativeDimension_jets hG (2 * a))
    rfl (isZero_restrict_pushforward_point (ρ.loopPoint (K := k) (a + N) 1) _ _
      fun x hx => hx ⟨x, rfl⟩)
    (fun x => hZ.ge (range_jetEmbedding_subset ρ a N hG ⟨x, rfl⟩)) fun z hz hzE ⟨o, ho⟩ =>
      mem_range_jetEmbedding ρ a N hG P (hZ.subset hzE) hz (ho.symm.trans
        (congrArg (ρ.loopPoint (a + N) (1 : LoopGroup k H k)).left
          (@Subsingleton.elim (PrimeSpectrum k) _ _ _)))

end LanglandsSatake

end
