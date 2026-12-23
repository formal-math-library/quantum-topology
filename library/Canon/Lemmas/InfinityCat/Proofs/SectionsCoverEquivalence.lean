import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.CartesianOfReflective
import Canon.Lemmas.InfinityCat.Proofs.StableCoverEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks
import Canon.Lemmas.InfinityCat.StableSections.ReflectiveValues
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# A functor to coCartesian sections is an equivalence when it is one on a finite cover

Let `q` be a coCartesian fibration with stable cocomplete fibres and left adjoint transports, and
`Φ` a functor from the fibre over `s` to the coCartesian sections over a map `v : K ⟶ S`, whose
values are transports out of `s`, as pullback from a scheme to its affine points.  Let finitely
many reflective parts of `K` with strongly initial centres be given such that transport to the
centres has fully faithful right adjoints, so does transport along the tracks of the reflections,
with base change between the two, and both families detect zero objects.  Then `Φ` is an
equivalence.

## Main results

* `InfinityCat.MarkedPair.isEquivalence_of_reflective_cover`
-/

universe w u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

variable {E S K : SSet.{u}} {q : E ⟶ S}

variable (q) in
/-- The fibre over a vertex, as a quasicategory. -/
abbrev fibreCategory [InnerFibration q] (s : S _⦋0⦌) : SSet.QCat.{u} :=
  ⟨(fibre q s : SSet.{u}), quasicategory_fibre q s⟩

namespace MarkedPair

/-- The values of a section at the ends of an edge correspond under transport along it. -/
theorem nonempty_iso_sectionsOverValue [Quasicategory S] (hq : IsCoCartesianFibration q)
    {v : K ⟶ S} {y z : K _⦋0⦌} (τ : SSet.Edge y z)
    {T : (fibre q (v.app _ y) : SSet.{u}) ⟶ fibre q (v.app _ z)}
    (hT : IsAssociatedFunctor q (τ.map v) T) (b : (sectionsOver q v) _⦋0⦌) :
    Nonempty (hoObj (T.app _ ((sectionsOverValue q v y).app _ b)) ≅
      hoObj ((sectionsOverValue q v z).app _ b)) := by
  let m := InfinityCat.sectionsAt.value q (fst K (Δ[0] : SSet.{u}) ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) b
  refine IsAssociatedFunctor.nonempty_hoObj_iso hq hT _ (e := m.app _ τ.edge)
    (InfinityCat.sectionsAt.isCoCartesianEdge_value b τ.edge) ?_ ?_ ?_
  · rw [← NatTrans.comp_app_apply, InfinityCat.sectionsAt.value_comp]
    exact congrArg (fun φ : K ⟶ S => φ.app (op ⦋1⦌) τ.edge) (baseAt_fst v)
  · rw [← δ_naturality_apply, τ.src_eq, sectionsOverValue_app_val]
  · rw [← δ_naturality_apply, τ.tgt_eq, sectionsOverValue_app_val]

variable [Quasicategory S] [Quasicategory K] [InnerFibration q] [UnivLE.{w, u}]

/-- **A functor to coCartesian sections is an equivalence if it is one on a finite cover by
reflective parts.** -/
theorem isEquivalence_of_reflective_cover (hq : IsCoCartesianFibration q)
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hcol : ∀ (s) (L : SSet.{u}), (∀ n, Small.{w} (L.obj n)) →
      HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hadj : ∀ {s t : S _⦋0⦌} (f : SSet.Edge s t),
      ∃ (T : fibreCategory q s ⟶ fibreCategory q t) (R : fibreCategory q t ⟶ fibreCategory q s),
        IsAssociatedFunctor q f T.hom ∧ Nonempty (InfinityCat.Adjunction T R))
    {v : K ⟶ S} {s : S _⦋0⦌} (Φ : (fibre q s : SSet.{u}) ⟶ sectionsOver q v)
    (e : ∀ y : K _⦋0⦌, SSet.Edge s (v.app _ y))
    (hΦ : ∀ y, IsAssociatedFunctor q (e y) (Φ ≫ sectionsOverValue q v y))
    {ι : Type} [Finite ι] (A : ι → K.Subcomplex) (r : ∀ i, K ⟶ (A i : SSet.{u}))
    (H : ι → ((Δ[1] : SSet.{u}) ⊗ K ⟶ K))
    (h₀ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H i = 𝟙 _)
    (h₁ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H i = r i ≫ (A i).ι)
    (hA : ∀ i, Δ[1] ◁ (A i).ι ≫ H i = snd _ _ ≫ (A i).ι)
    (hinv : ∀ i (y : K _⦋0⦌), K.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H i ≫ r i ≫ (A i).ι)))
    (c : ∀ i, (A i : SSet.{u}) _⦋0⦌) (hc : ∀ i, IsStronglyInitial (c i))
    (hcover : ∀ i, ∃ (T : fibreCategory q s ⟶ fibreCategory q (v.app _ ((A i).ι.app _ (c i))))
      (R : fibreCategory q (v.app _ ((A i).ι.app _ (c i))) ⟶ fibreCategory q s)
      (adj : InfinityCat.Adjunction T R), IsAssociatedFunctor q (e _) T.hom ∧
        IsIso adj.homotopyCategoryAdjunction.counit ∧
        ∀ (y : K _⦋0⦌) (τ : SSet.Edge y ((A i).ι.app _ ((r i).app _ y))),
          τ.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H i) →
          ∃ (T' : fibreCategory q (v.app _ y) ⟶
              fibreCategory q (v.app _ ((A i).ι.app _ ((r i).app _ y))))
            (R' : fibreCategory q (v.app _ ((A i).ι.app _ ((r i).app _ y))) ⟶
              fibreCategory q (v.app _ y))
            (adj' : InfinityCat.Adjunction T' R'), IsAssociatedFunctor q (τ.map v) T'.hom ∧
              IsIso adj'.homotopyCategoryAdjunction.counit ∧
              ∀ M, ∃ N, Nonempty (hoObj ((Φ ≫ sectionsOverValue q v y).app _ (R.hom.app _ M)) ≅
                hoObj (R'.hom.app _ N)))
    (hdet₀ : ∀ x, (∀ i, IsZero (hoObj
      ((Φ ≫ sectionsOverValue q v ((A i).ι.app _ (c i))).app _ x))) → IsZero (hoObj x))
    (hdet : ∀ (y : K _⦋0⦌) (x : (fibre q (v.app _ y) : SSet.{u}) _⦋0⦌),
      (∀ i (τ : SSet.Edge y ((A i).ι.app _ ((r i).app _ y))),
        τ.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H i) →
        ∀ T', IsAssociatedFunctor q (τ.map v) T' → IsZero (hoObj (T'.app _ x))) →
      IsZero (hoObj x)) :
    IsEquivalence Φ := by
  have hQ : ∀ x, Quasicategory (fibre q x : SSet.{u}) := fun x => quasicategory_fibre q x
  have := fun x => (fibreCategory q x).property
  let := fun x => hoPreadditive (hst x)
  let := fun x => hasZeroObject_hoFunctor (hst x).exists_zero
  have : Quasicategory (sectionsOver q v) := quasicategory_sectionsOver inferInstance v
  have hF : ∀ (L : SSet.{u}) {x z : S _⦋0⦌} (f : SSet.Edge x z), ∃ F,
      IsAssociatedFunctor q f F ∧ PreservesColimitsOfShape L F := fun L x z f => by
    obtain ⟨T, R, hT, ⟨adj⟩⟩ := hadj f
    exact ⟨T.hom, hT, fun _ _ hh => adj.isColimitCocone_comp hh⟩
  have hcol₂ : ∀ x, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q x : SSet.{u}) :=
    fun x => hcol x _ fun _ => inferInstance
  have hzero : ∀ {x z : S _⦋0⦌} {T : fibreCategory q x ⟶ fibreCategory q z}
      {R : fibreCategory q z ⟶ fibreCategory q x} (_ : InfinityCat.Adjunction T R)
      (o : (fibre q x : SSet.{u}) _⦋0⦌), IsZeroVertex (fibre q x : SSet.{u}) o →
        IsZeroVertex (fibre q z : SSet.{u}) (T.hom.app _ o) := fun {x z T R} adj o ho =>
    isZeroVertex_app_of_preservesSmallColimits
      ((preservesSmallColimits_iff T.hom).2 fun _ _ _ _ hh => adj.isColimitCocone_comp hh :
        SSet.PreservesSmallColimits.{w} T.hom) (hst z).exists_zero ho
  have hS : IsStableCategory (sectionsOver q v) := by
    have := isIso_sectionsOver_ι q v
    refine isStableCategory_of_iso
      (asIso (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι).symm
      (isStableCategory_coCartesianSections hq rfl hst
        (fun x d => exists_isFinalCone_of_isStableCategory (hst x) d) hcol₂ fun f => ?_)
    obtain ⟨T, R, hT, ⟨adj⟩⟩ := hadj f
    exact ⟨T.hom, hT, fun _ _ hh => adj.isColimitCocone_comp hh, hzero adj⟩
  have hSc : ∀ L : SSet.{u}, (∀ n, Small.{w} (L.obj n)) →
      HasColimitsOfShape L (sectionsOver q v) := fun L hL =>
    hasColimitsOfShape_sectionsOver hq (fun x => hcol x L hL) (hF L) v
  have hval : ∀ y, SSet.PreservesSmallColimits.{w} (sectionsOverValue q v y) := fun y =>
    (preservesSmallColimits_iff _).2 fun L hL _ _ hh =>
      (isColimitCocone_sectionsOver_iff hq (fun x => hcol x L hL) (hF L) hh.1).1 hh y
  -- the tracks
  have hτ : ∀ i y, ∃ τ : SSet.Edge y ((A i).ι.app _ ((r i).app _ y)),
      τ.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H i) := fun i y => by
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H i))
      ?_ ?_, rfl⟩
    · refine (δ_yonedaEquiv_eq_app _ 1).trans ((congrArg ((H i).app _) ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ i) (op ⦋0⦌)) y))
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (const_app_vertex (X := Δ[1]) y _)
    · refine (δ_yonedaEquiv_eq_app _ 0).trans ((congrArg ((H i).app _) ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ i) (op ⦋0⦌)) y))
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (const_app_vertex (X := Δ[1]) y _)
  choose τ hτ using hτ
  choose T R adj hT hcounit htrack using hcover
  have := hcounit
  -- zero objects along the tracks
  have hto : ∀ i y (t : (sectionsOver q v) _⦋0⦌),
      IsZero (hoObj ((sectionsOverValue q v ((A i).ι.app _ (c i))).app _ t)) →
        IsZero (hoObj ((sectionsOverValue q v ((A i).ι.app _ ((r i).app _ y))).app _ t)) := by
    intro i y t ht
    obtain ⟨f⟩ := (hc i).nonempty_edge ((r i).app _ y)
    obtain ⟨G, R', hG, ⟨a⟩⟩ := hadj ((f.map (A i).ι).map v)
    obtain ⟨iso⟩ := nonempty_iso_sectionsOverValue hq (f.map (A i).ι) hG t
    have : Functor.IsLeftAdjoint ((hoFunctor.map G.hom).toFunctor) :=
      ⟨_, ⟨a.homotopyCategoryAdjunction⟩⟩
    exact IsZero.of_iso (Functor.map_isZero ((hoFunctor.map G.hom).toFunctor) ht) iso.symm
  have hval₀ : ∀ t : (sectionsOver q v) _⦋0⦌,
      (∀ y, IsZero (hoObj ((sectionsOverValue q v y).app _ t))) → IsZero (hoObj t) := by
    intro t ht
    obtain ⟨o, ho⟩ := hS.exists_zero
    obtain ⟨f⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge t
    have hf : IsInvertibleEdge f := isInvertibleEdge_sectionsOver inferInstance f fun y => by
      rw [isInvertibleEdge_iff_isIso_class]
      exact IsZero.isIso (isZero_hoObj
        (isZeroVertex_app_of_preservesSmallColimits (hval y) (hst _).exists_zero ho)) (ht y) _
    have := (isInvertibleEdge_iff_isIso_class f).1 hf
    exact IsZero.of_iso (isZero_hoObj ho)
      (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk f.toTruncated) this).symm
  let C : SSet.QCat.{u} := fibreCategory q s
  let P : SSet.QCat.{u} := ⟨sectionsOver q v, inferInstance⟩
  let F : C ⟶ P := ObjectProperty.homMk Φ
  let res : ∀ i, P ⟶ fibreCategory q (v.app _ ((A i).ι.app _ (c i))) := fun i =>
    ObjectProperty.homMk (sectionsOverValue q v _)
  have hα : ∀ i, AreNaturallyEquivalent (T i).hom (Φ ≫ sectionsOverValue q v _) := fun i =>
    (hT i).areNaturallyEquivalent hq rfl (hΦ _)
  let a := fun i => (adj i).homotopyCategoryAdjunction
  have : ∀ i, ((hoFunctor.map (R i).hom).toFunctor).Full := fun i =>
    (a i).fullyFaithfulROfIsIsoCounit.full
  have : ∀ i, ((hoFunctor.map (R i).hom).toFunctor).Faithful := fun i =>
    (a i).fullyFaithfulROfIsIsoCounit.faithful
  have hisoT : ∀ i x, Nonempty (hoObj ((T i).hom.app _ x) ≅
      hoObj ((Φ ≫ sectionsOverValue q v ((A i).ι.app _ (c i))).app _ x)) := fun i x =>
    ⟨(hα i).nonempty_iso_hoFunctor.some.app (hoObj x)⟩
  change IsEquivalence F.hom
  refine isEquivalence_of_stable_cover.{w} (D := fun i => fibreCategory q _)
    (T := fun i => fibreCategory q _) (hst s) hS (fun i => hst _) (fun i => hst _)
    (fun L hL => hcol s L hL) hSc (fun i L hL => hcol _ L hL) F T R res (fun i => 𝟙 _)
    (fun i => ?_) a (fun i => (preservesSmallColimits_iff _).2 fun _ _ _ _ hh =>
      (adj i).isColimitCocone_comp hh) (fun i => hval _)
    (fun i => isEquivalence_of_isIso (𝟙 _)) ?_ ?_ ?_ ?_
  · refine cast (congrArg₂ AreNaturallyEquivalent ?_ ?_) (hα i)
    · exact (Category.comp_id _).symm
    · rfl
  · intro X hX
    obtain ⟨x, rfl⟩ : ∃ x, hoObj x = X := ⟨X.as.as, rfl⟩
    exact hdet₀ x fun i => IsZero.of_iso (hX i) (hisoT i x).some.symm
  · intro X hX
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = X := ⟨X.as.as, rfl⟩
    refine hval₀ t fun y => hdet y _ fun i τ' _ T' hT' => ?_
    obtain ⟨iso⟩ := nonempty_iso_sectionsOverValue hq τ' hT' t
    exact IsZero.of_iso (hto i y t (hX i)) iso
  · intro i X M
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = X := ⟨X.as.as, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, hoObj m = M := ⟨M.as.as, rfl⟩
    refine bijective_map_sectionsOverValue_of_cartesian hq v (A i) (r i) (H i) (h₀ i) (h₁ i)
      (hA i) (hinv i) (hc i) t (Φ.app _ ((R i).hom.app _ m)) fun y => ?_
    obtain ⟨T', R', adj', hT', hiso, hbc⟩ := htrack i y (τ i y) (hτ i y)
    obtain ⟨N, ⟨iso⟩⟩ := hbc m
    let b : (sectionsOver q v) _⦋0⦌ := Φ.app _ ((R i).hom.app _ m)
    let b' := InfinityCat.sectionsAt.value q (fst K (Δ[0] : SSet.{u}) ≫ v)
      (stdSimplex.obj₀Equiv.symm 0) b
    rw [SSet.yonedaEquiv_comp, ← hτ i y]
    refine isCartesianEdge_of_isCoCartesianEdge_of_iso hq ((τ i y).map v) (hQ _) (hQ _) hT' adj'
      ?_ (InfinityCat.sectionsAt.isCoCartesianEdge_value b _)
      (a := (sectionsOverValue q v y).app _ b) ?_ (b := N) iso
    · rw [← NatTrans.comp_app_apply, InfinityCat.sectionsAt.value_comp]
      exact congrArg (fun φ : K ⟶ S => φ.app (op ⦋1⦌) (τ i y).edge) (baseAt_fst v)
    · rw [← δ_naturality_apply, (τ i y).src_eq, sectionsOverValue_app_val]
  · intro i j X M hX hM
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = X := ⟨X.as.as, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, hoObj m = M := ⟨M.as.as, rfl⟩
    obtain ⟨iM⟩ := hM
    let y := (A j).ι.app _ (c j)
    let z := (A i).ι.app _ ((r i).app _ y)
    obtain ⟨T', R', adj', hT', hiso, hbc⟩ := htrack i y (τ i y) (hτ i y)
    obtain ⟨N, ⟨iN⟩⟩ := hbc m
    let b : (sectionsOver q v) _⦋0⦌ := Φ.app _ ((R i).hom.app _ m)
    have : Functor.IsLeftAdjoint ((hoFunctor.map T'.hom).toFunctor) :=
      ⟨_, ⟨adj'.homotopyCategoryAdjunction⟩⟩
    obtain ⟨i₁⟩ := nonempty_iso_sectionsOverValue hq (τ i y) hT' t
    obtain ⟨i₂⟩ := nonempty_iso_sectionsOverValue hq (τ i y) hT' b
    obtain ⟨f⟩ := (hc i).nonempty_edge ((r i).app _ y)
    obtain ⟨G, R'', hG, ⟨aG⟩⟩ := hadj ((f.map (A i).ι).map v)
    obtain ⟨i₃⟩ := nonempty_iso_sectionsOverValue hq (f.map (A i).ι) hG t
    obtain ⟨i₄⟩ := nonempty_iso_sectionsOverValue hq (f.map (A i).ι) hG b
    have hz : IsZero (hoObj ((sectionsOverValue q v z).app _ t)) :=
      IsZero.of_iso (Functor.map_isZero ((hoFunctor.map T'.hom).toFunctor) hX) i₁.symm
    have iG : hoObj (G.hom.app _ ((sectionsOverValue q v ((A i).ι.app _ (c i))).app _ t)) ≅
        hoObj (G.hom.app _ ((sectionsOverValue q v ((A i).ι.app _ (c i))).app _ b)) :=
      ((hoFunctor.map G.hom).toFunctor).mapIso
        (iM.symm ≪≫ (asIso ((a i).counit.app (hoObj m))).symm ≪≫ (hisoT i _).some)
    have hb : IsZero (hoObj (T'.hom.app _ ((sectionsOverValue q v y).app _ b))) :=
      IsZero.of_iso hz (i₂ ≪≫ i₄.symm ≪≫ iG.symm ≪≫ i₃)
    have := hiso
    let a' := adj'.homotopyCategoryAdjunction
    have := a'.fullyFaithfulROfIsIsoCounit.full
    have := a'.fullyFaithfulROfIsIsoCounit.faithful
    have iN' : hoObj ((sectionsOverValue q v y).app _ b) ≅
        (HoCat.functor R').obj (hoObj N) := iN
    have hu : IsIso (a'.unit.app (hoObj ((sectionsOverValue q v y).app _ b))) :=
      a'.isIso_unit_app_of_iso iN'
    have : Functor.IsRightAdjoint ((hoFunctor.map R'.hom).toFunctor) := ⟨_, ⟨a'⟩⟩
    exact IsZero.of_iso (Functor.map_isZero ((hoFunctor.map R'.hom).toFunctor) hb)
      (@asIso _ _ _ _ (a'.unit.app (hoObj ((sectionsOverValue q v y).app _ b))) hu)

end MarkedPair

end InfinityCat
