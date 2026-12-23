import Canon.Lemmas.InfinityCat.CartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.Proofs.SectionsCoverEquivalence
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# A functor to coCartesian sections is an equivalence when it is one on finitely many parts

Let `q` be a coCartesian fibration with stable cocomplete fibres and left adjoint transports, and
`Φ` a functor from a cocomplete stable infinity-category to the coCartesian sections over a map
`v : K ⟶ S`. Let finitely many reflective parts of `K` and localisations with fully faithful right
adjoints of the source be given, on which `Φ` is an equivalence, so that the images of the objects
extended from a part have Cartesian values along the tracks of its reflection, and both sides
detect zero objects. Then `Φ` is an equivalence. The parts need no initial vertex: the points of
a de Rham prestack in an affine open have none.

## Main results

* `InfinityCat.isZero_of_isCartesianEdge`: the source of a Cartesian edge into zero is zero.
* `InfinityCat.MarkedPair.isEquivalence_of_reflective_parts`: the criterion.
-/

universe w u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

variable {E S K : SSet.{u}} {q : E ⟶ S}

/-- The source of a Cartesian edge into a zero object of a fibre is a zero object. -/
theorem isZero_of_isCartesianEdge [Quasicategory S] (hq : IsCoCartesianFibration q)
    {s t : S _⦋0⦌} (η : SSet.Edge s t) (hs : IsStableCategory (fibre q s : SSet.{u}))
    {x : (fibre q s : SSet.{u}) _⦋0⦌} {y : (fibre q t : SSet.{u}) _⦋0⦌} (b : SSet.Edge x.1 y.1)
    (hbp : q.app _ b.edge = η.edge) (hb : SSet.IsCartesianEdge q b.edge)
    (hy : IsZero (hoObj y)) : IsZero (hoObj x) := by
  have := hq.1
  have := hs.quasicategory
  let := hoPreadditive hs
  obtain ⟨e, he₁, hep, hec⟩ := hq.2 x.1 η.edge
    (η.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2).symm)
  have he₀ : q.app _ (E.δ 0 e) = t := by
    rw [δ_naturality_apply, hep]
    exact η.tgt_eq
  let x' : (fibre q t : SSet.{u}) _⦋0⦌ := ⟨E.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 he₀⟩
  obtain ⟨Ψ, -⟩ := exists_equiv_fibre_hom_of_coCartesian_cartesian η (x := x) (y := x)
    (x' := x') (y' := y) (SSet.Edge.mk e he₁ rfl) b hec
    ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 hb) hep hbp
  exact (IsZero.iff_id_eq_zero _).2 (Ψ.injective (hy.eq_of_tgt _ _))

namespace MarkedPair

variable [Quasicategory S] [Quasicategory K]

omit [Quasicategory S] [Quasicategory K] in
/-- Restriction to a part is the restriction of sections at the vertex of trivial parameters,
followed by an isomorphism. -/
theorem exists_restriction_eq_fibreMap_comp (q : E ⟶ S) (v : K ⟶ S) (A : K.Subcomplex) :
    ∃ κ : (sectionsAt q (A.ι ▷ (Δ[0] : SSet.{u}) ≫ fst K Δ[0] ≫ v)
        (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) ⟶ sectionsOver q (A.ι ≫ v),
      IsIso κ ∧ fibreMap (coCartesianSectionsRestrict q (fst K Δ[0] ≫ v) A.ι)
        (coCartesianSectionsRestrict_proj q (fst K Δ[0] ≫ v) A.ι)
          (stdSimplex.obj₀Equiv.symm 0) ≫ κ = restriction q A.ι rfl := by
  have e : A.ι ▷ (Δ[0] : SSet.{u}) ≫ fst K Δ[0] ≫ v = fst _ Δ[0] ≫ A.ι ≫ v :=
    whiskerRight_fst_assoc _ _ _
  obtain ⟨κ, hκ⟩ := exists_restrict (q := q) (g := A.ι ▷ (Δ[0] : SSet.{u}) ≫ fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (g' := fst (A : SSet.{u}) Δ[0] ≫ A.ι ≫ v)
    (t' := stdSimplex.obj₀Equiv.symm 0) (𝟙 _) (by rw [Category.id_comp, e])
  refine ⟨κ, isIso_of_restrict_id (by rw [e]) hκ, sectionsAt_hom_ext ?_⟩
  rw [restriction_family, MonoidalCategory.whiskerLeft_comp, Category.assoc, hκ, id_whiskerRight,
    Category.id_comp]
  exact whiskerLeft_fibreMap_restrict_family q _ A.ι _

variable [InnerFibration q] [UnivLE.{w, u}]

/-- **A functor to coCartesian sections is an equivalence if it is one on finitely many
reflective parts.** -/
theorem isEquivalence_of_reflective_parts (hq : IsCoCartesianFibration q)
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hcol : ∀ (s) (L : SSet.{u}), (∀ n, Small.{w} (L.obj n)) →
      HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hadj : ∀ {s t : S _⦋0⦌} (f : SSet.Edge s t),
      ∃ (T : fibreCategory q s ⟶ fibreCategory q t) (R : fibreCategory q t ⟶ fibreCategory q s),
        IsAssociatedFunctor q f T.hom ∧ Nonempty (InfinityCat.Adjunction T R))
    {v : K ⟶ S} {C : SSet.QCat.{u}} (hC : IsStableCategory C.obj)
    (hCc : ∀ (L : SSet.{u}), (∀ n, Small.{w} (L.obj n)) → HasColimitsOfShape L C.obj)
    (Φ : C.obj ⟶ sectionsOver q v)
    {ι : Type} [Finite ι] (A : ι → K.Subcomplex) (r : ∀ i, K ⟶ (A i : SSet.{u}))
    (H : ι → ((Δ[1] : SSet.{u}) ⊗ K ⟶ K))
    (h₀ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H i = 𝟙 _)
    (h₁ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H i = r i ≫ (A i).ι)
    (hA : ∀ i, Δ[1] ◁ (A i).ι ≫ H i = snd _ _ ≫ (A i).ι)
    (hinv : ∀ i (y : K _⦋0⦌), K.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H i ≫ r i ≫ (A i).ι)))
    {D : ι → SSet.QCat.{u}} (hD : ∀ i, IsStableCategory (D i).obj)
    (L : ∀ i, C ⟶ D i) (R : ∀ i, D i ⟶ C) (adj : ∀ i, InfinityCat.Adjunction (L i) (R i))
    (hcounit : ∀ i, IsIso (adj i).homotopyCategoryAdjunction.counit)
    (Φ' : ∀ i, (D i).obj ⟶ sectionsOver q ((A i).ι ≫ v)) (hΦ' : ∀ i, IsEquivalence (Φ' i))
    (hsq : ∀ i, AreNaturallyEquivalent ((L i).hom ≫ Φ' i) (Φ ≫ restriction q (A i).ι rfl))
    (hcart : ∀ i (M : (D i).obj _⦋0⦌) (y : K _⦋0⦌), SSet.IsCartesianEdge q
      (SSet.yonedaEquiv (((lift (𝟙 Δ[1]) (SSet.const y) ≫ H i) : (Δ[1] : SSet.{u}) ⟶ K) ≫
        sectionsAt.value q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)
          (Φ.app _ ((R i).hom.app _ M)))))
    (hdet₀ : ∀ x, (∀ i, IsZero (hoObj ((L i).hom.app _ x))) → IsZero (hoObj x))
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
  have hF : ∀ (N : SSet.{u}) {x z : S _⦋0⦌} (f : SSet.Edge x z), ∃ F,
      IsAssociatedFunctor q f F ∧ PreservesColimitsOfShape N F := fun N x z f => by
    obtain ⟨T, R, hT, ⟨a⟩⟩ := hadj f
    exact ⟨T.hom, hT, fun _ _ hh => a.isColimitCocone_comp hh⟩
  have hzero : ∀ {x z : S _⦋0⦌} {T : fibreCategory q x ⟶ fibreCategory q z}
      {R : fibreCategory q z ⟶ fibreCategory q x} (_ : InfinityCat.Adjunction T R)
      (o : (fibre q x : SSet.{u}) _⦋0⦌), IsZeroVertex (fibre q x : SSet.{u}) o →
        IsZeroVertex (fibre q z : SSet.{u}) (T.hom.app _ o) := fun {x z T R} a o ho =>
    isZeroVertex_app_of_preservesSmallColimits
      ((preservesSmallColimits_iff T.hom).2 fun _ _ _ _ hh => a.isColimitCocone_comp hh :
        SSet.PreservesSmallColimits.{w} T.hom) (hst z).exists_zero ho
  -- sections over any map form a cocomplete stable infinity-category
  have hsec : ∀ {K' : SSet.{u}} (v' : K' ⟶ S), IsStableCategory (sectionsOver q v') := fun v' => by
    have := isIso_sectionsOver_ι q v'
    refine isStableCategory_of_iso
      (asIso (sectionsAt q (fst _ Δ[0] ≫ v') (stdSimplex.obj₀Equiv.symm 0)).ι).symm
      (isStableCategory_coCartesianSections hq rfl hst
        (fun x d => exists_isFinalCone_of_isStableCategory (hst x) d)
        (fun x => hcol x _ fun _ => inferInstance) fun f => ?_)
    obtain ⟨T, R, hT, ⟨a⟩⟩ := hadj f
    exact ⟨T.hom, hT, fun _ _ hh => a.isColimitCocone_comp hh, hzero a⟩
  have hsecc : ∀ {K' : SSet.{u}} (v' : K' ⟶ S) (N : SSet.{u}), (∀ n, Small.{w} (N.obj n)) →
      HasColimitsOfShape N (sectionsOver q v') := fun v' N hN =>
    hasColimitsOfShape_sectionsOver hq (fun x => hcol x N hN) (hF N) v'
  have hQs := fun {K' : SSet.{u}} (v' : K' ⟶ S) => quasicategory_sectionsOver (q := q) hq.1 v'
  have hval : ∀ {K' : SSet.{u}} (v' : K' ⟶ S) (y : K' _⦋0⦌),
      haveI := hQs v'
      SSet.PreservesSmallColimits.{w} (sectionsOverValue q v' y) := fun v' y =>
    haveI := hQs v'
    (preservesSmallColimits_iff _).2 fun N hN _ _ hh =>
      (isColimitCocone_sectionsOver_iff hq (fun x => hcol x N hN) (hF N) hh.1).1 hh y
  have hres : ∀ i, haveI := hQs v; haveI := hQs ((A i).ι ≫ v)
      SSet.PreservesSmallColimits.{w} (restriction q (A i).ι (rfl : (A i).ι ≫ v = _)) :=
    fun i => haveI := hQs v; haveI := hQs ((A i).ι ≫ v); (preservesSmallColimits_iff _).2 fun N hN =>
      preservesColimitsOfShape_restriction hq (fun x => hcol x N hN) (hF N) _ rfl
  have hpt : ∀ i (a : (A i : SSet.{u}) _⦋0⦌), restriction q (A i).ι (rfl : (A i).ι ≫ v = _) ≫
      sectionsOverValue q ((A i).ι ≫ v) a = sectionsOverValue q v ((A i).ι.app _ a) := fun i a =>
    (cancel_mono (fibre q (((A i).ι ≫ v).app _ a)).ι).1
      ((Category.assoc _ _ _).trans (restriction_comp_sectionsOverValue_ι (A i).ι a))
  -- zero objects among sections
  have hval₀ : ∀ {K' : SSet.{u}} (v' : K' ⟶ S) (t : (sectionsOver q v') _⦋0⦌),
      (∀ y, IsZero (hoObj ((sectionsOverValue q v' y).app _ t))) → IsZero (hoObj t) := by
    intro K' v' t ht
    have := quasicategory_sectionsOver (q := q) inferInstance v'
    let := hoPreadditive (hsec v')
    obtain ⟨o, ho⟩ := (hsec v').exists_zero
    obtain ⟨f⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge t
    have hf : IsInvertibleEdge f := isInvertibleEdge_sectionsOver inferInstance f fun y => by
      rw [isInvertibleEdge_iff_isIso_class]
      exact IsZero.isIso (isZero_hoObj
        (isZeroVertex_app_of_preservesSmallColimits (hval v' y) (hst _).exists_zero ho)) (ht y) _
    have := (isInvertibleEdge_iff_isIso_class f).1 hf
    exact IsZero.of_iso (isZero_hoObj ho)
      (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk f.toTruncated) this).symm
  have hvalZero : ∀ i (t : (sectionsOver q v) _⦋0⦌),
      IsZero (hoObj ((restriction q (A i).ι (rfl : (A i).ι ≫ v = _)).app _ t)) →
      ∀ a, IsZero (hoObj ((sectionsOverValue q v ((A i).ι.app _ a)).app _ t)) := by
    intro i t ht a
    have := quasicategory_sectionsOver (q := q) inferInstance ((A i).ι ≫ v)
    let := hoPreadditive (hsec ((A i).ι ≫ v))
    obtain ⟨o, ho⟩ := (hsec ((A i).ι ≫ v)).exists_zero
    have iso := ((hoFunctor.map (sectionsOverValue q ((A i).ι ≫ v) a)).toFunctor).mapIso
      (ht.iso (isZero_hoObj ho))
    refine IsZero.of_iso (isZero_hoObj (isZeroVertex_app_of_preservesSmallColimits
      (hval _ a) (hst _).exists_zero ho)) ?_
    rw [← hpt i a]
    exact iso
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
  let P : SSet.QCat.{u} := ⟨sectionsOver q v, hQs v⟩
  let T : ι → SSet.QCat.{u} := fun i => ⟨sectionsOver q ((A i).ι ≫ v), hQs _⟩
  let F : C ⟶ P := ObjectProperty.homMk Φ
  let res : ∀ i, P ⟶ T i := fun i => ObjectProperty.homMk (restriction q (A i).ι rfl)
  let F' : ∀ i, D i ⟶ T i := fun i => ObjectProperty.homMk (Φ' i)
  have := C.property
  have := fun i => (D i).property
  have := fun i => (T i).property
  have := P.property
  let a := fun i => (adj i).homotopyCategoryAdjunction
  have := hcounit
  have : ∀ i, ((hoFunctor.map (R i).hom).toFunctor).Full := fun i =>
    (a i).fullyFaithfulROfIsIsoCounit.full
  have : ∀ i, ((hoFunctor.map (R i).hom).toFunctor).Faithful := fun i =>
    (a i).fullyFaithfulROfIsIsoCounit.faithful
  change IsEquivalence F.hom
  refine isEquivalence_of_stable_cover.{w} hC (hsec v) hD (fun i => hsec _) hCc (hsecc v)
    (fun i => hsecc _) F L R res F' hsq a
    (fun i => (preservesSmallColimits_iff _).2 fun _ _ _ _ hh => (adj i).isColimitCocone_comp hh)
    hres hΦ' ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨x, rfl⟩ : ∃ x, hoObj x = X := ⟨X.as.as, rfl⟩
    exact hdet₀ x hX
  · intro X hX
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = X := ⟨X.as.as, rfl⟩
    refine hval₀ v t fun y => hdet y _ fun i τ' _ T' hT' => ?_
    obtain ⟨iso⟩ := nonempty_iso_sectionsOverValue hq τ' hT' t
    exact IsZero.of_iso (hvalZero i t (hX i) _) iso
  · intro i X M
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = X := ⟨X.as.as, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, hoObj m = M := ⟨M.as.as, rfl⟩
    obtain ⟨κ, hκ, e⟩ := exists_restriction_eq_fibreMap_comp q v (A i)
    have : Quasicategory (sectionsAt q ((A i).ι ▷ (Δ[0] : SSet.{u}) ≫ fst K Δ[0] ≫ v)
      (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) := quasicategory_sectionsAt hq.1
    have h := LeftLocalization.bijective_map_restrict_of_cartesian (A i) (r i) (H i) (h₀ i) (h₁ i)
      (hA i) (hinv i) hq (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) t
      (Φ.app _ ((R i).hom.app _ m)) (fun y => hcart i m y)
    have : IsIso κ := hκ
    have : (hoFunctor.map κ).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map
      (isEquivalence_of_isIso κ)
    change Function.Bijective ((hoFunctor.map (restriction q (A i).ι rfl)).toFunctor.map :
      (hoObj t ⟶ hoObj (Φ.app _ ((R i).hom.app _ m))) → _)
    rw [← e, congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ κ)]
    exact ((Functor.FullyFaithful.ofFullyFaithful
      (hoFunctor.map κ).toFunctor).map_bijective _ _).comp h
  · intro i j X M hX hM
    obtain ⟨t, rfl⟩ : ∃ t, hoObj t = X := ⟨X.as.as, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, hoObj m = M := ⟨M.as.as, rfl⟩
    obtain ⟨iM⟩ := hM
    let b : (sectionsOver q v) _⦋0⦌ := Φ.app _ ((R i).hom.app _ m)
    let G := (hoFunctor.map (Φ' i)).toFunctor
    -- on the part `i` the extended object is the given section
    have iB : hoObj ((restriction q (A i).ι (rfl : (A i).ι ≫ v = _)).app _ b) ≅
        hoObj ((restriction q (A i).ι (rfl : (A i).ι ≫ v = _)).app _ t) :=
      ((hsq i).nonempty_iso_hoFunctor.some.app (hoObj ((R i).hom.app _ m))).symm ≪≫
        G.mapIso ((@asIso _ _ _ _ (a i).counit (hcounit i)).app (hoObj m)) ≪≫ iM
    refine hval₀ ((A j).ι ≫ v) _ fun c => ?_
    let y := (A j).ι.app _ c
    let z := (A i).ι.app _ ((r i).app _ y)
    obtain ⟨T', R', hT', ⟨a'⟩⟩ := hadj ((τ i y).map v)
    obtain ⟨i₁⟩ := nonempty_iso_sectionsOverValue hq (τ i y) hT' t
    have : Functor.IsLeftAdjoint ((hoFunctor.map T'.hom).toFunctor) :=
      ⟨_, ⟨a'.homotopyCategoryAdjunction⟩⟩
    have hz : IsZero (hoObj ((sectionsOverValue q v z).app _ t)) :=
      IsZero.of_iso (Functor.map_isZero ((hoFunctor.map T'.hom).toFunctor) (hvalZero j t hX c))
        i₁.symm
    have iz : hoObj ((sectionsOverValue q v z).app _ b) ≅
        hoObj ((sectionsOverValue q v z).app _ t) := by
      have h := ((hoFunctor.map (sectionsOverValue q ((A i).ι ≫ v)
        ((r i).app _ y))).toFunctor).mapIso iB
      rw [← hpt i]
      exact h
    have hb := hcart i m y
    rw [SSet.yonedaEquiv_comp, ← hτ i y] at hb
    have hzero' : IsZero (hoObj ((sectionsOverValue q v y).app _ b)) :=
      isZero_of_isCartesianEdge hq ((τ i y).map v) (hst _)
        (SSet.Edge.mk _ (by rw [← δ_naturality_apply, (τ i y).src_eq, sectionsOverValue_app_val])
          (by rw [← δ_naturality_apply, (τ i y).tgt_eq, sectionsOverValue_app_val]))
        (by
          change q.app _ ((sectionsAt.value q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) b).app
            _ (τ i y).edge) = v.app _ (τ i y).edge
          rw [← NatTrans.comp_app_apply, InfinityCat.sectionsAt.value_comp]
          exact congrArg (fun φ : K ⟶ S => φ.app (op ⦋1⦌) (τ i y).edge) (baseAt_fst v))
        hb (IsZero.of_iso hz iz)
    rw [← hpt j c] at hzero'
    exact hzero'

end MarkedPair

end InfinityCat
