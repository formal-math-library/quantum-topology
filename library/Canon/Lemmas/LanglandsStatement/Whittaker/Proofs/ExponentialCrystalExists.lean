import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialLaws
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialAddition
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialFamilies

/-!
# The exponential crystal exists

A sheaf on the de Rham prestack of the line that is the crystal of the exponential connection on
the resolved points is the exponential crystal: the frame of the connection at the universal lift
is moved by the exponential of the displacement along maps of algebras of finite type.

## Main results

* `LanglandsStatement.exists_isExponentialCrystal`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine CommDGAlgCat

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- The two exponentials of an element of the algebra of a point agree. -/
theorem exp_eq_nilpotentExp (z : LinePoint k) (d : z.alg) :
    IsNilpotent.exp d = nilpotentExp (k := k) d :=
  congrArg (fun i => @IsNilpotent.exp z.alg _ i d) (Subsingleton.elim _ _)

/-- The exponential of a sum of nilpotents is the product. -/
theorem nilpotentExp_add {R : Type u} [CommRing R] [Algebra k R] {a b : R} (ha : IsNilpotent a)
    (hb : IsNilpotent b) :
    nilpotentExp (k := k) (a + b) = nilpotentExp (k := k) a * nilpotentExp (k := k) b :=
  letI : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  IsNilpotent.exp_add_of_commute (Commute.all _ _) ha hb

/-- Cycles of a resolution over exponentials have classes that differ by the exponential of the
difference. -/
theorem toZeroHomology_eq_nilpotentExp_mul (A : RanContractible.Algebras k)
    {τ₀ τ₁ c₀ c₁ : zeroCycles ((RanContractible.resolution k).obj A).1} {d₀ d₁ : A.obj}
    (h₀ : IsNilpotent d₀) (h₁ : IsNilpotent d₁)
    (hτ : DerivedGeometry.resolutionPoint A.obj τ₁ - DerivedGeometry.resolutionPoint A.obj τ₀ =
      d₁ - d₀)
    (hc₀ : DerivedGeometry.resolutionPoint A.obj c₀ = nilpotentExp (k := k) d₀)
    (hc₁ : DerivedGeometry.resolutionPoint A.obj c₁ = nilpotentExp (k := k) d₁) :
    CommDGAlgCat.toZeroHomology _ c₁ =
      nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology _ (τ₁ - τ₀)) *
      CommDGAlgCat.toZeroHomology ((RanContractible.resolution k).obj A).1 c₀ := by
  let Q := (RanContractible.resolution k).obj A
  let ρ := ((RanContractible.resolutionPiZeroIso k).hom.app A).hom
  let i := (RanContractible.resolutionPiZeroIso k).app A
  have hρ : Function.Injective ρ := fun x y h =>
    (congr($(i.hom_inv_id).hom x)).symm.trans
      ((congrArg i.inv.hom h).trans congr($(i.hom_inv_id).hom y))
  have hker : ∀ x : zeroCycles Q.1,
      DerivedGeometry.resolutionPoint A.obj x = 0 ↔ x ∈ zeroBoundaries Q.1 := fun x => by
    rw [← RanContractible.ker_cycleClass, RingHom.mem_ker,
      ← RanContractible.resolutionPiZeroIso_cycleClass A x]
    exact map_eq_zero_iff ρ hρ
  let ψ : Q.1.zeroHomology →ₐ[k] A.obj :=
    Ideal.Quotient.liftₐ (zeroBoundaries Q.1) (DerivedGeometry.resolutionPoint A.obj)
      fun x hx => (hker x).2 hx
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker x).1 hc)
  have hd : IsNilpotent (d₁ - d₀) := (Commute.all _ _).isNilpotent_sub h₁ h₀
  have hδ : ψ (CommDGAlgCat.toZeroHomology _ (τ₁ - τ₀)) = d₁ - d₀ := (map_sub _ τ₁ τ₀).trans hτ
  have hn : IsNilpotent (CommDGAlgCat.toZeroHomology Q.1 (τ₁ - τ₀)) :=
    (IsNilpotent.map_iff hψ).1 (hδ ▸ hd)
  refine hψ ?_
  rw [map_mul, map_nilpotentExp ψ hn, hδ]
  show DerivedGeometry.resolutionPoint A.obj c₁ =
    _ * DerivedGeometry.resolutionPoint A.obj c₀
  rw [hc₀, hc₁, ← nilpotentExp_add hd h₀, sub_add_cancel]

/-- An element of the reduced quotient of a resolution, as an element. -/
abbrev resolvedElement (A : RanContractible.Algebras k)
    (x : (semifreeClasses k).obj ((RanContractible.resolution k).obj A)) :
    (resolvedClasses k).Elements :=
  ⟨A, x⟩

/-- The lift of the class of the universal cycle is the variable. -/
theorem resolvedLift_linePoint :
    resolvedLift k (resolvedElement (lineAlgebra k) (linePoint k).2) =
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) := by
  let r := resolvedElement (lineAlgebra k) (linePoint k).2
  let i := (RanContractible.resolutionPiZeroIso k).app (lineAlgebra k)
  have h : Ideal.Quotient.mk (nilradical _) (i.inv.hom (resolvedLift k r)) =
      Ideal.Quotient.mk (nilradical _)
        (RanContractible.cycleClass ((RanContractible.resolution k).obj (lineAlgebra k))
          (lineCycle k)) :=
    toReduction_resolvedLift k r
  have hn := (mem_nilradical.1 (Ideal.Quotient.eq.1 h)).map i.hom.hom
  rw [map_sub] at hn
  have e₁ : i.hom.hom (i.inv.hom (resolvedLift k r)) = resolvedLift k r :=
    congr($(i.inv_hom_id).hom (resolvedLift k r))
  have e₂ : i.hom.hom (RanContractible.cycleClass _ (lineCycle k)) =
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) :=
    (RanContractible.resolutionPiZeroIso_cycleClass (lineAlgebra k) (lineCycle k)).trans
      (resolutionPoint_lineCycle k)
  rw [e₁, e₂] at hn
  exact sub_eq_zero.1 (IsNilpotent.eq_zero (R := MvPolynomial (Fin 1) k) hn)

variable {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {H : nerve (resolvedClasses k).Elements ⊗ Δ[1] ⟶ moduleFamily k}
  (hH₀ : ι₀ ≫ H = nerveMap (resolvedToSemifree k) ≫ classesFamily e)
  (hH₁ : ι₁ ≫ H = nerveMap (resolvedExponential k) ≫ SemifreeTuples.toFamily k)
  (hN : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
  (hA : H ≫ moduleFamilyToAlgebra k =
    fst _ _ ≫ nerveMap (CategoryOfElements.π (resolvedClasses k)) ≫
      RanContractible.resolutionPoints k)
  (hI : IsInvertibleTransformation H)

include hH₀ hH₁ hN hA hI in
/-- The comparison at an element: a map of pairs over the algebra, with an inverse on classes. -/
theorem exists_comparison (A : RanContractible.Algebras k)
    (x : (semifreeClasses k).obj ((RanContractible.resolution k).obj A)) :
    ∃ (t : classesPair e ⟨(RanContractible.resolution k).obj A, x⟩ ⟶
        exponentialPair ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj)
      (s : exponentialPair ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj ⟶
        classesPair e ⟨(RanContractible.resolution k).obj A, x⟩),
      SemifreePair.edge t =
          SSet.yonedaEquiv (lift (const (nerveEquiv.symm (resolvedElement A x))) (𝟙 Δ[1]) ≫ H) ∧
        (∀ a, zeroHomologyMap (SemifreePair.algMap t) a = a) ∧
        IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge s) ∧
        (∀ c, SemifreePair.pushClass s (SemifreePair.pushClass t c) = c) ∧
        ∀ c, SemifreePair.pushClass t (SemifreePair.pushClass s c) = c := by
  let v : (nerve (resolvedClasses k).Elements) _⦋0⦌ := nerveEquiv.symm (resolvedElement A x)
  let L : (Δ[1] : SSet.{u + 1}) ⟶ moduleFamily k := lift (const v) (𝟙 Δ[1]) ≫ H
  have hL : L ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc, hN, SSet.comp_const]
  let ε : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  have hc : SSet.yonedaEquiv L = L.app _ ε :=
    (congrArg SSet.yonedaEquiv (Category.id_comp L).symm).trans (SSet.yonedaEquiv_comp _ _)
  obtain ⟨t, ht⟩ := SemifreePair.exists_edgeMap L hL ε
    (X := classesPair e ⟨(RanContractible.resolution k).obj A, x⟩)
    (Y := exponentialPair ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj)
    (by
      refine Eq.trans (congrArg tupleOf ?_) (tupleOf_classesFamily e _)
      refine (SSet.δ_naturality_apply L 1 ε).trans ((congrArg _ hc.symm).trans
        ((δ_one_component H v).trans ((ConcreteCategory.congr_hom
          (NatTrans.congr_app hH₀ (op ⦋0⦌)) v).trans ?_)))
      exact congrArg ((classesFamily e).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (by
      refine Eq.trans (congrArg tupleOf ((SSet.δ_naturality_apply L 0 ε).trans
        ((congrArg _ hc.symm).trans ((δ_zero_component H v).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app hH₁ (op ⦋0⦌)) v))))) ?_
      exact crystalFunctor_obj_exponential _)
  have ht' : SemifreePair.edge t = SSet.yonedaEquiv L := ht.trans hc.symm
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨s, hs, hst, hts⟩ := SemifreePair.exists_inverse t
    (ht' ▸ (isInvertibleEdge_iff_edge _).1 (hI v))
  refine ⟨t, s, ht', fun a => ?_, hs, hst, hts⟩
  let X : (semifreeAlgebras k).Obj := (RanContractible.resolution k).obj A
  have hid : underlyingAlgMap (𝟙 X) = 𝟙 X.1 :=
    (congrArg underlyingAlgMap homOfMap_id.symm).trans (underlyingAlgMap_homOfMap _)
  have halg : SemifreePair.algMap t = underlyingAlgMap (𝟙 X) := by
    refine SemifreePair.algMap_eq_of_edge t ?_
    refine Eq.trans ?_ (algebraEdge_underlyingAlgMap (𝟙 X)).symm
    refine (congrArg _ ht').trans ((SSet.yonedaEquiv_comp L _).symm.trans ?_)
    have hLA : L ≫ moduleFamilyToAlgebra k =
        SSet.const ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
          (nerveEquiv.symm X)) := by
      rw [Category.assoc, hA, lift_fst_assoc, SSet.const_comp]
      refine congrArg SSet.const ?_
      exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)
    refine (congrArg SSet.yonedaEquiv hLA).trans ((SSet.yonedaEquiv_const_one _).trans ?_)
    refine (SSet.σ_naturality_apply _ 0 _).symm.trans ?_
    exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
      (Edge.ext_iff.1 (nerve.edgeMk_id X)).symm
  refine (congrArg (fun φ => zeroHomologyMap φ a) (halg.trans hid)).trans ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

include hH₀ in
/-- The edge of the sheaf at a map that resolves a map of elements is that of the homotopy. -/
theorem edge_classesEdge_eq_app {A₀ A : RanContractible.Algebras k}
    {x₀ : (semifreeClasses k).obj ((RanContractible.resolution k).obj A₀)}
    {x : (semifreeClasses k).obj ((RanContractible.resolution k).obj A)}
    (φ : resolvedElement A₀ x₀ ⟶ resolvedElement A x)
    (F : @Quiver.Hom (semifreeClasses k).Elements _ ⟨(RanContractible.resolution k).obj A₀, x₀⟩
      ⟨(RanContractible.resolution k).obj A, x⟩)
    (hF : F.val = (RanContractible.resolution k).map φ.val) :
    SemifreePair.edge (classesEdge e F) = (ι₀ ≫ H).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
  refine (edge_classesEdge e _).trans (Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ (op ⦋1⦌)) _).symm)
  refine congrArg ((classesFamily e).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact CategoryOfElements.ext _ _ _ hF

section Relation

variable {A₀ A : RanContractible.Algebras k}
  {x₀ : (semifreeClasses k).obj ((RanContractible.resolution k).obj A₀)}
  {x : (semifreeClasses k).obj ((RanContractible.resolution k).obj A)}
  {t₀ : classesPair e ⟨(RanContractible.resolution k).obj A₀, x₀⟩ ⟶
    exponentialPair ((resolvedToFinitePoints k).obj (resolvedElement A₀ x₀)).obj}
  {t₁ : classesPair e ⟨(RanContractible.resolution k).obj A, x⟩ ⟶
    exponentialPair ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj}
  (ht₀ : SemifreePair.edge t₀ =
    SSet.yonedaEquiv (lift (const (nerveEquiv.symm (resolvedElement A₀ x₀))) (𝟙 Δ[1]) ≫ H))
  (ht₁ : SemifreePair.edge t₁ =
    SSet.yonedaEquiv (lift (const (nerveEquiv.symm (resolvedElement A x))) (𝟙 Δ[1]) ≫ H))
  {v : (classesPair e ⟨(RanContractible.resolution k).obj A₀, x₀⟩).module.toDGModule.homology 0}
  (hv : SemifreePair.pushClass t₀ v = QuotientAddGroup.mk
    (exponentialFrame ((resolvedToFinitePoints k).obj (resolvedElement A₀ x₀)).obj 0))

include hH₀ hH₁ hN ht₀ ht₁ hv in
/-- Along a map of elements the comparison takes a class over the frame to a multiple of the
frame by a cycle over the exponential of the displacement. -/
theorem exists_moved_frame (f : A₀ ⟶ A)
    (F : @Quiver.Hom (semifreeClasses k).Elements _ ⟨(RanContractible.resolution k).obj A₀, x₀⟩
      ⟨(RanContractible.resolution k).obj A, x⟩)
    (hF : F.val = (RanContractible.resolution k).map f) :
    ∃ (d : A.obj) (c : zeroCycles ((RanContractible.resolution k).obj A).1),
      IsNilpotent d ∧ d = f.hom.hom (resolvedLift k (resolvedElement A₀ x₀)) -
          resolvedLift k (resolvedElement A x) ∧
      DerivedGeometry.resolutionPoint A.obj c = nilpotentExp (k := k) d ∧
      SemifreePair.pushClass t₁ (classesPush e F v) =
        CommDGAlgCat.toZeroHomology
            ((pointsModel k).obj ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj).1 c •
          (QuotientAddGroup.mk
            (exponentialFrame ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj 0) :
            (exponentialPair
              ((resolvedToFinitePoints k).obj (resolvedElement A x)).obj).module.toDGModule.homology
                0) := by
  let φ : resolvedElement A₀ x₀ ⟶ resolvedElement A x := CategoryOfElements.homMk _ _ f
    ((congrArg (fun φ => (semifreeClasses k).map φ x₀) hF).symm.trans F.2)
  obtain ⟨b, hb, hb'⟩ := exists_exponentialEdge ((resolvedToFinitePoints k).map φ).hom
  obtain ⟨c, hc⟩ := DerivedGeometry.resolutionPoint_surjective A.obj
    (nilpotentExp (k := k) (displacement ((resolvedToFinitePoints k).map φ).hom))
  refine ⟨displacement ((resolvedToFinitePoints k).map φ).hom, c, isNilpotent_displacement _,
    rfl, hc, ?_⟩
  have ha := edge_classesEdge_eq_app hH₀ φ F hF
  have hb₁ : SemifreePair.edge b = (ι₁ ≫ H).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
    refine hb.trans (Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ (op ⦋1⦌)) _).symm)
    exact congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine (SemifreePair.pushClass_naturality hN φ ha hb₁ ht₀ ht₁ v).trans ?_
  exact (congrArg (SemifreePair.pushClass b) hv).trans
    (hb' c (hc.trans (exp_eq_nilpotentExp _ _).symm))

include hH₀ hH₁ hN ht₀ ht₁ hv in
/-- Along two maps of elements a class over the frame is moved by the exponential. -/
theorem classesPush_eq_nilpotentExp_smul {f₀ f₁ : A₀ ⟶ A}
    {F₀ F₁ : @Quiver.Hom (semifreeClasses k).Elements _ ⟨(RanContractible.resolution k).obj A₀, x₀⟩
      ⟨(RanContractible.resolution k).obj A, x⟩}
    (hF₀ : F₀.val = (RanContractible.resolution k).map f₀)
    (hF₁ : F₁.val = (RanContractible.resolution k).map f₁)
    (hta : ∀ a, zeroHomologyMap (SemifreePair.algMap t₁) a = a)
    (hinj : Function.Injective (SemifreePair.pushClass t₁))
    {τ₀ τ₁ : zeroCycles ((RanContractible.resolution k).obj A).1}
    (hτ₀ : DerivedGeometry.resolutionPoint A.obj τ₀ =
      f₀.hom.hom (resolvedLift k (resolvedElement A₀ x₀)))
    (hτ₁ : DerivedGeometry.resolutionPoint A.obj τ₁ =
      f₁.hom.hom (resolvedLift k (resolvedElement A₀ x₀))) :
    classesPush e F₁ v =
      nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology _ (τ₁ - τ₀)) • classesPush e F₀ v := by
  obtain ⟨d₀, c₀, hn₀, hd₀, hc₀, h₀⟩ := exists_moved_frame hH₀ hH₁ hN ht₀ ht₁ hv f₀ F₀ hF₀
  obtain ⟨d₁, c₁, hn₁, hd₁, hc₁, h₁⟩ := exists_moved_frame hH₀ hH₁ hN ht₀ ht₁ hv f₁ F₁ hF₁
  refine hinj ?_
  refine h₁.trans (Eq.trans ?_ ((SemifreePair.pushClass t₁).map_smulₛₗ _ _).symm)
  refine Eq.trans ?_ (congrArg₂ (· • ·) (hta _).symm h₀.symm)
  refine Eq.trans (congrArg (· • _) ?_) (mul_smul _ _ _)
  refine toZeroHomology_eq_nilpotentExp_mul A hn₀ hn₁ ?_ hc₀ hc₁
  rw [hτ₀, hτ₁, hd₀, hd₁]
  exact (sub_sub_sub_cancel_right _ _ _).symm

end Relation

/-- The cycle of a map from the universal lift lies over the image of the variable. -/
theorem resolutionPoint_map_lineCycle {A : RanContractible.Algebras k} (f : lineAlgebra k ⟶ A)
    {F : (RanContractible.resolution k).obj (lineAlgebra k) ⟶ (RanContractible.resolution k).obj A}
    (hF : F = (RanContractible.resolution k).map f) :
    DerivedGeometry.resolutionPoint A.obj (zeroCyclesMap (underlyingAlgMap F) (lineCycle k)) =
      f.hom.hom (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) := by
  rw [hF]
  exact (RanContractible.resolutionPiZeroIso_cycleClass A _).symm.trans
    (resolutionPiZeroIso_map_lineCycle f)

variable (k) in
/-- **The exponential crystal exists.** -/
theorem exists_isExponentialCrystal :
    ∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
      IsExponentialCrystal e := by
  obtain ⟨e, H, hH₀, hH₁, hN, hA, hI⟩ := exists_sheaf_exponentialHomotopy k
  choose t s ht hta hs hst hts using exists_comparison hH₀ hH₁ hN hA hI
  let t₀ := t (lineAlgebra k) (linePoint k).2
  let s₀ := s (lineAlgebra k) (linePoint k).2
  let z := ((resolvedToFinitePoints k).obj (resolvedElement (lineAlgebra k) (linePoint k).2)).obj
  let g : (classesPair e (linePoint k)).module.toDGModule.cycles 0 :=
    pushCycle s₀ (exponentialFrame z 0)
  have hg : IsFrame (R := (classesPair e (linePoint k)).alg.1)
      (classesPair e (linePoint k)).module.toDGModule g :=
    IsFrame.apply_pair ((SemifreePair.isCoCartesianEdge_edge_proj_iff s₀).1 (hs _ _))
      (isFrame_exponentialFrame z 0)
  have htg : SemifreePair.pushClass t₀ (QuotientAddGroup.mk g) =
      QuotientAddGroup.mk (exponentialFrame z 0) :=
    (congrArg _ (SemifreePair.pushClass_mk s₀ _).symm).trans (hts _ _ _)
  suffices he : IsExponentialDModule e from ⟨e, he, he.isTensorOf_addition⟩
  refine isExponentialDModule_of_relation hg fun A f₀ f₁ x F₀ F₁ hF₀ hF₁ => ?_
  exact classesPush_eq_nilpotentExp_smul hH₀ hH₁ hN (ht _ _) (ht A x) htg hF₀ hF₁ (hta A x)
    (Function.LeftInverse.injective (hst A x))
    ((resolutionPoint_map_lineCycle f₀ hF₀).trans
      (congrArg f₀.hom.hom resolvedLift_linePoint.symm))
    ((resolutionPoint_map_lineCycle f₁ hF₁).trans
      (congrArg f₁.hom.hom resolvedLift_linePoint.symm))

end LanglandsStatement

end
