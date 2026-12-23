import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Straighten
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Left modules over the set without points are the left modules over the algebra

Transporting the families along the arrows to the algebra, and sending a module over the algebra
to itself with constant arrows, are inverse equivalences between the left modules in a module
over the set without points and the left modules of the restricted left tensored
infinity-category.  They are compatible with the underlying objects.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.8.4.

## Main results

* `InfinityCat.leftModuleFamily.exists_isEquivalence_fibre_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The families of the left modules over the set without points send the inclusions of
intervals keeping the last vertex to coCartesian edges. -/
theorem isCoCartesianEdge_zeroValue (x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
    (e : (NDelta.{u} 1) _⦋1⦌) (he : NDelta.IsLastVertexEdge e) :
    IsCoCartesianEdge (pullback.snd s NMarked.cut.{u})
      ((zeroValue q s r A).app _
        (e, (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}).σ 0 x)) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback s NMarked.cut.{u}) ?_
  have hx := ((mem_leftModuleVertices_iff A x.1.1).1 x.1.2).2 e he
  rw [← σ_naturality_apply] at hx
  refine Eq.mp ?_ hx
  refine congrArg (IsCoCartesianEdge s) ?_
  refine Eq.trans ?_ (congrArg (fun φ : NDelta.{u} 1 ⊗
    (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ M => φ.app (op ⦋1⦌) (e, _))
      (pullback.lift_fst _ _ _ : zeroValue q s r A ≫ pullback.fst _ _ = _)).symm
  rfl

variable (q s r) in
/-- The constant arrows at the algebra. -/
noncomputable abbrev algebraConstArrows : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  algebraFamily q A ≫ curry (snd _ _)

/-- The constant arrows are coCartesian and lie over the cut. -/
theorem algebraConstArrows_spec (hq : InnerFibration q) :
    Subcomplex.range (algebraConstArrows q A) ≤ coCartesianArrows q ∧
      algebraConstArrows q A ≫ (ihom (Δ[1] : SSet.{u})).map q =
        curry (snd _ _ ≫ NDelta.cut.{u} 1) ∧
      ∀ i, algebraConstArrows q A ≫ arrowEnd V i = algebraFamily q A := by
  refine ⟨range_le_fullSubcomplex _ fun k => ?_, ?_, fun i => ?_⟩
  · change IsCoCartesianEdge q (ihomEdge _)
    have e : ihomEdge ((algebraConstArrows q A).app (op ⦋0⦌) k) =
        V.σ 0 ((algebraFamily q A).app _ k) := by
      rw [← yonedaEquiv_const_edge, ihomEdge]
      refine congrArg SSet.yonedaEquiv ?_
      refine ((congrArg (lift _ · ≫ _) (const_comp k (algebraConstArrows q A))).symm).trans ?_
      rw [← lift_whiskerLeft_assoc, ← MonoidalClosed.uncurry_eq,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
        lift_snd_assoc, const_comp]
    rw [e, ← Edge.id_edge]
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
    exact isCoCartesianEdge_of_isInvertibleEdge hq (Edge.id _)
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  · rw [Category.assoc, ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
    refine congrArg curry ?_
    rw [whiskerLeft_snd_assoc]
    refine congrArg (snd _ _ ≫ ·) ?_
    rw [algebraFamily, Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ NDelta.cut.{u} 1) (algebraSection_comp A)).trans (Category.id_comp _)
  · rw [Category.assoc, curry_arrowEnd]
    simp

/-- An edge of a fibre that is invertible in the total space is invertible in the fibre. -/
theorem isInvertibleEdge_fibre_of_map {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) [Quasicategory S] {v : S _⦋0⦌}
    {x y : (fibre p v : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : X.IsInvertibleEdge (e.edge).1) : IsInvertibleEdge e :=
  isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre hp _
      (isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' _) he))

variable (h : IsCommutativeModule q s r)

/-- The restricted left tensored infinity-category of a module. -/
noncomputable abbrev restrictionMap :
    commutativeModuleRestriction s ⟶ associativeMonoidalTotal q :=
  commutativeModuleRestrictionToMonoidal q s r h.comp_eq

/-- The left modules over the algebra in the restriction. -/
noncomputable abbrev restrictedModules : SSet.{u} :=
  leftModulesOver (associativeMonoidal q) (restrictionMap h) A

/-- The families of the left modules over the algebra. -/
noncomputable abbrev restrictedFamily :
    NDelta.{u} 1 ⊗ restrictedModules A h ⟶ commutativeModuleRestriction s :=
  uncurry (leftModulesOverIncl (associativeMonoidal q) (restrictionMap h) A)

/-- The families of the left modules over the algebra lie strictly over it and over the cut. -/
theorem restrictedFamily_comp :
    restrictedFamily A h ≫ restrictionMap h = fst _ _ ≫ algebraSection A ∧
      restrictedFamily A h ≫ pullback.snd _ _ = fst _ _ := by
  obtain ⟨ε, hε⟩ := exists_iso_fullSubcomplex_leftModulesOver (r := restrictionMap h) A
  have e : restrictedFamily A h ≫ restrictionMap h = fst _ _ ≫ algebraSection A := by
    rw [restrictedFamily, ← ε.inv_hom_id_assoc (leftModulesOverIncl _ _ A), hε, ← Category.assoc]
    exact uncurry_sections_comp _
  refine ⟨e, ?_⟩
  have := congrArg (· ≫ associativeMonoidal q) e
  simp only [Category.assoc] at this
  rw [show restrictionMap h ≫ associativeMonoidal q = pullback.snd s NMarked.cut.{u} from
    pullback.lift_snd _ _ _] at this
  exact this.trans ((congrArg (fst _ _ ≫ ·) (algebraSection_comp A)).trans (Category.comp_id _))

/-- The left modules over the algebra send the inclusions of intervals keeping the last vertex to
coCartesian edges. -/
theorem isCoCartesianEdge_restrictedFamily (x : restrictedModules A h _⦋0⦌)
    (e : (NDelta.{u} 1) _⦋1⦌) (he : NDelta.IsLastVertexEdge e) :
    IsCoCartesianEdge (pullback.snd s NMarked.cut.{u})
      ((restrictedFamily A h).app _ (e, (restrictedModules A h).σ 0 x)) := by
  have := ((vertex_mem_fullSubcomplex_iff _).1 x.1.2.2).isCoCartesianEdge e he
  rw [show restrictionMap h ≫ associativeMonoidal q = pullback.snd s NMarked.cut.{u} from
    pullback.lift_snd _ _ _] at this
  refine Eq.mp (congrArg (IsCoCartesianEdge _) ?_) this
  change ((homVertexEquiv (NDelta.{u} 1) _).symm ((leftModulesOverIncl (associativeMonoidal q)
    (restrictionMap h) A).app _ x)).app _ e = _
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  change (restrictedFamily A h).app _
    (e, (SSet.const x : NDelta.{u} 1 ⟶ restrictedModules A h).app _ e) = _
  rw [SSet.const_app_one_eq_σ]

include h

omit h in
/-- The degenerate edge at an end is constant at it. -/
theorem σ_end (i : Fin 2) :
    (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i) = endSimplex (op ⦋1⦌) i :=
  congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map g.op
    (stdSimplex.obj₀Equiv.symm i)) (Subsingleton.elim _ _)

omit h in
/-- The vertices of a transformation of families are those of its ends. -/
theorem isCoCartesianEdge_transformation {T N : SSet.{u}} {π : N ⟶ NDelta.{u} 1}
    (H : (NDelta.{u} 1 ⊗ T) ⊗ Δ[1] ⟶ N) (e : (NDelta.{u} 1) _⦋1⦌)
    (h₀ : ∀ x, IsCoCartesianEdge π ((ι₀ ≫ H).app _ (e, T.σ 0 x)))
    (h₁ : ∀ x, IsCoCartesianEdge π ((ι₁ ≫ H).app _ (e, T.σ 0 x))) (y : (T ⊗ Δ[1]) _⦋0⦌) :
    IsCoCartesianEdge π (H.app _ ((e, T.σ 0 y.1), (Δ[1] : SSet.{u}).σ 0 y.2)) := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective y.2
  rw [← hi, σ_end]
  fin_cases i
  · exact h₀ y.1
  · exact h₁ y.1

/-- Straightening gives a map to the left modules over the algebra. -/
theorem exists_toRestricted :
    ∃ (Ψ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ restrictedModules A h)
      (H : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
        commutativeModuleRestriction s),
      ι₀ ≫ H = zeroValue q s r A ∧ ι₁ ≫ H = (NDelta.{u} 1 ◁ Ψ) ≫ restrictedFamily A h ∧
      H ≫ restrictionMap h = algebraCylinder q s r A ∧ IsInvertibleTransformation H := by
  obtain ⟨H, hH₀, hHr, hH⟩ := exists_straightening A h
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have hi : InnerFibration (pullback.snd s NMarked.cut.{u}) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      h.isCoCartesianFibration.1
  have := h.isLeftTensored.isIsofibration.1
  obtain ⟨g, hg⟩ := exists_hom_leftModulesOver A h (ι₁ ≫ H)
    (by rw [Category.assoc, hHr]; exact (algebraCylinder_ends A h.comp_eq).2)
    (fun x e he => hH.isCoCartesianEdge_end hi _ (hH₀ ▸ isCoCartesianEdge_zeroValue A x e he))
  refine ⟨g, H, hH₀, ?_, hHr, hH⟩
  rw [← MonoidalClosed.uncurry_natural_left]
  exact hg.symm

/-- A left module over the algebra is one over the set without points, with constant arrows. -/
theorem exists_fromRestricted :
    ∃ Φ : restrictedModules A h ⟶ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}),
      (NDelta.{u} 1 ◁ Φ) ≫ zeroValue q s r A = restrictedFamily A h ∧
      (NDelta.{u} 1 ◁ Φ) ≫ zeroArrows q s r A = fst _ _ ≫ algebraConstArrows q A := by
  obtain ⟨hr', hs'⟩ := restrictedFamily_comp A h
  obtain ⟨hc, hcq, hcE⟩ := algebraConstArrows_spec (q := q) A
    h.isSymmetricMonoidal.isCoCartesianFibration.1
  let u₀ : ((⊥ : (restrictedModules A h).Subcomplex) : SSet.{u}) ⟶
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) :=
    { app := fun d => TypeCat.ofHom fun x => x.2.elim
      naturality := fun d d' f => by ext x; exact x.2.elim }
  have hP : (fst _ (restrictedModules A h) ≫ Subcomplex.lift (algebraConstArrows q A) hc) ≫
      (coCartesianArrows q).ι = fst _ _ ≫ algebraConstArrows q A := by
    rw [Category.assoc, Subcomplex.lift_ι]
  have hsec : algebraSection A ≫ pullback.fst _ _ = algebraFamily q A := rfl
  obtain ⟨Φ, -, hΦv, hΦa⟩ := exists_extension_zero A h ⊥ u₀
    (restrictedFamily A h ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% hs'])
    (fst _ _ ≫ Subcomplex.lift (algebraConstArrows q A) hc)
    (by
      rw [Category.assoc, Subcomplex.lift_ι_assoc, hcE, ← hsec, ← reassoc_of% hr', Category.assoc]
      exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    (by rw [Category.assoc, Subcomplex.lift_ι_assoc, hcE])
    (by rw [Category.assoc, Subcomplex.lift_ι_assoc, hcq])
    (by ext d x; exact x.2.2.elim) (by ext d x; exact x.2.2.elim)
    (fun b e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      h.isCoCartesianFibration (IsPullback.of_hasPullback s NMarked.cut.{u}) _).2
        (isCoCartesianEdge_restrictedFamily A h b e he))
  refine ⟨Φ, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact hΦv
  · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst, hs']
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, hΦa, hP]

/-- Straightening a left module over the algebra gives it back, up to equivalence. -/
theorem areNaturallyEquivalent_fromRestricted_toRestricted
    {Ψ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ restrictedModules A h}
    {H : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
      commutativeModuleRestriction s}
    (hH₀ : ι₀ ≫ H = zeroValue q s r A) (hH₁ : ι₁ ≫ H = (NDelta.{u} 1 ◁ Ψ) ≫ restrictedFamily A h)
    (hHr : H ≫ restrictionMap h = algebraCylinder q s r A) (hH : IsInvertibleTransformation H)
    {Φ : restrictedModules A h ⟶ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})}
    (hΦv : (NDelta.{u} 1 ◁ Φ) ≫ zeroValue q s r A = restrictedFamily A h)
    (hΦa : (NDelta.{u} 1 ◁ Φ) ≫ zeroArrows q s r A = fst _ _ ≫ algebraConstArrows q A) :
    AreNaturallyEquivalent (𝟙 _) (Φ ≫ Ψ) := by
  let C : NDelta.{u} 1 ⊗ (restrictedModules A h ⊗ Δ[1]) ⟶ commutativeModuleRestriction s :=
    (α_ _ _ _).inv ≫ ((NDelta.{u} 1 ◁ Φ) ▷ Δ[1]) ≫ H
  have hC : C ≫ restrictionMap h = fst _ _ ≫ algebraSection A := by
    rw [Category.assoc, Category.assoc, hHr]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, whiskerRight_arrowCylinder, hΦa,
        ← Category.assoc (fst _ _), arrowCylinder_comp_curry_snd]
      simp only [Category.assoc, associator_inv_fst_fst_assoc]
      rfl
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc,
        whiskerLeft_fst, associator_inv_fst_fst, Category.assoc]
      exact ((congrArg (fst _ _ ≫ ·) (algebraSection_comp A)).trans (Category.comp_id _)).symm
  obtain ⟨k, hk⟩ := exists_hom_leftModulesOver A h C hC fun y e he =>
    isCoCartesianEdge_transformation (π := pullback.snd s NMarked.cut.{u})
      (((NDelta.{u} 1 ◁ Φ) ▷ Δ[1]) ≫ H) e
      (fun x => by
        have := isCoCartesianEdge_zeroValue A (Φ.app _ x) e he
        rw [← hH₀, ← σ_naturality_apply] at this
        exact this)
      (fun x => by
        have := isCoCartesianEdge_restrictedFamily A h (Ψ.app _ (Φ.app _ x)) e he
        rw [← σ_naturality_apply, ← σ_naturality_apply] at this
        exact Eq.mpr (congrArg (IsCoCartesianEdge _) (congrArg (fun φ : NDelta.{u} 1 ⊗
          (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ _ =>
            φ.app (op ⦋1⦌) (e, Φ.app _ ((restrictedModules A h).σ 0 x))) hH₁)) this)
      y
  refine ⟨k, ?_, ?_, fun x => ?_⟩
  · refine (cancel_mono (leftModulesOverIncl (associativeMonoidal q) (restrictionMap h) A)).1
      (MonoidalClosed.uncurry_injective ?_)
    rw [Category.assoc, Category.id_comp, MonoidalClosed.uncurry_natural_left, hk]
    refine Eq.trans ?_ hΦv
    rw [← hH₀]
    rfl
  · refine (cancel_mono (leftModulesOverIncl (associativeMonoidal q) (restrictionMap h) A)).1
      (MonoidalClosed.uncurry_injective ?_)
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hk,
      MonoidalClosed.uncurry_natural_left, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    refine Eq.trans ?_ (congrArg ((NDelta.{u} 1 ◁ Φ) ≫ ·) hH₁)
    rfl
  · have hr := h.isLeftTensored
    have : Quasicategory (NDelta.{u} 1) :=
      inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
    have := hr.isIsofibration.1
    refine isConservative_leftModulesForget hr A _ (isInvertibleEdge_fibre_of_map
      hr.isCoCartesianFibration _ ?_)
    have := (isInvertibleEdge_iff_edge _).1 (hH (NDelta.pt (fun _ => ⦋0⦌), Φ.app _ x))
    refine Eq.mpr (congrArg _ ?_) this
    refine (?_ : _ = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 _) ≫ uncurry (k ≫ leftModulesOverIncl
        (associativeMonoidal q) (restrictionMap h) A))).trans ?_
    · rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
      rfl
    · rw [hk]
      refine congrArg SSet.yonedaEquiv (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _
        fun t => ?_)
      exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ _ => H.app d
        (((SSet.const (NDelta.pt fun _ => ⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ NDelta.{u} 1).app d t,
          φ.app d t), t)) (const_comp x Φ)

omit h in
/-- Families of arrows with equal cylinders are equal. -/
theorem arrowCylinder_injective {T X : SSet.{u}} {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (e : arrowCylinder a = arrowCylinder b) : a = b :=
  MonoidalClosed.uncurry_injective ((cancel_epi (β_ _ _).hom).1 e)

variable (q s r) in
omit h in
/-- The square that contracts the arrows to the algebra onto their targets. -/
noncomputable abbrev contraction :
    (NDelta.{u} 1 ⊗ ((fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⊗ Δ[1])) ⊗ Δ[1] ⟶
      (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] :=
  lift (fst _ _ ≫ NDelta.{u} 1 ◁ fst _ _)
    (lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _) ≫ supSquare)

variable (q s r) in
omit h in
/-- The arrows to the algebra, contracted onto constant ones. -/
noncomputable abbrev contractedArrows :
    NDelta.{u} 1 ⊗ ((fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⊗ Δ[1]) ⟶
      (ihom (Δ[1] : SSet.{u})).obj V :=
  curry ((β_ _ _).hom ≫ contraction q s r A ≫ arrowCylinder (zeroArrows q s r A))

omit h in
/-- The cylinder of the contracted arrows. -/
theorem arrowCylinder_contractedArrows :
    arrowCylinder (contractedArrows q s r A) =
      contraction q s r A ≫ arrowCylinder (zeroArrows q s r A) := by
  rw [arrowCylinder, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

omit h in
/-- The contraction starts at the arrows and ends at constant ones. -/
theorem contractedArrows_ι :
    (NDelta.{u} 1 ◁ ι₀) ≫ contractedArrows q s r A = zeroArrows q s r A ∧
      (NDelta.{u} 1 ◁ ι₁) ≫ contractedArrows q s r A = fst _ _ ≫ algebraConstArrows q A := by
  constructor <;> refine arrowCylinder_injective ?_ <;>
    rw [← whiskerRight_arrowCylinder, arrowCylinder_contractedArrows]
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ arrowCylinder (zeroArrows q s r A)) ?_)).trans (Category.id_comp _)
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x <;> rfl)
      (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    exact congrArg (fun φ : _ ⟶ (Δ[1] : SSet.{u}) => φ.app d y)
      (lift_const_zero_supSquare (snd (NDelta.{u} 1 ⊗
        (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) Δ[1]))
  · rw [← Category.assoc (fst _ _) (algebraFamily q A), arrowCylinder_comp_curry_snd,
      ← (zeroArrows_ends A).2, ← ι₁_arrowCylinder]
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ arrowCylinder (zeroArrows q s r A)) ?_).trans (Category.assoc _ _ _))
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x <;> rfl)
      (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    exact congrArg (fun φ : _ ⟶ (Δ[1] : SSet.{u}) => φ.app d y)
      (lift_const_one_supSquare (snd (NDelta.{u} 1 ⊗
        (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) Δ[1]))

omit h in
/-- The contracted arrows keep the steps. -/
theorem contractedArrows_comp_map :
    contractedArrows q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
      fst _ _ ≫ curry (snd _ _ ≫ NDelta.cut.{u} 1) := by
  refine arrowCylinder_injective ?_
  have key : ∀ {T : SSet.{u}} (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj V),
      arrowCylinder (a ≫ (ihom (Δ[1] : SSet.{u})).map q) = arrowCylinder a ≫ q := fun a => by
    rw [arrowCylinder, MonoidalClosed.uncurry_natural_right, Category.assoc]
  rw [key, arrowCylinder_contractedArrows, Category.assoc, ← key, zeroArrows_comp_map]
  simp only [arrowCylinder, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd_assoc, braiding_hom_snd_assoc]
  ext d x; rfl

/-- The contracted arrows are coCartesian. -/
theorem range_contractedArrows :
    Subcomplex.range (contractedArrows q s r A) ≤ coCartesianArrows q :=
  range_le_fullSubcomplex _ fun t => by
    obtain ⟨k, x, y⟩ := t
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    change IsCoCartesianEdge q (ihomEdge _)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have e : (contractedArrows q s r A).app (op ⦋0⦌) (k, x, stdSimplex.obj₀Equiv.symm 0) =
          (zeroArrows q s r A).app _ (k, x) :=
        congrArg (fun φ : NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ _ =>
          φ.app (op ⦋0⦌) (k, x)) (contractedArrows_ι A).1
      exact e.symm ▸ (arrowOf_edge _ ▸ isCoCartesianEdge_toAlgebraArrow A k x.1 :)
    · have e : (contractedArrows q s r A).app (op ⦋0⦌) (k, x, stdSimplex.obj₀Equiv.symm 1) =
          (algebraConstArrows q A).app _ k :=
        congrArg (fun φ : NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ _ =>
          φ.app (op ⦋0⦌) (k, x)) (contractedArrows_ι A).2
      exact e.symm ▸ (vertex_mem_fullSubcomplex_iff _).1
        ((algebraConstArrows_spec (q := q) A h.isSymmetricMonoidal.isCoCartesianFibration.1).1 _
          ⟨k, rfl⟩)

/-- Constant arrows give a left module over the set without points back, up to equivalence. -/
theorem areNaturallyEquivalent_toRestricted_fromRestricted
    {Ψ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ restrictedModules A h}
    {H : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
      commutativeModuleRestriction s}
    (hH₀ : ι₀ ≫ H = zeroValue q s r A) (hH₁ : ι₁ ≫ H = (NDelta.{u} 1 ◁ Ψ) ≫ restrictedFamily A h)
    (hHr : H ≫ restrictionMap h = algebraCylinder q s r A) (hH : IsInvertibleTransformation H)
    {Φ : restrictedModules A h ⟶ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})}
    (hΦv : (NDelta.{u} 1 ◁ Φ) ≫ zeroValue q s r A = restrictedFamily A h)
    (hΦa : (NDelta.{u} 1 ◁ Φ) ≫ zeroArrows q s r A = fst _ _ ≫ algebraConstArrows q A) :
    AreNaturallyEquivalent (𝟙 _) (Ψ ≫ Φ) := by
  let F : SSet.{u} := (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})
  let N := NDelta.{u} 1
  let S : (F ⊗ Δ[1]).Subcomplex :=
    (⊥ : F.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let g : ((⊥ : F.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ F :=
    { app := fun d => TypeCat.ofHom fun x => x.1.2.elim
      naturality := fun d d' f => by ext x; exact x.1.2.elim }
  obtain ⟨u₀, hu₀, hu₁, -⟩ := exists_glueEnds (⊥ : F.Subcomplex) (G := g) (g₀ := 𝟙 F)
    (g₁ := Ψ ≫ Φ) (by ext d x; exact x.2.elim) (by ext d x; exact x.2.elim)
  let P := contractedArrows q s r A
  have hP : arrowCylinder P = contraction q s r A ≫ arrowCylinder (zeroArrows q s r A) :=
    arrowCylinder_contractedArrows A
  have hPend : (N ◁ ι₀) ≫ P = zeroArrows q s r A ∧
      (N ◁ ι₁) ≫ P = fst _ _ ≫ algebraConstArrows q A := contractedArrows_ι A
  have hPq : P ≫ (ihom (Δ[1] : SSet.{u})).map q =
      fst _ _ ≫ curry (snd _ _ ≫ NDelta.cut.{u} 1) := contractedArrows_comp_map A
  have hPr : Subcomplex.range P ≤ coCartesianArrows q := range_contractedArrows A h
  -- the families
  let G : N ⊗ (F ⊗ Δ[1]) ⟶ M := (α_ _ _ _).inv ≫ H ≫ pullback.fst _ _
  have hGend : (N ◁ ι₀) ≫ G = zeroValue q s r A ≫ pullback.fst _ _ ∧
      (N ◁ ι₁) ≫ G = ((N ◁ (Ψ ≫ Φ)) ≫ zeroValue q s r A) ≫ pullback.fst _ _ := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc (N ◁ Ψ), hΦv, ← hH₁, ← hH₀]
    exact ⟨rfl, rfl⟩
  have hHfst : H ≫ pullback.fst s NMarked.cut.{u} ≫ r = arrowCylinder (zeroArrows q s r A) := by
    have := congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1)) hHr
    simpa only [Category.assoc, commutativeModuleRestrictionToMonoidal, pullback.lift_fst]
      using this
  have hHsnd : H ≫ pullback.snd _ _ = fst _ _ ≫ fst _ _ := by
    have := congrArg (· ≫ pullback.snd q (NDelta.cut.{u} 1)) hHr
    simpa only [Category.assoc, commutativeModuleRestrictionToMonoidal, pullback.lift_snd]
      using this
  have hz : ∀ i : Fin 2, ∀ d (y : N.obj d) (x : F.obj d),
      G.app d (y, x, endSimplex d i) = ((![N ◁ ι₀, N ◁ ι₁] i) ≫ G).app d (y, x) :=
    fun i d y x => by fin_cases i <;> rfl
  obtain ⟨u, hu, huv, -⟩ := exists_extension_zero A h S u₀ G
    (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hHsnd,
        associator_inv_fst_fst_assoc])
    (Subcomplex.lift P hPr)
    (by
      rw [Subcomplex.lift_ι_assoc, ← ι₀_arrowCylinder, hP, Category.assoc, Category.assoc, hHfst,
        ← Category.assoc]
      refine congrArg (· ≫ arrowCylinder (zeroArrows q s r A)) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x <;> rfl)
        (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
      exact congrArg (fun φ : _ ⟶ (Δ[1] : SSet.{u}) => φ.app d y)
        (lift_zero_const_supSquare (snd N (F ⊗ Δ[1]) ≫ snd F Δ[1])))
    (by
      have e : ι₁ ≫ contraction q s r A = (N ◁ fst F Δ[1]) ≫ ι₁ := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x <;> rfl)
          (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
        exact congrArg (fun φ : _ ⟶ (Δ[1] : SSet.{u}) => φ.app d y)
          (lift_one_const_supSquare (snd N (F ⊗ Δ[1]) ≫ snd F Δ[1]))
      rw [Subcomplex.lift_ι_assoc, ← ι₁_arrowCylinder, hP, reassoc_of% e, ι₁_arrowCylinder,
        (zeroArrows_ends A).2, whiskerLeft_fst_assoc])
    (by rw [Subcomplex.lift_ι_assoc, hPq])
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, z, hz'⟩ => ?_
      obtain ⟨x, t⟩ := z
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz' with ht | hx
      swap
      · exact hx.elim
      obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      refine Eq.trans ?_ (hz i d y x).symm
      fin_cases i
      · refine Eq.trans ?_ (congrArg (fun φ : N ⊗ F ⟶ M => φ.app d (y, x)) hGend.1).symm
        refine (congrArg (fun z : F.obj d => (value q s r A).app d (y, z.1))
          (hu₀ d ⟨(x, _), hz'⟩ rfl) :).trans ?_
        exact (congrArg (fun φ : N ⊗ F ⟶ M => φ.app d (y, x))
          (pullback.lift_fst _ _ _ : zeroValue q s r A ≫ pullback.fst _ _ = _)).symm
      · refine Eq.trans ?_ (congrArg (fun φ : N ⊗ F ⟶ M => φ.app d (y, x)) hGend.2).symm
        refine (congrArg (fun z : F.obj d => (value q s r A).app d (y, z.1))
          (hu₁ d ⟨(x, _), hz'⟩ rfl) :).trans ?_
        exact (congrArg (fun φ : N ⊗ F ⟶ M => φ.app d (y, (Ψ ≫ Φ).app d x))
          (pullback.lift_fst _ _ _ : zeroValue q s r A ≫ pullback.fst _ _ = _)).symm)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, z, hz'⟩ => ?_
      obtain ⟨x, t⟩ := z
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz' with ht | hx
      swap
      · exact hx.elim
      obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      refine Eq.trans ?_ (congrArg (fun φ : N ⊗ (F ⊗ Δ[1]) ⟶ _ => φ.app d (y, x, endSimplex d i))
        (Subcomplex.lift_ι P hPr)).symm
      fin_cases i
      · refine (congrArg (fun z : F.obj d => (algebraArrows q s r A).app d (y, z.1))
          (hu₀ d ⟨(x, _), hz'⟩ rfl) :).trans ?_
        exact (congrArg (fun φ : N ⊗ F ⟶ _ => φ.app d (y, x)) hPend.1).symm
      · refine (congrArg (fun z : F.obj d => (algebraArrows q s r A).app d (y, z.1))
          (hu₁ d ⟨(x, _), hz'⟩ rfl) :).trans ?_
        exact (congrArg (fun φ : N ⊗ restrictedModules A h ⟶ _ => φ.app d (y, Ψ.app d x))
          hΦa).trans (congrArg (fun φ : N ⊗ F ⟶ _ => φ.app d (y, x)) hPend.2).symm)
    (fun b e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      h.isCoCartesianFibration (IsPullback.of_hasPullback s NMarked.cut.{u}) _).2
        (isCoCartesianEdge_transformation (π := pullback.snd s NMarked.cut.{u}) H e
          (fun x => hH₀ ▸ isCoCartesianEdge_zeroValue A x e he)
          (fun x => by
            rw [hH₁]
            have := isCoCartesianEdge_restrictedFamily A h (Ψ.app _ x) e he
            rw [← σ_naturality_apply] at this
            exact this) b))
  have hend : ∀ (i : Fin 2) d (x : F.obj d), (x, endSimplex d i) ∈ S.obj d := fun i d x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨u, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_, fun x => ?_⟩
  · exact (congrArg (fun φ : (S : SSet.{u}) ⟶ F => φ.app d ⟨_, hend 0 d x⟩) hu :).trans
      (hu₀ d _ rfl)
  · exact (congrArg (fun φ : (S : SSet.{u}) ⟶ F => φ.app d ⟨_, hend 1 d x⟩) hu :).trans
      (hu₁ d _ rfl)
  · have : Quasicategory M := h.isIsofibration.1
    have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
    have := h.isLeftTensored.isIsofibration.1
    refine isConservative_underlyingMap A h _ (isInvertibleEdge_fibre_of_map
      h.isCoCartesianFibration _ ?_)
    have hx := LocalizationExistence.isInvertibleEdge_app (pullback.fst s NMarked.cut.{u})
      ((isInvertibleEdge_iff_edge _).1 (hH (NDelta.pt (fun _ => ⦋0⦌), x)))
    refine Eq.mpr (congrArg _ ?_) hx
    refine (?_ : _ = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 _) ≫
        (N ◁ (u ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι)) ≫ value q s r A)).trans ?_
    · rw [lift_whiskerLeft_assoc, Category.id_comp]
      rfl
    · rw [huv]
      refine (congrArg SSet.yonedaEquiv (?_ : _ = (lift (SSet.const
        ((NDelta.pt fun _ => ⦋0⦌, x) : (N ⊗ F) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) ≫
          pullback.fst s NMarked.cut.{u})).trans (SSet.yonedaEquiv_comp _ _)
      rfl

/-- **Left modules over the set without points are the left modules over the algebra.** -/
theorem exists_isEquivalence_fibre_zero :
    ∃ (Ψ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ restrictedModules A h)
      (H : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
        commutativeModuleRestriction s),
      ι₀ ≫ H = zeroValue q s r A ∧ ι₁ ≫ H = (NDelta.{u} 1 ◁ Ψ) ≫ restrictedFamily A h ∧
      H ≫ restrictionMap h = algebraCylinder q s r A ∧
      IsInvertibleTransformation H ∧ IsEquivalence Ψ := by
  obtain ⟨Ψ, H, hH₀, hH₁, hHr, hH⟩ := exists_toRestricted A h
  obtain ⟨Φ, hΦv, hΦa⟩ := exists_fromRestricted A h
  have := (isCoCartesianFibration_toBase A h).1
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  have := h.isLeftTensored.isIsofibration.2.2.1
  have hL : Quasicategory (restrictedModules A h) :=
    quasicategory_leftModulesOver (restrictionMap h) A
  exact ⟨Ψ, H, hH₀, hH₁, hHr, hH, inferInstance, hL, Φ,
    areNaturallyEquivalent_toRestricted_fromRestricted A h hH₀ hH₁ hHr hH hΦv hΦa,
    (areNaturallyEquivalent_fromRestricted_toRestricted A h hH₀ hH₁ hHr hH hΦv hΦa).symm⟩

end leftModuleFamily

end InfinityCat
