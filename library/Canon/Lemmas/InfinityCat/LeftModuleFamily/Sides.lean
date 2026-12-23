import Canon.InfinityCat.LeftModuleFamily
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ArrowEnds
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Left modules in a module as a pullback of families of arrows

The data of a left module in a module `(s, r)` are a family of `s` over sets with added steps, an
object of `q` and two natural families of coCartesian arrows with prescribed ends and images.
The prescribed sides are compatible, so the data are a pullback of the map that sends families of
pairs of coCartesian arrows to their sides.  An edge of such families is coCartesian for this map
when the ends of its arrows are coCartesian, and such edges lift.

## Main results

* `InfinityCat.leftModuleData.isPullback`
* `InfinityCat.isCoCartesianEdge_pairSides`, `InfinityCat.exists_lift_pairSides`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- A pair of coCartesian arrows goes to the pair of their sides. -/
noncomputable abbrev pairSides :
    (coCartesianArrows q : SSet.{u}) ⊗ (coCartesianArrows q : SSet.{u}) ⟶
      arrowBoundary q ⊗ arrowBoundary q :=
  ((coCartesianArrows q).ι ≫ arrowSides q) ⊗ₘ ((coCartesianArrows q).ι ≫ arrowSides q)

/-- The sides of an arrow as a triple. -/
noncomputable def arrowBoundary.toEdgeBoundary : arrowBoundary q ⟶ edgeBoundary V :=
  lift (pullback.fst _ _ ≫ fst _ _) (lift (pullback.snd _ _) (pullback.fst _ _ ≫ snd _ _))

instance : Mono (arrowBoundary.toEdgeBoundary q) := by
  refine ⟨fun a b h => ?_⟩
  have h₁ := h =≫ fst _ _
  have h₂ := (h =≫ snd _ _) =≫ fst _ _
  have h₃ := (h =≫ snd _ _) =≫ snd _ _
  simp only [arrowBoundary.toEdgeBoundary, Category.assoc, lift_fst, lift_snd] at h₁ h₂ h₃
  exact pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
    (by simpa using h₃)) h₂

/-- The sides of a coCartesian arrow, as a triple. -/
theorem coCartesianSides_toEdgeBoundary :
    (coCartesianArrows q).ι ≫ arrowSides q ≫ arrowBoundary.toEdgeBoundary q = edgeSides q := by
  rw [edgeSides, arrowBoundary.toEdgeBoundary]
  congr 1
  have h := comp_arrowSides q (𝟙 _)
  simp only [Category.id_comp] at h
  rw [comp_lift, comp_lift, reassoc_of% h.1, reassoc_of% h.1, h.2, lift_fst, lift_snd]

/-- The ends of the arrows between two nerves of a natural transformation. -/
theorem nervePairArrow_arrowEnd {C D E : Type u} [Category.{0} C] [Category.{0} D]
    [Category.{0} E] {F G : C × D ⥤ E} (α : F ⟶ G) :
    nervePairArrow α ≫ arrowEnd _ 0 = lift (snd _ _) (fst _ _) ≫ nervePair C D ≫ nerveMap F ∧
      nervePairArrow α ≫ arrowEnd _ 1 = lift (snd _ _) (fst _ _) ≫ nervePair C D ≫ nerveMap G := by
  constructor
  · rw [nervePairArrow, curry_arrowEnd, ← ι₀_nerveHomotopy α]
    rfl
  · rw [nervePairArrow, curry_arrowEnd, ← ι₁_nerveHomotopy α]
    rfl

/-- The image of the algebra in pointed finite sets is the cut. -/
theorem algebraFamily_comp : algebraFamily q A ≫ q = NDelta.cut 1 := by
  have h : (homVertexEquiv (NDelta.{u} 1) (associativeMonoidalTotal q)).symm A.1 ≫
      associativeMonoidal q = 𝟙 _ :=
    (homVertexEquiv _ _).injective ((congrArg (((ihom (NDelta.{u} 1)).map _).app _)
      ((homVertexEquiv _ _).apply_symm_apply A.1)).trans ((vertex_mem_fibre_iff _ _ _).1 A.2.1))
  rw [algebraFamily, Category.assoc, pullback.condition]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NDelta.cut 1) h).trans
    (Category.id_comp _))

variable {q s r}

/-- The pair of the two sides that the edges of a left module are to have. -/
noncomputable def leftModuleSides (h : r ≫ q = s ≫ NMarked.collapse) :
    NDelta.{u} 1 ⊗ stepSections q s ⟶ arrowBoundary q ⊗ arrowBoundary q :=
  have hsec : uncurry (stepSections.sections q s) ≫ s =
      (NDelta.{u} 1 ◁ stepSections.set q s) ≫
        lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫ nerveMap (MarkedFin.addSteps ()) := by
    have e : stepSections.sections q s ≫ (ihom (NDelta.{u} 1)).map s =
        stepSections.set q s ≫ NMarked.addSteps () := by
      change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ (ihom (NDelta.{u} 1)).map s =
        (pullback.fst _ _ ≫ pullback.snd _ _) ≫ NMarked.addSteps ()
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition
    rw [← uncurry_natural_right, e, uncurry_natural_left]
    exact congrArg (_ ≫ ·) (uncurry_curry _)
  lift
    (pullback.lift
      (lift (uncurry (stepSections.sections q s) ≫ r) (fst _ _ ≫ algebraFamily q A))
      ((NDelta.{u} 1 ◁ stepSections.set q s) ≫ nervePairArrow (MarkedFin.keepSteps ()))
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc]
          rw [h, reassoc_of% hsec]
          refine (congrArg (_ ≫ ·)
            (nervePairArrow_arrowEnd (MarkedFin.keepSteps.{u} ())).1).symm.trans ?_
          exact (Category.assoc _ _ _).symm
        · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc]
          rw [algebraFamily_comp, ← NMarked.cut_collapse]
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_
            (congrArg (_ ≫ ·) (nervePairArrow_arrowEnd (MarkedFin.keepSteps.{u} ())).2).symm
          rfl))
    (pullback.lift
      (lift (uncurry (stepSections.sections q s) ≫ r) (snd _ _ ≫ stepSections.coefficient q s))
      ((NDelta.{u} 1 ◁ stepSections.set q s) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc]
          rw [h, reassoc_of% hsec]
          refine (congrArg (_ ≫ ·)
            (nervePairArrow_arrowEnd (MarkedFin.forgetSteps.{u} ())).1).symm.trans ?_
          exact (Category.assoc _ _ _).symm
        · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc]
          rw [stepSections.coefficient, ← pullback.condition]
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_
            (congrArg (_ ≫ ·) (nervePairArrow_arrowEnd (MarkedFin.forgetSteps.{u} ())).2).symm
          rfl))

/-- The compatible sides are the sides in the definition of left modules. -/
theorem leftModuleSides_toEdgeBoundary (h : r ≫ q = s ≫ NMarked.collapse) :
    leftModuleSides A h ≫
      (arrowBoundary.toEdgeBoundary q ⊗ₘ arrowBoundary.toEdgeBoundary q) =
        stepSections.sides q s r A := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [leftModuleSides, stepSections.sides, Category.assoc, tensorHom_fst, lift_fst,
      lift_fst_assoc, arrowBoundary.toEdgeBoundary, comp_lift, pullback.lift_fst_assoc,
      pullback.lift_snd, lift_snd]
  · simp only [leftModuleSides, stepSections.sides, Category.assoc, tensorHom_snd, lift_snd,
      lift_snd_assoc, arrowBoundary.toEdgeBoundary, comp_lift, pullback.lift_fst_assoc,
      pullback.lift_snd, lift_fst]

/-- The data of left modules are a pullback of the map of families to their sides. -/
theorem leftModuleData.isPullback (h : r ≫ q = s ≫ NMarked.collapse) :
    IsPullback (leftModuleData.edges q s r A) (leftModuleData.toSections q s r A)
      ((ihom (NDelta.{u} 1)).map (pairSides q)) (curry (leftModuleSides A h)) := by
  have e₁ : pairSides q ≫
      (arrowBoundary.toEdgeBoundary q ⊗ₘ arrowBoundary.toEdgeBoundary q) =
        edgeSides q ⊗ₘ edgeSides q := by
    rw [tensorHom_comp_tensorHom, Category.assoc, coCartesianSides_toEdgeBoundary]
  have hm : Mono ((ihom (NDelta.{u} 1)).map
      (arrowBoundary.toEdgeBoundary q ⊗ₘ arrowBoundary.toEdgeBoundary q)) := by
    have : Mono (arrowBoundary.toEdgeBoundary q ⊗ₘ arrowBoundary.toEdgeBoundary q) := by
      refine ⟨fun a b hab => ?_⟩
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [← cancel_mono (arrowBoundary.toEdgeBoundary q)]
        simpa using hab =≫ fst _ _
      · rw [← cancel_mono (arrowBoundary.toEdgeBoundary q)]
        simpa using hab =≫ snd _ _
    infer_instance
  have e₂ : curry (stepSections.sides q s r A) = curry (leftModuleSides A h) ≫
      (ihom (NDelta.{u} 1)).map
        (arrowBoundary.toEdgeBoundary q ⊗ₘ arrowBoundary.toEdgeBoundary q) := by
    rw [← curry_natural_right, leftModuleSides_toEdgeBoundary]
  have sq := IsPullback.of_hasPullback ((ihom (NDelta.{u} 1)).map (edgeSides q ⊗ₘ edgeSides q))
    (curry (stepSections.sides q s r A))
  have w : leftModuleData.edges q s r A ≫ (ihom (NDelta.{u} 1)).map (pairSides q) =
      leftModuleData.toSections q s r A ≫ curry (leftModuleSides A h) := by
    rw [← cancel_mono ((ihom (NDelta.{u} 1)).map
      (arrowBoundary.toEdgeBoundary q ⊗ₘ arrowBoundary.toEdgeBoundary q)), Category.assoc,
      Category.assoc, ← Functor.map_comp, e₁, ← e₂]
    exact sq.w
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => sq.lift c.fst c.snd (by
      rw [← e₁, Functor.map_comp, reassoc_of% c.condition, e₂]))
    (fun c => sq.lift_fst _ _ _) (fun c => sq.lift_snd _ _ _) fun c m h₁ h₂ => ?_⟩⟩
  exact sq.hom_ext (h₁.trans (sq.lift_fst _ _ _).symm) (h₂.trans (sq.lift_snd _ _ _).symm)

variable (q) in
/-- The sides of pairs of coCartesian arrows form an inner fibration. -/
theorem innerFibration_pairSides [InnerFibration q] : InnerFibration (pairSides q) := by
  have := innerFibration_coCartesianSides q
  exact innerFibration_tensorHom _ _

/-- An edge of families of pairs of coCartesian arrows is coCartesian over their sides as soon as
the ends of its arrows are coCartesian. -/
theorem isCoCartesianEdge_pairSides [InnerFibration q] {K : SSet.{u}}
    (e : ((ihom K).obj ((coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q)) _⦋1⦌)
    (he : ∀ (k : K _⦋0⦌) i,
      IsCoCartesianEdge q ((arrowEnd V i).app _
          (((ihom.ev K).app _).app _ (K.σ 0 k, e)).1.1) ∧
        IsCoCartesianEdge q ((arrowEnd V i).app _
          (((ihom.ev K).app _).app _ (K.σ 0 k, e)).2.1)) :
    IsCoCartesianEdge ((ihom K).map (pairSides q)) e := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := innerFibration_tensorHom q q
  let P := pullback.snd (q ⊗ₘ q) (lift (arrowEnd (NFin.{u}) 0) (arrowEnd (NFin.{u}) 1))
  have : InnerFibration P :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩
  have := innerFibration_tensorHom P P
  have := quasicategory_tensorObj ((ihom (Δ[1] : SSet.{u})).obj NFin.{u})
    ((ihom (Δ[1] : SSet.{u})).obj NFin.{u})
  have : Quasicategory (arrowBoundary q ⊗ arrowBoundary q) :=
    quasicategory_of_innerFibration (P ⊗ₘ P)
  exact isCoCartesianEdge_ihom_map (innerFibration_pairSides q) e fun k =>
    isCoCartesianEdge_tensorHom (isCoCartesianEdge_coCartesianSides q _ fun i => (he k i).1)
      (isCoCartesianEdge_coCartesianSides q _ fun i => (he k i).2)

/-- An edge of the sides of families with coCartesian ends lifts, with a given start. -/
theorem exists_lift_pairSides [InnerFibration q] {K : SSet.{u}}
    (x : ((ihom K).obj ((coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q)) _⦋0⦌)
    (β : ((ihom K).obj (arrowBoundary q ⊗ arrowBoundary q)) _⦋1⦌)
    (hβ : ((ihom K).obj (arrowBoundary q ⊗ arrowBoundary q)).δ 1 β =
      ((ihom K).map (pairSides q)).app _ x)
    (hco : ∀ k : K _⦋0⦌,
      (IsCoCartesianEdge q ((pullback.fst (q ⊗ₘ q) _).app _
          (((ihom.ev K).app _).app _ (K.σ 0 k, β)).1).1 ∧
        IsCoCartesianEdge q ((pullback.fst (q ⊗ₘ q) _).app _
          (((ihom.ev K).app _).app _ (K.σ 0 k, β)).1).2) ∧
      (IsCoCartesianEdge q ((pullback.fst (q ⊗ₘ q) _).app _
          (((ihom.ev K).app _).app _ (K.σ 0 k, β)).2).1 ∧
        IsCoCartesianEdge q ((pullback.fst (q ⊗ₘ q) _).app _
          (((ihom.ev K).app _).app _ (K.σ 0 k, β)).2).2)) :
    ∃ e, ((ihom K).obj ((coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q)).δ 1 e = x ∧
      ((ihom K).map (pairSides q)).app _ e = β ∧
      IsCoCartesianEdge ((ihom K).map (pairSides q)) e := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let xu : K ⟶ (coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q :=
    lift (𝟙 K) (SSet.const x) ≫ (ihom.ev K).app _
  let b : Δ[1] ⊗ K ⟶ arrowBoundary q ⊗ arrowBoundary q :=
    (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm β)
  have hb₀ : endIncl 0 K ≫ b = xu ≫ pairSides q := by
    have h₁ : endIncl 0 K ≫ b =
        lift (𝟙 K) (SSet.const ((SSet.yonedaEquiv.symm β).app _
          (stdSimplex.obj₀Equiv.symm 0))) ≫ (ihom.ev K).app _ := by
      rw [← const_comp, ← lift_whiskerLeft_assoc, ← uncurry_eq]
      rfl
    rw [h₁, yonedaEquiv_symm_app_zero, hβ, Category.assoc, ← ihom.ev_naturality,
      lift_whiskerLeft_assoc, const_comp]
  have hev : ∀ (k : K _⦋0⦌) {Z : SSet.{u}} (g : arrowBoundary q ⊗ arrowBoundary q ⟶ Z),
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ b ≫ g) =
        g.app _ (((ihom.ev K).app _).app _ (K.σ 0 k, β)) := fun k Z g => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg (g.app _) ?_
    change SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ (β_ _ _).hom ≫
      uncurry (SSet.yonedaEquiv.symm β)) = _
    rw [uncurry_eq, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg (((ihom.ev K).app _).app _) (Prod.ext ?_ ?_)
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
    · exact Equiv.apply_symm_apply SSet.yonedaEquiv β
  obtain ⟨l₁, hl₁, hs₁⟩ := exists_lift_coCartesianSides q (xu ≫ fst _ _) (b ≫ fst _ _)
    (by rw [reassoc_of% hb₀, tensorHom_fst]; simp only [Category.assoc])
    (fun k => by
      constructor <;> rw [Category.assoc, hev]
      exacts [(hco k).1.1, (hco k).1.2])
  obtain ⟨l₂, hl₂, hs₂⟩ := exists_lift_coCartesianSides q (xu ≫ snd _ _) (b ≫ snd _ _)
    (by rw [reassoc_of% hb₀, tensorHom_snd]; simp only [Category.assoc])
    (fun k => by
      constructor <;> rw [Category.assoc, hev]
      exacts [(hco k).2.1, (hco k).2.2])
  let e : Δ[1] ⟶ (ihom K).obj ((coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q) :=
    curry ((β_ _ _).hom ≫ lift l₁ l₂)
  have he : e ≫ (ihom K).map (pairSides q) = SSet.yonedaEquiv.symm β := by
    rw [← curry_natural_right, Category.assoc, lift_map, hs₁, hs₂, lift_comp_fst_snd,
      SymmetricCategory.symmetry_assoc, curry_uncurry]
  have he' : ((ihom K).map (pairSides q)).app _ (SSet.yonedaEquiv e) = β := by
    rw [← SSet.yonedaEquiv_comp, he, Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv e, ?_, he', isCoCartesianEdge_pairSides _ fun k i => ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry]
    have h₀ : K ◁ stdSimplex.δ (1 : Fin 2) ≫ (β_ _ _).hom =
        fst K Δ[0] ≫ endIncl 0 K := by
      rw [SSet.stdSimplex.δ_one_eq_const]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    rw [reassoc_of% h₀, comp_lift, hl₁, hl₂, lift_comp_fst_snd, uncurry_eq]
    refine Eq.trans ?_ (congrArg (fun f => K ◁ f ≫ (ihom.ev K).app _)
      (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const x).trans
        (Equiv.apply_symm_apply _ x).symm) : (SSet.const x : Δ[0] ⟶ _) = _))
    rw [← Category.assoc]
    refine congrArg (· ≫ (ihom.ev K).app _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  · have h₁ := ihom.ev_naturality K (pairSides q)
    have hk := congrArg (fun φ : _ ⟶ arrowBoundary q ⊗ arrowBoundary q =>
      φ.app (op ⦋1⦌) (K.σ 0 k, SSet.yonedaEquiv e)) h₁
    have hw : (pairSides q).app _ (((ihom.ev K).app _).app _ (K.σ 0 k, SSet.yonedaEquiv e)) =
        ((ihom.ev K).app _).app _ (K.σ 0 k, β) := by
      rw [← he']
      exact hk.symm
    have hc := hco k
    rw [← hw] at hc
    match i with
    | 0 =>
      refine ⟨(congrArg (IsCoCartesianEdge q) ?_).mp hc.1.1,
        (congrArg (IsCoCartesianEdge q) ?_).mp hc.2.1⟩ <;>
      · exact (congrArg Prod.fst (arrowSides_fst_app q _) :)
    | 1 =>
      refine ⟨(congrArg (IsCoCartesianEdge q) ?_).mp hc.1.2,
        (congrArg (IsCoCartesianEdge q) ?_).mp hc.2.2⟩ <;>
      · exact (congrArg Prod.snd (arrowSides_fst_app q _) :)

end InfinityCat
