import Canon.Lemmas.DerivedGeometry.Laft.SplitInduction
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.LanglandsSpectral.ICN.CornerClasses
import Canon.Lemmas.LanglandsSpectral.ICN.SplitLegs
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Prestacks along filtered families of Postnikov stages

Let `Y` be Postnikov local with deformations along split extensions connected, carrying filtered
colimits of ordinary algebras to colimits of spaces.  Along a filtered diagram of semifree algebras
that generates and separates the homology of its end, `Y` does the same to each stage of their
Postnikov towers: the stage zero and the lower right corners of the squares are ordinary algebras,
the bases are split extensions, and each next stage is the apex of a square.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_zeroCorner`, `isWeakEquivalence_start_squareBase`
* `LanglandsSpectral.isWeakEquivalence_start_stage`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open SSet hiding π₀

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The colimits of ordinary algebras that a prestack carries to colimits of spaces: the
hypothesis on filtered diagrams of essentially small shape. -/
def CarriesAlgebraColimits (Y : Prestack k) : Prop :=
  ∀ {J : Type (u + 1)} [Category.{u} J] [IsFiltered J] [EssentiallySmall.{u} J]
    {G : J ⥤ CommAlgCat.{u} k} (d : Cocone G), IsColimit d →
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) ι₀)

variable {J : Type (u + 1)} [Category.{u} J]

omit [CharZero k] in
/-- Weak equivalence at the start depends on the cocone alone. -/
theorem isWeakEquivalence_start_of_eq {g g' : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k} (e : g = g')
    (h : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g')) ι₀) :=
  e ▸ h

variable [IsFiltered J] {g : nerve J ⊗ Δ[1] ⟶ DGAlgebra k} {R : (DGAlgebra k).obj (op ⦋0⦌)}
  {hg : ι₁ ≫ g = SSet.const R}

omit [IsFiltered J] [CharZero k] in
/-- A functor on semifree algebras gives a cocone of its values along a cocone. -/
theorem exists_cocone_classNerve {D : Type (u + 1)} [Category.{u} D]
    {Q : (semifreeAlgebras k).Obj ⥤ D} (hQ : CoherentNerve.IsConstantOnEdges Q)
    (hg : ι₁ ≫ g = SSet.const R) :
    ∃ (G : J ⥤ D) (c : Cocone G), nerveCocone c = g ≫ classNerve hQ := by
  obtain ⟨c, hc, -⟩ := exists_nerveCocone_eq (g ≫ classNerve hQ)
    ((classNerve hQ).app (op ⦋0⦌) R) (nerveMap_functorOfNerveMap (ι₀ ≫ g ≫ classNerve hQ)).symm
    (by rw [reassoc_of% hg, SSet.const_comp])
  exact ⟨_, c, hc⟩

/-- **A corner of ordinary algebras.** -/
theorem isWeakEquivalence_start_zeroCorner [EssentiallySmall.{u} J] (hCl : CarriesAlgebraColimits Y)
    {I : Type} [SmallCategory I] {F : FormsFamily k I} {i : I} (hF : HasConstantMaps F i)
    (a : ∀ R : (semifreeAlgebras k).Obj, R.1 ⟶ (F.obj R).obj i)
    (ha : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d),
      a R ≫ F.app ψ (𝟙 i) = ψ ≫ (tensorFormsHom (a S)).app d)
    (hdisc : ∀ R, ∀ q, q ≠ 0 → ∀ x ∈ ((F.obj R).obj i).obj.deg q, x = 0)
    (hbij : ∀ R, Function.Bijective (CommDGAlgCat.homologyModuleMap (a R) 0))
    (hgen : LegsGenerate g hg 0) (hsep : LegsSeparate g hg 0) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g ≫ F.corner i)) ι₀) := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Y.obj.hom := Y.property
  let hQ := isConstantOnEdges_comp hF.isConstantOnEdges CommDGAlgCat.degreeZeroCycles
  obtain ⟨G, c, hc⟩ := exists_cocone_classNerve hQ hg
  obtain ⟨hcol⟩ := nonempty_isColimit_zeroClasses hF a ha (fun R => hdisc R 1 one_ne_zero) hbij
    hgen hsep hc
  have h := (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW
    (areNaturallyEquivalent_formsDiagram_degreeZeroAlgebras k) (nerveCocone c)).2 (hCl c hcol)
  refine (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW
    (areNaturallyEquivalent_corner_classes hF hQ (degreeZeroAlgebras k)
      (fun R => zeroPartHom ((F.obj R).obj i))
      (fun f => zeroPartHom_naturality ((cornerFunctor F i).map f))
      (fun R n hn => (Submodule.eq_bot_iff _).2 fun x hx =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k)
          (A := CommDGAlgCat.zeroCycles ((F.obj R).obj i)) hn.ne hx)
      (fun R n hn => (Submodule.eq_bot_iff _).2 fun x hx => hdisc R n hn.ne x hx)
      (fun R => isHomologyBijective_zeroPartHom _ (hdisc R))) g).1 ?_
  exact isWeakEquivalence_start_of_eq (Y := Y) (by rw [hc, Category.assoc]) h

omit [CharZero k] in
/-- The differential of a base vanishes. -/
theorem d_base_eq_zero (m : ℕ) {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (x : (postnikovSquareZero hA m).base.obj.carrier) :
    (postnikovSquareZero hA m).base.obj.d x = 0 := by
  classical
  induction x using DirectSum.Decomposition.inductionOn (postnikovSquareZero hA m).base.obj.deg with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | @homogeneous q x =>
    by_cases hq : q = 0 ∨ q = (m : ℤ) + 2
    · exact eq_zero_of_mem_base hA m (q := q - 1) (by omega) (by omega)
        ((postnikovSquareZero hA m).base.obj.d_mem x.2)
    · rw [show (x : (postnikovSquareZero hA m).base.obj.carrier) = 0 from
        eq_zero_of_mem_base hA m (by omega) (by omega) x.2, map_zero]

/-- **The bases of the squares.** -/
theorem isWeakEquivalence_start_squareBase [EssentiallySmall.{u} J]
    (hCl : CarriesAlgebraColimits Y) (hY : IsPostnikovLocal Y.obj)
    (hinj : ∀ m : ℕ, InjectiveOnShift Y.obj ((m : ℤ) + 1)) (m : ℕ)
    (hgen₀ : LegsGenerate g hg 0) (hsep₀ : LegsSeparate g hg 0)
    (hgen : LegsGenerate g hg (m + 1)) (hsep : LegsSeparate g hg (m + 1)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g ≫
        (postnikovSquareForms k m).corner (WithInitial.of WalkingCospan.one))) ι₀) := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Y.obj.hom := Y.property
  obtain ⟨G, c, hc⟩ := exists_cocone_classNerve (isConstantOnEdges_baseClasses m) hg
  have h := isWeakEquivalence_start_shifts hY
    (isElementwiseColimit_baseClasses m hgen₀ hsep₀ hgen hsep hc) (fun d hd => hCl d hd)
    (fun m X y p hp hy => exists_leftLeg_extension m (hinj m) X y p hp hy)
    (fun m X y p hp hy => exists_rightLeg_extension m (hinj m) X y p hp hy) (m + 2)
  rw [show (((m + 2 : ℕ)) : ℤ) = (m : ℤ) + 2 by push_cast; rfl] at h
  have hdeg : ∀ (R : (semifreeAlgebras k).Obj) (q : ℤ), q ≠ 0 → q ≠ (m : ℤ) + 2 →
      ∀ x ∈ (postnikovSquareZero (toStrictSemifree R).deg_eq_bot m).base.obj.deg q, x = 0 :=
    fun R q h₀ h₂ x hx => eq_zero_of_mem_base _ m h₀ h₂ hx
  have hm : (m : ℤ) + 2 ≠ 0 := by omega
  refine (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW
    (areNaturallyEquivalent_corner_classes (hasConstantMaps_squareBase m)
      (isConstantOnEdges_baseClasses m) (AlgebraModule.shifts ((m : ℤ) + 2))
      (fun R => partsHom hm (hdeg R) (d_base_eq_zero m (toStrictSemifree R).deg_eq_bot))
      (fun {R S} f => partsHom_naturality hm (hdeg R) (d_base_eq_zero m _) (hdeg S)
        (d_base_eq_zero m _) _)
      (fun R => squareZeroShift_connective k _ _ (by omega))
      (fun R n hn => (Submodule.eq_bot_iff _).2 fun x hx =>
        hdeg R n hn.ne (by omega) x hx)
      (fun R => isHomologyBijective_partsHom hm (hdeg R) _)) g).1 ?_
  exact isWeakEquivalence_start_of_eq (Y := Y) (by rw [hc, Category.assoc]) h

omit [CharZero k] in
/-- The maps to the stage zero commute with those of the towers. -/
theorem postnikovMap_app {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) (n : ℕ) :
    postnikovMap (toStrictSemifree R).deg_eq_bot n ≫
        (postnikovTowerForms k).app ψ (𝟙 (WithInitial.of (op n))) =
      ψ ≫ (tensorFormsHom (postnikovMap (toStrictSemifree S).deg_eq_bot n)).app d := by
  rw [postnikovTowerForms_app]
  exact postnikovMap_stageForms _ _ ψ n

omit [IsFiltered J] [CharZero k] in
/-- The section at a vertex of the twisted diagram of a family is the corner. -/
theorem lift_braiding_animatedDiagram {I : Type} [SmallCategory I] (F : FormsFamily k I)
    {v : (nerve (AsSmall.{u + 1} I)) _⦋0⦌} {i : I} (hv : v = nerveEquiv.symm (AsSmall.up.obj i)) :
    lift (SSet.const v) (𝟙 _) ≫ (β_ (nerve (AsSmall.{u + 1} I)) (DGAlgebra k)).hom ≫
      F.animatedDiagram = F.corner i := by
  subst hv
  rw [lift_braiding_hom_assoc]
  rfl

/-- **The stages.** -/
theorem isWeakEquivalence_start_stage [EssentiallySmall.{u} J] (hCl : CarriesAlgebraColimits Y)
    (hY : IsPostnikovLocal Y.obj) (hinj : ∀ m : ℕ, InjectiveOnShift Y.obj ((m : ℤ) + 1))
    (hgen : ∀ p, LegsGenerate g hg p) (hsep : ∀ p, LegsSeparate g hg p) (m : ℕ) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g ≫
        (postnikovTowerForms k).corner (WithInitial.of (op m)))) ι₀) := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Y.obj.hom := Y.property
  induction m with
  | zero =>
    exact isWeakEquivalence_start_zeroCorner hCl hasConstantMaps_stage_zero
      (fun R => postnikovMap (toStrictSemifree R).deg_eq_bot 0) (fun ψ => postnikovMap_app ψ 0)
      (fun R q hq x hx => by
        rcases lt_or_gt_of_ne hq with hq | hq
        · exact eq_zero_of_connective (postnikov_connective (toStrictSemifree R).deg_eq_bot 0) hq hx
        · exact eq_zero_of_lt_deg (toStrictSemifree R).deg_eq_bot (by exact_mod_cast hq) hx)
      (fun R => bijective_homologyModuleMap_postnikovMap _ (by simp)) (hgen 0) (hsep 0)
  | succ m ih =>
    let F := postnikovSquareForms k m
    let D := nerveMap (shapeIncl.{u} WalkingCospan)
    let ψ := (β_ (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) (DGAlgebra k)).hom ≫
      F.animatedDiagram
    let t : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌ :=
      nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
    obtain ⟨R₀, hR₀⟩ : ∃ R₀ : (semifreeAlgebras k).Obj, algebraVertex R₀ = R :=
      ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
    have hmono : Mono D :=
      mono_coneInclusion (postnikovSquareZero (toStrictSemifree R₀).deg_eq_bot m).squareCone
    have hloc : ∀ b, Restricts (diagramAt ψ D b) Y.obj := fun b => by
      obtain ⟨S, rfl⟩ : ∃ S : (semifreeAlgebras k).Obj, algebraVertex S = b :=
        ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
      have key : ∀ φ, strictDiagram (F.obj S) = φ →
          Restricts (Over.homMk D rfl : Over.mk (D ≫ φ) ⟶ Over.mk φ) Y.obj := by
        rintro _ rfl
        exact (SSet.isLocalAlong_iff_restricts _ hW).1
          (((hY.tower S.1 (toStrictSemifree S).deg_eq_bot S.2).2 m).of_areNaturallyEquivalent D hW
            (areNaturallyEquivalent_resolvedDiagram _ fun l =>
              match l with
              | WithInitial.star => postnikov_connective (toStrictSemifree S).deg_eq_bot (m + 1)
              | WithInitial.of WalkingCospan.left => SquareZeroIdeals.cover_connective _
                  (postnikov_connective (toStrictSemifree S).deg_eq_bot (m + 1))
              | WithInitial.of WalkingCospan.right => fun i hi => (Submodule.eq_bot_iff _).2
                  fun x hx => eq_zero_of_mem_annQuotient _ m hi.ne hx
              | WithInitial.of WalkingCospan.one => fun i hi => (Submodule.eq_bot_iff _).2
                  fun x hx => eq_zero_of_mem_base _ m hi.ne (by omega) hx))
      refine key _ ?_
      rw [← F.animatedDiagram_vertex S]
      exact (lift_braiding_hom_assoc (𝟙 _) (SSet.const (algebraVertex S)) _).symm
    have hcorner : ∀ j : WalkingCospan,
        lift (SSet.const (D.app _ (cospanVertex j))) (𝟙 _) ≫ ψ = F.corner (WithInitial.of j) :=
      fun j => lift_braiding_animatedDiagram F (nerveMap_app_mk₀ _ _)
    refine isWeakEquivalence_start_of_eq (Y := Y)
      (g := g ≫ lift (SSet.const t) (𝟙 _) ≫ ψ)
      (congrArg (g ≫ ·) ((lift_braiding_animatedDiagram F rfl).trans (corner_squareApex m))) ?_
    refine Eventual.isWeakEquivalence_start_apex (W := Y.obj) (ψ := ψ) (h := g) (D := D) hW
      (leftAnodyne_const_asSmall WithInitial.starInitial) hloc hg exists_homotopy_const_largeNerve
      ?_ ?_ ?_
    · refine isWeakEquivalence_start_of_eq (Y := Y) (congrArg (g ≫ ·) (hcorner _)).symm ?_
      exact (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW
        (areNaturallyEquivalent_squareLeft m) g).2 ih
    · refine isWeakEquivalence_start_of_eq (Y := Y) (congrArg (g ≫ ·) (hcorner _)).symm ?_
      exact isWeakEquivalence_start_zeroCorner hCl (hasConstantMaps_squareRight m)
        (fun R => annMap (toStrictSemifree R).deg_eq_bot m) (fun ψ => annMap_app m ψ)
        (fun R q hq x hx => eq_zero_of_mem_annQuotient _ m hq hx)
        (fun R => CommDGAlgCat.bijective_homologyModuleMap_zero
          (bijective_homologyZeroMap_annMap _ m)) (hgen 0) (hsep 0)
    · refine isWeakEquivalence_start_of_eq (Y := Y) (congrArg (g ≫ ·) (hcorner _)).symm ?_
      exact isWeakEquivalence_start_squareBase hCl hY hinj m (hgen 0) (hsep 0) (hgen (m + 1))
        (hsep (m + 1))

end LanglandsSpectral

end
