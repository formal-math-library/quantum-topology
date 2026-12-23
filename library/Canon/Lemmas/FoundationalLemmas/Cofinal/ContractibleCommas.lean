import Canon.Lemmas.FoundationalLemmas.Cofinal.LeftFibrations
import Canon.Lemmas.FoundationalLemmas.Cofinal.RightFibrationBaseChange
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.NotSifted
import Canon.Lemmas.HigherCat.BoundaryLifting
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.LeftStraighten.TrivialOfFibrewise
import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds
import Canon.Lemmas.InfinityCat.StronglyFinalFibre

/-!
# Functors with contractible comma categories have cofinal nerves

Let `Ψ : C ⥤ D` be a functor of small categories such that for every object `y` of `D` the nerve
of the category of maps from values of `Ψ` to `y` is weakly contractible.  The nerve of `Ψ`
factors as a left anodyne map followed by a left fibration.  Pulled back to the slice over `y`
the left anodyne map stays left anodyne, so the fibres of the left fibration are contractible;
hence it is a trivial fibration and the nerve of `Ψ` is right cofinal.  This is Quillen's
Theorem A for nerves (Lurie, *Higher topos theory*, Theorem 4.1.3.1).

## Main results

* `FoundationalLemmas.Cofinal.isPullback_nerveMap_toOver`: the comma category as a base change.
* `FoundationalLemmas.Cofinal.isRightCofinal_of_rlp_monomorphisms`: trivial fibrations.
* `FoundationalLemmas.Cofinal.isRightCofinal_nerveMap_of_isWeakEquivalence`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.Cofinal

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (Ψ : C ⥤ D) (y : D)

/-- Two objects of a comma category over `y` with one source and one image over `y` are equal. -/
theorem costructuredArrow_ext {X Y : CostructuredArrow Ψ y} (h₁ : X.left = Y.left)
    (h₂ : (CostructuredArrow.toOver Ψ y).obj X = (CostructuredArrow.toOver Ψ y).obj Y) : X = Y := by
  obtain ⟨a, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨b, ⟨⟨⟩⟩, g⟩ := Y
  obtain rfl : a = b := h₁
  obtain rfl : f = g := by
    injection h₂
  rfl

/-- The nerve of a comma category is the base change of the nerve of the slice. -/
theorem isPullback_nerveMap_toOver :
    IsPullback (nerveMap (CostructuredArrow.toOver Ψ y)) (nerveMap (CostructuredArrow.proj Ψ y))
      (nerveMap (Over.forget y)) (nerveMap Ψ) := by
  refine IsPullback.of_forall_isPullback_app fun d => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows (CostructuredArrow Ψ y) d.unop.len at s t
    change s ⋙ CostructuredArrow.toOver Ψ y = t ⋙ CostructuredArrow.toOver Ψ y at h₁
    change s ⋙ CostructuredArrow.proj Ψ y = t ⋙ CostructuredArrow.proj Ψ y at h₂
    refine CategoryTheory.Functor.ext (fun k => costructuredArrow_ext Ψ y
      (Functor.congr_obj h₂ k) (Functor.congr_obj h₁ k)) fun k l f => ?_
    apply CostructuredArrow.hom_ext
    have := Functor.congr_hom h₂ f
    simpa using! this
  · intro σ τ h
    change ComposableArrows (Over y) d.unop.len at σ
    change ComposableArrows C d.unop.len at τ
    change σ ⋙ Over.forget y = τ ⋙ Ψ at h
    have ho : ∀ k, (σ.obj k).left = Ψ.obj (τ.obj k) := Functor.congr_obj h
    have hm : ∀ {k l} (f : k ⟶ l),
        Ψ.map (τ.map f) = eqToHom (ho k).symm ≫ (σ.map f).left ≫ eqToHom (ho l) :=
      fun f => Functor.congr_hom h.symm f
    let F : ComposableArrows (CostructuredArrow Ψ y) d.unop.len :=
      { obj := fun k => CostructuredArrow.mk (eqToHom (ho k).symm ≫ (σ.obj k).hom)
        map := fun {k l} f => CostructuredArrow.homMk (τ.map f) (by
          change Ψ.map (τ.map f) ≫ eqToHom (ho l).symm ≫ (σ.obj l).hom =
            eqToHom (ho k).symm ≫ (σ.obj k).hom
          rw [hm f, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, Over.w (σ.map f)]) }
    have key : ∀ {a b : D} (g : a ⟶ y) (e : a = b), Over.mk (eqToHom e.symm ≫ g) = Over.mk g := by
      rintro a _ g rfl
      rw [eqToHom_refl, Category.id_comp]
    refine ⟨F, CategoryTheory.Functor.ext (fun k => key (σ.obj k).hom (ho k)) fun k l f => ?_, rfl⟩
    apply Over.OverMorphism.ext
    have hl : ∀ {X Y : Over y} (p : X = Y), (eqToHom p).left = eqToHom (congrArg (·.left) p) := by
      rintro X _ rfl
      rfl
    change Ψ.map (τ.map f) = _
    rw [hm f, Over.comp_left, Over.comp_left]
    erw [hl, hl]
    rfl

/-- The nerve of the projection from a slice is a right fibration. -/
theorem isRightFibration_nerveMap_forget :
    InfinityCat.IsRightFibration (nerveMap (Over.forget y)) := by
  refine SiftedCategory.isRightFibration_nerveMap_of_existsUnique _ (fun a S f => ?_)
    fun {a b} φ c g w hw => ?_
  · exact ⟨Over.mk (f ≫ a.hom), Over.homMk f rfl,
      Functor.IsHomLift.map (p := Over.forget y) (Over.homMk f rfl : Over.mk (f ≫ a.hom) ⟶ a)⟩
  · refine ⟨Over.homMk w ?_, ⟨rfl, Over.OverMorphism.ext hw⟩,
      fun χ hχ => Over.OverMorphism.ext hχ.1⟩
    exact (congrArg (w ≫ ·) (Over.w φ)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a.hom) hw).trans (Over.w g)))

/-- A left anodyne monomorphism is right cofinal. -/
theorem isRightCofinal_of_leftAnodyne {A B : SSet.{u}} {i : A ⟶ B} (hi : SSet.leftAnodyne i) :
    IsRightCofinal i :=
  (isRightCofinal_iff_leftFibrations i).2 fun _ q hq =>
    isHomotopyEquivalence_of_hasLiftingProperty_boundary _ fun n =>
      (LeftLocalization.restricts_of_leftAnodyne
        (Over.homMk i (Category.comp_id _) : Over.mk i ⟶ Over.mk (𝟙 B)) hi
        (V := Over.mk q) hq) _ (MorphismProperty.monomorphisms.infer_property ∂Δ[n].ι)

/-- A trivial fibration is right cofinal. -/
theorem isRightCofinal_of_rlp_monomorphisms {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsRightCofinal p := by
  have : IsEmpty (((⊥ : B.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2.elim⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : B.Subcomplex) : SSet.{u})) A
  have sq : CommSq e (⊥ : B.Subcomplex).ι p (𝟙 B) := ⟨hom_ext_of_isEmpty_vertex _ _⟩
  have := hp _ (MorphismProperty.monomorphisms.infer_property (⊥ : B.Subcomplex).ι)
  have sq' : CommSq (cylinderEnds.glue ![p ≫ sq.lift, 𝟙 A]) (cylinderEnds A).ι p (fst _ _ ≫ p) :=
    ⟨cylinderEnds.hom_ext₀ (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)⟩
  have := hp _ (MorphismProperty.monomorphisms.infer_property (cylinderEnds A).ι)
  have hK : ∀ j, lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ sq'.lift =
      ![p ≫ sq.lift, 𝟙 A] j := fun j => by
    rw [← cylinderEnds.incl_ι, Category.assoc, sq'.fac_left, cylinderEnds.incl_glue]
  refine (isRightCofinal_iff_leftFibrations p).2 fun _ q _ => ?_
  obtain ⟨h₁, h₂⟩ := restrict_comp_precomp_of_section p sq.lift sq.fac_right sq'.lift (hK 0) (hK 1)
    sq'.fac_right q
  exact ⟨_, ⟨homotopyMk (fst _ _ ≫ 𝟙 _) (by rw [h₁, Category.comp_id, ι₀_fst])
    (by rw [Category.comp_id, ι₁_fst])⟩, h₂⟩

/-- **Quillen's Theorem A for nerves.**  If all comma categories of `Ψ` over objects of `D` have
weakly contractible nerves then the nerve of `Ψ` is right cofinal. -/
theorem isRightCofinal_nerveMap_of_isWeakEquivalence
    (h : ∀ y : D, HigherCat.IsWeakEquivalence
      (stdSimplex.isTerminalObj₀.from (nerve (CostructuredArrow Ψ y)))) :
    IsRightCofinal (nerveMap Ψ) := by
  obtain ⟨Z, i, p, _, hi, hp, hip⟩ := SSet.exists_leftAnodyne_comp_leftFibration (nerveMap Ψ)
  have : SSet.leftFibrations.{u}.IsStableUnderBaseChange :=
    MorphismProperty.rlp_isStableUnderBaseChange _
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    refine SSet.leftFibrations.rlp_monomorphisms_of_fibrewise_isWeakEquivalence hp (p := p)
      (q := 𝟙 (nerve D)) (fun _ _ j _ => inferInstance) (Category.comp_id p) fun b => ?_
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
    let ω := nerveMap (Over.forget y)
    let x : (nerve (Over y)) _⦋0⦌ := nerveEquiv.symm (Over.mk (𝟙 y))
    have hx : SSet.const x ≫ ω = (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve D) := by
      rw [SSet.const_comp]
      rfl
    have sqK := (isPullback_nerveMap_toOver Ψ y).flip
    let j : nerve (CostructuredArrow Ψ y) ⟶ pullback p ω :=
      pullback.lift (nerveMap (CostructuredArrow.proj Ψ y) ≫ i)
        (nerveMap (CostructuredArrow.toOver Ψ y)) (by rw [Category.assoc, hip, sqK.w])
    have sqj : IsPullback j (nerveMap (CostructuredArrow.proj Ψ y)) (pullback.fst p ω) i := by
      refine (IsPullback.of_bot (v₁₁ := j) ?_ (pullback.lift_fst _ _ _).symm
        (IsPullback.of_hasPullback p ω)).flip
      rw [pullback.lift_snd, hip]
      exact sqK
    have hj : SSet.leftAnodyne j := leftAnodyne_of_isPullback hi
      (isRightFibration_of_isPullback (IsPullback.of_hasPullback p ω).flip
        (isRightFibration_nerveMap_forget y)) sqj
    have hj' : HigherCat.IsWeakEquivalence j :=
      HigherCat.IsWeakEquivalence.of_anodyneExtensions fun _ _ f hf =>
        have : HomotopicalAlgebra.Fibration f := ⟨hf⟩
        hj f (HigherCat.leftFibrations_of_fibration f)
    have hP : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (pullback p ω)) :=
      hj'.of_comp_left (by rw [stdSimplex.isTerminalObj₀.comp_from]; exact h y)
    have sqF := IsPullback.of_hasPullback (pullback.snd p ω)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ nerve (Over y))
    have hF := (SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback p ω) hp)
      (isStronglyFinal_nerve_of_isTerminal Over.mkIdTerminal) sqF).comp hP
    have sqF' := sqF.paste_horiz (IsPullback.of_hasPullback p ω)
    rw [hx] at sqF'
    have hF' : HigherCat.IsWeakEquivalence
        (pullback.snd p (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve D)) := by
      rw [show pullback.snd p (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve D) =
        sqF'.isoPullback.inv ≫ (pullback.fst _ _ ≫ stdSimplex.isTerminalObj₀.from _) from
          stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact (HigherCat.isWeakEquivalence_of_isIso _).comp hF
    refine (HigherCat.isWeakEquivalence_of_isIso
      (pullback.snd (𝟙 (nerve D)) (SSet.const (nerveEquiv.symm y)))).of_comp_right ?_
    rw [pullbackFibreMap_snd]
    exact hF'
  rw [← hip]
  exact isRightCofinal_comp (isRightCofinal_of_leftAnodyne hi)
    (isRightCofinal_of_rlp_monomorphisms htriv)

end FoundationalLemmas.Cofinal

end
