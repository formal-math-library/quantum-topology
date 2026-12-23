import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# The bar construction of a right tensored infinity-category and the regular one

Let `r : M ⟶ A` be right tensored over a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)`.  An object
of the bar construction `M ×_A A` over `[n]` is a family `(m, a₁, …, aₙ)` of `M` with a further
last entry of `A`, and so, up to a contractible choice, a family of `M` over `[n + 1]`.

## Main results

* `FurtherTheory.UnitBar.exists_iso_endLifts`: the bar construction as pairs of a coCartesian arrow
  of `A` that forgets the last scalar and a family of `M` over its end.
* `FurtherTheory.UnitBar.rlp_toEndLifts`: the coCartesian arrows of `M` that forget the last scalar
  are trivially fibred over these pairs.
* `FurtherTheory.UnitBar.rlp_toShift`: they are trivially fibred over the families of `M` over
  `[n + 1]`, by their starts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat MonoidalClosed

namespace FurtherTheory.UnitBar

variable {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- The coCartesian arrows over the marked edges are the action of `A` on itself. -/
theorem exists_iso_selfTensored :
    ∃ e : coCartesianArrowsOver p NDelta.markedArrow ≅ (selfTensored p : SSet.{u}),
      e.hom ≫ (selfTensored p).ι = coCartesianArrowsOver.arrow p NDelta.markedArrow := by
  have h₁ : Subcomplex.range (coCartesianArrowsOver.arrow p NDelta.markedArrow) ≤ selfTensored p :=
    selfTensored.range_le _ (by
      have := coCartesianArrowsOver.finish_comp (p := p) (g := NDelta.markedArrow)
      rw [NDelta.markedArrow_arrowEnd_one, Category.comp_id, Category.assoc] at this
      rw [this]
      exact coCartesianArrowsOver.arrow_map) coCartesianArrowsOver.isCoCartesianEdge_arrow
  have h₂ : selfTensored p ≤ coCartesianArrows p := inf_le_left
  have hι : Subcomplex.homOfLE h₂ ≫ (coCartesianArrows p).ι = (selfTensored p).ι := rfl
  refine ⟨⟨Subcomplex.lift _ h₁, pullback.lift (Subcomplex.homOfLE h₂) (selfTensored.toBase p)
    (by rw [← Category.assoc, hι, selfTensored.ι_map]), pullback.hom_ext ?_ ?_, ?_⟩,
    Subcomplex.lift_ι _ h₁⟩
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono (coCartesianArrows p).ι,
      Category.assoc, hι, Subcomplex.lift_ι]
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp, selfTensored.toBase,
      selfTensored.toOperad, Category.assoc, ← Category.assoc (Subcomplex.lift _ h₁),
      Subcomplex.lift_ι]
    have := coCartesianArrowsOver.finish_comp (p := p) (g := NDelta.markedArrow)
    rwa [NDelta.markedArrow_arrowEnd_one, Category.comp_id, Category.assoc] at this
  · rw [← cancel_mono (selfTensored p).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      ← Category.assoc, pullback.lift_fst, hι]

/-- The pairs of an arrow of `A` over a marked edge and an object of `M` over its end are the bar
construction `M ×_A A`. -/
theorem exists_iso_endLifts :
    ∃ e : coCartesianArrowsOver.endLifts r p NDelta.markedArrow ≅
        pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)),
      e.hom ≫ pullback.fst _ _ = pullback.snd _ _ ∧
        e.hom ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source p (𝟙 A) =
          pullback.fst _ _ ≫ coCartesianArrowsOver.start p NDelta.markedArrow := by
  obtain ⟨e, he⟩ := exists_iso_selfTensored p
  let s := asIso (pullback.snd (𝟙 A) (selfTensored.toOperad p))
  let e' : coCartesianArrowsOver p NDelta.markedArrow ≅ leftModuleOfFunctor p (𝟙 A) := e ≪≫ s.symm
  have hs : e'.hom ≫ pullback.snd (𝟙 A) (selfTensored.toOperad p) = e.hom := by simp [e', s]
  have h₁ : e'.hom ≫ leftModuleOfFunctor.toAlgebra p (𝟙 A) =
      coCartesianArrowsOver.finish p NDelta.markedArrow := by
    have : leftModuleOfFunctor.toAlgebra p (𝟙 A) = pullback.snd _ _ ≫ selfTensored.toOperad p :=
      (Category.comp_id _).symm.trans pullback.condition
    rw [this, ← Category.assoc, hs, selfTensored.toOperad, ← Category.assoc, he]
  have sq : IsPullback (pullback.snd (coCartesianArrowsOver.finish p NDelta.markedArrow) r)
      (pullback.fst (coCartesianArrowsOver.finish p NDelta.markedArrow) r ≫ e'.hom) r
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) :=
    (IsPullback.of_hasPullback _ r).flip.of_iso (Iso.refl _) (Iso.refl _) e' (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [h₁])
  refine ⟨sq.isoPullback, sq.isoPullback_hom_fst, ?_⟩
  rw [← Category.assoc, sq.isoPullback_hom_snd, leftModuleOfFunctor.source, Category.assoc,
    ← Category.assoc e'.hom, hs, selfTensored.source, ← Category.assoc e.hom, he]

variable {p r}

/-- Forgetting the last scalar keeps the marked first entry. -/
theorem exists_segal_comparison (h : IsLeftTensored (reversedMonoidal p) r) {K : SSet.{u}}
    {a b : (NDelta.{u} 1) _⦋0⦌} (φ : Edge a b) (n : ℕ)
    (hφ : φ.edge = (NDelta.edgeOf.{u}
      (SimplexCategory.δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌)).edge)
    {H : K ⊗ Δ[1] ⟶ M} (hH : IsCoCartesianTransformation (r ≫ p) φ.edge H)
    {x : K ⟶ fibre (r ≫ p) a} {y : K ⟶ fibre (r ≫ p) b}
    (h₀ : ι₀ ≫ H = x ≫ (fibre (r ≫ p) a).ι) (h₁ : ι₁ ≫ H = y ≫ (fibre (r ≫ p) b).ι) :
    ∃ (F₀ : (fibre (r ≫ p) a : SSet.{u}) ⟶ tensoredUnderlying p r)
      (F₁ : (fibre (r ≫ p) b : SSet.{u}) ⟶ tensoredUnderlying p r),
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl a) F₀) ∧
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl b) F₁) ∧
          AreNaturallyEquivalent (x ≫ F₀) (y ≫ F₁) := by
  obtain rfl : a = NDelta.pt fun _ => ⦋n + 1⦌ :=
    φ.src_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 1) hφ).trans (Edge.src_eq _))
  obtain rfl : b = NDelta.pt fun _ => ⦋n⦌ :=
    φ.tgt_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 0) hφ).trans (Edge.tgt_eq _))
  obtain rfl := Edge.ext hφ
  have hM := RightTensored.isCoCartesianFibration h
  have := hM.1
  obtain ⟨F₀, ⟨η₀, hη₀, hη₀₀, hη₀₁⟩, hE₀⟩ := RightTensored.segal h (n + 1)
  obtain ⟨F₁, ⟨η₁, hη₁, hη₁₀, hη₁₁⟩, hE₁⟩ := RightTensored.segal h n
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct
      (NDelta.edgeOf.{u} (SimplexCategory.δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌))
      (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))
      (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 (Quiver.Hom.unop_inj (funext fun _ => by
      ext i : 3
      exact Fin.succAbove_ne_zero_zero (Fin.last_pos.ne')))
  refine ⟨F₀, F₁, hE₀, hE₁, @AreNaturallyEquivalent.symm _ _
    (quasicategory_fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌)) _ _
    (hM.areNaturallyEquivalent_transport_composite c hH
      (h₂ := y ▷ Δ[1] ≫ η₁) (h₃ := x ▷ Δ[1] ≫ η₀) ?_ ?_ ?_ ?_ ?_ ?_)⟩
  · refine ⟨(Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hη₁.1).trans (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact hη₁.2 _
  · refine ⟨(Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hη₀.1).trans (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact hη₀.2 _
  · rw [h₁, ι₀_comp_assoc, hη₁₀]
  · rw [h₀, ι₀_comp_assoc, hη₀₀]
  · exact (ι₁_comp_assoc _ _).trans ((congrArg (y ≫ ·) hη₁₁).trans (Category.assoc _ _ _).symm)
  · exact (ι₁_comp_assoc _ _).trans ((congrArg (x ≫ ·) hη₀₁).trans (Category.assoc _ _ _).symm)

/-- A family of `M` over `[n + 1]` with the last scalar forgotten is determined up to a contractible
choice by its scalars and the family with the last one forgotten. -/
theorem rlp_toEndLifts (h : IsLeftTensored (reversedMonoidal p) r) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coCartesianArrowsOver.toEndLifts r p
      NDelta.markedArrow (RightTensored.isCoCartesianEdge_map h)) := by
  have hM := RightTensored.isCoCartesianFibration h
  have hp : IsCoCartesianFibration p := by
    have := ModuleReversal.isCoCartesianFibration_reversedMonoidal
      h.isDeltaMonoidal.isCoCartesianFibration
    rwa [reversedMonoidal, reversedMonoidal, Category.assoc, NDelta.reverse_reverse,
      Category.comp_id] at this
  have := hM.1
  have := quasicategory_nDelta_one.{u}
  refine coCartesianArrowsOver.rlp_toEndLifts h.isIsofibration hp hM _ fun w => ?_
  let g := NDelta.markedArrow.{u}
  let K : SSet.{u} := fibre (coCartesianArrowsOver.proj (r ≫ p) g) w
  let k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M :=
    (fibre (coCartesianArrowsOver.proj (r ≫ p) g) w).ι ≫ coCartesianArrowsOver.arrow (r ≫ p) g
  let H : K ⊗ Δ[1] ⟶ M := lift (snd _ _) (fst _ _) ≫ uncurry k
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H =
      k ≫ arrowEnd M j := fun j => by
    rw [comp_lift_assoc, lift_snd, lift_fst, InfinityCat.lift_const_uncurry]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w = NDelta.pt fun _ => ⦋n⦌ :=
    ⟨((nerveEquiv w).unop.shape 0).len, nerveEquiv.injective (by
      refine Eq.trans ?_ (nerveEquiv.apply_symm_apply _).symm
      refine congrArg (fun I => op (DeltaN.of I)) (funext fun k => ?_)
      rw [Subsingleton.elim k 0]
      exact (SimplexCategory.mk_len _).symm)⟩
  obtain ⟨F₀, F₁, hE₀, hE₁, hF⟩ := exists_segal_comparison h
    (Edge.mk (ihomEdge (g.app _ w)) (ihomEdge_δ g w).1 (ihomEdge_δ g w).2) n (by
      subst hn
      exact ihomEdge_markedArrow _) (H := H)
    (x := fibreMapOver (g ≫ arrowEnd (NDelta.{u} 1) 0) (coCartesianArrowsOver.start (r ≫ p) g)
      coCartesianArrowsOver.start_comp w)
    (y := fibreMapOver (g ≫ arrowEnd (NDelta.{u} 1) 1) (coCartesianArrowsOver.finish (r ≫ p) g)
      coCartesianArrowsOver.finish_comp w)
    ⟨by
      have e : k ≫ (ihom (Δ[1] : SSet.{u})).map (r ≫ p) = SSet.const (g.app _ w) := by
        rw [Category.assoc, coCartesianArrowsOver.arrow_map, ← Category.assoc, fibre_ι_comp,
          const_comp]
      rw [Category.assoc, ← uncurry_natural_right, e, uncurry_const, lift_fst_assoc]
      rfl,
    fun z => by
      rw [comp_lift_assoc, lift_snd, lift_fst, ← ihomEdge_app]
      exact coCartesianArrowsOver.isCoCartesianEdge_arrow
        ((fibre (coCartesianArrowsOver.proj (r ≫ p) g) w).ι.app _ z)⟩
    (by
      rw [show (ι₀ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]
      simp only [fibreMapOver, Subcomplex.lift_ι, k, Category.assoc])
    (by
      rw [show (ι₁ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend]
      simp only [fibreMapOver, Subcomplex.lift_ι, k, Category.assoc])
  exact ⟨_, quasicategory_fibre (r ≫ p) _, F₀, F₁, hE₀, hE₁, hF⟩

/-- The coCartesian arrows over the marked edges lie, by their starts, over the shift of the
infinity-category. -/
noncomputable def toShift (q : M ⟶ NDelta.{u} 1) : coCartesianArrowsOver q NDelta.markedArrow ⟶
    pullback q NDelta.addMarked :=
  pullback.lift (coCartesianArrowsOver.start q _) (coCartesianArrowsOver.proj q _)
    (by rw [coCartesianArrowsOver.start_comp, NDelta.markedArrow_arrowEnd_zero])

/-- An arrow over a marked edge is determined up to a contractible choice by its start. -/
theorem rlp_toShift {q : M ⟶ NDelta.{u} 1} (hq : IsCoCartesianFibration q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toShift q) := fun A₀ K i hi => by
  have : Mono i := hi
  refine ⟨fun {σ v} sq => ?_⟩
  obtain ⟨σ', h₁, h₂, h₃⟩ := coCartesianArrowsOver.exists_extension hq i σ
    (v ≫ pullback.snd _ _) (v ≫ pullback.fst _ _)
    (by rw [← Category.assoc, ← sq.w, Category.assoc, toShift, pullback.lift_snd])
    (by rw [Category.assoc, pullback.condition, NDelta.markedArrow_arrowEnd_zero, Category.assoc])
    (by rw [← Category.assoc, ← sq.w, Category.assoc, toShift, pullback.lift_fst])
  exact ⟨⟨⟨σ', h₁, pullback.hom_ext
    (by rw [Category.assoc, toShift, pullback.lift_fst, h₃])
    (by rw [Category.assoc, toShift, pullback.lift_snd, h₂])⟩⟩⟩

end FurtherTheory.UnitBar
