import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.UnderlyingEdge
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# The fibrations of the tensored infinity-categories of monoidal functors

Forgetting the marked object of a monoidal infinity-category tensored over itself is an
isofibration.  For a monoidal functor `f : A ⟶ B` the infinity-category `B`, as tensored over `A`,
is therefore a coCartesian fibration over `N(Δᵒᵖ)` whose map to `A` is an isofibration, and an
edge is coCartesian exactly when its image in `A` and its marked source are.

## Main results

* `InfinityCat.selfTensored.isIsofibration_toOperad`
* `InfinityCat.leftModuleOfFunctor.isIsofibration_toAlgebra`
* `InfinityCat.IsMonoidalFunctor.isCoCartesianFibration_module`
* `InfinityCat.IsMonoidalFunctor.isCoCartesianEdge_module_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

/-- A map over the base preserves coCartesian edges when every edge of the base has, out of every
object over its start, a coCartesian lift with coCartesian image. -/
theorem isCoCartesianEdge_map_of_exists_lift {D : Type u} [Category.{0} D] {X Y : SSet.{u}}
    {p : X ⟶ nerve D} {q : Y ⟶ nerve D} (hp : InnerFibration p) (hq : InnerFibration q)
    (F : X ⟶ Y)
    (hlift : ∀ (x : X _⦋0⦌) (f : (nerve D) _⦋1⦌), (nerve D).δ 1 f = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ IsCoCartesianEdge p e ∧
        IsCoCartesianEdge q (F.app _ e))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) : IsCoCartesianEdge q (F.app _ e) := by
  have := hp
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  obtain ⟨e₀, h₁, h₂, hc, hFc⟩ := hlift _ (p.app _ e) (δ_naturality_apply p 1 e).symm
  obtain ⟨-, s, -, hs, hsi⟩ := IsCoCartesianEdge.exists_comparison (p := p)
    (e := Edge.mk e₀ h₁ rfl) hc (e₁ := Edge.mk' e) he h₂
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hs
  have hsi' := LocalizationExistence.isInvertibleEdge_app F
    ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hsi)
  rw [show F.app _ e = Y.δ 1 (c.map F).simplex from (c.map F).d₁.symm]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [(c.map F).d₂]
    exact hFc
  · rw [(c.map F).d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hq _ hsi'

namespace selfTensored

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- **Forgetting the marked object is an isofibration.** -/
theorem isIsofibration_toOperad (hp : IsCoCartesianFibration p) : IsIsofibration (toOperad p) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  have := (isCoCartesianFibration_toBase hp).1
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (selfTensored p : SSet.{u}) := quasicategory_of_innerFibration (toBase p)
  refine ⟨inferInstance, inferInstance, innerFibration_toOperad, fun x y f ⟨I⟩ => ?_⟩
  let g : (NDelta.{u} 1) _⦋1⦌ := p.app _ f.edge
  have hgi : (NDelta.{u} 1).IsInvertibleEdge g :=
    LocalizationExistence.isInvertibleEdge_app p ⟨I.ofEq rfl⟩
  have hg₁ : (NDelta.{u} 1).δ 1 g = (toBase p).app _ x := by
    rw [← δ_naturality_apply, f.src_eq]
    rfl
  obtain ⟨a, ha₁, ha₂, hac⟩ := hp.2 ((source p).app _ x) ((NDelta.addMarked.{u}).app _ g)
    (by
      have e := ConcreteCategory.congr_hom
        (NatTrans.congr_app (source_comp (p := p)) (op ⦋0⦌)) x
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
      rw [← δ_naturality_apply, hg₁, e])
  have hai : C.IsInvertibleEdge a :=
    IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 (Edge.mk' a) hac
      (ha₂ ▸ LocalizationExistence.isInvertibleEdge_app _ hgi)
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let sw : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hsw₁ : ∀ i, lift (SSet.const (v i)) (𝟙 Δ[1]) ≫ sw = lift (𝟙 _) (SSet.const (v i)) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  have hsw₂ : ∀ i, lift (𝟙 Δ[1]) (SSet.const (v i)) ≫ sw = lift (SSet.const (v i)) (𝟙 _) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  let k₀ : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.yonedaEquiv.symm x ≫ (selfTensored p).ι
  let pt : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let α : (Δ[1] : SSet.{u}) ⟶ C := pt ≫ uncurry k₀
  let h : Δ[1] ⊗ Δ[1] ⟶ NDelta.{u} 1 :=
    uncurry (SSet.yonedaEquiv.symm g ≫ NDelta.markedArrow)
  have hk₀ : k₀ ≫ (ihom (Δ[1] : SSet.{u})).map p =
      SSet.yonedaEquiv.symm ((toBase p).app _ x) ≫ NDelta.markedArrow := by
    rw [Category.assoc, ι_map, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  have hpt : ∀ i, α.app _ (v i) = (arrowEnd C i).app _ x.1 := fun i => by
    have e : (SSet.const (v i) : Δ[0] ⟶ Δ[1]) ≫ α = SSet.const ((arrowEnd C i).app _ x.1) := by
      rw [← Category.assoc, comp_lift, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        lift_const_uncurry, Category.assoc, SSet.yonedaEquiv_symm_zero, const_comp,
        NatTrans.comp_app_apply]
      rfl
    rw [const_comp] at e
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv e
  obtain ⟨l, hlh, hl₀, hlε', hlε⟩ := exists_lift_arrow_square (q := p) α (sw ≫ h)
    (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm f.edge)
    (by
      rw [← Category.assoc _ sw, hsw₁, Category.assoc, ← uncurry_natural_right, hk₀, ← hg₁,
        ← stdSimplex.δ_comp_yonedaEquiv_symm, Category.assoc, uncurry_natural_left,
        ← Category.assoc]
      refine congrArg (· ≫ h) ?_
      rw [lift_whiskerLeft]
      refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (lift_fst _ _).symm) ?_
      rw [lift_snd, lift_snd, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.isTerminalObj₀.from _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
      exact congrArg SSet.const (stdSimplex.obj₀Equiv.injective rfl))
    (by rw [hpt, yonedaEquiv_symm_app_zero, ha₁]; rfl)
    (by rw [hpt, yonedaEquiv_symm_app_zero, f.src_eq]; rfl)
    (by
      rw [← Category.assoc _ sw, hsw₂, lift_const_uncurry, Category.assoc,
        NDelta.markedArrow_arrowEnd_zero, SSet.yonedaEquiv_symm_comp, ha₂]
      exact (SSet.yonedaEquiv_symm_comp g NDelta.addMarked.{u}).symm)
    (by
      rw [← Category.assoc _ sw, hsw₂, lift_const_uncurry, Category.assoc,
        NDelta.markedArrow_arrowEnd_one, Category.comp_id, SSet.yonedaEquiv_symm_comp])
    (by rwa [Equiv.apply_symm_apply])
  let σ := curry (sw ≫ l)
  have hσ₁ : σ ≫ arrowEnd C 1 = SSet.yonedaEquiv.symm f.edge := by
    rw [curry_arrowEnd, ← Category.assoc, hsw₁, hlε]
  have hσ₀ : σ ≫ arrowEnd C 0 = SSet.yonedaEquiv.symm a := by
    rw [curry_arrowEnd, ← Category.assoc, hsw₁, hlε']
  have hσp : σ ≫ (ihom (Δ[1] : SSet.{u})).map p =
      SSet.yonedaEquiv.symm g ≫ NDelta.markedArrow := by
    rw [← curry_natural_right, Category.assoc, hlh, ← Category.assoc,
      show sw ≫ sw = 𝟙 _ by rw [comp_lift, lift_fst, lift_snd, lift_fst_snd], Category.id_comp,
      curry_uncurry]
  have hle : Subcomplex.range σ ≤ selfTensored p := by
    refine range_le σ ?_ fun y => ?_
    · rw [hσp, reassoc_of% hσ₁, SSet.yonedaEquiv_symm_comp f.edge p]
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      rw [ihomEdge_app, uncurry_curry, ← Category.assoc, hsw₂]
      match i with
      | 0 =>
        rw [hl₀, SSet.yonedaEquiv_comp]
        have := isCoCartesianEdge_vertex x
        rw [← SSet.yonedaEquiv_comp]
        refine (congrArg (IsCoCartesianEdge p) ?_).mpr this
        rfl
      | 1 =>
        refine isCoCartesianEdge_square hp.1 l ?_ ?_ ?_
        · rw [hl₀]
          exact isCoCartesianEdge_vertex x
        · rw [hlε', Equiv.apply_symm_apply]
          exact hac
        · rw [hlε, Equiv.apply_symm_apply]
          exact isCoCartesianEdge_of_isInvertibleEdge hp.1 f ⟨I.ofEq rfl⟩
  let e := Subcomplex.lift σ hle
  have he : e ≫ (selfTensored p).ι = σ := Subcomplex.lift_ι _ _
  have hs : (selfTensored p : SSet.{u}).δ 1 (SSet.yonedaEquiv e) = x := by
    refine Subtype.ext (SSet.yonedaEquiv.symm.injective ?_)
    change SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj C).δ 1
      ((selfTensored p).ι.app _ (SSet.yonedaEquiv e))) = _
    rw [← SSet.yonedaEquiv_comp, he, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (Category.id_comp _)
    have hid : fst (Δ[1] : SSet.{u}) Δ[0] ≫ pt = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [pt])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← hid, Category.assoc, show pt ≫ uncurry (SSet.yonedaEquiv.symm x.1) = α from by
      simp only [α, k₀, SSet.yonedaEquiv_symm_comp]; rfl, ← hl₀, ← Category.assoc]
    rw [← Category.assoc, comp_lift]
    refine congrArg (· ≫ l) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp only [Category.assoc, lift_fst, whiskerLeft_snd, comp_const]
    rw [stdSimplex.isTerminalObj₀.hom_ext (snd (Δ[1] : SSet.{u}) Δ[0])
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
    exact congrArg SSet.const (stdSimplex.obj₀Equiv.injective rfl)
  have hop : (toOperad p).app _ (SSet.yonedaEquiv e) = f.edge := by
    rw [← SSet.yonedaEquiv_comp, show e ≫ toOperad p = SSet.yonedaEquiv.symm f.edge from by
      change e ≫ (selfTensored p).ι ≫ arrowEnd C 1 = _
      rw [reassoc_of% he, hσ₁], Equiv.apply_symm_apply]
  have hso : (source p).app _ (SSet.yonedaEquiv e) = a := by
    rw [← SSet.yonedaEquiv_comp, source, reassoc_of% he, hσ₀, Equiv.apply_symm_apply]
  obtain ⟨J⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base (isCoCartesianFibration_toBase hp).1
    (Edge.mk' (SSet.yonedaEquiv e)) (isCoCartesianEdge_toBase hp (hso.symm ▸ hac))
    (by
      rw [Edge.mk'_edge, toBase, NatTrans.comp_app_apply, hop]
      exact hgi)
  exact ⟨_, Edge.mk (SSet.yonedaEquiv e) hs rfl, ⟨J.ofEq rfl⟩, hop⟩

/-- An edge with coCartesian marked source has coCartesian image under forgetting the marked
object. -/
theorem isCoCartesianEdge_toOperad (hp : IsCoCartesianFibration p)
    {e : (selfTensored p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge p ((source p).app _ e)) :
    IsCoCartesianEdge p ((toOperad p).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  let ε := SSet.yonedaEquiv.symm e ≫ (selfTensored p).ι
  have hε : ∀ i : Fin 2, SSet.yonedaEquiv (ε ≫ arrowEnd C i) =
      (uncurry ε).app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := fun i => by
    rw [← lift_const_uncurry, SSet.yonedaEquiv_comp]
    refine congrArg ((uncurry ε).app _) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun k => rfl
  have h₀ : SSet.yonedaEquiv (ε ≫ arrowEnd C 0) = (source p).app _ e := by
    rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₁ : SSet.yonedaEquiv (ε ≫ arrowEnd C 1) = (toOperad p).app _ e := by
    rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h := isCoCartesianEdge_end_one hp.1 (uncurry ε) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    (fun i => by
      have := isCoCartesianEdge_vertex ((SSet.yonedaEquiv.symm e).app _
        ((Δ[1] : SSet.{u}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
      change IsCoCartesianEdge p (ihomEdge ((ε.app _) _)) at this
      rw [ihomEdge_app, SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at this
      exact this)
    (by rw [← hε 0, h₀]; exact he)
  rwa [← hε 1, h₁] at h

/-- Forgetting the marked object preserves coCartesian edges. -/
theorem isCoCartesianEdge_toOperad_of_toBase (hp : IsCoCartesianFibration p)
    {e : (selfTensored p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (toBase p) e) :
    IsCoCartesianEdge p ((toOperad p).app _ e) :=
  isCoCartesianEdge_toOperad hp (isCoCartesianEdge_source hp he)

end selfTensored

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

namespace leftModuleOfFunctor

/-- The map to `A` of `B`, as tensored over `A`, is an isofibration. -/
theorem isIsofibration_toAlgebra (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) : IsIsofibration (leftModuleOfFunctor.toAlgebra q f) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  obtain ⟨-, hB, hi, hlift⟩ := selfTensored.isIsofibration_toOperad hq
  have sq := (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip
  have hA : Quasicategory A := quasicategory_of_innerFibration p
  have hr : InnerFibration (leftModuleOfFunctor.toAlgebra q f) :=
    ⟨MorphismProperty.of_isPullback sq hi.mem⟩
  have hM : Quasicategory (leftModuleOfFunctor q f) :=
    quasicategory_of_innerFibration (leftModuleOfFunctor.toAlgebra q f)
  refine ⟨hM, hA, hr, fun x y a ⟨I⟩ => ?_⟩
  let j : Edge ((selfTensored.toOperad q).app _
      ((pullback.snd f (selfTensored.toOperad q)).app _ x)) (f.app _ y) :=
    Edge.mk (f.app _ a.edge)
      (by
        rw [← δ_naturality_apply, a.src_eq]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w.symm (op ⦋0⦌)) x)
      (by rw [← δ_naturality_apply, a.tgt_eq])
  obtain ⟨z, ε, ⟨J⟩, hε⟩ := hlift _ _ j ⟨(I.map f).ofEq rfl⟩
  obtain ⟨e, hew, het⟩ := exists_app_of_isPullback sq ε.edge a.edge hε
  have hec : IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f) e :=
    IsCoCartesianEdge.of_isPullback sq
      (hew.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hi ε ⟨J.ofEq rfl⟩)
  obtain ⟨K⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hr (Edge.mk' e) hec
    ⟨I.ofEq het.symm⟩
  refine ⟨_, Edge.mk e (app_ext_of_isPullback sq ?_ ?_) rfl, ⟨K.ofEq rfl⟩, het⟩
  · rw [δ_naturality_apply, hew, ε.src_eq]
  · exact (δ_naturality_apply _ 1 e).trans ((congrArg _ het).trans a.src_eq)

/-- An edge of `B`, as tensored over `A`, with coCartesian image in `A` and coCartesian marked
source is coCartesian. -/
theorem isCoCartesianEdge_of_components (hq : IsCoCartesianFibration q)
    {e : (leftModuleOfFunctor q f) _⦋1⦌}
    (hA : IsCoCartesianEdge p ((leftModuleOfFunctor.toAlgebra q f).app _ e))
    (hB : IsCoCartesianEdge q ((leftModuleOfFunctor.source q f).app _ e)) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) e := by
  have := hq.1
  have : InnerFibration (selfTensored.toOperad q) := selfTensored.innerFibration_toOperad
  exact isCoCartesianEdge_fibreProduct (qY := selfTensored.toBase q) (qZ := q)
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip rfl hq.1
    (fun _ => selfTensored.isCoCartesianEdge_toOperad_of_toBase hq)
    (selfTensored.isCoCartesianEdge_toBase hq (by rwa [← NatTrans.comp_app_apply])) hA

end leftModuleOfFunctor

namespace IsMonoidalFunctor

/-- `B`, as tensored over `A`, is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_module (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (leftModuleOfFunctor.toAlgebra q f ≫ p) := by
  have := hq.1
  have : InnerFibration (selfTensored.toOperad q) := selfTensored.innerFibration_toOperad
  refine isCoCartesianFibration_fibreProduct (qY := selfTensored.toBase q) (qZ := q)
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip hf.1 rfl hp
    (selfTensored.isCoCartesianFibration_toBase hq) hq hf.2
    (fun _ => selfTensored.isCoCartesianEdge_toOperad_of_toBase hq)
    fun s => isIsofibration_fibreMap q (selfTensored.toOperad q)
      (selfTensored.isIsofibration_toOperad hq) s

/-- An edge of `B`, as tensored over `A`, is coCartesian exactly when its image in `A` and its
marked source are. -/
theorem isCoCartesianEdge_module_iff (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (e : (leftModuleOfFunctor q f) _⦋1⦌) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) e ↔
      IsCoCartesianEdge p ((leftModuleOfFunctor.toAlgebra q f).app _ e) ∧
        IsCoCartesianEdge q ((leftModuleOfFunctor.source q f).app _ e) := by
  refine ⟨fun he => ?_, fun h => leftModuleOfFunctor.isCoCartesianEdge_of_components hq h.1 h.2⟩
  have hM := hf.isCoCartesianFibration_module hp hq
  have := hq.1
  have : InnerFibration (selfTensored.toOperad q) := selfTensored.innerFibration_toOperad
  have hl : ∀ (x : (leftModuleOfFunctor q f) _⦋0⦌) (g : (NDelta.{u} 1) _⦋1⦌),
      (NDelta.{u} 1).δ 1 g = (leftModuleOfFunctor.toAlgebra q f ≫ p).app _ x →
      ∃ a, (leftModuleOfFunctor q f).δ 1 a = x ∧
        (leftModuleOfFunctor.toAlgebra q f ≫ p).app _ a = g ∧
        IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) a ∧
        IsCoCartesianEdge p ((leftModuleOfFunctor.toAlgebra q f).app _ a) ∧
        IsCoCartesianEdge q ((leftModuleOfFunctor.source q f).app _ a) := fun x g hg => by
    obtain ⟨a, ha₁, hag, hY, hX⟩ := exists_isCoCartesianEdge_fibreProduct
      (qY := selfTensored.toBase q) (qZ := q)
      (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip hf.1 rfl hp
      (selfTensored.isCoCartesianFibration_toBase hq) hq hf.2
      (fun _ => selfTensored.isCoCartesianEdge_toOperad_of_toBase hq)
      (fun s => isIsofibration_fibreMap q (selfTensored.toOperad q)
      (selfTensored.isIsofibration_toOperad hq) s) x g hg
    have hs : IsCoCartesianEdge q ((leftModuleOfFunctor.source q f).app _ a) :=
      selfTensored.isCoCartesianEdge_source hq hY
    exact ⟨a, ha₁, hag, leftModuleOfFunctor.isCoCartesianEdge_of_components hq hX hs, hX, hs⟩
  refine ⟨isCoCartesianEdge_map_of_exists_lift hM.1 hp.1 _ (fun x g hg => ?_) he,
    isCoCartesianEdge_map_of_exists_lift hM.1 hq.1 _ (fun x g hg => ?_) he⟩
  · obtain ⟨a, ha₁, hag, hc, hX, -⟩ := hl x g hg
    exact ⟨a, ha₁, hag, hc, hX⟩
  · obtain ⟨a, ha₁, hag, hc, -, hs⟩ := hl x g hg
    exact ⟨a, ha₁, hag, hc, hs⟩

end IsMonoidalFunctor

end InfinityCat
