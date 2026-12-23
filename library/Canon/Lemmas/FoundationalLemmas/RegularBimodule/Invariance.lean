/-
Invariance of regular bimodules under equivalences of modules.
-/
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Existence
import Canon.Lemmas.InfinityCat.BarContraction.Composite
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LeftModuleConservative

/-!
# Regular bimodules and equivalences of modules and algebras

A module equivalent over the base to a regular bimodule of an algebra is one: the witnessing
homotopy, followed by the equivalence, has a composite with coCartesian components.  A regular
bimodule of an algebra is one of every equivalent algebra, by the composite in the other order.

## Main results

* `FoundationalLemmas.RegularBimodule.isRegularBimodule_of_invertible`: invariance.
* `FoundationalLemmas.RegularBimodule.isRegularBimodule_of_invertible_algebra`: invariance in
  the algebra.
* `FoundationalLemmas.RegularBimodule.exists_invertible_underlying`: the underlying object of a
  regular bimodule is equivalent to that of the algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FoundationalLemmas.RegularBimodule

/-- **Being a regular bimodule is invariant under equivalence**: a module joined over the base to
a regular bimodule of `A` by an invertible transformation is one. -/
theorem isRegularBimodule_of_invertible {V : SSet.{u}} (q : V ⟶ NFin.{u})
    [hq : IsSymmetricMonoidal q]
    {A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}} {M M'}
    (h : IsRegularBimodule q A M)
    (T : NDelta.{u} 1 ⊗ Δ[1] ⟶
      (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}))
    (h₀ : ι₀ ≫ T = M.1) (h₁ : ι₁ ≫ T = M'.1) (hT : T ≫ selfTensored.toBase _ = fst _ _)
    (hinv : IsInvertibleTransformation T) : IsRegularBimodule q A M' := by
  obtain ⟨k, hkq, hk₀, hk₁, hk⟩ := h
  let p := pullback.snd q (NDelta.cut.{u} 1)
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  have := quasicategory_nDelta_one.{u}
  have := (selfTensored.isCoCartesianFibration_toBase (isDeltaMonoidal_of_isPullback_cut
    (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) hq).isCoCartesianFibration).1
  have : Quasicategory (selfTensored p : SSet.{u}) :=
    quasicategory_of_innerFibration (selfTensored.toBase p)
  let e : (selfTensored p : SSet.{u}) ⟶ V :=
    selfTensored.source p ≫ pullback.fst q (NDelta.cut.{u} 1)
  have hab : ι₁ ≫ k = ι₀ ≫ T ≫ e := hk₁.trans
    ((congrArg (· ≫ e) h₀).symm.trans (Category.assoc _ _ _))
  have hend : ι₁ ≫ k ≫ q = NDelta.addMarked.{u} ≫ NDelta.cut.{u} 1 :=
    (congrArg (ι₁ ≫ ·) hkq).trans (ι₁_nerveHomotopy DeltaN.pairing.{u})
  have he : e ≫ q = selfTensored.toBase p ≫ NDelta.addMarked.{u} ≫ NDelta.cut.{u} 1 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ NDelta.cut.{u} 1) selfTensored.source_comp).trans (Category.assoc _ _ _)
  obtain ⟨c, hc₀, hc₁, hcq, hc⟩ := exists_coCartesian_composite (q := q')
    hq.isCoCartesianFibration.1 k (T ≫ e) hab
    ((Category.assoc _ _ _).trans ((congrArg (T ≫ ·) he).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT).trans
        (congrArg (fst _ _ ≫ ·) hend.symm))))) hk fun x =>
        isCoCartesianEdge_component_of_isInvertibleTransformation hq.isCoCartesianFibration
          (hinv.image e) x
  exact ⟨c, hcq.trans hkq, hc₀.trans hk₀,
    hc₁.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) h₁)), hc⟩

/-- A transformation over the constant one followed by one with coCartesian components has, if
its own components are coCartesian, a composite over the base of the second with coCartesian
components. -/
theorem exists_coCartesian_composite_of_const {X S K : SSet.{u}} {q : X ⟶ S} [Quasicategory S]
    (hq : InnerFibration q) (a c : K ⊗ Δ[1] ⟶ X) (hac : ι₁ ≫ a = ι₀ ≫ c)
    (haq : a ≫ q = fst _ _ ≫ ι₀ ≫ c ≫ q)
    (ha : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))) :
    ∃ b : K ⊗ Δ[1] ⟶ X, ι₀ ≫ b = ι₀ ≫ a ∧ ι₁ ≫ b = ι₁ ≫ c ∧ b ≫ q = c ≫ q ∧
      ∀ k : K _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)) := by
  let π : K ⊗ Δ[2] ⟶ S := K ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ c ≫ q
  have hσ : ∀ i : Fin 3, i ≠ 2 →
      K ◁ stdSimplex.δ i ≫ K ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _ := by
    intro i hi
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
    refine congrArg (K ◁ ·) ?_
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    change (0 : Fin 2).predAbove (i.succAbove (stdSimplex.asOrderHom x l)) = _
    generalize hy : stdSimplex.asOrderHom x l = y
    revert hi
    fin_cases i <;> fin_cases y <;> simp_all <;> exact hy.symm
  have hπ₂ : K ◁ stdSimplex.δ (2 : Fin 3) ≫ π = a ≫ q := by
    rw [haq, ← Category.assoc (fst K Δ[1]), ← Category.assoc, ← Category.assoc, Category.assoc]
    refine congrArg (· ≫ c ≫ q) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d ⟨x, y⟩
    apply SSet.stdSimplex.ext
    intro l
    change (0 : Fin 2).predAbove ((2 : Fin 3).succAbove (stdSimplex.asOrderHom y l)) = 0
    generalize stdSimplex.asOrderHom y l = z
    fin_cases z <;> rfl
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over a c hac π hπ₂
    (by rw [← Category.assoc, hσ 0 (by decide), Category.id_comp])
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · rw [Category.assoc, hσq, ← Category.assoc, hσ 1 (by decide), Category.id_comp]
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hq t
      (by rw [face, hσ₂]; exact ha k) (by rw [face, hσ₀]; exact hc k)
    rwa [face] at hlong

/-- **Being a regular bimodule is invariant in the algebra**: a regular bimodule of `A` is one of
every algebra `A'` joined to `A` over the base by an invertible transformation. -/
theorem isRegularBimodule_of_invertible_algebra {V : SSet.{u}} (q : V ⟶ NFin.{u})
    [hq : IsSymmetricMonoidal q]
    {A A' : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}} {M}
    (h : IsRegularBimodule q A M)
    (T : NDelta.{u} 1 ⊗ Δ[1] ⟶ pullback q (NDelta.cut.{u} 1))
    (h₀ : ι₀ ≫ T = A'.1) (h₁ : ι₁ ≫ T = A.1) (hT : T ≫ pullback.snd _ _ = fst _ _)
    (hinv : IsInvertibleTransformation T) : IsRegularBimodule q A' M := by
  obtain ⟨k, hkq, hk₀, hk₁, hk⟩ := h
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  have := quasicategory_nDelta_one.{u}
  have := (hq.isCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))).1
  have : Quasicategory (pullback q (NDelta.cut.{u} 1)) :=
    quasicategory_of_innerFibration (pullback.snd q (NDelta.cut.{u} 1))
  let d : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ NDelta.{u} 1 := nerveMap DeltaN.double.{u}.op
  let f := pullback.fst q (NDelta.cut.{u} 1)
  let a : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V := d ▷ _ ≫ T ≫ f
  have hab : ι₁ ≫ a = ι₀ ≫ k := by
    rw [hk₀, ← h₁]
    simp only [a, ← Category.assoc]
    rfl
  have haq : a ≫ q' = fst _ _ ≫ ι₀ ≫ k ≫ q' := by
    rw [show ι₀ ≫ k ≫ q' = d ≫ A.1 ≫ f ≫ q from
      (congrArg (· ≫ q) hk₀).trans (by simp only [Category.assoc]; rfl)]
    simp only [a, f, Category.assoc]
    erw [pullback.condition, reassoc_of% hT, reassoc_of% A.2.1]
    exact whiskerRight_fst_assoc d _ _
  obtain ⟨c, hc₀, hc₁, hcq, hc⟩ := exists_coCartesian_composite_of_const (q := q')
    hq.isCoCartesianFibration.1 a k hab haq (fun x => by
      have e : lift (SSet.const x) (𝟙 Δ[1]) ≫ a =
          lift (SSet.const (d.app _ x)) (𝟙 Δ[1]) ≫ T ≫ f := by
        simp only [a, ← Category.assoc, lift_whiskerRight, const_comp]
      rw [e]
      exact isCoCartesianEdge_component_of_isInvertibleTransformation hq.isCoCartesianFibration
        (hinv.image f) _) hk
  refine ⟨c, hcq.trans hkq, hc₀.trans ?_, hc₁.trans hk₁, hc⟩
  rw [← h₀]
  simp only [a, ← Category.assoc]
  rfl

/-- **The underlying object is that of the algebra**, up to an invertible edge. -/
theorem exists_invertible_underlying {V : SSet.{u}} (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q]
    {A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}} {M}
    (h : IsRegularBimodule q A M) :
    ∃ e : V _⦋1⦌, V.IsInvertibleEdge e ∧
      V.δ 1 e = (A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)).app _ (NDelta.pt fun _ => ⦋1⦌) ∧
      V.δ 0 e = (pullback.fst q (NDelta.cut.{u} 1)).app _
        (leftModuleUnderlying (pullback.snd q (NDelta.cut.{u} 1)) M.1) := by
  obtain ⟨k, hkq, h₀, h₁, hk⟩ := h
  let q' : V ⟶ nerve FinPtd.{u} := q
  let z : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  have : IsIso (DeltaN.pairing.{u}.app z) :=
    ⟨fun _ => some (0 : Fin 1),
      funext fun (i : Fin 1) => congrArg some (Subsingleton.elim (α := Fin 1) _ i),
      funext fun (i : Fin 1) => congrArg some (Subsingleton.elim (α := Fin 1) _ i)⟩
  refine ⟨SSet.yonedaEquiv (lift (SSet.const (ComposableArrows.mk₀ z)) (𝟙 Δ[1]) ≫ k), ?_, ?_, ?_⟩
  · refine IsCoCartesianEdge.isInvertibleEdge_of_base (p := q') hq.isCoCartesianFibration.1
      (Edge.mk' _) (hk _) ?_
    refine Eq.mpr (congrArg (nerve FinPtd.{u}).IsInvertibleEdge ?_)
      (isInvertibleEdge_nerve_mk₁ (DeltaN.pairing.{u}.app z))
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hkq))).trans ?_
    exact component_nerveHomotopy _ z
  · refine (δ_one_component k (ComposableArrows.mk₀ z)).trans ?_
    rw [h₀]
    exact congrArg ((A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋0⦌))
      (nerveMap_app_mk₀ DeltaN.double.{u}.op z)
  · refine (δ_zero_component k (ComposableArrows.mk₀ z)).trans ?_
    rw [h₁]
    rfl

end FoundationalLemmas.RegularBimodule
