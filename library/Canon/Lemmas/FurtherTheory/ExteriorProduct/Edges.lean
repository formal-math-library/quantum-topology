import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Bar
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# CoCartesian edges of the two-sided bar construction

A coCartesian edge of the bar construction of two monoidal functors has coCartesian components,
and an edge of squares is coCartesian as soon as its two sides start with coCartesian edges.

## Main results

* `FurtherTheory.ExteriorProduct.isCoCartesianEdge_components`
* `FurtherTheory.ExteriorProduct.isCoCartesianEdge_of_sides`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat MonoidalClosed

namespace FurtherTheory.ExteriorProduct

/-- A map carries coCartesian edges to coCartesian edges as soon as every edge of the base has,
out of every vertex over its start, a coCartesian lift that it carries to a coCartesian edge. -/
theorem isCoCartesianEdge_app_of_exists_lift {D : Type u} [Category.{0} D] {X C S : SSet.{u}}
    [Quasicategory S] {p : C ⟶ S} (hp : InnerFibration p) {q : X ⟶ nerve D} (hq : InnerFibration q)
    (F : X ⟶ C) (hlift : ∀ (x : X _⦋0⦌) (f : (nerve D) _⦋1⦌), (nerve D).δ 1 f = q.app _ x →
      ∃ e, X.δ 1 e = x ∧ q.app _ e = f ∧ IsCoCartesianEdge q e ∧ IsCoCartesianEdge p (F.app _ e))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge q e) : IsCoCartesianEdge p (F.app _ e) := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨e₀, h₁, h₂, h₃, h₄⟩ := hlift _ (q.app _ e) (δ_naturality_apply q 1 e).symm
  obtain ⟨-, s, -, hs, hsi⟩ := IsCoCartesianEdge.exists_comparison (p := q)
    (e := Edge.mk e₀ h₁ rfl) h₃ (e₁ := Edge.mk' e) he h₂
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hs
  have hsi' := LocalizationExistence.isInvertibleEdge_app F
    ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hsi)
  rw [show F.app _ e = C.δ 1 (c.map F).simplex from (c.map F).d₁.symm]
  refine IsCoCartesianEdge.long_of_triangle hp _ ?_ ?_
  · rw [(c.map F).d₂]
    exact h₄
  · rw [(c.map F).d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp _ hsi'

/-- An edge of coCartesian arrows with coCartesian start has a coCartesian end. -/
theorem isCoCartesianEdge_end {D : Type u} [Category.{0} D] {X : SSet.{u}} {q : X ⟶ nerve D}
    (hq : InnerFibration q) {e : (coCartesianArrows q : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge q (((coCartesianArrows q).ι ≫ arrowEnd X 0).app _ e)) :
    IsCoCartesianEdge q (((coCartesianArrows q).ι ≫ arrowEnd X 1).app _ e) := by
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    SSet.yonedaEquiv.symm e ≫ (coCartesianArrows q).ι
  have hk : ∀ i : Fin 2, ((coCartesianArrows q).ι ≫ arrowEnd X i).app _ e = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        uncurry k) := fun i => by
    rw [InfinityCat.lift_const_uncurry, Category.assoc, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  have hv : ∀ w : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const w) ≫ uncurry k)) :=
    fun w => by
      rw [← ihomEdge_app]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((SSet.yonedaEquiv.symm e).app _ w).2
  rw [hk 1]
  exact isCoCartesianEdge_square hq _ (hk 0 ▸ he) (hv _) (hv _)

/-- Keeping the marked first entry preserves coCartesian edges. -/
theorem isCoCartesianEdge_source {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}
    (hq : IsCoCartesianFibration q) {e : (rightSelfTensored q : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (rightSelfTensored.toBase q) e) :
    IsCoCartesianEdge q ((rightSelfTensored.source q).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  refine isCoCartesianEdge_app_of_exists_lift hq.1
    (rightSelfTensored.isCoCartesianFibration_toBase hq).1 _ (fun x f hf => ?_) he
  obtain ⟨e₀, h₁, h₂, h₃⟩ := rightSelfTensored.exists_isCoCartesianEdge_source hq x f hf
  exact ⟨e₀, h₁, h₂, rightSelfTensored.isCoCartesianEdge_toBase hq h₃, h₃⟩

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {q : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- **CoCartesian edges of the bar construction**: for two monoidal functors out of `A`, an edge of
`B ×_A C` that is coCartesian over the base has coCartesian images in `B` and in `C`, the marked
entries kept. -/
theorem isCoCartesianEdge_components (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsCoCartesianFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    {e : (pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e) :
    IsCoCartesianEdge qB ((pullback.fst (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g) ≫ rightModuleOfFunctor.source qB f).app _ e) ∧
      IsCoCartesianEdge qC ((pullback.snd (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g) ≫ leftModuleOfFunctor.source qC g).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  have hR := ModuleReversal.isCoCartesianFibration_module hf hp hqB
  have hL := hg.isCoCartesianFibration_module hp hqC
  have hr := ModuleReversal.isCoCartesianEdge_module_iff hf hp hqB
  have hl := hg.isCoCartesianEdge_module_iff hp hqC
  have hi := leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hp hqC
  have : InnerFibration (leftModuleOfFunctor.toAlgebra qC g) := hi.2.2.1
  let sq := (IsPullback.of_hasPullback (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra qC g)).flip
  have hiso := fun s => isIsofibration_fibreMap p (leftModuleOfFunctor.toAlgebra qC g) hi s
  have hP : InnerFibration (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) :=
    (isCoCartesianFibration_fibreProduct sq rfl rfl hR hL hp (fun d hd => ((hr d).1 hd).1)
      (fun d hd => ((hl d).1 hd).1) hiso).1
  refine ⟨isCoCartesianEdge_app_of_exists_lift hqB.1 hP _ (fun x a ha => ?_) he,
    isCoCartesianEdge_app_of_exists_lift hqC.1 hP _ (fun x a ha => ?_) he⟩
  all_goals
    obtain ⟨d, hd₁, hda, hY, hX⟩ := exists_isCoCartesianEdge_fibreProduct sq rfl rfl hR hL hp
      (fun d hd => ((hr d).1 hd).1) (fun d hd => ((hl d).1 hd).1) hiso x a ha
    have hd := isCoCartesianEdge_fibreProduct sq rfl hp.1 (fun d hd => ((hl d).1 hd).1) hY hX
  exacts [⟨d, hd₁, hda, hd, ((hr _).1 hX).2⟩, ⟨d, hd₁, hda, hd, ((hl _).1 hY).2⟩]

/-- **CoCartesian edges of squares**: an edge of squares is coCartesian as soon as the edges of
families at the starts of its two sides are. -/
theorem isCoCartesianEdge_of_sides (hq : IsDeltaMonoidal 1 q)
    {e : (rightSelfTensored (selfTensored.toBase q) : SSet.{u}) _⦋1⦌}
    (h₁ : IsCoCartesianEdge q (((rightSelfTensored (selfTensored.toBase q)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q) ≫ arrowEnd E 0).app _ e))
    (h₂ : IsCoCartesianEdge q ((rightSelfTensored.toOperad (selfTensored.toBase q) ≫
      selfTensored.source q).app _ e)) :
    IsCoCartesianEdge (rightSelfTensored.toBase (selfTensored.toBase q)) e := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  obtain ⟨t, ht₁, ht₂, ht⟩ := exists_toSides hq
  have hb : t ≫ pullback.fst _ _ ≫ rightSelfTensored.toBase q =
      rightSelfTensored.toBase (selfTensored.toBase q) := by
    rw [rightSelfTensored.toBase, rightSelfTensored.toBase, pullback.condition_assoc,
      reassoc_of% ht₂]
    rfl
  rw [← hb]
  have : InnerFibration (selfTensored.toOperad q) := selfTensored.innerFibration_toOperad
  refine (isCoCartesianEdge_comp_iff_of_rlp ht _ _).2 (isCoCartesianEdge_fibreProduct
    (IsPullback.of_hasPullback (rightSelfTensored.toOperad q) (selfTensored.toOperad q)).flip rfl
    hc.1 (fun _ => selfTensored.isCoCartesianEdge_toOperad_of_toBase hc)
    (selfTensored.isCoCartesianEdge_toBase hc ?_)
    (rightSelfTensored.isCoCartesianEdge_toBase hc ?_))
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, reassoc_of% ht₂]
    exact h₂
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, rightSelfTensored.source,
      reassoc_of% ht₁]
    exact h₁

end FurtherTheory.ExteriorProduct
