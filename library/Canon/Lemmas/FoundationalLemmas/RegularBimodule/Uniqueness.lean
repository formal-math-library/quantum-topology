/-
Any two regular bimodules of an algebra are equivalent.
-/
import Canon.InfinityCat.RegularBimodule
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Any two regular bimodules of an algebra are equivalent

Two regular bimodules of an algebra have marked families that are pushforwards of one map along
one transformation, so these differ by an invertible homotopy over the constant one.  It lifts to
the infinity-category of the action, where it is again invertible.

## Main results

* `FoundationalLemmas.RegularBimodule.exists_invertible_between_regularBimodules`.
-/

namespace FoundationalLemmas.RegularBimodule

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

/-- Two sections of the infinity-category of the action whose marked sources differ by a homotopy
with coCartesian components over the constant one differ by an invertible transformation over
the base. -/
theorem exists_invertible_between_sections {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    (hp : IsCoCartesianFibration p) (M M' : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u}))
    (hM : M ≫ selfTensored.toBase p = 𝟙 _) (hM' : M' ≫ selfTensored.toBase p = 𝟙 _)
    (a : Δ[1] ⊗ NDelta.{u} 1 ⟶ C) (ha : a ≫ p = snd _ _ ≫ NDelta.addMarked.{u})
    (ha₀ : endIncl 0 _ ≫ a = M ≫ selfTensored.source p)
    (ha₁ : endIncl 1 _ ≫ a = M' ≫ selfTensored.source p)
    (hac : ∀ x, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ a))) :
    ∃ T : NDelta.{u} 1 ⊗ Δ[1] ⟶ (selfTensored p : SSet.{u}),
      ι₀ ≫ T = M ∧ ι₁ ≫ T = M' ∧ T ≫ selfTensored.toBase p = fst _ _ ∧
        IsInvertibleTransformation T := by
  let i := (⊥ : (NDelta.{u} 1).Subcomplex).ι
  have hbot : ∀ {Z : SSet.{u}}
      (f g : Δ[1] ⊗ ((⊥ : (NDelta.{u} 1).Subcomplex) : SSet.{u}) ⟶ Z), f = g := fun f g => by
    ext n z
    exact z.2.2.elim
  have hbot' : ∀ {Z : SSet.{u}}
      (f g : ((⊥ : (NDelta.{u} 1).Subcomplex) : SSet.{u}) ⟶ Z), f = g := fun f g => by
    ext n z
    exact z.2.elim
  obtain ⟨σ, hσ, -⟩ := endsUnion.exists_desc i ![M, M'] (snd _ _ ≫ i ≫ M) fun ε => hbot' _ _
  obtain ⟨T, hT₀, hTb, hTs⟩ := selfTensored.exists_extension hp (endsUnion i).ι σ (snd _ _) a
    (endsUnion.hom_ext i (fun ε => by
      rw [← Category.assoc, hσ, ← Category.assoc, endsUnion.ofEnd_ι, lift_snd]
      fin_cases ε
      exacts [hM, hM']) (hbot _ _)) ha
    (endsUnion.hom_ext i (fun ε => by
      rw [← Category.assoc, ← Category.assoc, endsUnion.ofEnd_ι, hσ]
      fin_cases ε
      exacts [ha₀, ha₁]) (hbot _ _))
  have hend : ∀ ε, endIncl ε _ ≫ T = ![M, M'] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, Category.assoc, hT₀, hσ]
  let T' : NDelta.{u} 1 ⊗ Δ[1] ⟶ (selfTensored p : SSet.{u}) := (β_ _ _).hom ≫ T
  have hT' : T' ≫ selfTensored.toBase p = fst _ _ := by
    rw [Category.assoc, hTb]
    ext d x
    rfl
  refine ⟨T', ?_, ?_, hT', fun x => ?_⟩
  · rw [← Category.assoc]
    exact (congrArg (· ≫ T) (show ι₀ ≫ (β_ _ _).hom = endIncl 0 (NDelta.{u} 1) from rfl)).trans
      (hend 0)
  · rw [← Category.assoc]
    exact (congrArg (· ≫ T) (show ι₁ ≫ (β_ _ _).hom = endIncl 1 (NDelta.{u} 1) from rfl)).trans
      (hend 1)
  · let p' : (selfTensored p : SSet.{u}) ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := selfTensored.toBase p
    have := (selfTensored.isCoCartesianFibration_toBase hp).1
    have : InnerFibration p' := this
    have : Quasicategory (selfTensored p : SSet.{u}) := quasicategory_of_innerFibration p'
    have hcc : IsCoCartesianEdge p'
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ T')) := by
      refine selfTensored.isCoCartesianEdge_toBase hp ?_
      refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) (hac x)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hTs]
    have hdeg : p'.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ T')) =
        (NDelta.{u} 1).σ 0 x := by
      refine Eq.trans ?_ ((component_fst_comp (𝟙 _) x).trans (by rfl))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.comp_id]
      exact congrArg (fun z => SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ z)) hT'
    obtain ⟨I⟩ := hcc.invStruct_of_degenerate hdeg
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Any two regular bimodules of an algebra are equivalent**: they are joined by an invertible
transformation over the base. -/
theorem exists_invertible_between_regularBimodules {V : SSet.{u}} (q : V ⟶ NFin.{u})
    [hq : IsSymmetricMonoidal q]
    (A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}) {M M'}
    (h : IsRegularBimodule q A M) (h' : IsRegularBimodule q A M') :
    ∃ T : NDelta.{u} 1 ⊗ Δ[1] ⟶
        (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}),
      ι₀ ≫ T = M.1 ∧ ι₁ ≫ T = M'.1 ∧
        T ≫ selfTensored.toBase _ = fst _ _ ∧ IsInvertibleTransformation T := by
  let sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have hD := isDeltaMonoidal_of_isPullback_cut sq hq
  let p := pullback.snd q (NDelta.cut.{u} 1)
  obtain ⟨k, hkq, hk₀, hk₁, hk⟩ := h
  obtain ⟨k', hkq', hk₀', hk₁', hk'⟩ := h'
  let q' : V ⟶ nerve FinPtd.{u} := q
  have hi : InnerFibration q' := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  obtain ⟨c, hc₀, hc₁, hcq, hc⟩ := IsCoCartesianFibration.exists_invertible_between_ends
    (p := q') hq.isCoCartesianFibration k k' (hkq'.trans hkq.symm) (hk₀'.trans hk₀.symm) hk hk'
  have hbase : ι₁ ≫ k ≫ q = NDelta.addMarked.{u} ≫ NDelta.cut.{u} 1 :=
    (congrArg (ι₁ ≫ ·) hkq).trans (ι₁_nerveHomotopy DeltaN.pairing.{u})
  have hc' : ((β_ Δ[1] (NDelta.{u} 1)).hom ≫ c) ≫ q =
      (snd _ _ ≫ NDelta.addMarked.{u}) ≫ NDelta.cut.{u} 1 := by
    refine (Category.assoc _ _ _).trans ((congrArg ((β_ _ _).hom ≫ ·) hcq).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (congrArg (fun z => (β_ Δ[1] (NDelta.{u} 1)).hom ≫ fst _ _ ≫ z) hbase).trans ?_
    ext d x
    rfl
  have hsec : ∀ N : {N : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u}) //
      IsLeftModuleObject p (N ≫ selfTensored.toOperad p) N},
      N.1 ≫ selfTensored.toBase p = 𝟙 _ := fun N =>
    (Category.assoc _ _ _).symm.trans N.2.isAlgebra.1
  have hends : ∀ (N : {N : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u}) //
      IsLeftModuleObject p (N ≫ selfTensored.toOperad p) N}) (ε : Fin 2)
      (a : Δ[1] ⊗ NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1)),
      a ≫ p = snd _ _ ≫ NDelta.addMarked.{u} →
      endIncl ε _ ≫ a ≫ pullback.fst _ _ = N.1 ≫ selfTensored.source p ≫ pullback.fst _ _ →
        endIncl ε _ ≫ a = N.1 ≫ selfTensored.source p := by
    intro N ε a ha h₁
    refine pullback.hom_ext ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (endIncl ε _ ≫ ·) ha).trans ?_)
    rw [← Category.assoc, lift_snd, Category.id_comp, Category.assoc]
    refine Eq.trans ?_ (congrArg (N.1 ≫ ·) selfTensored.source_comp).symm
    rw [← Category.assoc, hsec N, Category.id_comp]
  refine exists_invertible_between_sections hD.isCoCartesianFibration M.1 M'.1 (hsec M) (hsec M')
    (pullback.lift _ _ hc') (pullback.lift_snd _ _ _)
    (hends M 0 _ (pullback.lift_snd _ _ _) ?_) (hends M' 1 _ (pullback.lift_snd _ _ _) ?_)
    fun x => ?_
  · refine ((congrArg (endIncl 0 _ ≫ ·) (pullback.lift_fst _ _ hc')).trans ?_).trans hk₁
    refine Eq.trans ?_ hc₀
    rfl
  · refine ((congrArg (endIncl 1 _ ≫ ·) (pullback.lift_fst _ _ hc')).trans ?_).trans hk₁'
    refine Eq.trans ?_ hc₁
    rfl
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    obtain ⟨l, r, ⟨hl⟩, ⟨hr⟩⟩ := hc x
    refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) (isCoCartesianEdge_of_isInvertibleEdge
      (p := q') hi (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c))) ?_)
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      refine congrArg SSet.yonedaEquiv ?_
      refine Eq.trans ?_ (congrArg (fun z => lift (SSet.const x) (𝟙 Δ[1]) ≫
        (β_ (NDelta.{u} 1) Δ[1]).hom ≫ z) (pullback.lift_fst _ _ hc')).symm
      rfl
    · exact isInvertibleEdge_of_left_right _ hl hr

end FoundationalLemmas.RegularBimodule
