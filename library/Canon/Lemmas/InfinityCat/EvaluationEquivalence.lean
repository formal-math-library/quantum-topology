import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Evaluations that exhibit a right Kan extension

Over a quasicategory `S` let `K` and `W` be left fibrations, `N` be over `S` and `ε` a map from
`K ×_S N` to `W` over `S`. Evaluation along `ε` sends maps from `T` to `K` to maps from `T ×_S N`
to `W`. If it is a weak equivalence for some left fibration with an initial vertex over each
vertex of `S`, then it is one for every left fibration `T`: `K` is then the mapping object of `N`
and `W`.

## Main definitions

* `InfinityCat.mappingFibration.evaluationMap`

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_evaluationMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {K N W : Over S}

/-- A pair of a point of `T` and of `N` with a map from `T` to `K`, as a pair in `K ×_S N`. -/
def evaluationPair (T : Over S) :
    pullback T.hom N.hom ⊗ mapOver T.hom K.hom ⟶ pullback K.hom N.hom :=
  pullback.lift ((pullback.fst T.hom N.hom ▷ _) ≫ mapOver.ev _ _)
    (fst _ _ ≫ pullback.snd T.hom N.hom)
    (by rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, pullback.condition,
      Category.assoc])

@[reassoc]
theorem evaluationPair_fst (T : Over S) :
    evaluationPair (K := K) (N := N) T ≫ pullback.fst K.hom N.hom =
      (pullback.fst T.hom N.hom ▷ _) ≫ mapOver.ev _ _ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem evaluationPair_snd (T : Over S) :
    evaluationPair (K := K) (N := N) T ≫ pullback.snd K.hom N.hom =
      fst _ _ ≫ pullback.snd T.hom N.hom :=
  pullback.lift_snd _ _ _

section Evaluation

variable (ε : pullback K.hom N.hom ⟶ W.left) (hε : ε ≫ W.hom = pullback.snd K.hom N.hom ≫ N.hom)

/-- Evaluation of maps to `K` along `ε`. -/
def evaluationMap (T : Over S) :
    mapOver T.hom K.hom ⟶ mapOver (pullback.snd T.hom N.hom ≫ N.hom) W.hom :=
  mapOver.curry _ _ (evaluationPair T ≫ ε)
    (by rw [Category.assoc, hε, evaluationPair_snd_assoc])

theorem whiskerLeft_evaluationMap_ev (T : Over S) :
    (pullback T.hom N.hom ◁ evaluationMap ε hε T) ≫ mapOver.ev _ _ = evaluationPair T ≫ ε :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

/-- For the mapping object this is composition with evaluation. -/
theorem overSHomIso_evaluationMap (T : Over S) :
    (SSet.overSHomIsoMapOver T (mappingFibration N W)).hom ≫
        evaluationMap (evalMap N W) (evalMap_hom N W) T =
      uncurryMap T N W ≫ (SSet.overSHomIsoMapOver _ W).hom := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  let A := SSet.stdSimplex.obj n.unop
  let h : (mapOver T.hom (mappingFibration N W).hom).obj n :=
    (SSet.overSHomIsoMapOver T (mappingFibration N W)).hom.app n σ
  let P := (pullback T.hom N.hom ◁ SSet.yonedaEquiv.symm h) ≫
    evaluationPair (K := mappingFibration N W) (N := N) T
  have hfst : P ≫ pullback.fst (mappingFibration N W).hom N.hom =
      (pullback.fst T.hom N.hom ▷ A) ≫ h.1 := by
    simp only [P, Category.assoc, evaluationPair_fst, whisker_exchange_assoc]
    exact congrArg (_ ≫ ·) (mapOver.whiskerLeft_yonedaEquiv_symm_ev _ _ h)
  have hsnd : P ≫ pullback.snd (mappingFibration N W).hom N.hom =
      fst _ A ≫ pullback.snd T.hom N.hom := by
    simp only [P, Category.assoc, evaluationPair_snd, whiskerLeft_fst_assoc, A]
  change P ≫ evalMap N W = SSet.overSHomToMap ((uncurryMap T N W).app n σ)
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine congrArg ((evalMap N W).app m) (pair_eta _ _ _ _ ?_ ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hfst m) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hsnd m) p

/-- Composition with evaluation is a homotopy equivalence on maps over the base. -/
theorem isHomotopyEquivalence_evaluationMap_eval [SSet.Quasicategory S] (T : Over S)
    (hT : SSet.leftFibrations T.hom) (hW : SSet.leftFibrations W.hom) :
    IsHomotopyEquivalence (evaluationMap (evalMap N W) (evalMap_hom N W) T) := by
  have e : evaluationMap (evalMap N W) (evalMap_hom N W) T =
      (SSet.overSHomIsoMapOver T (mappingFibration N W)).symm.hom ≫ uncurryMap T N W ≫
        (SSet.overSHomIsoMapOver _ W).hom := by
    rw [← overSHomIso_evaluationMap, Iso.symm_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact ((isHomotopyEquivalence_uncurryMap hT hW).comp_iso
    (SSet.overSHomIsoMapOver _ W)).iso_comp (SSet.overSHomIsoMapOver T _).symm

/-- A map to the mapping object acts by evaluation along its product with `N`. -/
theorem postcomp_evaluationMap (θ : K ⟶ mappingFibration N W) (T : Over S) :
    mapOver.postcomp T.hom θ.left (Over.w θ) ≫
        evaluationMap (evalMap N W) (evalMap_hom N W) T =
      evaluationMap (pairsMap θ.left (Over.w θ) N.hom ≫ evalMap N W)
        (by rw [Category.assoc, evalMap_hom, pairsMap_hom]) T := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evaluationMap_ev,
    whiskerLeft_evaluationMap_ev, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ evalMap N W) ?_
  refine pullback.hom_ext ?_ ?_
  · simp only [evaluationPair, pairsMap, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, whisker_exchange_assoc, mapOver.whiskerLeft_postcomp_ev]
  · simp only [evaluationPair, pairsMap, Category.assoc, pullback.lift_snd, whiskerLeft_fst_assoc]

variable {ε}

/-- Evaluations along vertically homotopic maps are homotopic. -/
theorem homotopyClass_evaluationMap {ε' : pullback K.hom N.hom ⟶ W.left}
    (hε' : ε' ≫ W.hom = pullback.snd K.hom N.hom ≫ N.hom)
    (H : pullback K.hom N.hom ⊗ Δ[1] ⟶ W.left) (h₀ : SSet.ι₀ ≫ H = ε) (h₁ : SSet.ι₁ ≫ H = ε')
    (hH : H ≫ W.hom = fst _ _ ≫ pullback.snd K.hom N.hom ≫ N.hom) (T : Over S) :
    HigherCat.HomotopyClass.mk (evaluationMap ε hε T) =
      HigherCat.HomotopyClass.mk (evaluationMap ε' hε' T) := by
  let Φ : pullback T.hom N.hom ⊗ (mapOver T.hom K.hom ⊗ Δ[1]) ⟶ W.left :=
    (α_ _ _ _).inv ≫ (evaluationPair T ▷ Δ[1]) ≫ H
  have hΦ : Φ ≫ W.hom = fst _ _ ≫ pullback.snd T.hom N.hom ≫ N.hom := by
    simp only [Φ, Category.assoc, hH, whiskerRight_fst_assoc, associator_inv_fst_fst_assoc,
      evaluationPair_snd_assoc]
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    (InfinityCat.homotopyMk (mapOver.curry _ _ Φ hΦ) ?_ ?_)
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      whiskerLeft_evaluationMap_ev, ← h₀]
    simp only [Φ, ← Category.assoc]
    exact congrArg (· ≫ H) rfl
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      whiskerLeft_evaluationMap_ev, ← h₁]
    simp only [Φ, ← Category.assoc]
    exact congrArg (· ≫ H) rfl

end Evaluation

/-- The inclusion of a simplicial set in its product with the point. -/
abbrev timesPoint (A : SSet.{u}) : A ⟶ A ⊗ Δ[0] :=
  lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A)

/-- A map out of the product with the point is its restriction. -/
theorem fst_timesPoint (A : SSet.{u}) : fst A Δ[0] ≫ timesPoint A = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The value of a vertex of maps over the base, followed by evaluation. -/
theorem timesPoint_comp_evaluationMap (T : Over S) (t : Δ[0] ⟶ mapOver T.hom K.hom)
    (ε : pullback K.hom N.hom ⟶ W.left) (hε : ε ≫ W.hom = pullback.snd K.hom N.hom ≫ N.hom)
    (f : T.left ⟶ K.left) (hf : f ≫ K.hom = T.hom)
    (ht : (T.left ◁ t) ≫ mapOver.ev _ _ = fst _ _ ≫ f) :
    timesPoint _ ≫ (pullback T.hom N.hom ◁ (t ≫ evaluationMap ε hε T)) ≫ mapOver.ev _ _ =
      pairsMap f hf N.hom ≫ ε := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_evaluationMap_ev,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ε) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, evaluationPair_fst, whisker_exchange_assoc, ht,
      whiskerRight_fst_assoc, pairsMap, pullback.lift_fst, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, Category.assoc, evaluationPair_snd, whiskerLeft_fst_assoc,
      lift_fst_assoc, Category.id_comp, pairsMap, pullback.lift_snd]

/-- An edge of maps over the base is a vertical homotopy. -/
theorem exists_vertical_homotopy {X : SSet.{u}} (p : X ⟶ S)
    (l : (Δ[1] : SSet.{u}) ⟶ mapOver p W.hom) :
    ∃ H : X ⊗ Δ[1] ⟶ W.left, H ≫ W.hom = fst _ _ ≫ p ∧
      ∀ i : Fin 2, lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H =
        timesPoint X ≫ (X ◁ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ l)) ≫
          mapOver.ev _ _ := by
  refine ⟨(X ◁ l) ≫ mapOver.ev _ _,
    by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc], fun i => ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (timesPoint X),
    lift_whiskerLeft, SSet.comp_const]

/-- A homotopy gives an edge between the images of a vertex. -/
theorem exists_edge_of_homotopy {M M' : SSet.{u}} {φ ψ : M ⟶ M'} (G : SSet.Homotopy φ ψ)
    (e : Δ[0] ⟶ M) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ M',
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ l = e ≫ φ ∧
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ l = e ≫ ψ := by
  have e' (i : Fin 2) :
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (e ▷ Δ[1]) =
        e ≫ lift (𝟙 M) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [SSet.comp_const])
    simp only [Category.assoc, whiskerRight_fst, lift_fst, Category.comp_id, lift_fst_assoc]
    rw [← Category.assoc]
    exact (congrArg (· ≫ e) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp e)
  refine ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (e ▷ Δ[1]) ≫ G.h, ?_, ?_⟩
  · rw [reassoc_of% e' 0]
    exact congrArg (e ≫ ·) G.h₀
  · rw [reassoc_of% e' 1]
    exact congrArg (e ≫ ·) G.h₁

/-- Up to a vertical homotopy every evaluation comes from a map to the mapping object. -/
theorem exists_uncurry [SSet.Quasicategory S] (hK : SSet.leftFibrations K.hom)
    (hW : SSet.leftFibrations W.hom) (ε : pullback K.hom N.hom ⟶ W.left)
    (hε : ε ≫ W.hom = pullback.snd K.hom N.hom ≫ N.hom) :
    ∃ (θ : K ⟶ mappingFibration N W) (H : pullback K.hom N.hom ⊗ Δ[1] ⟶ W.left),
      SSet.ι₀ ≫ H = pairsMap θ.left (Over.w θ) N.hom ≫ evalMap N W ∧ SSet.ι₁ ≫ H = ε ∧
        H ≫ W.hom = fst _ _ ≫ pullback.snd K.hom N.hom ≫ N.hom := by
  obtain ⟨g, -, ⟨G⟩⟩ := isHomotopyEquivalence_evaluationMap_eval (N := N) K hK hW
  obtain ⟨l, hl₀, hl₁⟩ := exists_edge_of_homotopy G
    (mapOver.curry _ _ (fst _ _ ≫ ε) (by rw [Category.assoc, hε]))
  obtain ⟨H, hH, hι⟩ := exists_vertical_homotopy (W := W) _ l
  obtain ⟨t, ht⟩ : ∃ t, t = mapOver.curry (pullback.snd K.hom N.hom ≫ N.hom) W.hom
      (fst _ Δ[0] ≫ ε) (by rw [Category.assoc, hε]) ≫ g := ⟨_, rfl⟩
  rw [← Category.assoc, ← ht] at hl₀
  have hf : (timesPoint K.left ≫ (K.left ◁ t) ≫ mapOver.ev _ _) ≫
      (mappingFibration N W).hom = K.hom := by
    simp only [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  refine ⟨Over.homMk _ hf, H, ?_, ?_, hH⟩
  · refine (hι 0).trans ?_
    rw [hl₀]
    exact timesPoint_comp_evaluationMap K t (evalMap N W) (evalMap_hom N W) _ hf
      (by rw [← Category.assoc (fst _ _), fst_timesPoint, Category.id_comp])
  · refine (hι 1).trans ?_
    rw [hl₁, Category.comp_id, mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp]

variable {ε : pullback K.hom N.hom ⟶ W.left} (hε : ε ≫ W.hom = pullback.snd K.hom N.hom ≫ N.hom)

/-- **Evaluations that are equivalences at representables are equivalences.** -/
theorem isWeakEquivalence_evaluationMap [SSet.Quasicategory S] (hK : SSet.leftFibrations K.hom)
    (hW : SSet.leftFibrations W.hom)
    (hz : ∀ z : S _⦋0⦌, ∃ (T : Over S) (t : T.left _⦋0⦌), SSet.leftFibrations T.hom ∧
      T.hom.app _ t = z ∧ SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T.left) ∧
      HigherCat.IsWeakEquivalence (evaluationMap ε hε T))
    (T : Over S) (hT : SSet.leftFibrations T.hom) :
    HigherCat.IsWeakEquivalence (evaluationMap ε hε T) := by
  obtain ⟨θ, H, h₀, h₁, hH⟩ := exists_uncurry hK hW ε hε
  have hM := leftFibrations_hom (N := N) hW
  have he (T : Over S) : HigherCat.HomotopyClass.mk
      (mapOver.postcomp T.hom θ.left (Over.w θ) ≫
        evaluationMap (evalMap N W) (evalMap_hom N W) T) =
      HigherCat.HomotopyClass.mk (evaluationMap ε hε T) := by
    rw [postcomp_evaluationMap]
    exact homotopyClass_evaluationMap _ hε H h₀ h₁ hH T
  have hfib : ∀ z : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (mapOver.postcomp (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S) θ.left (Over.w θ)) := fun z => by
    obtain ⟨R, t, hR, ht, hta, hRw⟩ := hz z
    have hp : HigherCat.IsWeakEquivalence (mapOver.postcomp R.hom θ.left (Over.w θ)) :=
      HigherCat.IsWeakEquivalence.of_comp_right
        (isHomotopyEquivalence_evaluationMap_eval R hR hW).isWeakEquivalence
        (hRw.of_homotopyClass_eq (he R).symm)
    have : Mono (SSet.const t : (Δ[0] : SSet.{u}) ⟶ R.left) :=
      SSet.stdSimplex.isTerminalObj₀.mono_from _
    have hj : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ R.left) ≫ R.hom = SSet.const z := by
      rw [SSet.const_comp, ht]
    refine HigherCat.IsWeakEquivalence.of_comp_left (hK.isWeakEquivalence_precomp _ hta hj) ?_
    rw [← mapOver.postcomp_precomp _ hj θ.left (Over.w θ)]
    exact hp.comp (hM.isWeakEquivalence_precomp _ hta hj)
  have hp := mapOver.isWeakEquivalence_postcomp_of_fibrewise T.hom hK hM θ.left (Over.w θ)
    fun s => (mapOver.isWeakEquivalence_postcomp_const_iff _ θ.left (Over.w θ)).1 (hfib _)
  exact (hp.comp (isHomotopyEquivalence_evaluationMap_eval T hT hW).isWeakEquivalence
    ).of_homotopyClass_eq (he T)

end InfinityCat.mappingFibration

end
