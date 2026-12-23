import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationRoundTrip
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.StrictSwap
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanPathsLifts

/-!
# The kernel over the Ran space, read with the ends exchanged

The evaluation kernel reads the two ends of a path near a finite subset in the order opposite to
`ranPathsEnds`.  Exchanging the two factors of `L × L` is an involution commuting with the
projection from `(L × L) × Ran` and fixing the diagonal, and the paths of `L` have the sheaves
of `L`.  So the homology of the kernel is the pushforward of the unit along the diagonal as soon as,
for `ranPathsEnds`, it is the pushforward of the unit of the paths of `L`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.nonempty_push_iso_of_involution`: exchange, for abstract functors.
* `LanglandsSpectral.nonempty_ranKernel_iso_diagonal`: the reduction.
-/

universe u

open CategoryTheory Limits SSet InfinityCat InfinityCat.Operators MonoidalCategory
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section

universe w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄

variable {A : Type x₁} [Category.{w₁} A] {B : Type x₂} [Category.{w₂} B] {P : Type x₃}
  [Category.{w₃} P] {L : Type x₄} [Category.{w₄} L]

/-- **Exchange of an involution.**  If `F'` is `S` followed by `F`, the involutions `S` and `s`
commute with `π` and `d` is fixed by `s`, then a left adjoint of `π` carries the value of a right
adjoint of `F` at an object to the value of one of `d` at another as soon as it does so for right
adjoints of `F'` and of `q`, an equivalence `e` turning `q` into `d`. -/
theorem nonempty_push_iso_of_involution {F F' : A ⥤ P} {S : A ⥤ A} {s : B ⥤ B} {π : B ⥤ A}
    {d : B ⥤ L} {Q : Type x₄} [Category.{w₄} Q] {q : B ⥤ Q} {e : Q ⥤ L} [e.IsEquivalence]
    (iS : S ⋙ S ≅ 𝟭 A) (is : s ⋙ s ≅ 𝟭 B) (iF : S ⋙ F ≅ F') (iπ : π ⋙ S ≅ s ⋙ π)
    (id' : s ⋙ d ≅ d) (iq : q ⋙ e ≅ d) {Γ : P ⥤ A} (adjF : F ⊣ Γ) {push : A ⥤ B}
    (adjp : push ⊣ π) {Δ : L ⥤ B} (adjd : d ⊣ Δ) {x : P} {y : Q} {z : L} (iy : e.obj y ≅ z)
    (h : ∀ {Γ' : P ⥤ A} (_ : F' ⊣ Γ') {G : Q ⥤ B} (_ : q ⊣ G),
      Nonempty (push.obj (Γ'.obj x) ≅ G.obj y)) :
    Nonempty (push.obj (Γ.obj x) ≅ Δ.obj z) := by
  let ES : A ≌ A := CategoryTheory.Equivalence.mk S S iS.symm iS
  let Es : B ≌ B := CategoryTheory.Equivalence.mk s s is.symm is
  let E := e.asEquivalence
  let adjF' : F' ⊣ Γ ⋙ S := (ES.toAdjunction.comp adjF).ofNatIsoLeft iF
  let adjq : q ⊣ e ⋙ Δ := (adjd.comp E.symm.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerRight iq.symm E.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft q E.unitIso.symm ≪≫ Functor.rightUnitor q)
  let jp : S ⋙ push ≅ push ⋙ s :=
    ((ES.toAdjunction.comp adjp).ofNatIsoRight iπ).leftAdjointUniq (adjp.comp Es.toAdjunction)
  let jd : Δ ⋙ s ≅ Δ := ((Es.toAdjunction.comp adjd).ofNatIsoLeft id').rightAdjointUniq adjd
  obtain ⟨i⟩ := h adjF' adjq
  let i₁ : s.obj (push.obj (Γ.obj x)) ≅ Δ.obj z :=
    (jp.app (Γ.obj x)).symm ≪≫ i ≪≫ Δ.mapIso iy
  exact ⟨(is.app _).symm ≪≫ s.mapIso i₁ ≪≫ jd.app z⟩

end

section

variable {k : Type u} [CommRing k]

/-- The exchange of the two factors of `L × L`. -/
abbrev pairsExchange (L : Prestack k) : Prestack.prod L L ⟶ Prestack.prod L L :=
  Prestack.prod.lift (Prestack.prod.snd L L) (Prestack.prod.fst L L)

/-- The exchange is an involution. -/
theorem pairsExchange_pairsExchange (L : Prestack k) :
    pairsExchange L ≫ pairsExchange L = 𝟙 (Prestack.prod L L) := by
  refine toProd_ext ?_ ?_ <;>
    simp only [Category.assoc, lift_component_fst, lift_component_snd, Category.id_comp]

/-- The exchange fixes the diagonal. -/
theorem diagonal_pairsExchange (L : Prestack k) :
    Prestack.prod.lift (𝟙 L) (𝟙 L) ≫ pairsExchange L = Prestack.prod.lift (𝟙 L) (𝟙 L) := by
  refine toProd_ext ?_ ?_ <;> simp only [Category.assoc, lift_component_fst, lift_component_snd]

/-- The exchange of `(L × L) × T` commutes with the projection. -/
theorem pairsExchange_fst (L T : Prestack k) :
    Prestack.prod.map (pairsExchange L) (𝟙 T) ≫ Prestack.prod.fst _ T =
      Prestack.prod.fst _ T ≫ pairsExchange L :=
  Prestack.prod.map_fst _ _

/-- The exchange of `(L × L) × T` is an involution. -/
theorem pairsExchangeTimes_involution (L T : Prestack k) :
    Prestack.prod.map (pairsExchange L) (𝟙 T) ≫ Prestack.prod.map (pairsExchange L) (𝟙 T) =
      𝟙 (Prestack.prod (Prestack.prod L L) T) := by
  refine toProd_ext ?_ ?_
  · rw [Category.assoc, pairsExchange_fst, ← Category.assoc, pairsExchange_fst, Category.assoc,
      pairsExchange_pairsExchange, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Prestack.prod.map_snd, Category.comp_id, Prestack.prod.map_snd,
      Category.comp_id, Category.id_comp]

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)

/-- The ends of the evaluation kernel are those of `ranPathsEnds`, exchanged. -/
theorem evaluationPairMap_exchange :
    evaluationPairMap (ranEvaluation X W) ≫
        Prestack.prod.map (pairsExchange (localSystems X W)) (𝟙 (ranSpace X)) =
      ranPathsEnds X W := by
  have h₁ : (evaluationPairMap (ranEvaluation X W) ≫
        Prestack.prod.map (pairsExchange (localSystems X W)) (𝟙 (ranSpace X))) ≫
      Prestack.prod.fst _ _ = evaluationPairMap (ranEvaluation X W) ≫ Prestack.prod.fst _ _ ≫
        pairsExchange (localSystems X W) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pairsExchange_fst _ _))
  refine toProd_ext (toProd_ext ?_ ?_) ?_
  · rw [h₁, evaluationPairMap, lift_fst_comp, Category.assoc, lift_component_fst,
      lift_component_snd]
    exact ((congrArg (· ≫ _) (lift_component_fst _ _)).trans (lift_component_fst _ _)).symm
  · rw [h₁, evaluationPairMap, lift_fst_comp, Category.assoc, lift_component_snd,
      lift_component_fst]
    exact ((congrArg (· ≫ _) (lift_component_fst _ _)).trans (lift_component_snd _ _)).symm
  · rw [Category.assoc, Prestack.prod.map_snd, Category.comp_id, evaluationPairMap,
      lift_component_snd]
    exact (lift_component_snd _ _).symm

/-- The constant paths lie over the diagonal. -/
theorem incl_pathsEnds (L : Prestack k) :
    pathReplacement.incl (𝟙 L) ≫ pathsEnds L = Prestack.prod.lift (𝟙 L) (𝟙 L) := by
  refine toProd_ext ?_ ?_
  · rw [Category.assoc, pathsEnds_fst, lift_component_fst]
    exact fibreProduct.lift_fst (𝟙 L) (𝟙 L) rfl
  · rw [Category.assoc, pathsEnds_snd, lift_component_snd]
    exact fibreProduct.lift_snd (𝟙 L) (𝟙 L) rfl

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

/-- **The kernel over the Ran space is that of the identity**, once the homology of the kernel
is the pushforward of the unit of the paths. -/
theorem nonempty_ranKernel_iso_diagonal (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)
    (h : ∀ {Γ} (_ : colourPullback (ranPathsEnds X W) ⊣ Γ) {push}
      (_ : push ⊣ colourPullback (Prestack.prod.fst
        (Prestack.prod (localSystems X W) (localSystems X W)) (ranSpace X))) {Q}
      (_ : colourPullback (pathsEnds (localSystems X W)) ⊣ Q),
      Nonempty (push.obj (Γ.obj (𝟙_ _)) ≅ Q.obj (𝟙_ _)))
    {Γ} (adjr : Prestack.colourPullback hq (evaluationPairMap (ranEvaluation X W)) ⊣ Γ) {push'}
    (adjb : push' ⊣ Prestack.colourPullback hq (Prestack.prod.fst
      (Prestack.prod (localSystems X W) (localSystems X W)) (ranSpace X))) {Δ}
    (adjΔ : Prestack.colourPullback hq
      (Prestack.prod.lift (𝟙 (localSystems X W)) (𝟙 (localSystems X W))) ⊣ Δ) :
    Nonempty (push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _)) := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  let σ := pairsExchange (localSystems X W)
  let σT := Prestack.prod.map σ (𝟙 (ranSpace X))
  let d := pathReplacement.incl (𝟙 (localSystems X W))
  have : (sheafPullback d).IsEquivalence :=
    isEquivalence_qcohHo_map_incl (𝟙 (localSystems X W))
  have := isEquivalence_colourPullback hq d
  obtain ⟨iS, -, -⟩ := exists_colourPullback_id
    (pairsExchangeTimes_involution (localSystems X W) (ranSpace X))
  obtain ⟨is, -, -⟩ := exists_colourPullback_id (pairsExchange_pairsExchange (localSystems X W))
  obtain ⟨iπ, -, -⟩ := exists_colourPullback_square
    (pairsExchange_fst (localSystems X W) (ranSpace X))
  exact nonempty_push_iso_of_involution (S := colourPullback σT) (s := colourPullback σ)
    (q := colourPullback (pathsEnds (localSystems X W))) (e := colourPullback d) iS is
    (colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback (ranPathsEnds X W))
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback
        (evaluationPairMap_exchange X W))))
    iπ
    (colourMapComp _ _ _ ((pullback_comp _ _).symm.trans
      (congrArg Prestack.pullback (diagonal_pairsExchange (localSystems X W)))))
    (colourMapComp _ _ _ ((pullback_comp _ _).symm.trans
      (congrArg Prestack.pullback (incl_pathsEnds (localSystems X W)))))
    adjr adjb adjΔ (Functor.Monoidal.εIso (colourPullback d)).symm
    fun a _ b => h a adjb b

end LanglandsSpectral

end
