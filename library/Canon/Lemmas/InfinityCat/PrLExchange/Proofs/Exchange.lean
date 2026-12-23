import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Comparison
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.ColimitSections
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.LimitSections
import Canon.Lemmas.InfinityCat.PrRLimits.OrthTransformation

/-!
# Exchange of colimits and limits of presentable infinity-categories

Let `t : A ⟶ Pr^L` be the colimit, over a small shape `J`, of functors `A ⟶ Pr^L` that keep limits
of shape `Kᵒᵖ`.  If the squares given by an edge of `A` and an edge of `J` are right adjointable,
then `t` keeps limits of shape `Kᵒᵖ` too.

The colimit over `J` is the infinity-category of Cartesian sections of the family, a limit is that
of its coCartesian sections, and for adjointable squares the sections that are Cartesian along `J`
and coCartesian along `K` can be restricted in either order.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2 and Theorem 5.5.3.18; *Higher algebra*,
Corollary 4.7.4.18.

## Main results

* `InfinityCat.preservesColimitsOfShape_op_of_exchange`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace InfinityCat

variable {A J K S X Q : SSet.{w + 1}}

/-- The diagram on a cone that a limit cone gives is natural in the target. -/
theorem limitDiagram_comp (c : K ⊗ Δ[1] ⟶ A.op) (x : A.op _⦋0⦌) (hx : ι₁ ≫ c = SSet.const x)
    (F : A ⟶ Q) (hx' : ι₁ ≫ c ≫ opFunctor.map F = SSet.const ((opFunctor.map F).app _ x)) :
    limitDiagram (c ≫ opFunctor.map F) _ hx' = limitDiagram c x hx ≫ F := by
  refine (congrArg (opFunctor.map · ≫ opFunctorCompOpFunctorIso.hom.app Q)
    (coneDesc_comp c x hx (opFunctor.map F) hx').symm).trans ?_
  refine (congrArg (· ≫ opFunctorCompOpFunctorIso.hom.app Q)
    (Functor.map_comp opFunctor _ _)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (opFunctorCompOpFunctorIso.hom.naturality F)).trans (Category.assoc _ _ _).symm)

/-- A family of cocones with natural vertices gives a family of diagrams on the cone. -/
theorem exists_coneFamily (H : A ⊗ (J ⊗ Δ[1]) ⟶ Q) (t : A ⟶ Q) (ht : A ◁ ι₁ ≫ H = fst A J ≫ t) :
    ∃ H' : A ⊗ cone J ⟶ Q, A ◁ coneBase J ≫ H' = A ◁ ι₀ ≫ H ∧ A ◁ conePoint J ≫ H' = fst _ _ ≫ t ∧
      ∀ (a : A _⦋0⦌) (hx : ι₁ ≫ lift (SSet.const a) (𝟙 _) ≫ H = SSet.const (t.app _ a)),
        lift (SSet.const a) (𝟙 _) ≫ H' = coneDesc _ _ hx := by
  have hP := (IsPushout.of_hasPushout (ι₁ : J ⟶ J ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from J)).map (tensorLeft A)
  have w : (tensorLeft A).map ι₁ ≫ H =
      (tensorLeft A).map (stdSimplex.isTerminalObj₀.from J) ≫ fst A Δ[0] ≫ t :=
    ht.trans (whiskerLeft_fst_assoc _ _ _).symm
  refine ⟨hP.desc H (fst A Δ[0] ≫ t) w, ?_, hP.inr_desc _ _ _, fun a hx => ?_⟩
  · rw [coneBase, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (hP.inl_desc _ _ _)
  · refine Limits.pushout.hom_ext ?_ ?_
    · rw [coneDesc, Limits.pushout.inl_desc, comp_lift_const_assoc]
      exact congrArg (_ ≫ ·) (hP.inl_desc _ _ _)
    · rw [coneDesc, Limits.pushout.inr_desc, comp_lift_const_assoc]
      refine (congrArg (_ ≫ ·) (hP.inr_desc _ _ _)).trans ?_
      rw [lift_fst_assoc, const_comp]

/-- **A family of presentable infinity-categories is a Cartesian fibration.** -/
theorem IsClassifyingEquivalence.isCoCartesianFibration_op [Quasicategory S]
    {χ : SSet.uliftFunctor.{w + 2, w + 1}.obj S ⟶ PrL.{w, w + 1}} {q : X ⟶ S}
    {e : catElements (χ ≫ PrL.inclusion) ⟶ X}
    (he : IsClassifyingEquivalence (χ ≫ PrL.inclusion) q e) :
    IsCoCartesianFibration (opFunctor.map q) := by
  obtain ⟨h₁, h₂⟩ := he.range_le_iff.1 range_comp_inclusion_le
  exact isCoCartesianFibration_op_of_adjunctions he.1
    (hasRightAdjointTransport_of_presentable he.1 h₁ h₂)

variable [Quasicategory Q] {E : SSet.uliftFunctor.{w + 2, w + 1}.obj Q ⟶ PrL.{w, w + 1}}
  (hE : IsEquivalence E) {q : X ⟶ Q} {e : catElements (E ≫ PrL.inclusion) ⟶ X}
  (he : IsClassifyingEquivalence (E ≫ PrL.inclusion) q e)
include hE he

/-- **Exchange of colimits and limits in `Pr^L`**: let `t : A ⟶ Q` be the colimit over `J` of
functors that keep limits of shape `K.op`.  If the squares given by an edge of `J` and one of `A`
are right adjointable, then `t` keeps these limits. -/
theorem preservesColimitsOfShape_op_of_exchange (hJ : ∀ n, Small.{w} (J.obj n))
    {B : Type (w + 1)} [Category.{0} B] (ψ : J ≅ nerve B) (hK : ∀ n, Small.{w} (K.obj n))
    (H : A ⊗ (J ⊗ Δ[1]) ⟶ Q) (t : A ⟶ Q) (ht : A ◁ ι₁ ≫ H = fst A J ≫ t)
    (hcol : ∀ a : A _⦋0⦌, IsColimitCocone (lift (SSet.const a) (𝟙 _) ≫ H) (t.app _ a))
    (hs : ∀ (a : J _⦋1⦌) (b : A _⦋1⦌), IsRightAdjointableSquare q
      (lift (snd _ _ ≫ SSet.yonedaEquiv.symm b) (fst _ _ ≫ SSet.yonedaEquiv.symm a ≫ ι₀) ≫ H))
    (hlim : ∀ j : J _⦋0⦌, PreservesColimitsOfShape K
      (opFunctor.map (lift (𝟙 A) (SSet.const j) ≫ A ◁ ι₀ ≫ H))) :
    PreservesColimitsOfShape K (opFunctor.map t) := fun c x hc => by
  obtain ⟨hx, -⟩ := id hc
  obtain ⟨H', h₀, h₁, hH⟩ := exists_coneFamily H t ht
  let d := limitDiagram c x hx
  let g : cone J ⊗ (cone K).op ⟶ Q := lift (snd _ _ ≫ d) (fst _ _) ≫ H'
  let pt : (cone J) _⦋0⦌ := (conePoint J).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hk : ∀ k : (cone K).op _⦋0⦌, lift (𝟙 (cone J)) (SSet.const k) ≫ g =
      coneDesc _ _ (hcol (d.app _ k)).1 := fun k => by
    rw [← hH, comp_lift_assoc, lift_snd_assoc, lift_fst, const_comp]
  have ht' : lift (SSet.const pt) (𝟙 (cone K).op) ≫ g = d ≫ t := by
    have e : lift (SSet.const pt) (𝟙 (cone K).op) ≫ lift (snd _ _ ≫ d) (fst _ _) =
        lift d (stdSimplex.isTerminalObj₀.from _) ≫ A ◁ conePoint J := by
      rw [comp_lift, lift_snd_assoc, Category.id_comp, lift_fst, lift_whiskerLeft]
      exact congrArg (lift d) (const_eq_from_comp (conePoint J) _)
    rw [← Category.assoc, e, Category.assoc, h₁, lift_fst_assoc]
  have hj : ∀ j : J _⦋0⦌, lift (SSet.const ((coneBase J).app _ j)) (𝟙 (cone K).op) ≫ g =
      d ≫ lift (𝟙 A) (SSet.const j) ≫ A ◁ ι₀ ≫ H := fun j => by
    rw [← h₀, comp_lift_assoc, lift_snd_assoc, Category.id_comp, lift_fst, ← const_comp,
      lift_whiskerLeft_assoc, comp_lift_assoc, Category.comp_id, ← Category.assoc d, comp_const]
  have hx' : ∀ F : A ⟶ Q, ι₁ ≫ c ≫ opFunctor.map F = SSet.const ((opFunctor.map F).app _ x) :=
    fun F => by rw [reassoc_of% hx, const_comp]
  refine (isColimitCocone_op_iff_descends hE he hK (hx' t)).2 ?_
  rw [limitDiagram_comp c x hx t, ← ht']
  have := mono_coneBase J
  have := mono_coneBase K
  have : Mono (opFunctor.map (coneBase K)) := inferInstanceAs (Mono (opEquivalence.functor.map _))
  refine descends_of_exchange he.1 (he.isCoCartesianFibration_op) g (coneBase J) pt
    (fun k => ?_) (fun k => ?_) (fun a b => ?_) (opFunctor.map (coneBase K)) fun j => ?_
  · rw [hk, show (SSet.const pt : Δ[0] ⟶ cone J) = conePoint J from
      ((const_eq_from_comp (conePoint J) _).trans (congrArg (· ≫ conePoint J)
        (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _)))).trans (Category.id_comp _)]
    exact descends_op_conePoint he.isCoCartesianFibration_op _
  · rw [hk]
    exact ((hcol (d.app _ k)).descends_op hE he ψ hJ (hcol (d.app _ k)).1).1
  · refine (congrArg (IsRightAdjointableSquare q) ?_).mpr (hs a (d.app _ b))
    have e : (SSet.yonedaEquiv.symm a ≫ coneBase J ⊗ₘ SSet.yonedaEquiv.symm b) ≫
        lift (snd _ _ ≫ d) (fst _ _) = lift (snd _ _ ≫ SSet.yonedaEquiv.symm b ≫ d)
          (fst _ _ ≫ SSet.yonedaEquiv.symm a) ≫ A ◁ coneBase J := by
      rw [comp_lift, tensorHom_snd_assoc, tensorHom_fst, lift_whiskerLeft, Category.assoc]
    have e' : SSet.yonedaEquiv.symm b ≫ d = SSet.yonedaEquiv.symm (d.app _ b) := by
      rw [Equiv.eq_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← Category.assoc, e, Category.assoc, h₀, lift_whiskerLeft_assoc, e', Category.assoc]
  · rw [hj, ← limitDiagram_comp c x hx _ (hx' _)]
    exact (isColimitCocone_op_iff_descends hE he hK (hx' _)).1 (hlim j c x hc)

end InfinityCat

end
