import Canon.Lemmas.FactorizationHomology.IntervalRestriction
import Canon.Lemmas.FurtherNotions.CollarBar
import Canon.Lemmas.FurtherNotions.CollarCocone
import Canon.Lemmas.StratifiedFactorization.ExhaustiveEdge
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Functors given by the spaces of manifolds are excisive

Let `F` be a symmetric monoidal functor on `B`-manifolds that forgets the structures, and whose
value on a manifold depends on its space only and sends homotopy equivalences to equivalences.  The
parts of a collar gluing over the disc-like open subsets of `[-1, 1]` are the bar construction of
the cover of the manifold by the two open parts.  So `F` is ⊗-excisive if it sends the bar
constructions of such covers to colimits.

## Main results

* `FurtherNotions.SpacesExcision.isExcisive`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold Limits
open FactorizationHomology (IntervalOp)
open FactorizationHomology.IntervalOp (Disc)
open FurtherNotions.OneMember FurtherNotions.CollarCocone

noncomputable section

namespace FurtherNotions.SpacesExcision

/-- The parts of a space with a product structure over `(-1, 1)` over an isotopy equivalence of
disc-like open subsets of `[-1, 1]` are homotopy equivalent. -/
theorem isHomotopyEquiv_map {X F : Type} [TopologicalSpace X] [TopologicalSpace F] {f : X → ℝ}
    {e : f ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F} (he : ∀ p, ((e p).1 : ℝ) = f p.1)
    (hf : Continuous f) {D : Disc.{0} (Icc (-1 : ℝ) 1) ⥤ TopCat.{0}}
    (ι : D ⟶ (Functor.const _).obj (TopCat.of X)) (hι : ∀ V, IsEmbedding (ι.app V))
    (hr : ∀ V, range (ι.app V) = f ⁻¹' V.down.1) {V V' : Disc.{0} (Icc (-1 : ℝ) 1)} (a : V ⟶ V')
    (h : IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) V.down.1 V'.down.1) :
    (D.map a).hom.IsHomotopyEquiv := by
  obtain ⟨E, hE⟩ := CollarDeformation.exists_homotopyEquiv_of_isIsotopyEquivalence he hf h
  let u (V : Disc.{0} (Icc (-1 : ℝ) 1)) : D.obj V ≃ₜ f ⁻¹' V.down.1 :=
    (hι V).toHomeomorph.trans (Homeomorph.setCongr (hr V))
  let E' := ((u V).toHomotopyEquiv.trans E).trans (u V').symm.toHomotopyEquiv
  have hE' : E'.toFun = (D.map a).hom := ContinuousMap.ext fun x => (u V').injective <| by
    refine ((u V').apply_symm_apply _).trans ((congrArg (fun k => k (u V x)) hE).trans ?_)
    exact Subtype.ext (ConcreteCategory.congr_hom (ι.naturality a) x).symm
  exact hE' ▸ ⟨E'.invFun, E'.left_inv, E'.right_inv⟩

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P] {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
  {Φ : snglrTensorNerve ⟶ V}

/-- **A symmetric monoidal functor on manifolds given by their spaces is excisive**, if it inverts
homotopy equivalences and every space is the colimit of the bar construction of its covers by two
open sets. -/
theorem isExcisive (hF : IsSymMonFunctor (mfldTensor.proj B P) q (toFam ≫ Φ))
    {Ψ : nerve TopCat.{0} ⟶ (underlying q : SSet.{1})}
    (hΦ : nerveMap single ≫ CoherentNerve.ofNerve SnglrFam ≫ Φ =
      nerveMap space ≫ Ψ ≫ (underlying q).ι)
    (hΨ : ∀ {A A' : TopCat.{0}} (a : A ⟶ A'), a.hom.IsHomotopyEquiv →
      IsInvertibleEdge (Edge.mk' (Ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ a))))
    (hbar : ∀ {X : Type} [TopologicalSpace X] (U : Fin 2 → Set X), (∀ i, IsOpen (U i)) →
      ⋃ i, U i = univ → IsColimitCocone
        (nerveCocone ((CoverBar.choicesCocone U).whisker CoverBar.ofDelta) ≫ Ψ)
        (Ψ.app _ (nerveEquiv.symm (TopCat.of X)))) :
    IsExcisive B q (toFam (P := P) ≫ Φ) := by
  refine ⟨hF, fun M f _ T d hd => ?_⟩
  obtain ⟨D, leg, hs, hr'⟩ := exists_strictCocone hd.2.2.2.2.2.2
  have hr U := (hr' U).trans (congrArg (point M ⁻¹' ·) (hd.2.2.2.1 (nerveEquiv.symm U)))
  obtain ⟨F₀, _, e, he⟩ := exists_homeomorph hd.1
  obtain ⟨hf, -, -, -, φ, -⟩ := hd.1
  let g := f.comp (point M)
  let U : Fin 2 → Set (space.obj (manifold M)) := ![{x | -1 < g x}, {x | g x < 1}]
  let c := space.mapCocone ⟨manifold M, leg⟩
  have hc : (nerveCocone c ≫ Ψ) ≫ (underlying q).ι =
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ toFam ≫ Φ :=
    nerveCocone_space_comp hΦ hs
  have hU : ∀ i, IsOpen (U i) := Fin.forall_fin_two.2
    ⟨isOpen_lt continuous_const g.continuous, isOpen_lt g.continuous continuous_const⟩
  have hX : ⋃ i, U i = univ := eq_univ_of_forall fun x => mem_iUnion.2 <| by
    rcases (hf (point M x)).1.lt_or_eq with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, show g x < 1 from h ▸ by norm_num⟩
  have h₀ : ι₀ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫
      toFam ≫ Φ = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T ≫ toFam ≫ Φ := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, altSliceOver.ι₀_cocone]
    exact congrArg (· ≫ toFam ≫ Φ) hd.2.2.1
  have hι (V) : IsEmbedding (c.ι.app V) := (isOpenEmbedding_space_map (leg.app V)).isEmbedding
  have hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q (T ≫ toFam ≫ Φ) := by
    refine ⟨inferInstance, ⟨(Category.assoc _ _ _).trans ((congrArg (T ≫ ·) hF.1).trans hd.2.1),
      fun e he => hF.2 _ (isCoCartesianEdge_of_isExhaustive _ (hd.2.2.2.2.2.1 e he))⟩,
      fun W W' h => ?_⟩
    let A : Disc.{0} (Icc (-1 : ℝ) 1) := ULift.up ⟨W, h.isDiscLike_left⟩
    let A' : Disc.{0} (Icc (-1 : ℝ) 1) := ULift.up ⟨W', h.isDiscLike_right⟩
    let a : A ⟶ A' := ⟨⟨h.subset⟩⟩
    refine isInvertibleEdge_of_edge_eq ?_
      ((hΨ _ (isHomotopyEquiv_map he g.continuous c.ι hι hr a h)).map (underlying q).ι)
    have h₂ : nerveMap (D ⋙ space) ≫ Ψ ≫ (underlying q).ι =
        nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T ≫ toFam ≫ Φ := by
      rw [← h₀, ← hc]
      exact congrArg (· ≫ Ψ ≫ (underlying q).ι) (ι₀_nerveCocone c).symm
    refine (congrArg ((Ψ ≫ (underlying q).ι).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (D ⋙ space) a)).symm.trans ((congrArg (fun φ => φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ a)) h₂).trans ?_)
    exact congrArg ((T ≫ toFam ≫ Φ).app (op ⦋1⦌)) (nerveMap_app_mk₁ (Disc.single _) a)
  refine ⟨IntervalOp.reparam φ ≫ T ≫ toFam ≫ Φ, ?_, h₀, nerveCocone c ≫ Ψ,
    Ψ.app _ (nerveEquiv.symm c.pt), hc, ?_,
    nerveCocone ((CoverBar.choicesCocone U).whisker CoverBar.ofDelta) ≫ Ψ,
    _, hbar U hU hX, ?_⟩
  · exact hT.isModulePair_reparam_comp φ
  · exact (congrArg (· ≫ Ψ) (ι₁_nerveCocone c)).trans (SSet.const_comp _ _)
  · exact CollarDeformation.areNaturallyEquivalent_bar he g.continuous (fun x => hf (point M x))
      (U := U) rfl rfl c.ι hι hr Ψ hΨ

end FurtherNotions.SpacesExcision

end
